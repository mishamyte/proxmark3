#!/usr/bin/env python3
"""
mf32_check.py - fingerprint a MIFARE Classic chip against "MF3.2" behaviour.

ChameLab firmware 2.4.35-cl (commits d9a8dc05, bd62c46d, d90149b6) aligned its
MIFARE Classic emulator with timings and state-machine behaviour measured on
genuine MF3.2 tags; 2.4.36-cl (5e257603) restored the protected-reader 7-bit
HALT probe (A9, A10, C10). This script runs the same probes against a real chip
on the Proxmark3 and reports, per criterion, what the chip did and whether that
matches the MF3.2 reference.

Results:   PASS = behaves like MF3.2,  FAIL = behaves differently,
           INFO = measured only (no MF3.2 reference),  N/A = skipped,  ERR = could not run
           (stored in the JSON as MATCH / DIFF / INFO / N/A / ERR)

Destructive?  Groups A-D only read: no block is written.  Group E (opt-in, --write-blk N)
writes block N: same data, then a value block, then zeros, then writes the original back.

Timings are frame delay times (FDT) from the Proxmark3 trace: tag frame start
minus reader frame end, in carrier cycles (fc, 1/13.56 MHz), the same numbers
as the Start/End columns of `trace list -t 14a`.

Usage (inside the pm3 client):
  script run mf32_check                              read-only tests, key A FFFFFFFFFFFF, block 4
  script run mf32_check --blk 8 -k A0A1A2A3A4A5 --label "NXP 1K"
  script run mf32_check --write-blk 5                also WRITE/VALUE tests on block 5 (restored after)
  script run mf32_check --only A,B                   run only groups A and B
  script run mf32_check --only A9,A10,C10            only the protected-reader probe tests
  script run mf32_check --only R1                    replay of the sniffed protected reader (pre-auth)
  script run mf32_check --compare mf32_*.json        pass/fail summary table of all saved runs
"""

import argparse
import datetime
import json
import os
import re
import statistics
import struct
import sys
import tempfile
import time

FC_PER_US = 13.56

# ISO14443-A: a tag answers on a 128 fc grid, FDT = n*128 + 84 (reader's last bit 1) or + 20 (last bit 0),
# n = 9 for the standard reply. The Proxmark3 adds its own constant to every measured FDT, so short
# timings are judged by slot n after removing that constant, measured on WUPA -> ATQA (ISO: 9*128+84).
ISO_N = 9
ISO_ATQA_FDT = ISO_N * 128 + 84
SLOT_TOL = 0.3                                   # slots (~38 fc), PM3 resolution is 16 fc

# MF3.2 reference timings, from the comments next to MF1_DELAY_* in ChameLab nfc_mf1.c.
# AUTH is noted as "~1828-1892 carrier cycles (n+6)": those fc values sit 112 fc below the ISO n+6
# FDTs (1940/2004), i.e. they were measured from another point of the frame. The slot is what counts.
REF_AUTH_SLOT = ISO_N + 6                        # n+6, ~143-148 us
REF_VALUE_SLOT = ISO_N + 18                      # ~3364 fc in the same convention = 3476 fc ISO = n+18
REF_WRITE_ACK = (36772 * 0.97, 36772 * 1.03)     # ~36772 fc (~2.71 ms), WRITE data ACK
REF_TRANSFER_ACK = (40292 * 0.97, 40292 * 1.03)  # ~40292 fc (~2.97 ms), TRANSFER ACK

ACK = 0x0A
NAK_TBIV = 0x05   # "invalid operation / CRC-parity error", MF3.2 answer to illegal commands
NAK_TBV = 0x01    # "CRC/parity error", MF3.2 answer to bad WRITE data / value operand

ANSI = re.compile(r'\x1b\[[0-9;]*[A-Za-z]')
REPLY_LINE = re.compile(r'^\[\+\]\s+((?:[0-9A-Fa-f]{2}\s*)+?)\s*(?:\[\s*([0-9A-Fa-f]{2})\s+([0-9A-Fa-f]{2})\s*\])?\s*$')


# ----------------------------------------------------------------------------- helpers

def crc_a(data):
    crc = 0x6363
    for b in data:
        b ^= crc & 0xFF
        b = (b ^ (b << 4)) & 0xFF
        crc = ((crc >> 8) ^ (b << 8) ^ (b << 3) ^ (b >> 4)) & 0xFFFF
    return bytes([crc & 0xFF, crc >> 8])


def bcc_ok(cl):
    return len(cl) == 5 and cl[0] ^ cl[1] ^ cl[2] ^ cl[3] == cl[4]


def bad_crc(data):
    c = crc_a(data)
    return bytes([c[0] ^ 0xFF, c[1] ^ 0xFF])


def value_block(value, adr):
    v = struct.pack('<i', value)
    nv = bytes(b ^ 0xFF for b in v)
    return v + nv + v + bytes([adr, adr ^ 0xFF, adr, adr ^ 0xFF])


def sector_of(blk):
    return blk // 4 if blk < 128 else 32 + (blk - 128) // 16


def first_block(sec):
    return sec * 4 if sec < 32 else 128 + (sec - 32) * 16


def trailer_of(blk):
    sec = sector_of(blk)
    return first_block(sec) + (3 if sec < 32 else 15)


def blocks_for_sak(sak):
    if sak == 0x19:
        return 128          # 2K
    if sak == 0x09:
        return 20           # Mini
    if sak & 0x18 == 0x18:
        return 256          # 4K
    return 64               # 1K


def fc(v):
    return '--' if v is None else f'{v:.0f}fc/{v / FC_PER_US:.1f}us'


def odd_parity_bit(b):
    return 1 - bin(b).count('1') % 2


class Frame:
    __slots__ = ('ts', 'dur', 'data', 'resp', 'par')

    def __init__(self, ts, dur, data, resp, par=b''):
        self.ts, self.dur, self.data, self.resp, self.par = ts, dur, data, resp, par

    @property
    def nibble(self):
        # a 4 bit ACK/NAK lasts ~640 fc, a full byte ~1200 fc
        return len(self.data) == 1 and self.dur < 960

    @property
    def last_bit(self):
        """Last bit on air of a reader frame: bit 7 of a short frame, else the parity of the last byte
        (taken from the trace, so it is right for encrypted frames too)."""
        if len(self.data) == 1:
            return (self.data[0] >> 6) & 1
        i = len(self.data) - 1
        if len(self.par) > i // 8:
            return (self.par[i // 8] >> (7 - i % 8)) & 1
        return odd_parity_bit(self.data[-1])

    def hex(self):
        s = self.data.hex(' ').upper()
        return s + '(4b)' if self.nibble else s


def parse_trace(buf):
    frames, pos = [], 0
    while pos + 8 <= len(buf):
        ts, dur, dl = struct.unpack_from('<IHH', buf, pos)
        resp = bool(dl & 0x8000)
        dl &= 0x7FFF
        data = bytes(buf[pos + 8:pos + 8 + dl])
        par = bytes(buf[pos + 8 + dl:pos + 8 + dl + (dl + 7) // 8])
        pos += 8 + dl + (dl + 7) // 8
        frames.append(Frame(ts, dur, data, resp, par))
    return frames


class Step:
    """One pm3 command: its console reply and the trace frames it produced."""

    def __init__(self, cmd, out, frames):
        self.cmd = cmd
        self.out = out
        self.reply = None
        for line in out.splitlines():
            m = REPLY_LINE.match(line.strip())
            if m:
                self.reply = bytes.fromhex(m.group(1) + (m.group(2) or '') + (m.group(3) or ''))
        self.pairs = []
        for f in frames:
            if not f.resp:
                self.pairs.append([f, None])
            elif self.pairs and self.pairs[-1][1] is None:
                self.pairs[-1][1] = f

    def _pair(self, i):
        try:
            return self.pairs[i]
        except IndexError:
            return (None, None)

    def tag(self, i=-1):
        return self._pair(i)[1]

    def answered(self, i=-1):
        return self.tag(i) is not None

    def fdt(self, i=-1):
        r, t = self._pair(i)
        return None if r is None or t is None else t.ts - (r.ts + r.dur)

    def sample(self, i=-1):
        """(fdt, reader last bit) for slot timing, None when the tag stayed silent."""
        r, t = self._pair(i)
        return None if r is None or t is None else (t.ts - (r.ts + r.dur), r.last_bit)

    def dec(self):
        """Firmware-decrypted reply of a --crypto1 command, None when the tag stayed silent."""
        return self.reply if self.answered() else None

    def plain(self, i=-1):
        t = self.tag(i)
        return '--' if t is None else t.hex()

    def enc(self):
        d = self.dec()
        if d is None:
            return '--'
        t = self.tag()
        if t.nibble:
            # also show the nibble as it was on air: equal to a NACK code means the tag did not encrypt it
            return f'{d.hex().upper()}(4b, air {t.data[0] & 0x0F:02X})'
        return d.hex(' ').upper()

    def is_nak(self, code, i=-1):
        t = self.tag(i)
        return t is not None and len(t.data) == 1 and (t.data[0] & 0x0F) == code

    def dec_is(self, code):
        d = self.dec()
        return d is not None and len(d) == 1 and d[0] == code

    def to_json(self):
        return {'cmd': self.cmd,
                'reply': None if self.reply is None else self.reply.hex(),
                'frames': [{'rdr': r.data.hex(), 'tag': None if t is None else t.data.hex(),
                            'fdt': None if t is None else t.ts - (r.ts + r.dur), 'lastbit': r.last_bit}
                           for r, t in self.pairs]}


class Reader:
    def __init__(self, p, verbose):
        self.p = p
        self.verbose = verbose
        self.seen = 0
        self.trace_path = os.path.join(tempfile.gettempdir(), 'mf32_check_tmp.trace').replace('\\', '/')

    def console(self, cmd):
        self.p.console(cmd)
        out = ANSI.sub('', self.p.grabbed_output or '')
        if self.verbose:
            print(f'  pm3> {cmd}')
            for line in out.splitlines():
                if line.strip():
                    print(f'       {line}')
        return out

    off_s = 0.05            # field-off time, --off-ms: slow emulators (stock CU) need longer to re-arm

    def off(self):
        self.console('hf 14a reader --drop')
        time.sleep(self.off_s)    # long enough for the tag to lose power and reset

    def frames(self):
        if os.path.exists(self.trace_path):
            os.remove(self.trace_path)
        path = f'"{self.trace_path}"' if ' ' in self.trace_path else self.trace_path
        self.console(f'trace save -f {path}')
        if not os.path.exists(self.trace_path):
            return []
        with open(self.trace_path, 'rb') as f:
            return parse_trace(f.read())

    def run(self, cmd, clears_trace=False):
        if clears_trace:
            self.seen = 0
        out = self.console(cmd)
        frames = self.frames()
        new, self.seen = frames[self.seen:], len(frames)
        return Step(cmd, out, new)

    wake = 10               # --wake: polls after field-on until a slow emulator (stock CU) boots

    def poll(self, first, data):
        """Repeat a 7-bit REQA/WUPA until the tag answers, like a reader polling a slow tag."""
        s = first
        for _ in range(self.wake):
            if s.answered():
                break
            time.sleep(0.05)
            s = self.raw('-k -b 7', data)
        return s

    def raw(self, flags, data, connect=False):
        """connect=True: power-cycle the field first, then -a/-s (which clears the trace)."""
        if connect:
            self.off()
        return self.run(f'hf 14a raw {flags} {data}', clears_trace=connect)


class Result:
    def __init__(self, tid, name, expected):
        self.tid, self.name, self.expected = tid, name, expected
        self.measured, self.verdict, self.note = '', 'ERR', ''
        self.values = {}
        self.steps = []

    def keep(self, *steps):
        self.steps.extend(s for s in steps if s is not None)

    def set(self, measured, ok, ref=True):
        self.measured = measured
        self.verdict = ('MATCH' if ok else 'DIFF') if ref else 'INFO'
        return self

    def to_json(self):
        return {'id': self.tid, 'name': self.name, 'expected': self.expected,
                'measured': self.measured, 'verdict': self.verdict, 'note': self.note,
                'values': self.values, 'steps': [s.to_json() for s in self.steps]}


def stats(vals):
    vals = [v for v in vals if v is not None]
    if not vals:
        return None
    return {'min': min(vals), 'med': statistics.median(vals), 'max': max(vals), 'n': len(vals)}


def fmt_stats(st):
    if st is None:
        return 'no response'
    if st['n'] == 1 or st['min'] == st['max']:
        return fc(st['med'])
    return f"{fc(st['med'])} ({st['min']}..{st['max']}, n={st['n']})"


def iso_slot(fdt, last_bit, offset):
    return (fdt - offset - (84 if last_bit else 20)) / 128


def slot_timing(res, samples, offset, target):
    """Judge (fdt, last_bit) samples by ISO slot n, with the PM3 offset measured in T0 removed."""
    samples = [s for s in samples if s is not None]
    st = stats([f for f, _ in samples])
    res.values['fdt'] = st
    if not samples:
        res.measured, res.verdict = 'no response / no ACK', 'DIFF'
        return res
    if offset is None:
        res.measured, res.verdict = fmt_stats(st) + ' (no T0 calibration)', 'ERR'
        return res
    slot = statistics.median(iso_slot(f, b, offset) for f, b in samples)
    res.values.update({'slot': slot, 'offset': offset})
    return res.set(f'{fmt_stats(st)} = n+{slot - ISO_N:.1f} (PM3 offset {offset:+.0f})',
                   abs(slot - target) <= SLOT_TOL)


def timing(res, st, win):
    res.values['fdt'] = st
    if st is None:
        # no ACK where MF3.2 sends one is a behaviour difference; without a reference it is an error
        res.measured, res.verdict = 'no response / no ACK', 'DIFF' if win else 'ERR'
    elif win is None:
        res.set(fmt_stats(st), True, ref=False)
    else:
        res.set(fmt_stats(st), win[0] <= st['med'] <= win[1])
    return res


# ----------------------------------------------------------------------------- card context

class Ctx:
    def __init__(self, r, args):
        self.r = r
        self.args = args
        self.blk = args.blk
        self.kt = 1 if args.keytype.upper() == 'B' else 0
        self.key = args.key.upper()
        self.uid = self.cl1 = self.atqa = None
        self.sak = None
        self.nblocks = args.blocks
        self.offset = None      # PM3 FDT offset vs ISO, from WUPA -> ATQA

    def auth(self, blk=None, kt=None, key=None, nested=False):
        blk = self.blk if blk is None else blk
        kt = self.kt if kt is None else kt
        data = f'{0x60 + kt:02X}{blk:02X}{key or self.key}'
        if nested:
            s = self.r.raw('--crypto1 -k -c', data)
        else:
            s = self.r.raw('--crypto1 -s -3 -k -c', data, connect=True)
        s.ok = s.reply == bytes([ACK]) and 'select' not in s.out.lower()
        return s

    def enc(self, data, crc=True):
        return self.r.raw('--crypto1 -k -c' if crc else '--crypto1 -k', data)

    def read_block(self, blk):
        a = self.auth(blk)
        if not a.ok:
            return None
        rd = self.enc(f'30{blk:02X}')
        d = rd.dec()
        if d is not None and len(d) == 18 and crc_a(d[:16]) == d[16:]:
            return d[:16]
        return None

    def write_block(self, blk, data16):
        a = self.auth(blk)
        if not a.ok:
            return False
        if not self.enc(f'A0{blk:02X}').dec_is(ACK):
            return False
        return self.enc(data16.hex()).dec_is(ACK)

    def other_sector_block(self):
        sec = sector_of(self.blk)
        nxt = first_block(sec + 1)
        return nxt if nxt < self.nblocks else first_block(sec - 1)


def discover(ctx):
    """T0: select by hand, collect UID/SAK and the PM3 baseline FDT for ATQA and SAK."""
    r = ctx.r
    res = Result('T0', 'Baseline select, ATQA/SAK FDT', 'ATQA/SAK at ISO FDT (~1172/1236 fc)')
    for _ in range(3):      # a weak link garbles the UID: retry until the BCC is right
        s0 = r.poll(r.raw('-a -k -b 7', '52', connect=True), '52')
        s1 = r.raw('-k', '9320')
        if s0.answered() and s1.answered() and bcc_ok(s1.tag().data):
            break
    res.keep(s0, s1)
    if not s0.answered() or not s1.answered() or len(s1.tag().data) != 5:
        res.measured = 'no card / no anticollision answer'
        return res
    if not bcc_ok(s1.tag().data):
        res.measured = f'UID read with bad BCC ({s1.plain()}): move the card closer'
        return res
    ctx.atqa = s0.tag().data
    ctx.cl1 = s1.tag().data
    s2 = r.raw('-k -c', '9370' + ctx.cl1.hex())
    res.keep(s2)
    if not s2.answered():
        res.measured = 'no SAK'
        return res
    ctx.sak = s2.tag().data[0]
    ctx.uid = ctx.cl1[:4]
    if ctx.cl1[0] == 0x88:
        s3 = r.raw('-k', '9520')
        res.keep(s3)
        if s3.answered() and len(s3.tag().data) == 5:
            cl2 = s3.tag().data
            s4 = r.raw('-k -c', '9570' + cl2.hex())
            res.keep(s4)
            if s4.answered():
                ctx.sak = s4.tag().data[0]
            ctx.uid = ctx.cl1[1:4] + cl2[:4]
    # calibration: WUPA -> ATQA is n=9 on every ISO tag; a few more samples for a stable median
    atqa = [s0.fdt()]
    for _ in range(4):
        s = r.raw('-a -k -b 7', '52', connect=True)
        if s.answered():
            atqa.append(s.fdt())
    r.off()
    if ctx.nblocks is None:
        ctx.nblocks = blocks_for_sak(ctx.sak)
    atqa_med = statistics.median(atqa)
    ctx.offset = atqa_med - ISO_ATQA_FDT
    res.values = {'atqa_fdt': atqa_med, 'atqa_fdts': atqa, 'sak_fdt': s2.fdt(), 'offset': ctx.offset}
    return res.set(f'UID {ctx.uid.hex().upper()} ATQA {ctx.atqa.hex().upper()} SAK {ctx.sak:02X}; '
                   f'ATQA {fc(atqa_med)} -> PM3 offset {ctx.offset:+.0f} fc', True, ref=False)


# ----------------------------------------------------------------------------- group A: ISO14443-3 state machine

def t_a1(ctx):
    res = Result('A1', 'READY + REQA', 'ATQA, then silence (back to IDLE), then ATQA')
    r = ctx.r
    s = [r.raw('-a -k -b 7', '26', connect=True), r.raw('-k -b 7', '26'), r.raw('-k -b 7', '26')]
    res.keep(*s)
    return res.set(' / '.join(x.plain() for x in s),
                   s[0].answered() and not s[1].answered() and s[2].answered())


def t_a2(ctx):
    res = Result('A2', 'READY + junk 7-bit frame (35)', 'ATQA, silence, then 93 20 ignored (IDLE)')
    r = ctx.r
    s = [r.raw('-a -k -b 7', '26', connect=True), r.raw('-k -b 7', '35'), r.raw('-k', '9320')]
    res.keep(*s)
    return res.set(' / '.join(x.plain() for x in s),
                   s[0].answered() and not s[1].answered() and not s[2].answered())


def t_a3(ctx):
    res = Result('A3', 'ACTIVE (selected, no auth) + REQA', 'ATQA right away, then answers 93 20 (READY)')
    r = ctx.r
    s0 = r.raw('-s -3 -k -b 7', '26', connect=True)
    s1 = r.raw('-k', '9320')
    res.keep(s0, s1)
    if 'select' in s0.out.lower():
        res.measured = 'select failed'
        return res
    return res.set(f'{s0.plain()} / {s1.plain()}', s0.answered() and s1.answered())


def t_a4(ctx):
    res = Result('A4', 'HALT, then REQA / WUPA', 'REQA ignored, WUPA -> ATQA')
    r = ctx.r
    s = [r.raw('-s -3 -k -c', '5000', connect=True), r.raw('-k -b 7', '26'), r.raw('-k -b 7', '52')]
    res.keep(*s)
    return res.set(f'HLTA {s[0].plain()} / REQA {s[1].plain()} / WUPA {s[2].plain()}',
                   not s[0].answered() and not s[1].answered() and s[2].answered())


def t_a5(ctx):
    res = Result('A5', 'Anticollision with partial UID (NVB 30..60)', 'remaining CL1 bytes for every NVB')
    r = ctx.r
    s0 = r.raw('-a -k -b 7', '26', connect=True)
    s1 = r.raw('-k', '9320')
    res.keep(s0, s1)
    if not s1.answered() or not bcc_ok(s1.tag().data):
        res.measured = 'no / garbled anticollision answer'
        return res
    cl1 = s1.tag().data
    parts, ok = [], True
    for k in range(1, 5):
        s = r.raw('-k', f'93{0x20 + 0x10 * k:02X}' + cl1[:k].hex())
        res.keep(s)
        good = s.answered() and s.tag().data == cl1[k:]
        ok &= good
        parts.append(f'{0x20 + 0x10 * k:02X}:{"ok" if good else s.plain()}')
    return res.set(' '.join(parts), ok)


def _bad_select(ctx, tid, name, make_frame):
    res = Result(tid, name, 'no SAK, then REQA -> ATQA (dropped to IDLE)')
    r = ctx.r
    s0 = r.raw('-a -k -b 7', '26', connect=True)
    s1 = r.raw('-k', '9320')
    res.keep(s0, s1)
    if not s1.answered() or not bcc_ok(s1.tag().data):
        res.measured = 'no / garbled anticollision answer'
        return res
    s2 = r.raw('-k', make_frame(s1.tag().data))
    s3 = r.raw('-k -b 7', '26')
    res.keep(s2, s3)
    return res.set(f'SEL {s2.plain()} / REQA {s3.plain()}', not s2.answered() and s3.answered())


def t_a6(ctx):
    def frame(cl1):
        f = bytes([0x93, 0x70]) + cl1[:4] + bytes([cl1[4] ^ 0xFF])
        return (f + crc_a(f)).hex()
    return _bad_select(ctx, 'A6', 'SELECT with wrong BCC', frame)


def t_a7(ctx):
    def frame(cl1):
        f = bytes([0x93, 0x70]) + cl1
        return (f + bad_crc(f)).hex()
    return _bad_select(ctx, 'A7', 'SELECT with bad CRC', frame)


def t_a8(ctx):
    res = Result('A8', 'Fudan probe 50(7) in IDLE, then REQA', '50(7) ignored, REQA -> ATQA')
    r = ctx.r
    s = [r.raw('-a -k -b 7', '50', connect=True), r.raw('-k -b 7', '26')]
    res.keep(*s)
    return res.set(f'{s[0].plain()} / {s[1].plain()}', not s[0].answered() and s[1].answered())


PROBE_IDS = ('A9', 'A10', 'C10')
PROBE_EXPECT = 'ATQA, SELECT ignored, then REQA/93 20 normal'
PROBE_NOTE = ('protected (IronLogic/Fudan) reader probe; reference: ChameLab 2.4.36-cl commit 5e257603, '
              'after u_n_k real-tag analysis')


def _reader_probe(ctx, res, pre):
    """After the 7-bit probe frames in `pre`: REQA -> ATQA, SELECT -> silence, then a normal REQA + 93 20."""
    r = ctx.r
    res.note = PROBE_NOTE
    rq = r.raw('-k -b 7', '26')
    sel = r.raw('-k -c', '9370' + ctx.cl1.hex())
    rq2 = r.raw('-k -b 7', '26')
    ac = r.raw('-k', '9320')
    res.keep(*pre, rq, sel, rq2, ac)
    ac_ok = ac.answered() and ac.tag().data == ctx.cl1
    pre_txt = ' '.join(x.plain() for x in pre)
    return res.set(f'{pre_txt} / REQA {rq.plain()} / SEL {sel.plain()} / REQA {rq2.plain()} / '
                   f'AC {"ok" if ac_ok else ac.plain()}',
                   not any(x.answered() for x in pre) and rq.answered() and not sel.answered()
                   and rq2.answered() and ac_ok)


def t_a9(ctx):
    res = Result('A9', 'Reader probe from IDLE: 50(7) REQA SELECT', PROBE_EXPECT)
    return _reader_probe(ctx, res, [ctx.r.raw('-a -k -b 7', '50', connect=True)])


def t_a10(ctx):
    res = Result('A10', 'Probe while selected: 50(7) 40(7) REQA SEL', PROBE_EXPECT)
    r = ctx.r
    s0 = r.raw('-s -3 -k -b 7', '50', connect=True)
    if 'select' in s0.out.lower():
        res.keep(s0)
        res.measured = 'select failed'
        return res
    return _reader_probe(ctx, res, [s0, r.raw('-k -b 7', '40')])


# ----------------------------------------------------------------------------- group R: replay of a sniffed protected reader

def t_r1(ctx):
    """Pre-auth part of a protected (IronLogic-style) reader, sniffed 2026-12-04:
    select, RATS, REQA, select, 50(7), 40(7), REQA [again if no ATQA], probe SELECT, REQA, SELECT, then AUTH.
    Reader verdicts in the sniffs: probe SELECT ignored -> valid AUTH 0 (pass); SAK -> fake {aR} on AUTH 0
    (reject); NACK to 50(7) -> no AUTH at all (reject)."""
    res = Result('R1', 'Replay sniffed reader: RATS, REQA, probe',
                 'ATQA after RATS; 50/40(7) silent; ATQA; probe SELECT ignored; SAK')
    r = ctx.r
    sel = '9370' + ctx.cl1.hex()
    for _ in range(3):      # a missed setup select is a weak link, not the reader check: retry
        s = {}
        s['rq0'] = r.poll(r.raw('-a -k -b 7', '26', connect=True), '26')   # the reader polls too
        for _ in range(5):      # a just-woken emulator can miss a frame: re-select in the same field, like the reader
            s['ac0'] = r.raw('-k', '9320')
            s['sel0'] = r.raw('-k -c', sel)
            if s['sel0'].answered():
                break
            s['rq0'] = r.poll(r.raw('-k -b 7', '26'), '26')
        s['rats'] = r.raw('-k -c', 'E080')
        s['rq1'] = r.raw('-k -b 7', '26')
        s['ac1'] = r.raw('-k', '9320')
        s['sel1'] = r.raw('-k -c', sel)
        s['p50'] = r.raw('-k -b 7', '50')
        s['p40'] = r.raw('-k -b 7', '40')
        s['rq2'] = r.raw('-k -b 7', '26')
        if not s['rq2'].answered():         # the reader sends REQA again when it gets no ATQA
            s['rq2b'] = r.raw('-k -b 7', '26')
        s['sel2'] = r.raw('-k -c', sel)
        if not s['sel2'].answered():        # the reader re-selects when the probe SELECT got no SAK
            s['rq3'] = r.raw('-k -b 7', '26')
            s['sel3'] = r.raw('-k -c', sel)
        ans = {k: v.answered() for k, v in s.items()}
        setup_ok = ans['rq0'] and ans['sel0'] and (not ans['rq1'] or (ans['ac1'] and ans['sel1']))
        if setup_ok:
            break
    res.keep(*s.values())
    if not setup_ok:
        res.measured = 'setup select failed 3 times: weak link?'
        return res
    txt = (f"RATS {s['rats'].plain()} / REQA {s['rq1'].plain()} / 50 {s['p50'].plain()} 40 {s['p40'].plain()} / "
           f"REQA {s['rq2'].plain()}" + (f" REQA {s['rq2b'].plain()}" if 'rq2b' in s else '') +
           f" / SEL {s['sel2'].plain()}")
    if 'sel3' in s:
        txt += f" / REQA {s['rq3'].plain()} / SEL {s['sel3'].plain()}"
    checks = [
        (ans['rq1'], 'no ATQA after RATS'),
        (not ans['p50'] and not ans['p40'], 'answers 50/40(7)'),
        (ans['rq2'] or ans.get('rq2b'), 'no ATQA after probe'),
        (not ans['sel2'], 'SAK on probe SELECT'),     # the reader then fakes AUTH 0
        (ans.get('rq3') and ans.get('sel3'), 'no SAK at the end'),
    ]
    bad = next((why for ok, why in checks if not ok), None)
    if bad:
        res.values['short'] = bad
    return res.set(txt, bad is None)


# ----------------------------------------------------------------------------- group B: unauthenticated errors

def _plain_nak(ctx, tid, name, data):
    res = Result(tid, name, 'plain NACK 05 (4 bit)')
    s = ctx.r.raw('-s -3 -k -c', data, connect=True)
    res.keep(s)
    if 'select' in s.out.lower():
        res.measured = 'select failed'
        return res
    res.values['fdt'] = s.fdt()
    return res.set(f'{s.plain()} @ {fc(s.fdt())}', s.is_nak(NAK_TBIV))


def t_b1(ctx):
    return _plain_nak(ctx, 'B1', 'READ 30 00 without auth', '3000')


def t_b2(ctx):
    return _plain_nak(ctx, 'B2', 'Unknown cmd 64 00 (FM11RF08S backdoor auth)', '6400')


def t_b3(ctx):
    return _plain_nak(ctx, 'B3', 'RATS E0 80 (Classic has no ATS)', 'E080')


def t_b4(ctx):
    if ctx.nblocks >= 256:
        res = Result('B4', 'AUTH to block past card size', 'plain NACK 05')
        res.verdict, res.measured = 'N/A', '4K card: every block number is valid'
        return res
    return _plain_nak(ctx, 'B4', f'AUTH to block {ctx.nblocks} (past card size)', f'60{ctx.nblocks:02X}')


# ----------------------------------------------------------------------------- group C: authenticated

def need_auth(res, s):
    res.keep(s)
    if not s.ok:
        res.verdict = 'N/A'
        res.measured = f'auth to block {s.cmd.split()[-1][2:4]} failed (key?)'
        return False
    return True


def t_c_timing(ctx):
    """C1..C4 share sessions: first AUTH, {nR}{aR}->{aT}, READ, nested AUTH."""
    c1 = Result('C1', 'AUTH -> nT FDT', f'ISO slot n+{REF_AUTH_SLOT - ISO_N} (~143-148 us)')
    c2 = Result('C2', '{nR}{aR} -> {aT} FDT', '(no reference)')
    c3 = Result('C3', 'READ -> data FDT', '(no reference)')
    c4 = Result('C4', 'Nested AUTH -> {nT} FDT', '(no reference)')
    nt, at, rd, ne = [], [], [], []
    for _ in range(ctx.args.repeat):
        a = ctx.auth()
        if not need_auth(c1, a):
            for x in (c2, c3, c4):
                x.verdict, x.measured = 'N/A', c1.measured
            return [c1, c2, c3, c4]
        nt.append(a.sample(-2))
        at.append(a.fdt(-1))
        s = ctx.enc(f'30{ctx.blk:02X}')
        n = ctx.auth(nested=True)
        c3.keep(s)
        c4.keep(n)
        rd.append(s.fdt())
        if n.ok:
            ne.append(n.fdt(-2))
    ctx.r.off()
    slot_timing(c1, nt, ctx.offset, REF_AUTH_SLOT)
    timing(c2, stats(at), None)
    timing(c3, stats(rd), None)
    timing(c4, stats(ne), None)
    return [c1, c2, c3, c4]


def t_c5(ctx):
    other = ctx.other_sector_block()
    res = Result('C5', f'READ block {other} (other sector)', 'encrypted NACK 05, then session dead')
    a = ctx.auth()
    if not need_auth(res, a):
        return res
    s1 = ctx.enc(f'30{other:02X}')
    s2 = ctx.enc(f'30{ctx.blk:02X}')
    res.keep(s1, s2)
    return res.set(f'{s1.enc()} / next READ {s2.enc()}', s1.dec_is(NAK_TBIV) and not s2.answered())


def t_c6(ctx):
    res = Result('C6', 'Unknown cmd E0 80 while authenticated', 'encrypted NACK 05')
    a = ctx.auth()
    if not need_auth(res, a):
        return res
    s = ctx.enc('E080')
    res.keep(s)
    return res.set(s.enc(), s.dec_is(NAK_TBIV))


def t_c7(ctx):
    res = Result('C7', 'Nested AUTH to block past card size', 'encrypted NACK 05')
    if ctx.nblocks >= 256:
        res.verdict, res.measured = 'N/A', '4K card: every block number is valid'
        return res
    a = ctx.auth()
    if not need_auth(res, a):
        return res
    s = ctx.enc(f'{0x60 + ctx.kt:02X}{ctx.nblocks:02X}')   # 4 byte frame: not the firmware auth shortcut
    res.keep(s)
    return res.set(s.enc(), s.dec_is(NAK_TBIV))


def t_c8(ctx):
    res = Result('C8', 'REQA while authenticated', 'silence (drops to IDLE), then REQA -> ATQA')
    a = ctx.auth()
    if not need_auth(res, a):
        return res
    s1 = ctx.r.raw('-k -b 7', '26')
    s2 = ctx.r.raw('-k -b 7', '26')
    res.keep(s1, s2)
    return res.set(f'{s1.plain()} / {s2.plain()}', not s1.answered() and s2.answered())


def t_c10(ctx):
    res = Result('C10', 'Probe after auth: 50(7) REQA SELECT', PROBE_EXPECT)
    a = ctx.auth()
    if not need_auth(res, a):
        return res
    return _reader_probe(ctx, res, [ctx.r.raw('-k -b 7', '50')])


def t_c9(ctx):
    res = Result('C9', 'AUTH with key B while key B is readable', 'auth succeeds ({aT} sent)')
    if ctx.kt != 0:
        res.verdict, res.measured = 'N/A', 'needs key A (-t A)'
        return res
    tr = trailer_of(ctx.blk)
    a = ctx.auth(tr)
    if not need_auth(res, a):
        return res
    rd = ctx.enc(f'30{tr:02X}')
    res.keep(rd)
    d = rd.dec()
    if d is None or len(d) != 18:
        res.verdict, res.measured = 'N/A', f'trailer {tr} not readable with key A'
        return res
    c1 = (d[7] >> 7) & 1
    c2 = (d[8] >> 3) & 1
    c3 = (d[8] >> 7) & 1
    cond = c1 << 2 | c2 << 1 | c3
    res.values['trailer_cond'] = f'{c1}{c2}{c3}'
    if cond not in (0b000, 0b010, 0b001):
        res.verdict, res.measured = 'N/A', f'key B not readable (C1C2C3={c1}{c2}{c3})'
        return res
    keyb = d[10:16].hex().upper()
    b = ctx.auth(ctx.blk, kt=1, key=keyb)
    res.keep(b)
    extra = ''
    if b.ok:
        s = ctx.enc(f'30{ctx.blk:02X}')
        res.keep(s)
        extra = f', READ -> {s.enc()}'
    return res.set(f'key B {keyb}: auth {"OK" if b.ok else "refused"}{extra}', b.ok)


# ----------------------------------------------------------------------------- group D: parity on {nR}{aR}

def _isen(ctx, flag):
    kt = '-b' if ctx.kt else '-a'
    ctx.r.off()
    s = ctx.r.run(f'hf mf isen --blk {ctx.blk} {kt} -k {ctx.key} -n 0 {flag}'.strip(), clears_trace=True)
    for i in range(len(s.pairs) - 1, -1, -1):
        if len(s.pairs[i][0].data) == 8:
            return s, s.answered(i), True
    return s, False, False


def t_d(ctx):
    d1 = Result('D1', '{nR}{aR} with a parity error', 'no {aT} (parity is checked)')
    d2 = Result('D2', '{nR}{aR} wrong value, right parity', 'no {aT}')
    s0, ok0, seen0 = _isen(ctx, '')
    d1.keep(s0)
    if not (seen0 and ok0):
        for x in (d1, d2):
            x.verdict = 'N/A'
            x.measured = 'control auth (no corruption) failed'
        return [d1, d2]
    s1, at1, _ = _isen(ctx, '--corruptnrarparity')
    s2, at2, _ = _isen(ctx, '--corruptnrar')
    d1.keep(s1)
    d2.keep(s2)
    ctx.r.off()
    d1.set('{aT} sent' if at1 else 'silent', not at1)
    d2.set('{aT} sent' if at2 else 'silent', not at2)
    return [d1, d2]


# ----------------------------------------------------------------------------- group E: write / value (opt-in)

def t_e(ctx):
    wb = ctx.args.write_blk
    names = [('E1', 'WRITE data -> ACK FDT', f'{REF_WRITE_ACK[0]:.0f}..{REF_WRITE_ACK[1]:.0f} fc (~2.71 ms)'),
             ('E2', 'WRITE data with bad CRC', 'encrypted NACK 01'),
             ('E3', 'DEC/INC/RESTORE -> ACK FDT', f'ISO slot n+{REF_VALUE_SLOT - ISO_N} (~256 us)'),
             ('E4', 'TRANSFER -> ACK FDT', f'{REF_TRANSFER_ACK[0]:.0f}..{REF_TRANSFER_ACK[1]:.0f} fc (~2.97 ms)'),
             ('E5', 'Value operand: no answer', 'silence after the 4 byte operand'),
             ('E6', 'INC operand of wrong length (3 bytes)', 'encrypted NACK 01'),
             ('E7', 'INC operand with bad CRC', 'encrypted NACK 01'),
             ('E8', 'DEC on block that is not a value block', 'encrypted NACK 05'),
             ('E9', 'TRANSFER without a value operation', 'encrypted NACK 05')]
    res = {tid: Result(tid, name, exp) for tid, name, exp in names}

    def skip(msg):
        for x in res.values():
            if x.verdict == 'ERR' and not x.measured:
                x.verdict, x.measured = 'N/A', msg
        return list(res.values())

    if wb is None:
        return skip('add --write-blk N to run')
    if wb == 0 or wb == trailer_of(wb) or wb >= ctx.nblocks:
        return skip(f'block {wb} is block 0, a trailer or past card size')

    orig = ctx.read_block(wb)
    if orig is None:
        return skip(f'cannot auth/read block {wb}')
    print(f'[=] Block {wb} original data: {orig.hex().upper()}  (restored at the end)')
    changed = False

    try:
        # E1: WRITE (same data back)
        a = ctx.auth(wb)
        s1 = ctx.enc(f'A0{wb:02X}')
        s2 = ctx.enc(orig.hex()) if s1.dec_is(ACK) else None
        res['E1'].keep(a, s1, s2)
        if s2 is None:
            return skip(f'WRITE to block {wb} refused ({s1.enc()}): no write permission?')
        res['E1'].values['cmd_ack_fdt'] = s1.fdt()
        if s2.dec_is(ACK):
            timing(res['E1'], stats([s2.fdt()]), REF_WRITE_ACK)
        else:
            res['E1'].set(f'data phase reply {s2.enc()}', False)

        # E2: WRITE with bad CRC (same data, so nothing changes if the chip accepts it)
        a = ctx.auth(wb)
        s1 = ctx.enc(f'A0{wb:02X}')
        s2 = ctx.enc((orig + bad_crc(orig)).hex(), crc=False)
        res['E2'].keep(a, s1, s2)
        res['E2'].set(s2.enc(), s2.dec_is(NAK_TBV))

        # E3/E4/E5: value ops on a value block
        changed = True
        if not ctx.write_block(wb, value_block(100, wb)):
            raise RuntimeError('could not format value block')
        ack1, xfer, silent = [], [], True
        parts = []
        for op, name in ((0xC0, 'DEC'), (0xC1, 'INC'), (0xC2, 'RST')):
            a = ctx.auth(wb)
            s1 = ctx.enc(f'{op:02X}{wb:02X}')
            s2 = ctx.enc(struct.pack('<i', 1).hex())
            s3 = ctx.enc(f'B0{wb:02X}')
            res['E3'].keep(a, s1, s2, s3)
            ack1.append(s1.sample() if s1.dec_is(ACK) else None)
            xfer.append(s3.fdt() if s3.dec_is(ACK) else None)
            silent &= not s2.answered()
            parts.append(f'{name}:{s1.enc()}/{s2.enc()}/{s3.enc()}')
        slot_timing(res['E3'], ack1, ctx.offset, REF_VALUE_SLOT)
        timing(res['E4'], stats(xfer), REF_TRANSFER_ACK)
        res['E5'].set(' '.join(parts), silent)

        # E6: operand of wrong length
        a = ctx.auth(wb)
        s1 = ctx.enc(f'C1{wb:02X}')
        s2 = ctx.enc('010000')
        res['E6'].keep(a, s1, s2)
        res['E6'].set(f'{s1.enc()} / {s2.enc()}', s1.dec_is(ACK) and s2.dec_is(NAK_TBV))

        # E7: operand with bad CRC
        a = ctx.auth(wb)
        s1 = ctx.enc(f'C1{wb:02X}')
        op = struct.pack('<i', 1)
        s2 = ctx.enc((op + bad_crc(op)).hex(), crc=False)
        res['E7'].keep(a, s1, s2)
        res['E7'].set(f'{s1.enc()} / {s2.enc()}', s1.dec_is(ACK) and s2.dec_is(NAK_TBV))

        # E8: DEC on a block of zeros (not a valid value block)
        if not ctx.write_block(wb, bytes(16)):
            raise RuntimeError('could not write zero block')
        a = ctx.auth(wb)
        s1 = ctx.enc(f'C0{wb:02X}')
        res['E8'].keep(a, s1)
        res['E8'].set(s1.enc(), s1.dec_is(NAK_TBIV))

        # E9: TRANSFER with no value operation in this session
        a = ctx.auth(wb)
        s1 = ctx.enc(f'B0{wb:02X}')
        res['E9'].keep(a, s1)
        res['E9'].set(s1.enc(), s1.dec_is(NAK_TBIV))
    finally:
        if changed:
            restore(ctx, wb, orig)
    return list(res.values())


def restore(ctx, wb, orig):
    for _ in range(3):
        if ctx.write_block(wb, orig) and ctx.read_block(wb) == orig:
            ctx.r.off()
            print(f'[+] Block {wb} restored.')
            ctx.restored = True
            return
    ctx.r.off()
    ctx.restored = False
    print(f'[!] Block {wb} NOT restored. Write it back by hand:')
    kt = 'b' if ctx.kt else 'a'
    print(f'[!]   hf mf wrbl --blk {wb} -{kt} -k {ctx.key} -d {orig.hex().upper()}')


# ----------------------------------------------------------------------------- output

GROUPS = {
    'A': [t_a1, t_a2, t_a3, t_a4, t_a5, t_a6, t_a7, t_a8, t_a9, t_a10],
    'B': [t_b1, t_b2, t_b3, t_b4],
    'C': [t_c_timing, t_c5, t_c6, t_c7, t_c8, t_c9, t_c10],
    'D': [t_d],
    'R': [t_r1],
    'E': [t_e],
}

# functions that report several test IDs
BUNDLED = {t_c_timing: ('C1', 'C2', 'C3', 'C4'), t_d: ('D1', 'D2'), t_e: tuple(f'E{i}' for i in range(1, 10))}


def ids_of(fn):
    return BUNDLED.get(fn, (fn.__name__[2:].upper(),))


def pick_tests(only):
    """--only takes groups (A) and test IDs (A9, C10) mixed; C2 runs the whole C1..C4 bundle."""
    all_fns = [(g, fn) for g, fns in GROUPS.items() for fn in fns]
    if not only:
        return [fn for _, fn in all_fns]
    items = {x.strip().upper() for x in only.split(',') if x.strip()}
    known = set(GROUPS) | {i for _, fn in all_fns for i in ids_of(fn)}
    for bad in sorted(items - known):
        print(f'[!] --only: unknown group/test {bad}')
    return [fn for g, fn in all_fns if g in items or items & set(ids_of(fn))]

COLORS = {'MATCH': '\x1b[32m', 'DIFF': '\x1b[31m', 'ERR': '\x1b[33m', 'N/A': '\x1b[90m', 'INFO': '\x1b[36m'}
BADGE = {'MATCH': '✅ PASS', 'DIFF': '❌ FAIL', 'INFO': 'ℹ️ INFO', 'N/A': '➖ N/A', 'ERR': '⚠️ ERR'}
BADGE_ASCII = {'MATCH': '[PASS]', 'DIFF': '[FAIL]', 'INFO': '[INFO]', 'N/A': '[N/A]', 'ERR': '[ERR]'}


USE_COLOR = hasattr(sys.stdout, 'isatty') and sys.stdout.isatty()


def paint(verdict, text):
    return f"{COLORS.get(verdict, '')}{text}\x1b[0m" if USE_COLOR else text


def badge(verdict):
    b = BADGE.get(verdict, verdict)
    enc = getattr(sys.stdout, 'encoding', None) or 'ascii'
    try:
        b.encode(enc)
        return b
    except (UnicodeEncodeError, LookupError):
        return BADGE_ASCII.get(verdict, verdict)


def print_table(results):
    """Markdown-style table; the result column is last so wide emoji cannot break the alignment."""
    rows = [(r.tid, r.name, r.expected, r.measured, r.verdict) for r in results]
    head = ('ID', 'Test', 'MF3.2 expects', 'Measured')
    w = [min(max(len(str(x[i])) for x in rows + [head]), lim) for i, lim in enumerate((4, 44, 46, 60))]

    def cell(text, i):
        text = str(text)
        return (text if len(text) <= w[i] else text[:w[i] - 1] + '…').ljust(w[i])

    print('| ' + ' | '.join(cell(h, i) for i, h in enumerate(head)) + ' | Result |')
    print('|' + '|'.join('-' * (x + 2) for x in w) + '|--------|')
    for tid, name, exp, meas, verdict in rows:
        cells = ' | '.join(cell(v, i) for i, v in enumerate((tid, name, exp, meas)))
        print(f'| {cells} | {paint(verdict, badge(verdict))} |')
    counts = {}
    for r in results:
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
    order = ['MATCH', 'DIFF', 'INFO', 'N/A', 'ERR']
    print('\n' + '   '.join(paint(k, f'{badge(k)}: {counts[k]}') for k in order if k in counts))


def rescore(doc):
    """Re-judge C1/E3 of a saved run by ISO slot (runs saved before slot timing existed). True if changed."""
    res = {t['id']: t for t in doc['results']}
    t0 = res.get('T0', {}).get('values') or {}
    offset = t0.get('offset')
    if offset is None and t0.get('atqa_fdt') is not None:
        offset = t0['atqa_fdt'] - ISO_ATQA_FDT
    changed = False
    for tid, target, pick in (('C1', REF_AUTH_SLOT, -2), ('E3', REF_VALUE_SLOT, 0)):
        t = res.get(tid)
        if t is None or t['verdict'] in ('N/A', 'ERR') or 'slot' in (t.get('values') or {}):
            continue
        samples = []
        for st in t['steps']:
            if tid == 'C1' and ' -s ' not in st['cmd']:
                continue            # C1 keeps only the first-auth sessions
            if tid == 'E3' and not re.search(r' C[012][0-9a-fA-F]{2}$', st['cmd']):
                continue
            fr = st['frames'][pick] if len(st['frames']) >= abs(pick) + (pick >= 0) else None
            if fr and fr['fdt'] is not None:
                lb = fr.get('lastbit')
                if lb is None:
                    lb = odd_parity_bit(bytes.fromhex(fr['rdr'])[-1])   # plain frame: parity of last byte
                samples.append((fr['fdt'], lb))
        r = Result(tid, t['name'], f'ISO slot n+{target - ISO_N}')
        slot_timing(r, samples, offset, target)
        t.update({'expected': r.expected, 'measured': r.measured, 'verdict': r.verdict, 'values': r.values})
        changed = True
    return changed


def short_of(t):
    """Compact cell text for the summary table."""
    m = t.get('measured') or ''
    v = t.get('values') or {}
    if 'slot' in v:
        return f"n+{v['slot'] - ISO_N:.0f}"
    if v.get('short'):
        return v['short']
    if t['verdict'] == 'N/A':
        return ''
    if t['verdict'] == 'ERR':
        return 'error'
    if t['id'] == 'A2' and not m.endswith('--'):
        return 'answers 93 20'
    if t['id'] == 'A4' and 'REQA --' not in m:
        return 'ignores HALT'
    if t['id'] in PROBE_IDS and m.count(' / ') >= 4:
        p = m.split(' / ')
        pre = ' '.join(p[:-4]).replace('--', '').strip()
        for bad, txt in ((pre, f'answers {pre}'), (p[-4] == 'REQA --', 'no ATQA'),
                         (p[-3] != 'SEL --', 'answers SELECT'), (p[-2] == 'REQA --', 'no ATQA after'),
                         (p[-1] != 'AC ok', 'no UID after')):
            if bad:
                return txt
    first = m.split(' / ')[0].split(' @ ')[0].strip()
    mm = re.match(r'^([0-9A-F]{2})\(4b(?:, air ([0-9A-F]{2}))?\)', first)
    if mm:
        dec, air = mm.groups()
        nacks = ('00', '01', '04', '05')
        if air is None or dec in nacks:
            return dec
        # an encrypted error reply that decrypts to no NACK code: the tag did not encrypt it
        return f'plain {air}' if air in nacks else 'unclear'
    if re.fullmatch(r'([0-9A-F]{2} ){3}[0-9A-F]{2}', first):
        return 'nonce'
    if first.startswith('SEL ') and not first.startswith('SEL --'):
        return 'sends SAK'
    if ':--' in m:
        return 'no answer'
    for key, txt in (('refused', 'refused'), ('{aT} sent', 'sends {aT}')):
        if key in m:
            return txt
    if first == '--':
        return 'silent'
    return m[:18]


def disp_len(s):
    return len(s) + sum(1 for ch in s if ch in '✅❌➖')     # emoji take two columns


def compare(patterns, write_back):
    import glob
    files = []
    for p in patterns:
        p = p.strip('\'"')      # pm3 passes quotes through literally
        files.extend(sorted(glob.glob(p)) or [p])
    runs = []
    for fn in files:
        with open(fn, encoding='utf-8') as f:
            doc = json.load(f)
        if rescore(doc) and write_back:
            with open(fn, 'w', encoding='utf-8') as f:
                json.dump(doc, f, indent=1)
            print(f'[+] re-scored {fn}')
        runs.append(doc)
    runs.sort(key=lambda d: d.get('date') or '')      # columns in the order the cards were tested
    # runs of the same card (label + UID) share one column; a newer run's result wins per test
    merged = {}
    for run in runs:
        key = (run.get('label'), run['card'].get('uid'))
        if key in merged:
            res = {t['id']: t for t in merged[key]['results']}
            res.update({t['id']: t for t in run['results'] if t['verdict'] not in ('N/A', 'ERR') or t['id'] not in res})
            merged[key] = dict(merged[key], results=list(res.values()))
        else:
            merged[key] = run
    runs = list(merged.values())

    ids, names = [], {}
    for run in runs:
        for t in run['results']:
            if t['id'] not in names and t['verdict'] in ('MATCH', 'DIFF'):
                ids.append(t['id'])
                names[t['id']] = t['name']
    ids.sort(key=lambda x: (x[0], int(re.sub(r'\D', '', x) or 0)))
    labels = [run.get('label') or run['card'].get('uid', '?') for run in runs]

    rows = [['ID', 'Test'] + labels]
    totals = [0, 0] * len(runs)
    for tid in ids:
        row = [tid, names[tid]]
        for i, run in enumerate(runs):
            t = next((x for x in run['results'] if x['id'] == tid), None)
            if t is None:
                row.append('')
                continue
            mark = BADGE.get(t['verdict'], t['verdict']).split()[0]
            if t['verdict'] == 'MATCH':
                totals[2 * i] += 1
                row.append(mark)
            else:
                if t['verdict'] == 'DIFF':
                    totals[2 * i + 1] += 1
                row.append(f'{mark} {short_of(t)}')
        rows.append(row)
    rows.append(['', 'Total (pass / fail)'] + [f'{totals[2 * i]} / {totals[2 * i + 1]}' for i in range(len(runs))])

    width = [max(disp_len(r[c]) for r in rows) for c in range(len(rows[0]))]

    def line(r):
        return '| ' + ' | '.join(r[c] + ' ' * (width[c] - disp_len(r[c])) for c in range(len(r))) + ' |'

    print(line(rows[0]))
    print('|' + '|'.join('-' * (w + 2) for w in width) + '|')
    for r in rows[1:]:
        print(line(r))


# ----------------------------------------------------------------------------- main

def join_quoted(argv):
    """pm3 splits script args on spaces and keeps the quotes: rejoin "two words" into one arg."""
    out, buf, q = [], [], None
    for a in argv:
        if q is None and a[:1] in '"\'' and not (len(a) > 1 and a.endswith(a[0])):
            q, buf = a[0], [a[1:]]
        elif q is not None:
            buf.append(a)
            if a.endswith(q):
                out.append(' '.join(buf)[:-1])
                q = None
        else:
            out.append(a[1:-1] if len(a) > 1 and a[0] in '"\'' and a.endswith(a[0]) else a)
    if q is not None:
        out.append(q + ' '.join(buf))
    return out


def main():
    ap = argparse.ArgumentParser(description='Check a MIFARE Classic chip against MF3.2 timings and state machine.')
    ap.add_argument('--blk', type=int, default=4, help='block for auth tests (default 4)')
    ap.add_argument('-t', '--keytype', default='A', choices=['A', 'B', 'a', 'b'], help='key type (default A)')
    ap.add_argument('-k', '--key', default='FFFFFFFFFFFF', help='6-byte key in hex (default FFFFFFFFFFFF)')
    ap.add_argument('--write-blk', type=int, help='opt-in: run WRITE/VALUE tests on this block, restored after')
    ap.add_argument('--blocks', type=int, help='card size in blocks (default: from SAK)')
    ap.add_argument('--repeat', type=int, default=3, help='sessions for timing tests C1..C4 (default 3)')
    ap.add_argument('--off-ms', type=int, default=50, help='field-off time between tests in ms (default 50)')
    ap.add_argument('--wake', type=int, default=10,
                    help='REQA/WUPA polls after field-on in T0 and R1, for slow emulators (default 10)')
    ap.add_argument('--only', help='comma separated groups and/or test IDs, e.g. A,B or A9,C10 (default all)')
    ap.add_argument('--label', help='name for this chip in the JSON and in --compare')
    ap.add_argument('--out', default='.', help='folder for the JSON result (default: current)')
    ap.add_argument('-v', '--verbose', action='store_true', help='print every pm3 command and its output')
    ap.add_argument('--compare', nargs='+', metavar='JSON', help='summary table of saved runs (globs ok), then exit')
    ap.add_argument('--rescore', action='store_true', help='with --compare: save re-scored C1/E3 back to the JSON')
    args = ap.parse_args(join_quoted(sys.argv[1:]))

    if args.compare:
        compare(args.compare, args.rescore)
        return

    if not re.fullmatch(r'[0-9A-Fa-f]{12}', args.key):
        print('[!] key must be 12 hex digits')
        return

    import pm3
    r = Reader(pm3.pm3(), args.verbose)
    r.off_s = max(args.off_ms, 0) / 1000
    r.wake = max(args.wake, 0)
    ctx = Ctx(r, args)
    tests = pick_tests(args.only)

    info_out = r.console('hf 14a info')
    keep = ('UID', 'ATQA', 'SAK', 'Prng', 'Magic', 'Static', 'Possible', 'Fudan', 'FM11', 'MIFARE', 'Backdoor')
    print('[=] hf 14a info:')
    for line in info_out.splitlines():
        if any(k in line for k in keep):
            print('    ' + line.strip())

    results = [discover(ctx)]
    if ctx.sak is None:
        print_table(results)
        print('[!] No card answered. Place the card on the antenna and retry.')
        r.off()
        return
    print(f'[=] Card: {ctx.nblocks} blocks, auth block {ctx.blk} key {"AB"[ctx.kt]} {ctx.key}')

    try:
        for fn in tests:
            print(f'[=] running {fn.__name__} ...', end='\r')
            try:
                out = fn(ctx)
            except Exception as e:    # keep going: one broken probe must not hide the others
                out = Result(fn.__name__[2:].upper(), fn.__name__, '')
                out.measured = f'{type(e).__name__}: {e}'
            results.extend(out if isinstance(out, list) else [out])
    finally:
        r.off()
        if os.path.exists(r.trace_path):
            os.remove(r.trace_path)

    print(' ' * 40)
    print_table(results)

    stamp = datetime.datetime.now().strftime('%Y%m%d-%H%M%S')
    name = re.sub(r'[^0-9A-Za-z_-]+', '_', args.label or ctx.uid.hex().upper())
    out_dir = args.out
    m = re.match(r'^/([A-Za-z])(/.*)?$', out_dir)
    if os.name == 'nt' and m:                      # msys path /c/foo -> C:/foo
        out_dir = f'{m.group(1).upper()}:{m.group(2) or "/"}'
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, f'mf32_{name}_{stamp}.json')
    doc = {'label': args.label, 'date': stamp,
           'card': {'uid': ctx.uid.hex().upper(), 'atqa': ctx.atqa.hex().upper(), 'sak': f'{ctx.sak:02X}',
                    'blocks': ctx.nblocks},
           'params': {'blk': ctx.blk, 'keytype': 'AB'[ctx.kt], 'key': ctx.key, 'write_blk': args.write_blk,
                      'repeat': args.repeat, 'write_blk_restored': getattr(ctx, 'restored', None)},
           'hf14a_info': info_out,
           'results': [x.to_json() for x in results]}
    with open(path, 'w', encoding='utf-8') as f:
        json.dump(doc, f, indent=1)
    print(f'\n[+] Saved {path}')


if __name__ == '__main__':
    main()
