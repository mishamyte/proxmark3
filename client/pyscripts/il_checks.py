#!/usr/bin/env python3
"""
il_checks.py - run the two anti-clone checks of the protected reader (IronLogic CP-Z-2 mod MF-I,
firmware 7.28) against the card on the Proxmark3, and keep a table of every card tested.

Check 1    50(7) and 40(7) right after the select. An original stays silent.
           A reply (a NACK, or the Gen1a ACK to 40) -> the reader never authenticates.
Check 2    REQA -> ATQA, a lone RF pause, then a SELECT without anticollision. An original stays
           silent: the pause put it back to idle. A SAK -> the reader carries on but fakes AUTH 0,
           so the card can never authenticate.
Recovery   After that, REQA -> ATQA and SELECT -> SAK must work, or the reader gets nowhere.
Pause only (info) the same pause + SELECT without 50(7)/40(7) first. Silent = the card really sees
           the pause (originals). SAK = it does not; it can still pass check 2 by tracking the
           50(7) probe instead (Chameleon Ultra fix, ChameLab).

Needs the Proxmark3 firmware and client from branch hf14a-raw-pause (hf 14a raw --seq / --fast).
Read-only: nothing is written to the card.

Usage (inside the pm3 client):
  script run il_checks --label "MF-3 #2"                   test the card on the antenna, save, print the table
  script run il_checks --label "MF-3 #2" --reader reject   also record what the real reader did with it
  script run il_checks --table                             only print the table of all saved cards
  script run il_checks --label x --no-save                 display only, nothing saved
"""

import argparse
import datetime
import glob
import json
import os
import re
import sys

try:
    HERE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import mf32_check                                    # noqa: E402
from mf32_check import Reader, bcc_ok, join_quoted   # noqa: E402  trace parsing and pm3 console helpers

# pm3 does not set __file__ for the script itself, but the imported helper module has one
PYSCRIPTS = os.path.dirname(os.path.abspath(mf32_check.__file__))
DEFAULT_OUT = os.path.normpath(os.path.join(PYSCRIPTS, '..', '..', '..', 'dumps', 'il_checks'))
LONE_PAUSE = 'c000'     # one Miller pause (~2.4 us) and nothing else, what the reader sends after the ATQA


def is_select(d):
    return len(d) >= 2 and d[0] in (0x93, 0x95, 0x97) and d[1] == 0x70


def find_pair(step, pred):
    for rdr, tag in reversed(step.pairs):
        if pred(rdr.data):
            return rdr, tag
    return None, None


def hx(tag):
    return '--' if tag is None else tag.hex()


INFO_LINE = re.compile(r'(Magic capabilities|Prng detection|Static nonce)\.*:?\s*(.+)$')


def fingerprint(r):
    """Chip traits from hf 14a info (PRNG, magic generation), to tell cards with the same UID apart."""
    traits = []
    for line in r.console('hf 14a info').splitlines():
        m = INFO_LINE.search(line)
        if m:
            traits.append(('PRNG ' if m.group(1).startswith('Prng') else
                           'static nonce ' if m.group(1).startswith('Static') else '') + m.group(2).strip())
    r.off()
    return ', '.join(dict.fromkeys(traits)) or '?'


def discover(r):
    """Wake the card and read its cascade level 1 (UID + BCC, or 88 + 3 UID bytes + BCC)."""
    s = r.poll(r.raw('-a -k -b 7', '52', connect=True), '52')
    if not s.answered():
        return None
    t = r.raw('-k', '9320').tag()
    r.off()
    if t is None or not bcc_ok(t.data):
        return None
    return t.data


def reader_sequence(r, sel):
    """The reader's pre-auth sequence. Returns (summary, steps)."""
    st = {}
    r.off()
    st['select'] = r.run('hf 14a raw -s -3 -k --fast -t 5 -b 7 50', clears_trace=True)
    _, sak = find_pair(st['select'], is_select)
    _, t50 = find_pair(st['select'], lambda d: d == b'\x50')
    out = {'selected': sak is not None}
    if sak is None:
        return out, st
    st['p40'] = r.run('hf 14a raw -t 5 -k -b 7 40')
    st['reqa'] = r.run('hf 14a raw -k -b 7 26')
    atqa = st['reqa'].answered()
    if not atqa:                                   # the reader polls again when the ATQA is missing
        st['reqa_retry'] = r.run('hf 14a raw -k -b 7 26')
        atqa = st['reqa_retry'].answered()
    st['pause'] = r.run(f'hf 14a raw -k -t 1 --seq {LONE_PAUSE}')
    st['probe'] = r.run(f'hf 14a raw -k -c {sel}')
    st['reqa2'] = r.run('hf 14a raw -k -b 7 26')
    st['sel2'] = r.run(f'hf 14a raw -k -c {sel}')
    out.update({
        'r50': hx(t50), 'r40': st['p40'].plain(),
        'atqa_retry': 'reqa_retry' in st, 'atqa': atqa,
        'probe': st['probe'].plain(),
        'recover_atqa': st['reqa2'].answered(), 'recover_sak': st['sel2'].plain(),
    })
    out['check1'] = out['r50'] == '--' and out['r40'] == '--'
    out['check2'] = atqa and out['probe'] == '--'
    out['recovered'] = out['recover_atqa'] and out['recover_sak'] != '--'
    return out, st


def pause_only(r, sel):
    st = {'reqa': r.poll(r.raw('-a -k -b 7', '26', connect=True), '26')}
    st['pause'] = r.run(f'hf 14a raw -k -t 1 --seq {LONE_PAUSE}')
    st['probe'] = r.run(f'hf 14a raw -k -c {sel}')
    r.off()
    return {'atqa': st['reqa'].answered(), 'probe': st['probe'].plain()}, st


def line_of(n, s):
    if not s['selected']:
        return f'  run {n}: no select'
    atqa = ('ATQA' if s['atqa'] else 'no ATQA') + (' (2nd REQA)' if s['atqa_retry'] else '')
    rec = f"REQA {'ATQA' if s['recover_atqa'] else '--'}, SELECT {s['recover_sak']}"
    return (f"  run {n}: 50(7) {s['r50']}  40(7) {s['r40']}  REQA {atqa}  pause  SELECT {s['probe']}"
            f"  | then {rec}")


def test_card(r, args):
    chip = fingerprint(r)
    cl1 = discover(r)
    if cl1 is None:
        print('[!] No card answered. Place the card on the antenna and retry.')
        return None
    sel = '9370' + cl1.hex()
    print(f'[=] Card CL1 {cl1.hex(" ").upper()} ({chip}), {args.repeat} reader runs + {args.pause_runs} pause-only runs')

    runs, steps = [], []
    for i in range(args.repeat):
        s, st = reader_sequence(r, sel)
        if not s['selected']:                      # a slow emulator may need a second try
            s, st = reader_sequence(r, sel)
        runs.append(s)
        steps.append({k: v.to_json() for k, v in st.items()})
        print(line_of(i + 1, s))
    r.off()

    pauses = []
    for i in range(args.pause_runs):
        p, st = pause_only(r, sel)
        pauses.append(p)
        steps.append({'pause_only': {k: v.to_json() for k, v in st.items()}})
        print(f"  pause only {i + 1}: REQA {'ATQA' if p['atqa'] else '--'}  pause  SELECT {p['probe']}")

    done = [s for s in runs if s['selected']]
    return {
        'label': args.label, 'date': datetime.datetime.now().strftime('%Y%m%d-%H%M%S'),
        'uid_cl1': cl1.hex().upper(), 'chip': chip, 'reader': args.reader,
        'runs': runs, 'pause_only': pauses, 'steps': steps,
        'check1': [sum(s['check1'] for s in done), len(done)],
        'check2': [sum(s['check2'] for s in done), len(done)],
        'recovery': [sum(s['recovered'] for s in done if s['check2']), sum(s['check2'] for s in done)],
        'sees_pause': [sum(p['atqa'] and p['probe'] == '--' for p in pauses), sum(p['atqa'] for p in pauses)],
    }


# ----------------------------------------------------------------------------- table

def cell(k_n, why=''):
    k, n = k_n
    if n == 0:
        return '--'
    mark = '✅' if k == n else ('❌' if k == 0 else '⚠️')
    return f'{mark} {k}/{n}' + (f' ({why})' if why and k < n else '')


def seen(k_n):
    k, n = k_n
    return '--' if n == 0 else f"{'yes' if k == n else 'no' if k == 0 else 'mixed'} {k}/{n}"


def common(vals):
    vals = [v for v in vals if v not in ('--', None)]
    return max(set(vals), key=vals.count) if vals else ''


def predicted(doc):
    c1, c2, rec = doc['check1'], doc['check2'], doc['recovery']
    if c1[1] == 0:
        return '?  no select'
    if c1[0] < c1[1]:
        return '❌ check 1' if c1[0] == 0 else '⚠️ check 1'
    if c2[0] < c2[1]:
        return '❌ check 2' if c2[0] == 0 else '⚠️ check 2'
    if rec[0] < rec[1]:
        return '⚠️ recovery'
    return '✅ pass'


def disp_len(s):
    return sum(0 if c == '\ufe0f' else 2 if ord(c) > 0x2000 else 1 for c in s)


def table(docs):
    head = ['Device', 'CL1', 'Chip (hf 14a info)', 'Check 1: 50/40(7) silent', 'Check 2: SELECT after pause silent',
            'Recovers', 'Sees pause (info)', 'Predicted', 'Reader']
    rows = [head]
    order = {'pass': 0, 'reject': 1}                 # reader-accepted first, then rejected, then untested
    for d in sorted(docs, key=lambda d: order.get(d.get('reader') or '', 2)):
        runs = [s for s in d['runs'] if s['selected']]
        r50, r40 = common([s['r50'] for s in runs]), common([s['r40'] for s in runs])
        why1 = ', '.join(f'{n}: {v}' for n, v in (('50', r50), ('40', r40)) if v)
        why2 = 'SAK' if any(s['probe'] != '--' for s in runs) else 'no ATQA'
        reader = {'pass': '✅ pass', 'reject': '❌ reject'}.get(d.get('reader') or '', '')
        pred = predicted(d)
        if reader and pred[:1] in '✅❌' and pred[:1] != reader[:1]:
            reader += '  ≠'
        rows.append([d.get('label') or '', d['uid_cl1'], d.get('chip', ''), cell(d['check1'], why1), cell(d['check2'], why2),
                     cell(d['recovery']), seen(d['sees_pause']), pred, reader])
    width = [max(disp_len(r[c]) for r in rows) for c in range(len(head))]

    def fmt(r):
        return '| ' + ' | '.join(r[c] + ' ' * (width[c] - disp_len(r[c])) for c in range(len(r))) + ' |'

    print(fmt(rows[0]))
    print('|' + '|'.join('-' * (w + 2) for w in width) + '|')
    for r in rows[1:]:
        print(fmt(r))
    print('  Sees pause: info only. "no" with check 2 passed = the card passes by tracking the 50(7) probe.')
    print('  ≠ = the real reader disagrees with the two checks: something else decides for that card.')


def saved(out_dir):
    """Newest saved result per label (or per UID when unlabelled)."""
    latest = {}
    for path in sorted(glob.glob(os.path.join(out_dir, 'il_*.json'))):
        with open(path, encoding='utf-8') as f:
            d = json.load(f)
        latest[d.get('label') or d['uid_cl1']] = d
    return sorted(latest.values(), key=lambda d: d['date'])


def main():
    ap = argparse.ArgumentParser(description='Anti-clone checks of the IronLogic CP-Z-2 FW 7.28 reader.')
    ap.add_argument('--label', help='name of the card or emulator (one table row per label)')
    ap.add_argument('--reader', choices=['pass', 'reject'], help='what the real reader did with this card')
    ap.add_argument('--repeat', type=int, default=5, help='runs of the reader sequence (default 5)')
    ap.add_argument('--pause-runs', type=int, default=3, help='runs of the pause-only test (default 3)')
    ap.add_argument('--off-ms', type=int, default=50, help='field-off time between runs in ms (default 50)')
    ap.add_argument('--wake', type=int, default=40, help='WUPA/REQA polls (50 ms apart) while waking a sleeping emulator (default 40)')
    ap.add_argument('--out', default=DEFAULT_OUT, help=f'folder for saved results (default {DEFAULT_OUT})')
    ap.add_argument('--no-save', action='store_true', help='display only, do not save this run')
    ap.add_argument('--table', action='store_true', help='only print the table of saved results')
    ap.add_argument('-v', '--verbose', action='store_true', help='print every pm3 command and its output')
    args = ap.parse_args(join_quoted(sys.argv[1:]))

    out_dir = args.out
    m = re.match(r'^/([A-Za-z])(/.*)?$', out_dir)
    if os.name == 'nt' and m:                      # msys path /c/foo -> C:/foo
        out_dir = f'{m.group(1).upper()}:{m.group(2) or "/"}'

    if args.table:
        docs = saved(out_dir)
        if docs:
            table(docs)
        else:
            print(f'[!] No saved results in {out_dir}')
        return

    import pm3
    r = Reader(pm3.pm3(), args.verbose)
    r.off_s = max(args.off_ms, 0) / 1000
    r.wake = max(args.wake, 0)
    try:
        doc = test_card(r, args)
    finally:
        r.off()
        if os.path.exists(r.trace_path):
            os.remove(r.trace_path)
    if doc is None:
        return

    docs = saved(out_dir) if os.path.isdir(out_dir) else []
    key = doc['label'] or doc['uid_cl1']
    docs = [d for d in docs if (d.get('label') or d['uid_cl1']) != key] + [doc]
    if not args.no_save:
        os.makedirs(out_dir, exist_ok=True)
        name = re.sub(r'[^0-9A-Za-z_-]+', '_', key)
        path = os.path.join(out_dir, f'il_{name}_{doc["date"]}.json')
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(doc, f, indent=1)
        print(f'[+] Saved {path}')
    print()
    table(docs)


if __name__ == '__main__':
    main()
