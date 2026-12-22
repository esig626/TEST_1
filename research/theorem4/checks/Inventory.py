"""Match the named support checks to actual proof records in a frozen replay.

Run from the root with the export, the corresponding disproof log, and the
output of Support.lean. SHA-256 identifies the entire export including every
referenced proof and type expression. Individual offsets are one-based lines.
"""
import hashlib
import json
import sys
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def main(export, log, checks):
    base = Path(__file__).resolve().parent
    roster = [tuple(line.split()) for line in (base / 'origins.txt').read_text().splitlines()]
    expected = {name: mod for mod, name in roster}
    check(len(expected) == len(roster) > 0, 'empty or duplicate roster')
    audits = [json.loads(line) for line in Path(checks).read_text().splitlines()]
    check([(r['module'], r['theorem']) for r in audits] == roster, 'audit roster mismatch')
    for r in audits:
        check(set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}, r['theorem'])
        check(r['type'], r['theorem'])
    digest = hashlib.sha256()
    names = {0: ''}
    terms = {}
    with open(export, 'rb') as stream:
        for line_no, line in enumerate(stream, 1):
            digest.update(line)
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                part = data.get('str', data.get('num'))
                prefix = names[part['pre']]
                last = part.get('str', str(part.get('i')))
                names[data['in']] = prefix + ('.' if prefix else '') + last
            elif line.startswith(b'{"thm":'):
                entry = json.loads(line)['thm']
                name = names[entry['name']]
                if name in expected:
                    check(name not in terms, f'duplicate proof {name}')
                    terms[name] = (line_no, entry['type'], entry['value'])
    sha = digest.hexdigest()
    print('Export SHA256', sha)
    out = Path(log).read_text().splitlines()
    check('Export SHA256: ' + sha in out, 'digest mismatch')
    check('Lean default kernel accepts the solution' in out, 'Lean verdict missing')
    check('Lean4Lean independent replay' in out, 'Lean4Lean invocation missing')
    check(any(s.startswith('checked ') and s.endswith(' declarations') for s in out),
          'Lean4Lean declaration count missing')
    check(any(s.startswith('Replayed MinimaxTesting.Theorem4.impossible at the exact disproof type.')
              for s in out), 'exact verdict missing')
    check(out[-1] == 'exit 0', 'unsuccessful script')
    print('Theorem\tExport line\tType expression\tProof expression')
    for name in expected:
        print(name, *terms.get(name, ['absent']), sep='\t')
    check(terms.keys() == expected.keys(), 'missing ' + str(expected.keys() - terms.keys()))
    print('Matched', len(terms), 'individual declaration audits to replayed proofs.')


if __name__ == '__main__':
    main(*sys.argv[1:])
