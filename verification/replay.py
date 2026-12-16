"""Replay the results named by Audit.lean, including all three main results.

Run with 'lake env python3 verification/replay.py' after building Solution.
Add --external for con-leche, con-ron and NanoDa. Use a trusted local
checkout. This is a direct kernel replay, with no statement comparison.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument('--external', action='store_true')
args = arguments.parse_args()

axioms = ['propext', 'Classical.choice', 'Quot.sound']
# Lean 4.35.0, Lake/CLI/Check.lean, primitiveTargets.
primitives = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()
targets = [line.split()[2] for line in Path('verification/Audit.lean').read_text().splitlines()
           if line.startswith('#print axioms ')]
if len(set(targets)) != len(targets) or 'ListEFL.theorem_F' not in targets or \
        'ListEFL.bounded_iff_completions' not in targets or not set(['ListEFL.list_efl', 'ListEFL.list_efl_minimum_two', 'ListEFL.list_efl_linear']).issubset(targets):
    raise SystemExit('Unexpected audit target list')

print('Exporting', len(targets), 'theorems from Solution', flush=True)
print('\n'.join(targets), flush=True)
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp) / 'results.ndjson'
    with out.open('wb') as f:
        subprocess.run(['leanexport', 'Solution', '--', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind',
                        *targets, *axioms, *primitives], stdout=f, check=True)
    sha = hashlib.sha256()
    with out.open('rb') as src:
        for block in iter(lambda: src.read(1024 * 1024), b''):
            sha.update(block)
    print('Export SHA-256', sha.hexdigest(), flush=True)
    subprocess.run(['leanchecker', '--from-export', str(out)], check=True)
    if args.external:
        for checker in ('con-ron', 'con-leche'):
            subprocess.run([checker, str(out)], check=True)
        config = Path(tmp) / 'nanoda.json'
        config.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(out), permitted_axioms=axioms,
            unpermitted_axiom_hard_error=True, num_threads=2,
            nat_extension=True, string_extension=True)))
        subprocess.run(['nanoda_bin', str(config)], check=True)
        print('NanoDa accepted the export.', flush=True)
print('All selected replay checks passed.')
