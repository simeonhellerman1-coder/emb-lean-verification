#!/usr/bin/env python3
"""Compile every submission, then independently request named axiom reports.
Trusted research source only: Lean elaboration can execute code.
"""
import hashlib
import pathlib
import re
import subprocess
import sys
import tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')

def audit(text, targets):
    for target in targets:
        pat = r"'" + re.escape(target) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pat, text))
        if len(matches) != 1:
            raise ValueError(f'{target}: missing or ambiguous axiom report')
        axioms = {x.strip() for x in (matches[0].group(1) or '').split(',') if x.strip()}
        if axioms - ALLOWED:
            raise ValueError(f'{target}: disallowed axioms {sorted(axioms - ALLOWED)}')
        print(f'AUDIT PASS {target}: {sorted(axioms)}', flush=True)

def run(cmd, cwd, env=None):
    print('COMMAND', repr(cmd), flush=True)
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace')
    print(p.stdout, end='' if p.stdout.endswith('\n') else '\n', flush=True)
    return p.returncode, p.stdout

def verify(root, src):
    import os
    targets = src.with_suffix('.targets').read_text().split()
    if not targets or len(set(targets)) != len(targets) or not all(NAME.fullmatch(x) for x in targets):
        raise ValueError(f'{src}: invalid or missing targets')
    print(f'SOURCE {src.relative_to(root)} SHA256 {hashlib.sha256(src.read_bytes()).hexdigest()}', flush=True)
    with tempfile.TemporaryDirectory(prefix='maggie-lean-') as td:
        tmp = pathlib.Path(td)
        module = tmp / 'Candidate.lean'
        module.write_bytes(src.read_bytes())
        code, _ = run(['lake','env','lean','--root='+td,'-o',str(tmp/'Candidate.olean'),str(module)], root)
        if code:
            raise ValueError('source compilation failed')
        check = tmp / 'IndependentAudit.lean'
        check.write_text('import Candidate\n' + ''.join(f'#print axioms {n}\n' for n in targets))
        env = dict(os.environ)
        env['LEAN_PATH'] = td + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
        # Set path inside lake env so Lake cannot overwrite the temporary module path.
        code, out = run(['lake','env','sh','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"','sh',td,'--root='+td,str(check)], root)
        if code:
            raise ValueError('independent audit compilation failed')
        audit(out, targets)

def main():
    root = pathlib.Path(__file__).resolve().parents[1]
    files = sorted((root/'Submissions').glob('*.lean'))
    if not files:
        sys.exit('No submissions')
    failed = False
    for src in files:
        try:
            verify(root, src)
        except (ValueError, OSError) as e:
            failed = True
            print(f'FAIL {src.name}: {e}', flush=True)
    return int(failed)

if __name__ == '__main__':
    sys.exit(main())
