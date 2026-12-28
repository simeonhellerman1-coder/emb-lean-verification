#!/usr/bin/env python3
"""Compile selected submissions, then independently request named axiom reports.
Trusted research source only: Lean elaboration can execute code.
"""
import argparse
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
    manifest = src.with_suffix('.targets')
    targets = manifest.read_text().split()
    if not targets or len(set(targets)) != len(targets) or not all(NAME.fullmatch(x) for x in targets):
        raise ValueError(f'{src}: invalid or missing targets')
    print(f'SOURCE {src.relative_to(root)} SHA256 {hashlib.sha256(src.read_bytes()).hexdigest()}', flush=True)
    print(f'MANIFEST {manifest.relative_to(root)} SHA256 {hashlib.sha256(manifest.read_bytes()).hexdigest()} TARGETS {len(targets)}', flush=True)
    # Modular Schauder candidate: build imported library before independent audit.
    if src.read_text().splitlines()[0] == 'import MJDLibrary':
        code, _ = run(['lake', 'build', 'MJDLibrary'], root)
        if code:
            raise ValueError('modular library compilation failed')
    with tempfile.TemporaryDirectory(prefix='maggie-lean-') as td:
        tmp = pathlib.Path(td)
        if src.read_text().splitlines()[0] == 'import Solution':
            workspace = root / 'generated' / 'schauder_fixed_point'
            for name, expected in [
                ('Submission', 'e5285de4298bc09b26e35794645a02b945c6a9b0'),
                ('Challenge', '721e827238d6783eeb126e4e3aec93393f497a90'),
                ('Solution', 'd66b2b56e656a7b5068fed2e3498a63a3dae178a')
            ]:
                data = (workspace / (name + '.lean')).read_bytes()
                actual = hashlib.sha1(f'blob {len(data)}\\0'.encode() + data).hexdigest()
                if actual != expected:
                    raise ValueError(f'{name}: benchmark blob mismatch')
                (tmp / (name + '.lean')).write_bytes(data)
                code, _ = run(['lake','env','sh','-c',
                    'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
                    'sh',td,'--root='+td,'-DautoImplicit=false',
                    '-o',str(tmp / (name + '.olean')),str(tmp / (name + '.lean'))], root)
                if code:
                    raise ValueError(f'{name}: native module compilation failed')
        module = tmp / 'Candidate.lean'
        module.write_bytes(src.read_bytes())
        code, _ = run(['lake','env','sh','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"','sh',td,'--root='+td,'-o',str(tmp/'Candidate.olean'),str(module)], root)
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
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--all', action='store_true')
    mode.add_argument('--revision', nargs='+')
    mode.add_argument('--changed-from')
    args = parser.parse_args()
    submissions = root / 'Submissions'
    if args.all:
        files = sorted(submissions.glob('*.lean'))
    elif args.revision:
        files = []
        for name in args.revision:
            if not re.fullmatch(r'[A-Za-z0-9_-]+', name):
                parser.error('revision must be a submission basename without extension')
            files.append(submissions / (name + '.lean'))
    else:
        # Fail closed if the comparison base cannot be resolved.
        base = subprocess.check_output(
            ['git', 'rev-parse', '--verify', args.changed_from + '^{commit}'],
            cwd=root, text=True).strip()
        changed = subprocess.check_output(
            ['git', 'diff', '--name-only', '-z', '--no-renames', base, 'HEAD'],
            cwd=root).decode().split('\0')
        pairs = {pathlib.Path(n).with_suffix('.lean') for n in changed
                 if re.fullmatch(r'Submissions/[^/]+\.(lean|targets)', n)}
        files = sorted(root / n for n in pairs)
        # Infrastructure-only changes exercise the immutable regression revision.
        if not files and any(n in {
            '.github/workflows/verify_R01_20261127.yml',
            'tools/verify_R01_20261127.py', 'tools/negative_R02.py'
        } for n in changed):
            name = 'TP08_A11_3_R01'
            for suffix, expected in [
                ('.lean', '6bede5edcc0336f5194e193354d6e6482007708e'),
                ('.targets', 'd6da2e969798963e0060308c66a47112b11e1890')
            ]:
                actual = subprocess.check_output(
                    ['git', 'hash-object', str(submissions / (name + suffix))],
                    cwd=root, text=True).strip()
                if actual != expected:
                    sys.exit('Regression revision identity mismatch')
            files = [submissions / (name + '.lean')]
    if not files:
        if args.changed_from:
            print('NO SUBMISSION CHANGES: no scientific certification attempted', flush=True)
            return 0
        sys.exit('No submissions')
    if len(set(files)) != len(files):
        parser.error('duplicate revision selection')
    for src in files:
        if not src.is_file() or not src.with_suffix('.targets').is_file():
            sys.exit(f'Missing submission pair: {src}')
    print('SELECTED', [str(src.relative_to(root)) for src in files], flush=True)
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
