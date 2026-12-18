import pathlib, subprocess, sys, tempfile, shutil
from verify_R01_20261127 import verify
root = pathlib.Path(__file__).resolve().parents[1]
p = subprocess.run(['lake','env','lean',str(root/'fixtures/Invalid.lean')],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,flush=True)
if p.returncode == 0 or 'error:' not in p.stdout or 'rfl' not in p.stdout:
    sys.exit('FAIL: expected deliberate Lean type error, not infrastructure failure')
print('EXPECTED TYPE ERROR CONFIRMED',flush=True)
try:
    verify(root,root/'fixtures/Sorry.lean')
except ValueError as e:
    if 'disallowed axioms' not in str(e) or 'sorryAx' not in str(e):
        raise
    print('EXPECTED SORRYAX REJECTION CONFIRMED',flush=True)
else:
    sys.exit('FAIL: admitted sorryAx')
