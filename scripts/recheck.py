"""Check every module from source in a fresh temporary directory.

python scripts/recheck.py [--lean /path/to/lean]
Use Lean v4.24.0 and Python 3.10+. No network access is needed by this
script. If using elan, have leanprover/lean4:v4.24.0 installed first.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from combine import root, sources, modules, make

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean',default='lean')
ap.add_argument('--single',action='store_true',help='Check only the combined source')
args=ap.parse_args()
exe=shutil.which(args.lean)
if not exe:
    sys.exit('Cannot find Lean. Pass --lean /path/to/lean')
exe=str(Path(exe).absolute())
def digest(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()

combined=make()
if combined!=(root/'ThueMorseFull.lean').read_text(encoding='utf-8'):
    raise RuntimeError('The combined source differs from its modules.')
print('Single-file SHA-256 (LF)',digest(combined),flush=True)
with tempfile.TemporaryDirectory(prefix='tm-proof-') as td:
    folder=Path(td)
    env=dict(os.environ)
    env['LEAN_PATH']=str(folder)
    shutil.copyfile(root/'lean-toolchain',folder/'lean-toolchain')
    def run(cmd):
        res=subprocess.run(cmd,env=env,cwd=folder,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           encoding='utf-8',errors='replace')
        if res.stdout.strip(): print(res.stdout.rstrip(),flush=True)
        if res.returncode: raise RuntimeError((cmd[1:],res.returncode))
        return res.stdout
    ver=run([exe,'--version'])
    if 'version 4.24.0,' not in ver:
        raise RuntimeError('This build was tested with Lean 4.24.0')
    # Regenerate the untrusted finite data, without modifying the original.
    run([sys.executable, str(root/'scripts'/'make_tm_data.py'), '--output', 'TmData.lean'])
    if (folder/'TmData.lean').read_text('utf-8')!=(sources/'TmData.lean').read_text('utf-8'):
        raise RuntimeError('The finite data changed during regeneration')
    print('Finite data regenerated identically.',flush=True)
    if args.single:
        (folder/'ThueMorseFull.lean').write_text(combined,encoding='utf-8',newline='\n')
        info=run([exe,'-j1','-DwarningAsError=true','ThueMorseFull.lean'])
    else:
        for i,name in enumerate(modules,1):
            print('checking',i,'of',len(modules),name,flush=True)
            shutil.copyfile(sources/(name+'.lean'),folder/(name+'.lean'))
            info=run([exe,'-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
    for target in ['TM.JoshiRust','TM.small_iff','TM.full_range']:
        line="'"+target+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if line not in info:
            raise RuntimeError('Unexpected axiom check for '+target)
print('PASS',flush=True)
