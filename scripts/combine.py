"""Make one self-contained Lean source file using only import Std."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
sources = root / 'modules'
modules = "TmBasic TmMod TmPair TmDigit TmFill TmPhase TmFrame TmLower TmOpp TmHigh TmOne TmLocal TmUp TmFamilies TmCommon TmTriple TmBoundary TmClose TmIsolated TmBits TmScale TmAllLarge TmData TmMachine TmTransition TmSound TmSix TmSmall ThueMorse".split()
header = """import Std

/-!
# Exact maxima of monochromatic progressions in Thue--Morse
Proof for Joshi--Rust, arXiv:2501.05830v2, Question 3.7.
Lean 4.24.0, Std only. The main theorem is TM.JoshiRust near the end.
For the mathematical specification see TM.t, TM.fiber_definition and TM.Exact.
This source can be checked directly with
    lean -j1 -DwarningAsError=true ThueMorseFull.lean
-/
"""
def make():
    parts=[header]
    seen={'Std'}
    for name in modules:
        src=(sources/(name+'.lean')).read_text(encoding='utf-8')
        imports=re.findall(r'^import (\w+)$',src,flags=re.M)
        if not set(imports) <= seen:
            raise ValueError((name,imports))
        body=re.sub(r'^import \w+$','',src,flags=re.M).strip()
        forbidden=re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',body)
        if forbidden:
            raise ValueError((name,forbidden.group()))
        parts.append('/- Source module: '+name+'.lean -/\n'+body+'\n')
        seen.add(name)
    return '\n'.join(parts)

if __name__=='__main__':
    data=make()
    dest=root/'ThueMorseFull.lean'
    dest.write_text(data,encoding='utf-8',newline='\n')
    print(dest.name,len(modules),'modules,',data.count('\n'),'lines')
