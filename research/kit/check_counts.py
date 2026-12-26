"""Cross-check the fixed target counts directly, at small bit lengths."""
from collections import Counter
from pathlib import Path
import json
from counts import term
from tm_direct import starts,exact,need

def main():
    f=Path(__file__).resolve().with_name('counts.json')
    data={int(n):r for n,r in json.loads(f.read_text()).items()}
    cap=max(data)+1
    for m in range(2,14):
        tally=Counter()
        for d in range((1<<(m-1))+1,1<<m,2):
            if starts(d,cap):continue
            a,x=exact(d)
            need(a<cap and x>=0)
            tally[a]+=1
        for n,row in data.items():
            need(tally[n]==term(row['numerator'],row['denominator'],m-2),m,n)
        print('PASS m =',m,'counts for n = 6..'+str(cap-1),*(tally[n] for n in data),flush=True)

if __name__=='__main__':main()
