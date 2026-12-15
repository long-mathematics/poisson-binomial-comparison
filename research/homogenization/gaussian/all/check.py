"""Rebuild and check all ranges. The count 0 denotes every n >= 16."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from collections import Counter
import subprocess, os, argparse, tempfile

def jobs():
    for n in (4,5,6,7,0,*range(8,16)):
        for j in (5,4,3,2,1,6,7,8,9,10,11,12,13,14,15,0):
            for sign in (0,1,-1):
                parts=[(0,0),(1,1),(2,2),(3,3)] if n in (4,5) and j<=6 else [(0,3)]
                for a,b in parts:
                    yield n,j,sign,a,b

def build(pair):
    src,n=pair
    binary=work/f'{src}{n}'
    subprocess.run([os.getenv('CXX','g++'),'-O3','-std=c++17','-fno-fast-math','-ffp-contract=off','-march=native',f'-DCOUNT={n}',src+'.cpp','-o',str(binary)],check=True)
    if src!='verify':
        return subprocess.check_output([str(binary)],text=True)
    return ''

def run(task):
    n,*rest=task
    r=subprocess.run([str(work/f'verify{n}'),*map(str,rest)],text=True,capture_output=True)
    line=r.stdout
    if r.returncode:
        print('FAILED',task,line,r.stderr,flush=True)
        return ''
    res=list(map(int,line.split()))
    if len(res)!=9 or res[:6]!=[*task,0]:
        raise RuntimeError(line)
    print(line,end='',flush=True)
    return line

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('-j',type=int,default=1)
    args=arg.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.j) as pool:
        work=Path(tmp)
        tasks=list(jobs())
        counts=[0,*range(4,16)]
        actual=Counter((n,j,s,q) for n,j,s,a,b in tasks for q in range(a,b+1))
        expected=Counter((n,j,s,q) for n in counts for j in range(16) for s in (0,1,-1) for q in range(4))
        if actual!=expected:
            raise RuntimeError("inconsistent subdivision")
        programs=[('verify',n) for n in counts]+[('ends',0)]+[('small',n) for n in (0,4,5,6,8)]
        print(''.join(pool.map(build,programs)),end='',flush=True)
        out=list(pool.map(run,tasks))
        if not all(out):
            raise RuntimeError("incomplete verification")
        print('Verified',len(out),'jobs',*[sum(int(r.split()[i]) for r in out) for i in range(6,9)])
