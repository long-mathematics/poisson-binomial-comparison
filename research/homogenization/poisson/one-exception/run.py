from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run,check_output
import sys
assert __debug__
run([sys.executable,'tables.py'],check=True)
run(['g++','-O3','-std=c++17','interval.cpp','-o','verify'],check=True)
jobs=Path('jobs').read_text().splitlines()
def job(j):
 s=check_output(['./verify'],input=j+'\n',text=True)
 print(s,end='',flush=True)
 return s
with ThreadPoolExecutor(7) as pool: lines=list(pool.map(job,jobs))
Path('cert.log').write_text(''.join(lines))
for i in [4,5]:
 print('lower bound',min(int(l.split()[i]) for l in lines)/2**44)
