from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run,check_output
import sys
assert __debug__

run(['g++','-O2','-fsanitize=undefined','-fno-sanitize-recover=all','-std=c++17','interval.cpp','-o','checked'],check=True)
jobs=Path('jobs').read_text().splitlines()
def job(j):
 s=check_output(['./checked'],input=j+'\n',text=True)
 print(s,end='',flush=True)
 return s
with ThreadPoolExecutor(7) as pool: lines=list(pool.map(job,jobs))
Path('audit.log').write_text(''.join(lines))
for i in [4,5]:
 print('lower bound',min(int(l.split()[i]) for l in lines)/2**44)
assert Path('audit.log').read_bytes()==Path('cert.log').read_bytes()
