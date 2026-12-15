"""Recompile both verifiers, check coverage and run every part of the certificate."""
import argparse
import concurrent.futures
from collections import Counter
from pathlib import Path
import os
import subprocess
import tempfile

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("-j", type=int, default=1, help="number of parallel processes")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("use at least one process")
    os.chdir(Path(__file__).resolve().parent)
    jobs = [tuple(map(int,line.split())) for line in Path('jobs.txt').read_text().splitlines()]
    cells = Counter((i, q) for i, a, b in jobs for q in range(a,b))
    if cells != Counter((i,q) for i in range(16) for q in range(1024)):
        raise ValueError("incomplete or overlapping subdivision")
    with tempfile.TemporaryDirectory() as work:
        def build(name):
            binary = str(Path(work)/name)
            subprocess.run([os.environ.get("CXX","g++"),"-std=c++17","-O3","-fno-fast-math",
                            "-ffp-contract=off",name+".cpp","-o",binary],check=True)
            return binary
        verify, tail = build("verify"), build("tail")
        def check(job):
            output = subprocess.check_output([verify,*map(str,job)],text=True)
            row = output.strip().split()
            if len(row)!=6 or row[0]!="ok" or tuple(map(int,row[1:4]))!=job:
                raise RuntimeError(output)
            return output
        total=0
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.j) as pool:
            for line in pool.map(check,jobs):
                print(line,end="",flush=True)
                total += int(line.split()[4])
        lines=subprocess.check_output([tail],text=True)
        if len(lines.splitlines())!=4:
            raise RuntimeError(lines)
        print(lines,end="")
        print("All checks passed. Main boxes",total,"Tail boxes",
              sum(int(line.split()[3]) for line in lines.splitlines()))

if __name__=="__main__":
    main()
