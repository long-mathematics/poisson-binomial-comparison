"""Replay with alternate interval arithmetic in a fresh temporary directory."""
from pathlib import Path
import sys, subprocess, shutil, tempfile
folder=Path(__file__).resolve().parent
subprocess.run([sys.executable,str(folder/'check.py')],check=True)
with tempfile.TemporaryDirectory() as temp:
    for case in ('three','all'):
        directory=Path(temp)/case
        directory.mkdir()
        for file in (folder.parent/case).iterdir():
            if file.suffix in ('.cpp','.h','.py') or file.name=='jobs.txt':
                shutil.copyfile(file,directory/file.name)
        shutil.copyfile(folder/(case+'-arithmetic.h'),directory/'rigor.h')
        subprocess.run([sys.executable,'check.py',*sys.argv[1:]],cwd=directory,check=True)
