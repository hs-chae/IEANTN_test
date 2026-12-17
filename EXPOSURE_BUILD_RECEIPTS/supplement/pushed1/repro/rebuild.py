"""Offline verification entry point for an extracted report."""
from pathlib import Path
import subprocess as sp,sys
root=Path(__file__).resolve().parents[1]
def run(*v):sp.run(v,cwd=root,check=True)
def main():
 run(sys.executable,'-IB','repro/manifest.py')
 run('bash','design/input/replay.sh')
 run(sys.executable,"-IB","repro/challenges.py")
 run("bash","repro/more.sh")
 for flags in [[],['-O'],['-OO']]:
  run(sys.executable,'-IB',*flags,'repro/reduce.py')
  run(sys.executable,'-IB',*flags,'repro/trace.py')
  run(sys.executable,'-IB',*flags,'repro/analyze.py')
  run(sys.executable,'-IB',*flags,'repro/meter.py')
 run(sys.executable,'-IB','repro/mutate.py')
if __name__=='__main__':main()
