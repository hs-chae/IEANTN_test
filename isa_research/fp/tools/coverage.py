"""Emit independent static/dynamic site-count receipts for the strict FFTW compute interval."""
import csv
from pathlib import Path
import subprocess
rows=list(csv.DictReader(Path("audit/strict-inventory.tsv").open(),delimiter="\t"))
sites={int(r["address"],16):r for r in rows if r["artifact"]=="fftw-strict.elf"}
out=["address\tsymbol\tword\tdynamic_count\tassembly"]
run=subprocess.check_output(["lake","env","lean","--run","tools/fft_coverage.lean"],text=True)
for line in run.splitlines():
    pc,n=map(int,line.split());r=sites[pc]
    out.append(f"{pc:08x}\t{r['symbol']}\t{r['raw_word']}\t{n}\t{r['assembly']}")
Path("audit/fft-strict-coverage.tsv").write_text("\n".join(out)+"\n")
