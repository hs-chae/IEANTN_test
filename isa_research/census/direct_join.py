"""Direct free-word enumeration and minimum witnesses, independent of the BDD join."""
import argparse
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent


def readtsv(p):
    with p.open() as f:
        return list(csv.DictReader(f,delimiter="\t"))


def main(hol,results):
    summary=json.loads((results/"joint.json").read_text())
    for name,h in summary["HOL_files_sha256"].items():
        assert hashlib.sha256((hol/name).read_bytes()).hexdigest()==h
    arms=json.loads((hol/"inventory.json").read_text())["decoder_branches"]
    guards=readtsv(hol/"control_table.tsv")
    reference=readtsv(results/"joint.tsv")
    fields=[]
    truth=bytearray()
    table=[]
    assert len(arms)==len(guards)==207
    for i,(arm,guard,r) in enumerate(zip(arms,guards,reference),1):
        assert int(guard["arm"])==i and arm["index"]==i
        assert arm["mask"]==r["mask"] and arm["value"]==r["value"]
        first=len(fields)
        for name in guard["control_fields_msb_first"].split(","):
            if not name:
                continue
            f,=[f for f in arm["fields"] if f["name"]==name]
            fields.append((f["lsb"],f["width"], (1<<f["width"])-1))
        accepted=bytes.fromhex(guard["accept_lsb_first_hex"])
        assert not any(bytes.fromhex(guard["unresolved_lsb_first_hex"]))
        table.append((arm["mask"],arm["value"],first,len(fields),len(truth)))
        truth.extend(accepted)
    with tempfile.TemporaryDirectory(prefix="native-domain-direct-") as tmp:
        tmp=Path(tmp)
        src=("#define HOL_ARMS 207\nstatic const struct Field { unsigned lsb,width,mask; } fields[] = {\n"
             + "".join("{%d,%d,%d},\n"%f for f in fields) + "};\n"
             + "static const struct Arm {uint32_t mask,value;unsigned first,end,offset;} arms[]={\n"
             + "".join("{0x%su,0x%su,%d,%d,%d},\n"%r for r in table)
             + "};\nstatic const uint8_t truth[]={"+",".join(map(str,truth))+"};\n")
        (tmp/"hol_guards.h").write_text(src)
        executable=tmp/"direct_join"
        subprocess.run([os.environ.get("CC","cc"), "-O3","-std=c11","-I"+str(tmp),
                        HERE/"direct_join.c","-o",executable],check=True)
        digest = hashlib.sha256()
        with gzip.open(results/"acceptance.bin.gz","rb") as fin, (tmp/"bitmap").open("wb") as fout:
            while chunk := fin.read(1 << 20):
                fout.write(chunk)
                digest.update(chunk)
        assert digest.hexdigest() == summary["DM_bitmap_sha256"]
        raw=subprocess.check_output([executable,tmp/"bitmap"],text=True)
    counts={}
    witnesses=[]
    labels=("neither","hol_only","dm_only","both")
    for line in raw.splitlines():
        ix,v,n,word=line.split("\t"); ix,v,n=int(ix)-1,int(v),int(n)
        row=reference[ix]; label=labels[v]
        assert n and int(row[label])==n and int(word,16)&int(row["mask"],16)==int(row["value"],16)
        counts[ix,label]=n
        witnesses.append((row["original_hol_outer"],label,n,word))
    for i,row in enumerate(reference[:-1]):
        for label in labels:
            assert counts.get((i,label),0)==int(row[label])
    total=sum(counts.values())
    assert total+summary["outside_HOL_cubes"]==1<<32
    # The first two words are respectively rejected and accepted by DM, and are outside
    # every HOL mask. Check the concrete witness bits and the complete outside counts.
    with gzip.open(results/"acceptance.bin.gz","rb") as f: first=f.read(1)[0]
    assert first&3==2 and reference[-1]["original_hol_outer"]=="outside"
    for w,label in [(0,"neither"),(1,"dm_only")]:
        assert all(w&int(a["mask"],16)!=int(a["value"],16) for a in arms)
        witnesses.append(("outside",label,int(reference[-1][label]),f"{w:08x}"))
    with (results/"joint_witnesses.tsv").open("w") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("hol_outer","cell","words","minimum_word"))
        writer.writerows(witnesses)
    print(f"Directly enumerated {total} raw in-mask words, checked all 207 masks and four cells. "
          f"Witnesses for {len(witnesses)} nonempty row/cell combinations including fallback.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hol",type=Path,required=True)
    p.add_argument("--results",type=Path,default=HERE/"results")
    args=p.parse_args()
    main(args.hol,args.results)
