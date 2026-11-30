#!/usr/bin/env python3
"""Regenerate all exact kernel numerical statements from the locked diagnostic grid.
Data are never accepted by this generator; Lean must prove every resulting equality.
"""
import argparse,csv,hashlib,json,re
from pathlib import Path

def need(ok,m):
    if not ok:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument("--grid",type=Path,required=True);ap.add_argument("--output",type=Path,required=True);ap.add_argument("--manifest",type=Path,required=True);a=ap.parse_args()
    need(not a.output.exists()and not a.manifest.exists(),"fresh outputs required")
    headers=["a","b","lower_a","upper_a","count","moment","lower_b","upper_b"]
    with a.grid.open(newline="")as f:
        reader=csv.DictReader(f);need(reader.fieldnames==headers,"exact CSV columns required");rows=[]
        for raw in reader:
            need(set(raw)==set(headers)and all(isinstance(raw[k],str)and re.fullmatch(r"0|[1-9][0-9]*",raw[k])for k in headers),"canonical unsigned decimal row required")
            rows.append({k:int(raw[k])for k in headers})
    need(len(rows)==13398 and rows[0]["a"]==12000 and rows[-1]["b"]==10000000,"locked grid geometry differs")
    for i,row in enumerate(rows):
        need(row["a"]<row["b"]and row["b"]-row["a"]<=1024,"block geometry")
        need(i==0 or rows[i-1]["b"]==row["a"],"gap or duplicate")
        need(row["count"]<=row["b"]-row["a"],"impossible claimed count")
        need(row["moment"]<100000000000000,"recorded moment must admit unique packing")
        need(row["count"]*(row["a"]+1)<=row["moment"]<=row["count"]*row["b"],"claimed moment outside elementary range")
    a.output.mkdir(parents=True)
    modules=[];records=[]
    header="/-\nCopyright (c) 2026 IEANTN contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: OpenAI (Codex)\n-/\nimport ButhePackedMoments\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace ButheRepair.PackedGrid\n"
    for batch,start in enumerate(range(0,len(rows),128)):
        name="ButhePackedGrid"+str(batch).zfill(3);lines=[header]
        for i in range(start,min(start+128,len(rows))):
            row=rows[i];theorem="block_"+str(i).zfill(5);word=row["count"]*100000000000000+row["moment"]
            lines.extend(["theorem "+theorem+" :",f'    ButheRepair.PackedMoments.packedSummary {row["a"]+1} {row["b"]-row["a"]} = {word} := by',"  decide +kernel"])
            records.append({"index":i,"module":name,"declaration":"ButheRepair.PackedGrid."+theorem,"a":row["a"],"b":row["b"],"lo":row["a"]+1,"length":row["b"]-row["a"],"count":row["count"],"moment":row["moment"],"packed_word":word})
        lines.extend(["#print axioms block_"+str(start).zfill(5),"#print axioms block_"+str(min(start+127,len(rows)-1)).zfill(5),"end ButheRepair.PackedGrid"])
        path=a.output/(name+".lean");path.write_text("\n".join(lines)+"\n")
        modules.append({"module":name,"source":str(path.resolve()),"sha256":sha(path),"first_index":start,"count":min(128,len(rows)-start)})
    manifest={"status":"GENERATED_STATEMENTS_NOT_NUMERICAL_ACCEPTANCE","grid":str(a.grid.resolve()),"grid_sha256":sha(a.grid),"generator_sha256":sha(Path(__file__)),"module_count":len(modules),"fact_count":len(records),"mathematical_inputs_changed":False,"modules":modules,"rows":records,"verification_boundary":"Kernel arithmetic provider; source-first PV requires separately verified C semantics and consumer composition."}
    a.manifest.write_text(json.dumps(manifest,indent=2)+"\n");print(json.dumps({"modules":len(modules),"facts":len(records),"grid_sha256":manifest["grid_sha256"]}))
if __name__=="__main__":main()
