import ISAIndependent.Image

open FreshA64

private def totalMap (strict : Bool) : FlatMap :=
  ⟨fun _ => true, fun _ => true, fun _ => true, strict⟩

private def input (site seed : Nat) : State :=
  let pc := producerBase + (4*site).toUInt64
  let bit := seed == 1
  { pc
    regs := fun k => if bit then 0xffffffffffffffff - k.toUInt64 else k.toUInt64 + 1
    sp := 0x430000
    flags := ⟨bit, bit, bit, bit⟩
    mem := fun a => if (a-pc).toNat < 4 then producerMem a else 0xa5
    simd := fun _ => 0 }

private def nzcv (f : Flags) : Nat :=
  (if f.n then 8 else 0) + (if f.z then 4 else 0) +
    (if f.c then 2 else 0) + (if f.v then 1 else 0)

private def classification (s : State) (strict : Bool) : String :=
  match stepIn (totalMap strict) s with
  | some _ => "ok"
  | none =>
    match decode (fetch s.mem s.pc) with
    | none => "decode"
    | some i => match (eval i s.pc s.regs s.sp s.flags).store with
      | none => "fetch"
      | some (a, _) =>
        let reasons := (if strict && a.toNat % 8 != 0 then ["alignment"] else []) ++
          (if a.toNat + 8 > 2^48 then ["address-width"] else [])
        String.intercalate "+" reasons

private def numbered (pre : String) (n : Nat) : List String :=
  (List.range n).map fun j => pre ++ toString j

def main : IO Unit := do
  let header := ["site","seed","word","before_pc","after_pc","sp","nzcv"] ++ numbered "x" 31 ++
    ["probe_address"] ++ numbered "byte" 8 ++ ["checked_unaligned_allowed","checked_aligned_required","simd_all_zero"]
  IO.println (String.intercalate "\t" header)
  for site in List.range 41 do
    for seed in List.range 2 do
      let s := input site seed
      let some t := step s | throw (IO.userError s!"raw step failed at {site}/{seed}")
      let a := s.regs 4 + (s.regs 0 <<< 3)
      let facts := [toString site,toString seed,toString (fetch s.mem s.pc).toNat,
        toString s.pc.toNat,toString t.pc.toNat,toString t.sp.toNat,toString (nzcv t.flags)] ++
        (List.range 31).map (fun i => toString (t.regs i).toNat) ++ [toString a.toNat] ++
        (List.range 8).map (fun j => toString (t.mem (a+j.toUInt64)).toNat) ++
        [classification s false,classification s true,toString ((List.range 32).all fun j => t.simd j == 0)]
      IO.println (String.intercalate "\t" facts)
