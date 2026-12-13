"""Emit local step lemmas. Lean checks each decode and execution equality."""
from pathlib import Path
out = ["""import ISAIndependent.Application.Model

namespace FreshA64.Application

set_option linter.unusedSimpArgs false

private theorem step_known (orig : State) (r : Regs) (f : Flags) (m : ByteMem)
    (code : CodeLoaded m) (k : Fin 41) (i : Instr)
    (al : (base + (4*k.val).toUInt64).toNat % 4 = 0)
    (dec : decode words[k.val]! = some i) :
    step (view orig (base + (4*k.val).toUInt64) r f m) =
      some (exec i (view orig (base + (4*k.val).toUInt64) r f m)) := by
  unfold step
  simp only [view, al, bne_self_eq_false, Bool.false_eq_true, ite_false, code k, dec]
  rfl

private theorem sitePath (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m)
    (k : Fin 41) (i : Instr) (t : State)
    (live : base + (4*k.val).toUInt64 ≠ stop)
    (al : (base + (4*k.val).toUInt64).toNat % 4 = 0)
    (dec : decode words[k.val]! = some i)
    (access : ∀ p, MappingOK p → storePermitted p
      (eval i (base+(4*k.val).toUInt64) (r.file o.regs) o.sp f).store = true)
    (e : some (exec i (view o (base+(4*k.val).toUInt64) r f m)) = some t) :
    Path (view o (base+(4*k.val).toUInt64) r f m) t := by
  apply Path.single live ((step_known o r f m c k i al dec).trans e)
  intro p ok
  refine (stepIn_of_decode p (view o (base+(4*k.val).toUInt64) r f m) i al (ok.fetch k) ?_ (access p ok)).trans e
  change decode (fetch m (base + (4*k.val).toUInt64)) = some i
  rw [c k, dec]

"""]
regs = {0:"count",8:"low",9:"scale",10:"minusOne",11:"candidate",12:"divisor",13:"scratch"}
for n,field in regs.items():
    out += [f"""private theorem wr{n} (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) {n} v = ({{r with {field} := v}} : Regs).file orig := by
  funext k
  by_cases h : k = {n}
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

"""]
# One independently inspected instruction per row, in ELF order.
rows = [
 ("orr 8 31 0","low","r.count"), ("subsReg 31 0 1","f","subFlags r.count 89693"),
 ("orr 0 31 31","count","0"), ("bCond 2 148","b","condHolds 2 f",40),
 ("cbz 3 144","x",5), ("orr 0 31 31","count","0"),
 ("addImm 9 2 1","scale","126"), ("movWide 10 0xffffffffffffffff","minusOne","0xffffffffffffffff"),
 ("subsImm 31 9 2","f","subFlags r.scale 2"), ("bCond 3 124","b","condHolds 3 f",40),
 ("cbz 8 120","b","r.low == 0",40),
 ("umulh 11 9 8","candidate","((r.scale.toNat * r.low.toNat) >>> 64).toUInt64"),
 ("subsReg 31 31 11","f","subFlags 0 r.candidate"), ("bCond 1 108","b","condHolds 1 f",40),
 ("madd 11 8 9 10","candidate","r.minusOne + r.low * r.scale"), ("udiv 11 11 2","candidate","r.candidate / 125"),
 ("subsReg 31 8 11","f","subFlags r.low r.candidate"), ("bCond 2 92","b","condHolds 2 f",40),
 ("subsImm 31 11 4","f","subFlags r.candidate 4"), ("bCond 3 56","b","condHolds 3 f",33),
 ("movWide 12 2","divisor","2"), ("udiv 13 11 12","scratch","if r.divisor == 0 then 0 else r.candidate / r.divisor"),
 ("msub 13 13 12 11","scratch","r.candidate - r.scratch * r.divisor"), ("cbz 13 24","b","r.scratch == 0",29),
 ("addImm 12 12 1","divisor","r.divisor + 1"), ("udiv 13 11 12","scratch","if r.divisor == 0 then 0 else r.candidate / r.divisor"),
 ("subsReg 31 12 13","f","subFlags r.divisor r.scratch"), ("bCond 9 0xffffffffffffffe8","b","condHolds 9 f",21),
 ("b 20","x",33), ("subImm 11 11 1","candidate","r.candidate - 1"),
 ("subsReg 31 8 11","f","subFlags r.low r.candidate"), ("bCond 3 0xffffffffffffffcc","b","condHolds 3 f",18),
 ("b 32","x",40), ("subsReg 31 11 1","f","subFlags r.candidate 89693"),
 ("strReg 11 4 0 true","m","write64 m ((0x420008 : Word) + (r.count <<< 3)) r.candidate"),
 ("addImm 0 0 1","count","r.count+1"), ("bCond 2 16","b","condHolds 2 f",40),
 ("subsReg 31 0 3","f","subFlags r.count 512"), ("orr 8 31 11","low","r.candidate"),
 ("bCond 3 0xffffffffffffff84","b","condHolds 3 f",8), ("ret 30","ret")
]
def addr(j): return f"0x{0x400000+4*j:x}"
for j,(ins,tag,*args) in enumerate(rows):
    p,rr,ff,mm=addr(j+1),"r","f","m"
    if tag=="f": ff=f"({args[0]})"
    elif tag=="m": mm=f"({args[0]})"
    elif tag=="x": p=addr(args[0])
    elif tag=="ret": p="stop"
    elif tag=="b": p=f"(if {args[0]} then {addr(args[1])} else {p})"
    else: rr=f"{{r with {tag} := {args[0]}}}"
    arg = " (haddr : ∃ j, j < 512 ∧ (0x420008 : Word) + (r.count <<< 3) = slot j)" if tag=="m" else ""
    out += [f"""theorem ins{j} (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m){arg} :
    Path (view o {addr(j)} r f m) (view o {p} {rr} {ff} {mm}) := by
  apply sitePath o r f m c ⟨{j}, by decide⟩ (.{ins}) _ (by decide) (by decide) (by decide)
  · intro mapping ok
"""]
    if tag=="m":
        out.append("    obtain ⟨j, hj, eq⟩ := haddr\n    change storePermitted mapping (some ((0x420008 : Word) + (r.count <<< 3), r.candidate)) = true\n    rw [eq]\n    exact ok.store _ hj _\n")
    else:
        out.append("    first | rfl | (simp only [eval]; split <;> rfl)\n")
    if tag=="b":
        out.append(f"  by_cases h : ({args[0]}) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl\n\n")
    else:
        simpl="exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase"
        out.append("  simp only ["+simpl+"]\n")
        if tag in regs.values():
            n=next(n for n,name in regs.items() if name==tag)
            out.append(f"  change some {{ o with pc := _, regs := writeReg (r.file o.regs) {n} _, flags := _, mem := _ }} = _\n  rw [wr{n}]\n")
        out.append("  first | rfl | simp [Regs.file] <;> rfl\n\n")
out += ["end FreshA64.Application\n"]
Path("ISAIndependent/Application/Steps.lean").write_text("".join(out))
