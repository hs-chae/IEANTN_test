import ISAIndependent.Application.Model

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

private theorem wr0 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 0 v = ({r with count := v} : Regs).file orig := by
  funext k
  by_cases h : k = 0
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr8 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 8 v = ({r with low := v} : Regs).file orig := by
  funext k
  by_cases h : k = 8
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr9 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 9 v = ({r with scale := v} : Regs).file orig := by
  funext k
  by_cases h : k = 9
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr10 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 10 v = ({r with minusOne := v} : Regs).file orig := by
  funext k
  by_cases h : k = 10
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr11 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 11 v = ({r with candidate := v} : Regs).file orig := by
  funext k
  by_cases h : k = 11
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr12 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 12 v = ({r with divisor := v} : Regs).file orig := by
  funext k
  by_cases h : k = 12
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

private theorem wr13 (r : Regs) (orig : RegFile) (v : Word) :
    writeReg (r.file orig) 13 v = ({r with scratch := v} : Regs).file orig := by
  funext k
  by_cases h : k = 13
  · subst k; rfl
  · simp [writeReg, Regs.file, h]

theorem ins0 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400000 r f m) (view o 0x400004 {r with low := r.count} f m) := by
  apply sitePath o r f m c ⟨0, by decide⟩ (.orr 8 31 0) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 8 _, flags := _, mem := _ } = _
  rw [wr8]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins1 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400004 r f m) (view o 0x400008 r (subFlags r.count 89693) m) := by
  apply sitePath o r f m c ⟨1, by decide⟩ (.subsReg 31 0 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins2 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400008 r f m) (view o 0x40000c {r with count := 0} f m) := by
  apply sitePath o r f m c ⟨2, by decide⟩ (.orr 0 31 31) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 0 _, flags := _, mem := _ } = _
  rw [wr0]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins3 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40000c r f m) (view o (if condHolds 2 f then 0x4000a0 else 0x400010) r f m) := by
  apply sitePath o r f m c ⟨3, by decide⟩ (.bCond 2 148) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 2 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins4 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400010 r f m) (view o 0x400014 r f m) := by
  apply sitePath o r f m c ⟨4, by decide⟩ (.cbz 3 144) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins5 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400014 r f m) (view o 0x400018 {r with count := 0} f m) := by
  apply sitePath o r f m c ⟨5, by decide⟩ (.orr 0 31 31) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 0 _, flags := _, mem := _ } = _
  rw [wr0]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins6 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400018 r f m) (view o 0x40001c {r with scale := 126} f m) := by
  apply sitePath o r f m c ⟨6, by decide⟩ (.addImm 9 2 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 9 _, flags := _, mem := _ } = _
  rw [wr9]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins7 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40001c r f m) (view o 0x400020 {r with minusOne := 0xffffffffffffffff} f m) := by
  apply sitePath o r f m c ⟨7, by decide⟩ (.movWide 10 0xffffffffffffffff) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 10 _, flags := _, mem := _ } = _
  rw [wr10]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins8 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400020 r f m) (view o 0x400024 r (subFlags r.scale 2) m) := by
  apply sitePath o r f m c ⟨8, by decide⟩ (.subsImm 31 9 2) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins9 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400024 r f m) (view o (if condHolds 3 f then 0x4000a0 else 0x400028) r f m) := by
  apply sitePath o r f m c ⟨9, by decide⟩ (.bCond 3 124) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 3 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins10 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400028 r f m) (view o (if r.low == 0 then 0x4000a0 else 0x40002c) r f m) := by
  apply sitePath o r f m c ⟨10, by decide⟩ (.cbz 8 120) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (r.low == 0) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins11 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40002c r f m) (view o 0x400030 {r with candidate := ((r.scale.toNat * r.low.toNat) >>> 64).toUInt64} f m) := by
  apply sitePath o r f m c ⟨11, by decide⟩ (.umulh 11 9 8) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 11 _, flags := _, mem := _ } = _
  rw [wr11]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins12 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400030 r f m) (view o 0x400034 r (subFlags 0 r.candidate) m) := by
  apply sitePath o r f m c ⟨12, by decide⟩ (.subsReg 31 31 11) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins13 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400034 r f m) (view o (if condHolds 1 f then 0x4000a0 else 0x400038) r f m) := by
  apply sitePath o r f m c ⟨13, by decide⟩ (.bCond 1 108) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 1 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins14 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400038 r f m) (view o 0x40003c {r with candidate := r.minusOne + r.low * r.scale} f m) := by
  apply sitePath o r f m c ⟨14, by decide⟩ (.madd 11 8 9 10) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 11 _, flags := _, mem := _ } = _
  rw [wr11]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins15 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40003c r f m) (view o 0x400040 {r with candidate := r.candidate / 125} f m) := by
  apply sitePath o r f m c ⟨15, by decide⟩ (.udiv 11 11 2) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 11 _, flags := _, mem := _ } = _
  rw [wr11]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins16 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400040 r f m) (view o 0x400044 r (subFlags r.low r.candidate) m) := by
  apply sitePath o r f m c ⟨16, by decide⟩ (.subsReg 31 8 11) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins17 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400044 r f m) (view o (if condHolds 2 f then 0x4000a0 else 0x400048) r f m) := by
  apply sitePath o r f m c ⟨17, by decide⟩ (.bCond 2 92) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 2 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins18 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400048 r f m) (view o 0x40004c r (subFlags r.candidate 4) m) := by
  apply sitePath o r f m c ⟨18, by decide⟩ (.subsImm 31 11 4) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins19 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40004c r f m) (view o (if condHolds 3 f then 0x400084 else 0x400050) r f m) := by
  apply sitePath o r f m c ⟨19, by decide⟩ (.bCond 3 56) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 3 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins20 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400050 r f m) (view o 0x400054 {r with divisor := 2} f m) := by
  apply sitePath o r f m c ⟨20, by decide⟩ (.movWide 12 2) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 12 _, flags := _, mem := _ } = _
  rw [wr12]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins21 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400054 r f m) (view o 0x400058 {r with scratch := if r.divisor == 0 then 0 else r.candidate / r.divisor} f m) := by
  apply sitePath o r f m c ⟨21, by decide⟩ (.udiv 13 11 12) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 13 _, flags := _, mem := _ } = _
  rw [wr13]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins22 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400058 r f m) (view o 0x40005c {r with scratch := r.candidate - r.scratch * r.divisor} f m) := by
  apply sitePath o r f m c ⟨22, by decide⟩ (.msub 13 13 12 11) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 13 _, flags := _, mem := _ } = _
  rw [wr13]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins23 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40005c r f m) (view o (if r.scratch == 0 then 0x400074 else 0x400060) r f m) := by
  apply sitePath o r f m c ⟨23, by decide⟩ (.cbz 13 24) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (r.scratch == 0) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins24 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400060 r f m) (view o 0x400064 {r with divisor := r.divisor + 1} f m) := by
  apply sitePath o r f m c ⟨24, by decide⟩ (.addImm 12 12 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 12 _, flags := _, mem := _ } = _
  rw [wr12]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins25 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400064 r f m) (view o 0x400068 {r with scratch := if r.divisor == 0 then 0 else r.candidate / r.divisor} f m) := by
  apply sitePath o r f m c ⟨25, by decide⟩ (.udiv 13 11 12) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 13 _, flags := _, mem := _ } = _
  rw [wr13]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins26 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400068 r f m) (view o 0x40006c r (subFlags r.divisor r.scratch) m) := by
  apply sitePath o r f m c ⟨26, by decide⟩ (.subsReg 31 12 13) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins27 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40006c r f m) (view o (if condHolds 9 f then 0x400054 else 0x400070) r f m) := by
  apply sitePath o r f m c ⟨27, by decide⟩ (.bCond 9 0xffffffffffffffe8) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 9 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins28 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400070 r f m) (view o 0x400084 r f m) := by
  apply sitePath o r f m c ⟨28, by decide⟩ (.b 20) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins29 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400074 r f m) (view o 0x400078 {r with candidate := r.candidate - 1} f m) := by
  apply sitePath o r f m c ⟨29, by decide⟩ (.subImm 11 11 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 11 _, flags := _, mem := _ } = _
  rw [wr11]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins30 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400078 r f m) (view o 0x40007c r (subFlags r.low r.candidate) m) := by
  apply sitePath o r f m c ⟨30, by decide⟩ (.subsReg 31 8 11) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins31 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40007c r f m) (view o (if condHolds 3 f then 0x400048 else 0x400080) r f m) := by
  apply sitePath o r f m c ⟨31, by decide⟩ (.bCond 3 0xffffffffffffffcc) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 3 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins32 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400080 r f m) (view o 0x4000a0 r f m) := by
  apply sitePath o r f m c ⟨32, by decide⟩ (.b 32) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins33 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400084 r f m) (view o 0x400088 r (subFlags r.candidate 89693) m) := by
  apply sitePath o r f m c ⟨33, by decide⟩ (.subsReg 31 11 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins34 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) (haddr : ∃ j, j < 512 ∧ (0x420008 : Word) + (r.count <<< 3) = slot j) :
    Path (view o 0x400088 r f m) (view o 0x40008c r f (write64 m ((0x420008 : Word) + (r.count <<< 3)) r.candidate)) := by
  apply sitePath o r f m c ⟨34, by decide⟩ (.strReg 11 4 0 true) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    obtain ⟨j, hj, eq⟩ := haddr
    change storePermitted mapping (some ((0x420008 : Word) + (r.count <<< 3), r.candidate)) = true
    rw [eq]
    exact ok.store _ hj _
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins35 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40008c r f m) (view o 0x400090 {r with count := r.count+1} f m) := by
  apply sitePath o r f m c ⟨35, by decide⟩ (.addImm 0 0 1) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 0 _, flags := _, mem := _ } = _
  rw [wr0]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins36 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400090 r f m) (view o (if condHolds 2 f then 0x4000a0 else 0x400094) r f m) := by
  apply sitePath o r f m c ⟨36, by decide⟩ (.bCond 2 16) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 2 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins37 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400094 r f m) (view o 0x400098 r (subFlags r.count 512) m) := by
  apply sitePath o r f m c ⟨37, by decide⟩ (.subsReg 31 0 3) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins38 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x400098 r f m) (view o 0x40009c {r with low := r.candidate} f m) := by
  apply sitePath o r f m c ⟨38, by decide⟩ (.orr 8 31 11) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  change some { o with pc := _, regs := writeReg (r.file o.regs) 8 _, flags := _, mem := _ } = _
  rw [wr8]
  first | rfl | simp [Regs.file] <;> rfl

theorem ins39 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x40009c r f m) (view o (if condHolds 3 f then 0x400020 else 0x4000a0) r f m) := by
  apply sitePath o r f m c ⟨39, by decide⟩ (.bCond 3 0xffffffffffffff84) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  by_cases h : (condHolds 3 f) = true <;> simp [exec, eval, applyEffect, view, getX, Regs.file, h] <;> rfl

theorem ins40 (o : State) (r : Regs) (f : Flags) (m : ByteMem) (c : CodeLoaded m) :
    Path (view o 0x4000a0 r f m) (view o stop r f m) := by
  apply sitePath o r f m c ⟨40, by decide⟩ (.ret 30) _ (by decide) (by decide) (by decide)
  · intro mapping ok
    first | rfl | (simp only [eval]; split <;> rfl)
  simp only [exec, eval, applyEffect, view, Effect.putX, Effect.putBase, getX, getBase]
  first | rfl | simp [Regs.file] <;> rfl

end FreshA64.Application
