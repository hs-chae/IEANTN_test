/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.StaticHelpers

namespace BinaryLCM.ASL.PlatformArithmetic
open Lexer

inductive Var | first | second deriving DecidableEq
private def parseVar (x y v : String) : Option Var :=
  if v == x then some .first else if v == y then some .second else none
private def get (x y : Nat) : Var → Nat | .first => x | .second => y

private def alignTree : Option (Var × Var × Var) := do
  let [(0,["integer","Align","(","integer","x",",","integer","y",")"]),
       (4,["return",a,"*","(",b,"DIV",c,")",";"]),
       (0,["bits","(","N",")","Align","(","bits","(","N",")","x",",","integer","y",")"]),
       (4,["return","Align","(","UInt","(","x",")",",","y",")","<","N","-","1",":","0",">",";"])] := lines Inputs.align | none
  return (← parseVar "x" "y" a, ← parseVar "x" "y" b, ← parseVar "x" "y" c)

private def minTree : Option (Var × Var) := do
  let [(0,ih),(4,ir),(0,rh),(4,rr)] := lines Inputs.minimum | none
  guard (ih == ["integer","Min","(","integer","a",",","integer","b",")"] &&
    rh == ["real","Min","(","real","a",",","real","b",")"])
  let ["return","if","a","<","=","b","then",l,"else",r,";"] := ir | none
  guard (rr == ir)
  return (← parseVar "a" "b" l, ← parseVar "a" "b" r)

private def extendTree : Option (String × String) := do
  let [(0,["bits","(","N",")","Extend","(","bits","(","M",")","x",",","integer","N",",","boolean","unsigned",")"]),
       (4,["return","if","unsigned","then",u,"(","x",",","N",")","else",s,"(","x",",","N",")",";"]),
       (0,["bits","(","N",")","Extend","(","bits","(","M",")","x",",","boolean","unsigned",")"]),
       (4,["return","Extend","(","x",",","N",",","unsigned",")",";"])] := lines Inputs.extend | none
  return (u,s)

structure DescriptorOps where
  firstKind : String
  secondKind : String
  pageTableWalk : Bool
  deriving DecidableEq

private def descriptorTree : Option DescriptorOps := do
  let [(0,["AccessDescriptor","CreateAccessDescriptor","(","AccType","acctype",")"]),
       (4,["AccessDescriptor","accdesc",";"]), (4,["accdesc.acctype","=","acctype",";"]),
       (4,["accdesc.mpam","=","GenMPAMcurEL","(","acctype","IN","{",a,",",b,"}",")",";"]),
       (4,["accdesc.page_table_walk","=",flag,";"]), (4,["return","accdesc",";"])] := lines Inputs.createDescriptor | none
  let v ← match flag with | "TRUE" => some true | "FALSE" => some false | _ => none
  return ⟨a,b,v⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 10000000
private theorem align_checked : alignTree = some (.second,.first,.second) := by decide +kernel
private theorem minimum_checked : minTree = some (.first,.second) := by decide +kernel
private theorem extend_checked : extendTree = some ("ZeroExtend","SignExtend") := by decide +kernel
private theorem descriptor_checked : descriptorTree = some ⟨"AccType_IFETCH","AccType_IC",false⟩ := by decide +kernel

/-- The bitvector overload calls the unsigned source reader, then the integer overload,
then extracts the low 64 bits. Integer DIV on nonnegative inputs and positive denominator
is Euclidean quotient. -/
def align (x : BitVec 64) (y : Nat) : Option (BitVec 64) := do
  let (a,b,c) ← alignTree
  let .num n ← StaticHelpers.sourceCall "UInt" [.bits 64 x.toNat] | none
  let denominator := get n y c
  guard (0 < denominator)
  return BitVec.ofNat 64 (get n y a * (get n y b / denominator))

theorem align_eq (x : BitVec 64) (size : Nat) (hsize : 0 < size) :
    align x size = some (BitVec.ofNat 64 (size * (x.toNat / size))) := by
  simp [align,align_checked,StaticHelpers.call_eq,Local.call,get,x.isLt,hsize,guard]

theorem align_compare (x : BitVec 64) (size : Nat) (hsize : 0 < size) :
    ((align x size).map (x == ·)) = some (x.toNat == size * (x.toNat / size)) := by
  have hbound : size * (x.toNat / size) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_div_le x.toNat size) x.isLt
  rw [align_eq x size hsize]
  simp only [Option.map_some, Bool.beq_eq_decide_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbound]

def minimum (x y : Nat) : Option Nat := do
  let (l,r) ← minTree
  return get x y (if x ≤ y then l else r)

theorem minimum_eq (x y : Nat) : minimum x y = some (min x y) := by
  simp [minimum,minimum_checked,Nat.min_def]; split <;> rfl

def extend (x : BitVec m) (n : Nat) (unsigned : Bool) : Option (BitVec n) := do
  let (u,s) ← extendTree
  let .bits width raw ← StaticHelpers.sourceCall (if unsigned then u else s) [.bits m x.toNat,.num n] | none
  guard (width == n)
  return BitVec.ofNat n raw

theorem extend_eq (x : BitVec m) (n : Nat) (u : Bool) (hm : 0 < m) (h : m ≤ n) :
    extend x n u = some (if u then x.zeroExtend n else x.signExtend n) := by
  cases u <;> simp [extend,extend_checked,StaticHelpers.call_eq,Local.call,guard,hm,h,x.isLt,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

structure Descriptor (α : Type) where
  acctype : String
  mpam : α
  pageTableWalk : Bool

/-- Preserve the bookkeeping field symbolically. The access classification projection is
independent of the value returned by the environment's MPAM metadata provider. -/
def accessDescriptor (mpam : Bool → α) (kind : String) : Option (Descriptor α) := do
  let p ← descriptorTree
  return ⟨kind, mpam (kind == p.firstKind || kind == p.secondKind), p.pageTableWalk⟩

def accessKind (kind : String) : Option String :=
  (accessDescriptor (fun b => b) kind).map Descriptor.acctype

theorem accessKind_eq (kind : String) : accessKind kind = some kind := by
  simp [accessKind,accessDescriptor,descriptor_checked]

theorem descriptor_projection (mpam : Bool → α) (kind : String) :
    (accessDescriptor mpam kind).map (fun d => (d.acctype,d.pageTableWalk)) = some (kind,false) := by
  simp [accessDescriptor,descriptor_checked]

end BinaryLCM.ASL.PlatformArithmetic
