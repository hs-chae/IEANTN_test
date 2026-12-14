import MultiplySites
import EventPorts
import WideByteMap
import ShuffleLane

namespace HOLBridge.Physical
open HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports

abbrev History := List EventPorts.Payload
abbrev State := NativeFields History
abbrev St := Ty.atom "STATE"
abbrev W := Ty.atom "W64"
abbrev Half := Ty.atom "W16"
abbrev Disp9 := Ty.atom "W9"
abbrev Imm := Ty.atom "W12"
abbrev D := Ty.atom "W32"
abbrev I := Ty.atom "W5"
abbrev Byte := Ty.atom "W8"
abbrev F := Ty.atom "W4"
abbrev V := Ty.atom "W128"
abbrev Lane4 := Ty.atom "W2"
abbrev Lane := Ty.atom "W3"
abbrev Ev := Ty.atom "EVENT"
abbrev Pair := Ty.atom "ADDRSIZE"
abbrev H := Ty.atom "HIST"
abbrev N := Ty.atom "NAT"
abbrev Z := Ty.atom "INT"
abbrev P := Ty.prop
infixr:25 " ⇒ₚ " => Ty.arr
abbrev M := W ⇒ₚ Byte

def carriers : String → Type
  | "STATE" => State
  | "W64" => BitVec 64
  | "W32" => BitVec 32
  | "W128" => BitVec 128
  | "W16" => BitVec 16
  | "W9" => BitVec 9
  | "W12" => BitVec 12
  | "W8" => BitVec 8
  | "W5" => BitVec 5
  | "W4" => BitVec 4
  | "W2" => BitVec 2
  | "W3" => BitVec 3
  | "EVENT" => EventPorts.Payload
  | "ADDRSIZE" => EventPorts.AddressSize
  | "INT" => Int
  | "NAT" => Nat
  | "HIST" => History
  | _ => PUnit

inductive Op : Ty → Type where
  | step : Op (St ⇒ₚ St ⇒ₚ P)
  | and : Op (P ⇒ₚ P ⇒ₚ P)
  | imp : Op (P ⇒ₚ P ⇒ₚ P)
  | eq (t : Ty) : Op (t ⇒ₚ t ⇒ₚ P)
  | all (t : Ty) : Op ((t ⇒ₚ P) ⇒ₚ P)
  | ex (t : Ty) : Op ((t ⇒ₚ P) ⇒ₚ P)
  | nat (n : Nat) : Op N
  | mod : Op (N ⇒ₚ N ⇒ₚ N)
  | word64 : Op (N ⇒ₚ W)
  | word8 : Op (N ⇒ₚ Byte)
  | word5 : Op (N ⇒ₚ I)
  | shflane : Op (V ⇒ₚ V ⇒ₚ N ⇒ₚ N ⇒ₚ N ⇒ₚ V)
  | word128 : Op (N ⇒ₚ V)
  | add5 : Op (I ⇒ₚ I ⇒ₚ I)
  | plus : Op (W ⇒ₚ W ⇒ₚ W)
  | val : Op (W ⇒ₚ N)
  | ival : Op (W ⇒ₚ Z)
  | iadd : Op (Z ⇒ₚ Z ⇒ₚ Z)
  | isub : Op (Z ⇒ₚ Z ⇒ₚ Z)
  | imul : Op (Z ⇒ₚ Z ⇒ₚ Z)
  | nmul : Op (N ⇒ₚ N ⇒ₚ N)
  | ndiv : Op (N ⇒ₚ N ⇒ₚ N)
  | intn : Op (N ⇒ₚ Z)
  | pc : Op (St ⇒ₚ W)
  | gprs : Op (St ⇒ₚ I ⇒ₚ W)
  | vecs : Op (St ⇒ₚ I ⇒ₚ V)
  | nzcv : Op (St ⇒ₚ F)
  | bytes : Op (St ⇒ₚ W ⇒ₚ Byte)
  | history : Op (St ⇒ₚ H)
  | record : Op (W ⇒ₚ (I ⇒ₚ W) ⇒ₚ (I ⇒ₚ V) ⇒ₚ F ⇒ₚ (W ⇒ₚ Byte) ⇒ₚ H ⇒ₚ St)
  | put : Op (I ⇒ₚ W ⇒ₚ (I ⇒ₚ W) ⇒ₚ I ⇒ₚ W)
  | sum : Op (W ⇒ₚ W ⇒ₚ W ⇒ₚ P)
  | integer : Op (Z ⇒ₚ W ⇒ₚ P)
  | word32 : Op (N ⇒ₚ D)
  | val5 : Op (I ⇒ₚ N)
  | val32 : Op (D ⇒ₚ N)
  | ival32 : Op (D ⇒ₚ Z)
  | nadd : Op (N ⇒ₚ N ⇒ₚ N)
  | npow : Op (N ⇒ₚ N ⇒ₚ N)
  | idiv : Op (Z ⇒ₚ Z ⇒ₚ Z)
  | ipow : Op (Z ⇒ₚ N ⇒ₚ Z)
  | widen : Op (D ⇒ₚ W)
  | narrow : Op (W ⇒ₚ D)
  | integer32 : Op (Z ⇒ₚ D ⇒ₚ P)
  | ifzrword : Op (I ⇒ₚ W ⇒ₚ W ⇒ₚ W)
  | ifzrregs : Op (I ⇒ₚ (I ⇒ₚ W) ⇒ₚ (I ⇒ₚ W) ⇒ₚ (I ⇒ₚ W))
  | rx4 : Op (St ⇒ₚ W) | rx0 : Op (St ⇒ₚ W) | rx11 : Op (St ⇒ₚ W)
  | divides : Op (N ⇒ₚ N ⇒ₚ P) | shl : Op (W ⇒ₚ N ⇒ₚ W)
  | zx3 : Op (Lane ⇒ₚ W) | val3 : Op (Lane ⇒ₚ N) | limb : Op (N ⇒ₚ N ⇒ₚ N ⇒ₚ N)
  | pair : Op (W ⇒ₚ N ⇒ₚ Pair) | store : Op (Pair ⇒ₚ Ev) | load : Op (Pair ⇒ₚ Ev)
  | cons : Op (Ev ⇒ₚ H ⇒ₚ H)
  | zx2 : Op (Lane4 ⇒ₚ W) | val2 : Op (Lane4 ⇒ₚ N)
  | guarded : Op (P ⇒ₚ P ⇒ₚ P)
  | bus4 : Op ((Lane4 ⇒ₚ W) ⇒ₚ (Lane4 ⇒ₚ Byte) ⇒ₚ M ⇒ₚ M ⇒ₚ P)
  | bus8 : Op ((Lane ⇒ₚ W) ⇒ₚ (Lane ⇒ₚ Byte) ⇒ₚ M ⇒ₚ M ⇒ₚ P)
  | move : Op ((W ⇒ₚ P) ⇒ₚ (W ⇒ₚ P) ⇒ₚ (W ⇒ₚ W ⇒ₚ M ⇒ₚ P) ⇒ₚ
      (W ⇒ₚ W ⇒ₚ W ⇒ₚ M ⇒ₚ St) ⇒ₚ St ⇒ₚ W ⇒ₚ W ⇒ₚ W ⇒ₚ M ⇒ₚ P)
  | frame : Op (W ⇒ₚ W ⇒ₚ St ⇒ₚ St ⇒ₚ P)

  | val12 : Op (Imm ⇒ₚ N)

  | zx12 : Op (Imm ⇒ₚ W)
  | zx8d : Op (Byte ⇒ₚ D)
  | zx16d : Op (Half ⇒ₚ D)
  | sx8w : Op (Byte ⇒ₚ W)
  | sx8d : Op (Byte ⇒ₚ D)
  | sx16w : Op (Half ⇒ₚ W)
  | sx16d : Op (Half ⇒ₚ D)
  | low8d : Op (D ⇒ₚ Byte)
  | low16d : Op (D ⇒ₚ Half)
  | read8map : Op (W ⇒ₚ M ⇒ₚ Byte)
  | read16map : Op (W ⇒ₚ M ⇒ₚ Half)
  | write8map : Op (W ⇒ₚ Byte ⇒ₚ M ⇒ₚ M)
  | write16map : Op (W ⇒ₚ Half ⇒ₚ M ⇒ₚ M)

  | falseP : Op P
  | and32 : Op (D ⇒ₚ D ⇒ₚ D)
  | putv : Op (I ⇒ₚ V ⇒ₚ (I ⇒ₚ V) ⇒ₚ I ⇒ₚ V)
  | low64v : Op (V ⇒ₚ W)
  | zx64v : Op (W ⇒ₚ V)
  | read64map : Op (W ⇒ₚ M ⇒ₚ W)
  | read128map : Op (W ⇒ₚ M ⇒ₚ V)
  | write64map : Op (W ⇒ₚ W ⇒ₚ M ⇒ₚ M)
  | write128map : Op (W ⇒ₚ V ⇒ₚ M ⇒ₚ M)
  | sx32w : Op (D ⇒ₚ W)
  | val9 : Op (Disp9 ⇒ₚ N)
  | sx9 : Op (Disp9 ⇒ₚ W)

def sourceTypes : Ty → List String
  | .prop => ["P"]
  | .atom n => [n]
  | .arr a b => "F"::(sourceTypes a ++ sourceTypes b)

def Op.tokens : Op t → List String
  | .eq t => "E"::sourceTypes t
  | .all t => "Q"::sourceTypes t
  | .ex t => "X"::sourceTypes t
  | .nat n => ["N",toString n]
  | .falseP => ["C","FALSE"] | .and32 => ["C","AND32"]
  | .putv => ["C","PUTV"] | .low64v => ["C","LOW64V"] | .zx64v => ["C","ZX64V"]
  | .read64map => ["C","READ64MAP"] | .read128map => ["C","READ128MAP"]
  | .write64map => ["C","WRITE64MAP"] | .write128map => ["C","WRITE128MAP"]
  | .sx32w => ["C","SX32W"]
  | .val9 => ["C","VAL9"] | .sx9 => ["C","SX9"]
  | .zx12 => ["C","ZX12"]
  | .zx8d => ["C","ZX8D"]
  | .zx16d => ["C","ZX16D"]
  | .sx8w => ["C","SX8W"]
  | .sx8d => ["C","SX8D"]
  | .sx16w => ["C","SX16W"]
  | .sx16d => ["C","SX16D"]
  | .low8d => ["C","LOW8D"]
  | .low16d => ["C","LOW16D"]
  | .read8map => ["C","READ8MAP"]
  | .read16map => ["C","READ16MAP"]
  | .write8map => ["C","WRITE8MAP"]
  | .write16map => ["C","WRITE16MAP"]
  | .val12 => ["C","VAL12"]
  | .step => ["C","STEP"] | .and => ["C","AND"] | .imp => ["C","IMP"] | .mod => ["C","MOD"]
  | .word64 => ["C","WORD64"] | .word8 => ["C","WORD8"] | .word5 => ["C","WORD5"]
  | .shflane => ["C","SHFLANE"] | .word128 => ["C","WORD128"]
  | .add5 => ["C","ADD5"]
  | .plus => ["C","PLUS"] | .val => ["C","VAL"] | .ival => ["C","IVAL"] | .iadd => ["C","IADD"]
  | .isub => ["C","ISUB"] | .imul => ["C","IMUL"] | .nmul => ["C","NMUL"] | .ndiv => ["C","NDIV"]
  | .intn => ["C","INTN"] | .pc => ["C","PC"] | .gprs => ["C","GPRS"] | .vecs => ["C","VECS"]
  | .nzcv => ["C","NZCV"] | .bytes => ["C","BYTES"] | .history => ["C","HISTORY"]
  | .record => ["C","RECORD"] | .put => ["C","PUT"] | .sum => ["C","SUM"]
  | .word32 => ["C","WORD32"] | .val5 => ["C","VAL5"] | .val32 => ["C","VAL32"] | .ival32 => ["C","IVAL32"]
  | .nadd => ["C","NADD"] | .npow => ["C","NPOW"] | .idiv => ["C","IDIV"] | .ipow => ["C","IPOW"]
  | .widen => ["C","WIDEN"] | .narrow => ["C","NARROW"] | .integer32 => ["C","INTEGER32"]
  | .ifzrword => ["C","IFZRWORD"] | .ifzrregs => ["C","IFZRREGS"]
  | .rx4 => ["C","RX4"]
  | .rx0 => ["C","RX0"]
  | .rx11 => ["C","RX11"]
  | .divides => ["C","DIVIDES"]
  | .shl => ["C","SHL"]
  | .zx3 => ["C","ZX3"]
  | .val3 => ["C","VAL3"]
  | .limb => ["C","LIMB"]
  | .pair => ["C","PAIR"]
  | .store => ["C","STORE"]
  | .load => ["C","LOAD"]
  | .cons => ["C","CONS"]
  | .zx2 => ["C","ZX2"] | .val2 => ["C","VAL2"] | .guarded => ["C","GUARDED"] | .bus4 => ["C","BUS4"]
  | .bus8 => ["C","BUS8"]
  | .move => ["C","MOVE"]
  | .integer => ["C","INTEGER"] | .frame => ["C","FRAME"]

def sourceMoveTypes : String → Type
  | "A" => BitVec 64
  | "B" => BitVec 64 → BitVec 8
  | _ => State

def Op.denote (stepRel : State → State → Prop) : Op t → t.denote carriers
  | .falseP => False | .and32 => fun (x y : BitVec 32) => x &&& y
  | .putv => fun (i : BitVec 5) (x : BitVec 128) (r : BitVec 5 → BitVec 128) (j : BitVec 5) => if j=i then x else r j
  | .low64v => BitVec.truncate 64 | .zx64v => BitVec.zeroExtend 128
  | .read64map => WideByteMap.read64 | .read128map => WideByteMap.read128
  | .write64map => WideByteMap.writeSpan 8 | .write128map => WideByteMap.writeSpan 16
  | .sx32w => BitVec.signExtend 64
  | .val9 => BitVec.toNat | .sx9 => BitVec.signExtend 64
  | .zx12 => BitVec.zeroExtend 64
  | .zx8d => BitVec.zeroExtend 32
  | .zx16d => BitVec.zeroExtend 32
  | .sx8w => BitVec.signExtend 64
  | .sx8d => BitVec.signExtend 32
  | .sx16w => BitVec.signExtend 64
  | .sx16d => BitVec.signExtend 32
  | .low8d => BitVec.truncate 8
  | .low16d => BitVec.truncate 16
  | .read8map => fun a m => m a
  | .read16map => fun (a : BitVec 64) (m : BitVec 64 → BitVec 8) => m (a+1) ++ m a
  | .write8map => fun (a : BitVec 64) (v : BitVec 8) (m : BitVec 64 → BitVec 8) (q : BitVec 64) => if q=a then v else m q
  | .write16map => fun (a : BitVec 64) (v : BitVec 16) (m : BitVec 64 → BitVec 8) (q : BitVec 64) => if (q-a).toNat<2 then v.extractLsb' (8*(q-a).toNat) 8 else m q
  | .val12 => BitVec.toNat
  | .step => stepRel
  | .and => And | .imp => fun p q => p → q
  | .eq _ => Eq | .all _ => fun f => ∀ x, f x | .ex _ => fun f => ∃ x, f x
  | .nat n => n | .mod => Nat.mod
  | .word64 => BitVec.ofNat 64 | .word8 => BitVec.ofNat 8 | .word5 => BitVec.ofNat 5
  | .shflane => HOLBridge.Shuffle.lane | .word128 => BitVec.ofNat 128
  | .add5 => fun (a b : BitVec 5) => a+b
  | .plus => fun (a b : BitVec 64) => a+b | .val => BitVec.toNat | .ival => BitVec.toInt
  | .iadd => Int.add | .isub => Int.sub | .imul => Int.mul | .nmul => Nat.mul | .ndiv => Nat.div
  | .intn => Int.ofNat
  | .pc => fun s => s.arch.pc | .gprs => fun s => s.arch.regs | .vecs => fun s => s.arch.vectors
  | .nzcv => fun s => s.arch.flags | .bytes => fun s => s.arch.bytes | .history => NativeFields.history
  | .record => fun p r v f m e => ⟨⟨p,r,v,f,m⟩,e⟩
  | .put => fun (i : BitVec 5) (x : BitVec 64) (r : BitVec 5 → BitVec 64) (j : BitVec 5) => if j=i then x else r j
  | .word32 => BitVec.ofNat 32 | .val5 => BitVec.toNat | .val32 => BitVec.toNat | .ival32 => BitVec.toInt
  | .nadd => Nat.add | .npow => Nat.pow | .idiv => Int.ediv | .ipow => fun (z : Int) (n : Nat) => z^n
  | .widen => BitVec.zeroExtend 64 | .narrow => BitVec.truncate 32 | .integer32 => Multiply.integerGraph
  | .ifzrword => fun (i : BitVec 5) (x y : BitVec 64) => if i=31#5 then x else y
  | .ifzrregs => fun (i : BitVec 5) (x y : BitVec 5 → BitVec 64) => if i=31#5 then x else y
  | .rx4 => fun s => s.arch.regs 4 | .rx0 => fun s => s.arch.regs 0 | .rx11 => fun s => s.arch.regs 11
  | .divides => fun (n m : Nat) => n ∣ m | .shl => fun (v : BitVec 64) (n : Nat) => v <<< n
  | .zx3 => BitVec.zeroExtend 64 | .val3 => BitVec.toNat | .limb => fun (n x i : Nat) => (x / 2^(n*i)) % 2^n
  | .pair => Prod.mk | .store => fun p => .inl (.inr p) | .load => fun p => .inl (.inl p)
  | .cons => List.cons | .bus8 => bus.eval (Env.nil (φ := busTypes))
  | .zx2 => BitVec.zeroExtend 64 | .val2 => BitVec.toNat | .guarded => fun p q => p → q
  | .bus4 => bus.eval (Env.nil (φ := Word32Bus.busTypes))
  | .move => HOLBridge.move.eval (Env.nil (φ := sourceMoveTypes))
  | .sum => addGraph | .integer => Multiply.integerGraph | .frame => frameGraph State

inductive Expr : List Ty → Ty → Type where
  | atom : Op t → Expr Γ t
  | var : Var Γ t → Expr Γ t
  | app : Expr Γ (a ⇒ₚ b) → Expr Γ a → Expr Γ b
  | lam (a : Ty) : Expr (a::Γ) b → Expr Γ (a ⇒ₚ b)

def Expr.tokens : Expr Γ t → List String
  | .atom f => f.tokens
  | .var v => ["V",toString v.idx]
  | .app f x => "A"::(f.tokens++x.tokens)
  | .lam a b => "L"::(sourceTypes a++b.tokens)

def Expr.eval (σ : ∀ {t}, Op t → t.denote carriers) : Expr Γ t → Env carriers Γ → t.denote carriers
  | .atom op, _ => σ op
  | .var v, e => e v
  | .app f x, e => f.eval σ e (x.eval σ e)
  | .lam _ b, e => fun x => b.eval σ (e.cons x)

def interpret (e : Expr [] t) (R : State → State → Prop) := e.eval (Op.denote R) Env.nil

end HOLBridge.Physical
