-- Generated from pinned ASLi source by legacy_round_source.py.
namespace LCMClosure.RoundingInput
def down : List String := [
  "let prim_round_down_real   (x: real): bigint =",
  "    if Q.sign x >= 0 then begin",
  "        Q.to_bigint x",
  "    end else if Z.equal Z.one (Q.den x) then begin (* exact int *)",
  "        Q.to_bigint x",
  "    end else begin",
  "        Z.sub Z.one (Q.to_bigint x)",
  "    end"]
def up : List String := [
  "let prim_round_up_real     (x: real): bigint =",
  "    if Q.sign x <= 0 then begin",
  "        Q.to_bigint x",
  "    end else if Z.equal Z.one (Q.den x) then begin (* exact int *)",
  "        Q.to_bigint x",
  "    end else begin",
  "        Z.add Z.one (Q.to_bigint x)",
  "    end"]
def downBuiltin : List String := [
  "__builtin integer   round_down_real(real x);",
  "integer RoundDown(real x)",
  "    return round_down_real(x);"]
def upBuiltin : List String := [
  "__builtin integer   round_up_real(real x);",
  "integer RoundUp(real x)",
  "    return round_up_real(x);"]
end LCMClosure.RoundingInput
