import FreshFP.FFTCore

namespace FreshFP.FFTCore

/-- Concrete numerical-kernel caller at the return address of main's memset.
SP is fixed after main's 64+4304-byte frame allocation. The external call returns
its destination pointer. The preserved X19, X21 and X29 are set by the prologue. -/
def concreteEntry : S :=
  let x := (((beginState.x.set! 0 (initialSP+3272)).set! 2 1032).set! 29 (initialSP+4304)).set! 30 firstPC
  let savedLR := ((initialSP+4312-stackBase).toNat/8)
  {beginState with x, mem := beginState.mem.set! savedLR 0x450000}

end FreshFP.FFTCore
