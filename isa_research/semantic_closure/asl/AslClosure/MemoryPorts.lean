import AslClosure.PhysicalBytes
import AslClosure.PhysicalSource

namespace AslClosure.Ports
open BinaryLCM.Reference

def fetch32 (m : Memory) (a : Address) : BitVec 32 :=
  if portOrder == some .little then readBytes m a 4 else 0

def write64 (m : Memory) (a : Address) (v : BitVec 64) : Memory :=
  if portOrder == some .little then writeBytes m a v 8 else m

theorem fetch32_eq : fetch32 = Memory.fetch32 := by
  funext m a
  rw [fetch32,port_little]
  exact read_bytes_eq m a 4

theorem write64_eq : write64 = Memory.write64 := by
  funext m a v
  rw [write64,port_little]
  exact write_bytes_eq m a v 8 (by decide)

end AslClosure.Ports
