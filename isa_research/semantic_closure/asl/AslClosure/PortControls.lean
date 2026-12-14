import AslClosure.ControlReg
import AslClosure.MemoryPorts

namespace AslClosure.Ports
open BinaryLCM.ASL

private def editLine (s old new : String) :=
  String.intercalate "\n" ((s.toList.splitOn '\n').map fun line =>
    if line == old.toList then new else String.ofList line)

/-- A byte-order edit is observable at the port interpretation. -/
theorem changed_order : parsePort (editLine Input.physical
    "// aligned, little-endian memory accesses of size bytes from/to the underlying physical"
    "// aligned, big-endian memory accesses of size bytes from/to the underlying physical") = some .big := by
  decide +kernel

/-- A hardware write whose data width differs from the read width is rejected. -/
theorem changed_write_width :
    parsePort (editLine Input.physical
      "_Mem[AddressDescriptor desc, integer size, AccessDescriptor accdesc] = bits(8*size) value;"
      "_Mem[AddressDescriptor desc, integer size, AccessDescriptor accdesc] = bits(4*size) value;") = none := by
  decide +kernel

/-- Each EL1 word supplies E0E to EL0 and EE to EL1. The other bank words
and all storage bits outside the selected field are unrestricted. -/
theorem endian_fields (b : Banks) :
    readField b 0 "E0E" = some (b.el1.getLsbD 24) ∧
    readField b 1 "EE" = some (b.el1.getLsbD 25) ∧
    readField b 0 "A" = some (b.el1.getLsbD 1) := by
  rw [user_field,kernel_field,user_field]
  exact ⟨rfl,rfl,rfl⟩

/-- Physical width of all used accesses follows from the configured 48-bit
stage-one address bound and the 52-bit physical array in the hardware contract. -/
theorem fits_physical (a : BinaryLCM.Reference.Address) (n : Nat)
    (h : Platform.fitsPA a n = true) : a.toNat + n ≤ 2^52 := by
  change decide (a.toNat + n ≤ 2^48) = true at h
  exact (of_decide_eq_true h).trans (by decide)

end AslClosure.Ports
