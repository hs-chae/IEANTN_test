import ASL.DecodeParameters
import ASL.DecodeSourceChecks

namespace BinaryLCM.ASL

/-- For every exact instruction fetched from the image, the Arm source tree
    selects a single encoding, its operands match the application instruction,
    every local Decode/Postdecode statement terminates with the stated values,
    and the selected Execute section supplies the bytes consumed by the next layer. -/
theorem xml_decode_parameters (i : Fin 41) :
    ∃ d st, XML.decode Documents.tree0 Documents.document (loadedWord i).toNat = some d ∧
      toInstr d = some (instruction i) ∧ DocumentInput.state d = some st ∧
      Local.Terminates st (Local.frozenEnv i.val) ∧
      DocumentInput.executeBytes d = OperationSource.raw d.file := by
  obtain ⟨d,hd,hstate,hexec⟩ := XMLSources.all_sites i
  have hlocal : decode (loadedWord i).toNat = some d := (XMLChecks.all_sites i).symm.trans hd
  obtain ⟨d',st,hd',hinit,hterm⟩ := Local.decode_terminates i
  have same : d' = d := Option.some.inj (hd'.symm.trans hlocal)
  subst d'
  exact ⟨d,st,hd,by simpa [hlocal] using decoded_image_operands i,hstate.trans hinit,hterm,hexec⟩

#print axioms xml_decode_parameters

end BinaryLCM.ASL
