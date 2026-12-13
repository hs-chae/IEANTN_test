import Std

namespace BinaryLCM.ASL.CheckedText

def bytes (s : String) : List Nat := s.toList.map Char.toNat

theorem bytes_join (ss : List String) : bytes (String.join ss) = ss.flatMap bytes := by
  induction ss with
  | nil => rfl
  | cons head tail ih => simp [String.join_cons, bytes, List.map_append] at ih ⊢; exact ih

end BinaryLCM.ASL.CheckedText
