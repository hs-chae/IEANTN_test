import ASL.LocalValues

namespace BinaryLCM.ASL.Local

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private theorem env_0 : localsAt 0 = some (frozenEnv 0) := by rfl
private theorem env_1 : localsAt 1 = some (frozenEnv 1) := by rfl
private theorem env_2 : localsAt 2 = some (frozenEnv 2) := by rfl
private theorem env_3 : localsAt 3 = some (frozenEnv 3) := by rfl
private theorem env_4 : localsAt 4 = some (frozenEnv 4) := by rfl
private theorem env_5 : localsAt 5 = some (frozenEnv 5) := by rfl
private theorem env_6 : localsAt 6 = some (frozenEnv 6) := by rfl
private theorem env_7 : localsAt 7 = some (frozenEnv 7) := by rfl
private theorem env_8 : localsAt 8 = some (frozenEnv 8) := by rfl
private theorem env_9 : localsAt 9 = some (frozenEnv 9) := by rfl
private theorem env_10 : localsAt 10 = some (frozenEnv 10) := by rfl
private theorem env_11 : localsAt 11 = some (frozenEnv 11) := by rfl
private theorem env_12 : localsAt 12 = some (frozenEnv 12) := by rfl
private theorem env_13 : localsAt 13 = some (frozenEnv 13) := by rfl
private theorem env_14 : localsAt 14 = some (frozenEnv 14) := by rfl
private theorem env_15 : localsAt 15 = some (frozenEnv 15) := by rfl
private theorem env_16 : localsAt 16 = some (frozenEnv 16) := by rfl
private theorem env_17 : localsAt 17 = some (frozenEnv 17) := by rfl
private theorem env_18 : localsAt 18 = some (frozenEnv 18) := by rfl
private theorem env_19 : localsAt 19 = some (frozenEnv 19) := by rfl
private theorem env_20 : localsAt 20 = some (frozenEnv 20) := by rfl
private theorem env_21 : localsAt 21 = some (frozenEnv 21) := by rfl
private theorem env_22 : localsAt 22 = some (frozenEnv 22) := by rfl
private theorem env_23 : localsAt 23 = some (frozenEnv 23) := by rfl
private theorem env_24 : localsAt 24 = some (frozenEnv 24) := by rfl
private theorem env_25 : localsAt 25 = some (frozenEnv 25) := by rfl
private theorem env_26 : localsAt 26 = some (frozenEnv 26) := by rfl
private theorem env_27 : localsAt 27 = some (frozenEnv 27) := by rfl
private theorem env_28 : localsAt 28 = some (frozenEnv 28) := by rfl
private theorem env_29 : localsAt 29 = some (frozenEnv 29) := by rfl
private theorem env_30 : localsAt 30 = some (frozenEnv 30) := by rfl
private theorem env_31 : localsAt 31 = some (frozenEnv 31) := by rfl
private theorem env_32 : localsAt 32 = some (frozenEnv 32) := by rfl
private theorem env_33 : localsAt 33 = some (frozenEnv 33) := by rfl
private theorem env_34 : localsAt 34 = some (frozenEnv 34) := by rfl
private theorem env_35 : localsAt 35 = some (frozenEnv 35) := by rfl
private theorem env_36 : localsAt 36 = some (frozenEnv 36) := by rfl
private theorem env_37 : localsAt 37 = some (frozenEnv 37) := by rfl
private theorem env_38 : localsAt 38 = some (frozenEnv 38) := by rfl
private theorem env_39 : localsAt 39 = some (frozenEnv 39) := by rfl
private theorem env_40 : localsAt 40 = some (frozenEnv 40) := by rfl

/-- The full environment after the selected procedure(s), including every guard,
    the postdecode STR locals, and all input fields of the selected page. -/
theorem all_decode_parameters (i : Fin 41) : localsAt i = some (frozenEnv i.val) :=
  match i with
  | ⟨0, _⟩ => env_0
  | ⟨1, _⟩ => env_1
  | ⟨2, _⟩ => env_2
  | ⟨3, _⟩ => env_3
  | ⟨4, _⟩ => env_4
  | ⟨5, _⟩ => env_5
  | ⟨6, _⟩ => env_6
  | ⟨7, _⟩ => env_7
  | ⟨8, _⟩ => env_8
  | ⟨9, _⟩ => env_9
  | ⟨10, _⟩ => env_10
  | ⟨11, _⟩ => env_11
  | ⟨12, _⟩ => env_12
  | ⟨13, _⟩ => env_13
  | ⟨14, _⟩ => env_14
  | ⟨15, _⟩ => env_15
  | ⟨16, _⟩ => env_16
  | ⟨17, _⟩ => env_17
  | ⟨18, _⟩ => env_18
  | ⟨19, _⟩ => env_19
  | ⟨20, _⟩ => env_20
  | ⟨21, _⟩ => env_21
  | ⟨22, _⟩ => env_22
  | ⟨23, _⟩ => env_23
  | ⟨24, _⟩ => env_24
  | ⟨25, _⟩ => env_25
  | ⟨26, _⟩ => env_26
  | ⟨27, _⟩ => env_27
  | ⟨28, _⟩ => env_28
  | ⟨29, _⟩ => env_29
  | ⟨30, _⟩ => env_30
  | ⟨31, _⟩ => env_31
  | ⟨32, _⟩ => env_32
  | ⟨33, _⟩ => env_33
  | ⟨34, _⟩ => env_34
  | ⟨35, _⟩ => env_35
  | ⟨36, _⟩ => env_36
  | ⟨37, _⟩ => env_37
  | ⟨38, _⟩ => env_38
  | ⟨39, _⟩ => env_39
  | ⟨40, _⟩ => env_40
  | ⟨n+41, h⟩ => by omega

theorem decode_terminates (i : Fin 41) :
    ∃ d st, decode (loadedWord i).toNat = some d ∧ initial d = some st ∧
      Terminates st (frozenEnv i.val) := by
  have h := all_decode_parameters i
  unfold localsAt at h
  cases hd : decode (loadedWord i).toNat with
  | none => simp [hd] at h
  | some d =>
    cases hs : initial d with
    | none => simp [hd, hs] at h
    | some st => exact ⟨d,st,rfl,hs,run_sound (by simpa [hd,hs] using h)⟩

end BinaryLCM.ASL.Local
