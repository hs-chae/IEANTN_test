import SourceVectorBudgetsV1.Block00
import SourceVectorBudgetsV1.Block01
import SourceVectorBudgetsV1.Block02
import SourceVectorBudgetsV1.Block03
import SourceVectorBudgetsV1.Block04
import SourceVectorBudgetsV1.Block05
import SourceVectorBudgetsV1.Block06
import SourceVectorBudgetsV1.Block07
import SourceVectorBudgetsV1.Block08
import SourceVectorBudgetsV1.Block09
import SourceVectorBudgetsV1.Block10
import SourceVectorBudgetsV1.Block11
import SourceVectorBudgetsV1.Block12
import SourceVectorBudgetsV1.Block13
import SourceVectorBudgetsV1.Block14
import SourceVectorBudgetsV1.Block15
import SourceVectorBudgetsV1.Block16
import SourceVectorBudgetsV1.Block17
import SourceVectorBudgetsV1.Block18
import SourceVectorBudgetsV1.Block19
import SourceVectorBudgetsV1.Block20
import SourceVectorBudgetsV1.Block21
import SourceVectorBudgetsV1.Block22
import SourceVectorBudgetsV1.Block23
import SourceVectorBudgetsV1.Block24
import SourceVectorBudgetsV1.Block25
import SourceVectorBudgetsV1.Block26
import SourceVectorBudgetsV1.Block27
import SourceVectorBudgetsV1.Block28
import SourceVectorBudgetsV1.Block29
import SourceVectorBudgetsV1.Block30
import SourceVectorBudgetsV1.Block31
import SourceVectorBudgetsV1.Block32
import SourceVectorBudgetsV1.Block33
import SourceVectorBudgetsV1.Block34
import SourceVectorBudgetsV1.Block35
import SourceVectorBudgetsV1.Block36
import SourceVectorBudgetsV1.Block37
import SourceVectorBudgetsV1.Block38
import SourceVectorBudgetsV1.Block39
import SourceVectorBudgetsV1.Block40
import SourceVectorBudgetsV1.Block41
import SourceVectorBudgetsV1.Block42
import SourceVectorBudgetsV1.Block43
import SourceVectorBudgetsV1.Block44
import SourceVectorBudgetsV1.Block45
import SourceVectorBudgetsV1.Block46
import SourceVectorBudgetsV1.Block47
import SourceVectorBudgetsV1.Block48
import SourceVectorBudgetsV1.Block49
import SourceVectorBudgetsV1.Block50
import SourceVectorBudgetsV1.Block51
import SourceVectorBudgetsV1.Block52
import SourceVectorBudgetsV1.Block53
import SourceVectorBudgetsV1.Block54
import SourceVectorBudgetsV1.Block55
import SourceVectorBudgetsV1.Block56
import SourceVectorBudgetsV1.Block57
import SourceVectorBudgetsV1.Block58
import SourceVectorBudgetsV1.Block59
import SourceVectorBudgetsV1.Block60
import SourceVectorBudgetsV1.Block61
import SourceVectorBudgetsV1.Block62
import SourceVectorBudgetsV1.Block63
import SourceVectorBudgetsV1.Block64
import SourceVectorBudgetsV1.Block65
import SourceVectorBudgetsV1.Block66
import SourceVectorBudgetsV1.Block67
import SourceVectorBudgetsV1.Block68
import SourceVectorBudgetsV1.Block69
import SourceVectorBudgetsV1.Block70
import SourceVectorBudgetsV1.Block71
import SourceVectorBudgetsV1.Block72
import SourceVectorBudgetsV1.Block73
import SourceVectorBudgetsV1.Block74
import SourceVectorBudgetsV1.Block75
import SourceVectorBudgetsV1.Block76
import SourceVectorBudgetsV1.Block77
import SourceVectorBudgetsV1.Block78
import SourceVectorBudgetsV1.Block79
import SourceVectorBudgetsV1.Block80
import SourceVectorBudgetsV1.Block81
import SourceVectorBudgetsV1.Block82
import SourceVectorBudgetsV1.Block83
import SourceVectorBudgetsV1.Block84
import SourceVectorBudgetsV1.Block85
import SourceVectorBudgetsV1.Block86
import SourceVectorBudgetsV1.Block87
import SourceVectorBudgetsV1.Block88
import SourceVectorBudgetsV1.Block89
import SourceVectorBudgetsV1.Block90
import SourceVectorBudgetsV1.Block91
import SourceVectorBudgetsV1.Block92
import SourceVectorBudgetsV1.Block93
import SourceVectorBudgetsV1.Block94
import SourceVectorBudgetsV1.Block95
namespace SourceVectorBudgetsV1.All
open SynergyVectorC300
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rows (i : Nat) (inside : i < 768) : FamilyAPI.ExactRow i := by
 let b:=i/8
 have bound : b < 96 := by dsimp [b];omega
 have lower : 8*b ≤ i := by dsimp [b];omega
 have upper : i < 8*b+8 := by dsimp [b];omega
 interval_cases b
 · exact Block00.rows i (by omega) (by omega)
 · exact Block01.rows i (by omega) (by omega)
 · exact Block02.rows i (by omega) (by omega)
 · exact Block03.rows i (by omega) (by omega)
 · exact Block04.rows i (by omega) (by omega)
 · exact Block05.rows i (by omega) (by omega)
 · exact Block06.rows i (by omega) (by omega)
 · exact Block07.rows i (by omega) (by omega)
 · exact Block08.rows i (by omega) (by omega)
 · exact Block09.rows i (by omega) (by omega)
 · exact Block10.rows i (by omega) (by omega)
 · exact Block11.rows i (by omega) (by omega)
 · exact Block12.rows i (by omega) (by omega)
 · exact Block13.rows i (by omega) (by omega)
 · exact Block14.rows i (by omega) (by omega)
 · exact Block15.rows i (by omega) (by omega)
 · exact Block16.rows i (by omega) (by omega)
 · exact Block17.rows i (by omega) (by omega)
 · exact Block18.rows i (by omega) (by omega)
 · exact Block19.rows i (by omega) (by omega)
 · exact Block20.rows i (by omega) (by omega)
 · exact Block21.rows i (by omega) (by omega)
 · exact Block22.rows i (by omega) (by omega)
 · exact Block23.rows i (by omega) (by omega)
 · exact Block24.rows i (by omega) (by omega)
 · exact Block25.rows i (by omega) (by omega)
 · exact Block26.rows i (by omega) (by omega)
 · exact Block27.rows i (by omega) (by omega)
 · exact Block28.rows i (by omega) (by omega)
 · exact Block29.rows i (by omega) (by omega)
 · exact Block30.rows i (by omega) (by omega)
 · exact Block31.rows i (by omega) (by omega)
 · exact Block32.rows i (by omega) (by omega)
 · exact Block33.rows i (by omega) (by omega)
 · exact Block34.rows i (by omega) (by omega)
 · exact Block35.rows i (by omega) (by omega)
 · exact Block36.rows i (by omega) (by omega)
 · exact Block37.rows i (by omega) (by omega)
 · exact Block38.rows i (by omega) (by omega)
 · exact Block39.rows i (by omega) (by omega)
 · exact Block40.rows i (by omega) (by omega)
 · exact Block41.rows i (by omega) (by omega)
 · exact Block42.rows i (by omega) (by omega)
 · exact Block43.rows i (by omega) (by omega)
 · exact Block44.rows i (by omega) (by omega)
 · exact Block45.rows i (by omega) (by omega)
 · exact Block46.rows i (by omega) (by omega)
 · exact Block47.rows i (by omega) (by omega)
 · exact Block48.rows i (by omega) (by omega)
 · exact Block49.rows i (by omega) (by omega)
 · exact Block50.rows i (by omega) (by omega)
 · exact Block51.rows i (by omega) (by omega)
 · exact Block52.rows i (by omega) (by omega)
 · exact Block53.rows i (by omega) (by omega)
 · exact Block54.rows i (by omega) (by omega)
 · exact Block55.rows i (by omega) (by omega)
 · exact Block56.rows i (by omega) (by omega)
 · exact Block57.rows i (by omega) (by omega)
 · exact Block58.rows i (by omega) (by omega)
 · exact Block59.rows i (by omega) (by omega)
 · exact Block60.rows i (by omega) (by omega)
 · exact Block61.rows i (by omega) (by omega)
 · exact Block62.rows i (by omega) (by omega)
 · exact Block63.rows i (by omega) (by omega)
 · exact Block64.rows i (by omega) (by omega)
 · exact Block65.rows i (by omega) (by omega)
 · exact Block66.rows i (by omega) (by omega)
 · exact Block67.rows i (by omega) (by omega)
 · exact Block68.rows i (by omega) (by omega)
 · exact Block69.rows i (by omega) (by omega)
 · exact Block70.rows i (by omega) (by omega)
 · exact Block71.rows i (by omega) (by omega)
 · exact Block72.rows i (by omega) (by omega)
 · exact Block73.rows i (by omega) (by omega)
 · exact Block74.rows i (by omega) (by omega)
 · exact Block75.rows i (by omega) (by omega)
 · exact Block76.rows i (by omega) (by omega)
 · exact Block77.rows i (by omega) (by omega)
 · exact Block78.rows i (by omega) (by omega)
 · exact Block79.rows i (by omega) (by omega)
 · exact Block80.rows i (by omega) (by omega)
 · exact Block81.rows i (by omega) (by omega)
 · exact Block82.rows i (by omega) (by omega)
 · exact Block83.rows i (by omega) (by omega)
 · exact Block84.rows i (by omega) (by omega)
 · exact Block85.rows i (by omega) (by omega)
 · exact Block86.rows i (by omega) (by omega)
 · exact Block87.rows i (by omega) (by omega)
 · exact Block88.rows i (by omega) (by omega)
 · exact Block89.rows i (by omega) (by omega)
 · exact Block90.rows i (by omega) (by omega)
 · exact Block91.rows i (by omega) (by omega)
 · exact Block92.rows i (by omega) (by omega)
 · exact Block93.rows i (by omega) (by omega)
 · exact Block94.rows i (by omega) (by omega)
 · exact Block95.rows i (by omega) (by omega)
#print axioms rows
end SourceVectorBudgetsV1.All
