import GaussianCells00
import GaussianAssembly
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open RHOnePrime.GaussianKernel
namespace RHOnePrime.GaussianKernel

/-- The first actual accepted packet rejects a different source coefficient. -/
theorem reject_changed_source : ¬ CellValid true (2::normSource.tail) norm000 := by decide +kernel

theorem reject_changed_shift : ¬ CellValid true normSource
    {norm000 with shifted := 2::norm000.shifted.tail} := by decide +kernel

theorem reject_changed_product : ¬ CellValid true normSource
    {norm000 with product := []} := by decide +kernel

theorem reject_understated_budget : ¬ CellValid true normSource
    {norm000 with M := 0} := by decide +kernel

theorem reject_zero_exponential : ¬ CellValid true normSource
    {norm000 with E := 0} := by decide +kernel

theorem reject_zero_integral_upper : ¬ CellValid true normSource
    {norm000 with upper := 0} := by decide +kernel

theorem reject_missing_partition : cellsConsecutive 0 8 [] = false := by decide +kernel

#print axioms reject_changed_source
#print axioms reject_changed_shift
#print axioms reject_changed_product
#print axioms reject_understated_budget
#print axioms reject_zero_exponential
#print axioms reject_zero_integral_upper
#print axioms reject_missing_partition
end RHOnePrime.GaussianKernel
