import ShiftedZones
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def projectSites (A : ι → E) (u : E) (i : ι) := ⟪u,A i⟫

theorem translate_zone (A : ι → E) (i : ι) (t : ℝ) (u x : E) :
    x + -(t • u) ∈ zone A i (fun k => t*⟪u,A i⟫-t*⟪u,A k⟫) ↔ x ∈ win A i 0 := by
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [margin,margin,inner_add_right,inner_neg_right,real_inner_smul_right,
    inner_sub_left (A i) (A k) u,real_inner_comm u (A i),real_inner_comm u (A k)]
  ring_nf

theorem kernel_translate (x u : E) (t : ℝ) :
    kernel x * (1-t^2*‖u‖^2/2) + t*(kernel x*⟪u,x⟫) ≤ kernel (x + -(t • u)) := by
  have h : kernel (x + -(t • u)) =
      kernel x * Real.exp (t*⟪u,x⟫-t^2*‖u‖^2/2) := by
    rw [kernel,kernel,← Real.exp_add,← sub_eq_add_neg,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm u x,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    congr 1
    ring
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*⟪u,x⟫-t^2*‖u‖^2/2))
    (kernel_pos x).le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem translate_amount (A : ι → E) (i : ι) (t : ℝ) (u : E) :
    amount (zone A i (fun k => t*⟪u,A i⟫-t*⟪u,A k⟫)) =
      ∫ x in win A i 0, kernel (x + -(t • u)) := by
  rw [amount,← integral_indicator (zone_closed ..).measurableSet,
    ← integral_add_right_eq_self _ (-(t • u)),← integral_indicator (win_closed ..).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ win A i 0
  · rw [indicator_of_mem ((translate_zone A i t u x).mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (mt (translate_zone A i t u x).mp h),indicator_of_notMem h]

def cellLinear (A : ι → E) (i : ι) (u : E) :=
  (∫ x in win A i 0, kernel x * ⟪u,x⟫) / normalizer E

theorem translate_bound (A : ι → E) (i : ι) (u : E) (t : ℝ) :
    cellMass A i * (1-t^2*‖u‖^2/2) + t*cellLinear A i u ≤
      probG (zone A i (fun k => t*⟪u,A i⟫-t*⟪u,A k⟫)) := by
  unfold cellMass cellLinear probG
  rw [translate_amount,div_mul_eq_mul_div,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (normalizer_pos E).le
  rw [amount,← integral_mul_const,← integral_const_mul,
    ← integral_add (kernel_int.mul_const _).integrableOn ((kernel_inner_int u).const_mul _).integrableOn]
  exact integral_mono ((kernel_int.mul_const _).add ((kernel_inner_int u).const_mul _)).integrableOn
    (kernel_int.comp_add_right _).integrableOn fun x => kernel_translate x u t

end Lloyd.Geometry
#print axioms Lloyd.Geometry.translate_bound
