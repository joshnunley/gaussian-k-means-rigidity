import StripComparison

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Coordinate-free first moments for the actual Gaussian cells.
Using every test direction avoids a choice of basis. -/
def Centroidal (A : ι → E) : Prop := ∀ (i : ι) (u : E),
  ∫ x in win A i 0, kernel x * ⟪u,x⟫ = amount (win A i 0) * ⟪u,A i⟫

theorem kernel_inner_int (u : E) :
    Integrable (fun x => kernel x * ⟪u,x⟫) := by
  have hs : Integrable (fun x : E => kernel ((1/2:ℝ) • x)) :=
    kernel_int.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  refine (hs.const_mul (2*‖u‖)).mono' (by unfold kernel; fun_prop) ?_
  refine Eventually.of_forall fun x => ?_
  have hc : ‖x‖ ≤ 2*Real.exp (3/8*‖x‖^2) := by
    nlinarith only [Real.add_one_le_exp (3/8*‖x‖^2),sq_nonneg (‖x‖-1)]
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ kernel x from (Real.exp_pos _).le)]
  have ht : kernel x * Real.exp (3/8*‖x‖^2) = kernel ((1/2:ℝ) • x) := by
    rw [kernel,kernel,← Real.exp_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    ring
  have hk : 0 ≤ kernel x := (Real.exp_pos _).le
  calc
    _ ≤ kernel x * (‖u‖ * (2*Real.exp (3/8*‖x‖^2))) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm u x).trans
        (mul_le_mul_of_nonneg_left hc (norm_nonneg _))) hk
    _ = _ := by rw [← ht]; ring

theorem kernel_inner_zero (u : E) : (∫ x, kernel x * ⟪u,x⟫) = 0 := by
  have he := integral_neg_eq_self (μ:=volume) (fun x : E => kernel x * ⟪u,x⟫)
  simp only [kernel,norm_neg,inner_neg_right,mul_neg,integral_neg] at he
  unfold kernel
  linarith only [he]

theorem gap_int (a b : E) : Integrable (fun x => kernel x * margin a b x) := by
  simp only [margin,mul_sub]
  exact (kernel_inner_int _).sub (kernel_int.mul_const _)

theorem restricted_int {S : Set E} (hs : MeasurableSet S) {f : E → ℝ}
    (hi : Integrable (fun x => kernel x * f x)) :
    Integrable (fun x => kernel x * S.indicator f x) := by
  apply (hi.indicator hs).congr
  filter_upwards with x
  by_cases h : x ∈ S <;> simp [h]

theorem restricted_value {S : Set E} (hs : MeasurableSet S) (f : E → ℝ) :
    expectG (S.indicator f) = (∫ x in S, kernel x*f x) / normalizer E := by
  rw [expectG,← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ S <;> simp [h]

variable {A : ι → E} {i j : ι}

theorem winning_moment (hc : Centroidal A) (i j : ι) :
    expectG ((win A i 0).indicator (margin (A i) (A j))) =
      (‖A i-A j‖^2/2) * cellMass A i := by
  rw [restricted_value (win_closed A i 0).measurableSet]
  simp only [margin,mul_sub]
  rw [integral_sub (kernel_inner_int _).integrableOn (kernel_int.mul_const _).integrableOn,
    integral_mul_const,hc i (A i-A j)]
  have hh := self_margin (A i) (A j)
  unfold margin at hh
  rw [← hh,cellMass,probG]
  unfold amount
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projected_winner (hij : i ≠ j) (hab : A i ≠ A j) (s : ℝ) :
    (win A i 0).indicator (margin (A i) (A j)) ∘ projectTie (A i) (A j) 0 s =
      (fun x => (Ici (0:ℝ)).indicator id s * mark (cylinder A i j 0 s) x) := by
  funext x
  have hm : projectTie (A i) (A j) 0 s x ∈ win A i 0 ↔
      0 ≤ s ∧ x ∈ cylinder A i j 0 s := by
    simpa only [neg_zero,test_zero A hij] using test_projected hab 0 s x
  rw [Function.comp_apply]
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs)]
    by_cases hx : x ∈ cylinder A i j 0 s
    · rw [indicator_of_mem (hm.mpr ⟨hs,hx⟩),projected_margin hab,sub_zero,mark,
        indicator_of_mem hx,id_eq,mul_one]
    rw [indicator_of_notMem (fun h => hx (hm.mp h).2),mark,indicator_of_notMem hx,mul_zero]
  rw [indicator_of_notMem (fun h => hs (hm.mp h).1),
    indicator_of_notMem (show s ∉ Ici (0:ℝ) from hs),zero_mul]

theorem expectG_const_mul (t : ℝ) (f : E → ℝ) :
    expectG (fun x => t * f x) = t * expectG f := by
  unfold expectG
  simp_rw [mul_left_comm (kernel _) t, integral_const_mul, mul_div_assoc]

theorem gap_moment (hinj : Function.Injective A) (hij : i ≠ j) (hc : Centroidal A) :
    (∫ s in Ioi (0:ℝ), s*tie A i j 0 s) = ‖A i-A j‖^2/2 * cellMass A i := by
  rw [← winning_moment hc,disintegrate (hinj.ne hij) 0
    (restricted_int (win_closed A i 0).measurableSet (gap_int _ _)),
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with s
  rw [projected_winner hij (hinj.ne hij),expectG_const_mul,mark,
    probG_indicator (cylinder_closed A i j 0 s).measurableSet]
  by_cases hs : s ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hs,indicator_of_mem hs,id_eq,tie,content,probG]
    ring
  rw [indicator_of_notMem hs,indicator_of_notMem hs,zero_mul,mul_zero]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.gap_moment
