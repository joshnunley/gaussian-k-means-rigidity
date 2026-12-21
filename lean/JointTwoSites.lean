import JointSample
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {n d : ℕ} {x y : Space d}


def twoGain (v z : Space d) :=
  ‖z‖^2 - min (dist z (center • v)^2) (dist z (-(center • v))^2)

theorem two_gain (hx : ‖x‖ = 1) (z : Space d) :
    twoGain x z = 2*center*|⟪x,z⟫| - center^2 := by
  have hc : 0 ≤ center := sqrt_nonneg _
  unfold twoGain
  simp only [dist_eq_norm,norm_sub_sq_real,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hc,hx,mul_one,inner_neg_right,real_inner_smul_right,real_inner_comm x z]
  rcases le_total 0 ⟪x,z⟫ with h|h
  · rw [abs_of_nonneg h,min_eq_left (by linarith only [mul_nonneg hc h])]
    ring
  rw [abs_of_nonpos h,min_eq_right (by linarith only [mul_nonpos_of_nonneg_of_nonpos hc h])]
  ring

/-- Exact empirical reduction relative to the origin for the two sites
at population radius, in the normalization of the sample theorem. -/
theorem empirical_gain (hn : 0 < n) (hd : 0 < d) (hx : ‖x‖ = 1) (X : Sample n d) :
    (∑ i, twoGain x (X i))/n =
      center^2 + 2*center*√((d:ℝ)/n)*score X x := by
  simp_rw [two_gain hx,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,score_formula hn]
  have hp : 0 < √((d:ℝ)/n) := by positivity
  unfold center
  field_simp
  ring

end Lloyd.Joint
#print axioms Lloyd.Joint.empirical_gain
