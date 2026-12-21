import JointTrialBound
import JointTypical
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {P : ι → ι → ℝ}
    {n d : ℕ → ℕ} {U η τ β p r δ : ℝ}

/-- At every tolerance the probabilities fail to tend to zero.
A witnessing positive lower probability can depend on the tolerance. -/
def Persistent (n d : ℕ → ℕ) (P : ι → ι → ℝ) (z : ι → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ¬Tendsto
    (fun k => (dataLaw (n k) (d k)).real {X | achieves P z η X}) atTop (𝓝 0)

theorem ratio_vanish (a : Regime n d) :
    Tendsto (fun k => ratioND (n k) (d k)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp a.ratio).sqrt
  simpa only [Function.comp_def,inv_div,sqrt_zero,ratioND] using h

theorem replacement_small (a : Regime n d) (hδ : 0 < δ) (β : ℝ) (w : ι → ℝ) :
    ∀ᶠ k in atTop, β*ratioND (n k) (d k) ≤ 1 ∧
      replacementLoss w β*ratioND (n k) (d k) ≤ δ := by
  have hb := (ratio_vanish a).const_mul β
  have he := (ratio_vanish a).const_mul (replacementLoss w β)
  rw [mul_zero] at hb he
  exact (hb.eventually (ge_mem_nhds zero_lt_one)).and (he.eventually (ge_mem_nhds hδ))

theorem exp_dim (a : Regime n d) (hδ : 0 < δ) :
    Tendsto (fun k => exp (-(d k:ℝ)*δ)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp a.dim
  simpa only [Function.comp_def,neg_mul] using
    tendsto_exp_neg_atTop_nhds_zero.comp (h.atTop_mul_const hδ)

omit [Fintype ι] in
theorem persistent_contra (a : Regime n d) (ha : Persistent n d P z)
    (hη : 0 < η) (hδ : 0 < δ)
    (h : ∀ᶠ k in atTop, (dataLaw (n k) (d k)).real {X | achieves P z η X} ≤
      6*exp (-(d k:ℝ)) + exp (-(d k:ℝ)*δ)) : False := by
  have he := ((exp_dim a zero_lt_one).const_mul 6).add (exp_dim a hδ)
  simp only [mul_one,mul_zero,zero_add] at he
  exact ha η hη (squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) h he)

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.ratio_vanish
