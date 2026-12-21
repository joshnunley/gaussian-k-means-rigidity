import JointRowReplace
import JointScoreMGF
open scoped NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

def momentBound (s : ℝ) := 2 * exp (144*s^2)

theorem moment_pos (s : ℝ) : 0 < momentBound s := by unfold momentBound;positivity

omit [IsProbabilityMeasure μ] in
theorem abs_moment {f : Ω → ℝ} {s : ℝ} (hf : Measurable f)
    (h : HasSubgaussianMGF f (2*s^2).toNNReal μ) :
    Integrable (fun z => exp (12*|f z|)) μ ∧
    (∫ z, exp (12*|f z|) ∂μ) ≤ momentBound s := by
  have hi := (h.integrable_exp_mul 12).add (h.integrable_exp_mul (-12))
  have he (z : Ω) : exp (12*|f z|) ≤ exp (12*f z)+exp (-12*f z) := by
    rcases le_total 0 (f z) with h₀|h₀
    · rw [abs_of_nonneg h₀]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h₀,mul_neg,←neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have ha : Integrable (fun z => exp (12*|f z|)) μ := by
    apply hi.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact he z
  refine ⟨ha,(integral_mono ha hi he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (h.integrable_exp_mul _) (h.integrable_exp_mul _)]
  refine (add_le_add (h.mgf_le 12) (h.mgf_le (-12))).trans ?_
  rw [neg_sq,coe_toNNReal _ (by positivity),←two_mul,show (2*s^2*12^2/2) = 144*s^2 by ring]
  exact le_rfl

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

def normalize (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) : Weights ι where
  mass i := w i / ∑ j, w j
  nonneg i := div_nonneg (hw i) hs.le
  total := by rw [←sum_div,div_self hs.ne']

theorem normalized_linear (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (t : ℝ)
    (f : ι → ℝ) :
    (normalize hw hs).avg (fun i => t*(∑ j, w j)*f i) = t*(∑ i, w i * f i) := by
  conv_rhs => rw [mul_sum]
  rw [Weights.avg]
  refine sum_congr rfl fun i _ => ?_
  simp only [normalize]
  field_simp

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.abs_moment
