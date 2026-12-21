import JointTower
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}

theorem normal_mgf (c : ℝ≥0) : HasSubgaussianMGF id c (gaussianReal 0 c) := by
  refine ⟨fun t => integrable_exp_mul_gaussianReal t,fun t => ?_⟩
  simp only [mgf_id_gaussianReal,zero_mul,zero_add,le_refl]

theorem even_exp {a b : ℝ} (h : |a| ≤ |b|) (t : ℝ) :
    exp (t*a) + exp (-t*a) ≤ exp (t*b) + exp (-t*b) := by
  have h₁ := Real.cosh_le_cosh.mpr (show |t*a| ≤ |t*b| by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  rw [cosh_eq,cosh_eq,←neg_mul,←neg_mul] at h₁
  linarith only [h₁]

theorem symmetric_domination (hf : Measurable f) (he : ∀ t, mgf f μ t = mgf f μ (-t))
    (hh : ∀ z, |f z| ≤ |g z|) (hg : HasSubgaussianMGF g c μ) :
    HasSubgaussianMGF f c μ := by
  have hi (t : ℝ) : Integrable (fun z => exp (t*f z)) μ := by
    apply ((hg.integrable_exp_mul t).add (hg.integrable_exp_mul (-t))).mono'
      (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (le_add_of_nonneg_right (exp_pos _).le).trans (even_exp (hh z) t)
  refine ⟨hi,fun t => ?_⟩
  have hx : mgf f μ t + mgf f μ (-t) ≤ mgf g μ t + mgf g μ (-t) := by
    unfold mgf
    rw [←integral_add (hi t) (hi (-t)),
      ←integral_add (hg.integrable_exp_mul t) (hg.integrable_exp_mul (-t))]
    apply integral_mono ((hi t).add (hi (-t))) ((hg.integrable_exp_mul t).add
      (hg.integrable_exp_mul (-t)))
    exact fun z => even_exp (hh z) t
  have hu := hg.mgf_le (-t)
  rw [neg_sq] at hu
  linarith only [hx,he t,hg.mgf_le t,hu]

end Lloyd.Joint
#print axioms Lloyd.Joint.symmetric_domination
