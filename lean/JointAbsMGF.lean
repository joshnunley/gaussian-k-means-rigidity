import JointNormalMean
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}

theorem diff_mgf_product [IsProbabilityMeasure μ] (f : Ω → ℝ) (t : ℝ) :
    mgf (fun z => f z.1-f z.2) (μ.prod μ) t = mgf f μ t * mgf f μ (-t) := by
  unfold mgf
  rw [←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [←exp_add,mul_sub,neg_mul,sub_eq_add_neg]

theorem independent_diff [IsProbabilityMeasure μ] (hf : HasSubgaussianMGF f c μ) :
    HasSubgaussianMGF (fun z => f z.1-f z.2) (c+c) (μ.prod μ) := by
  constructor
  · intro t
    have hi := (hf.integrable_exp_mul t).mul_prod (hf.integrable_exp_mul (-t))
    simp_rw [mul_sub,sub_eq_add_neg,←neg_mul,exp_add]
    exact hi
  intro t
  rw [diff_mgf_product,NNReal.coe_add,add_mul,add_div,exp_add]
  have hm := hf.mgf_le (-t)
  rw [neg_sq] at hm
  exact mul_le_mul (hf.mgf_le t) hm (integral_nonneg (fun _ => (exp_pos _).le)) (exp_pos _).le

theorem abs_diff_mgf [IsProbabilityMeasure μ] (hm : Measurable f)
    (hf : HasSubgaussianMGF f c μ) :
    HasSubgaussianMGF (fun z => |f z.1| - |f z.2|) (c+c) (μ.prod μ) := by
  apply symmetric_domination (by fun_prop) _ (fun _ => abs_abs_sub_abs_le_abs_sub _ _)
    (independent_diff hf)
  intro t
  rw [diff_mgf_product (f := fun z => |f z|),diff_mgf_product (f := fun z => |f z|),
    neg_neg,mul_comm]

theorem abs_exp_int (hm : Measurable f) (hf : HasSubgaussianMGF f c μ) (t : ℝ) :
    Integrable (fun z => exp (t*|f z|)) μ := by
  apply ((hf.integrable_exp_mul t).add (hf.integrable_exp_mul (-t))).mono' (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact (le_add_of_nonneg_right (exp_pos _).le).trans (even_exp (abs_abs _).le t)

theorem centered_abs [IsProbabilityMeasure μ] (hm : Measurable f) (hf : HasSubgaussianMGF f c μ) :
    HasSubgaussianMGF (fun z => |f z| - (∫ w, |f w| ∂μ)) (c+c) μ := by
  let a := ∫ w, |f w| ∂μ
  let g := fun z => |f z|-a
  have hi (t : ℝ) : Integrable (fun z => exp (t*g z)) μ := by
    simp_rw [g,mul_sub,sub_eq_add_neg,exp_add]
    exact (abs_exp_int hm hf _).mul_const _
  have hz : ∫ z, g z ∂μ = 0 := by
    unfold g a
    rw [integral_sub hf.integrable.abs (integrable_const _),integral_const]
    simp
  refine ⟨hi,fun t => ?_⟩
  have ht := (abs_diff_mgf hm hf).mgf_le t
  have hg : (fun z : Ω × Ω => |f z.1| - |f z.2|) = (fun z => g z.1 - g z.2) := by
    ext z;unfold g;ring
  rw [hg,diff_mgf_product] at ht
  have h₁ := (hf.integrable.abs.sub (integrable_const a)).const_mul (-t)
  have hu : 1 ≤ mgf g μ (-t) := by
    have h₂ := integral_mono (h₁.add (integrable_const 1)) (hi (-t)) (fun _ => add_one_le_exp _)
    simp only [Pi.add_apply] at h₂
    rw [integral_add h₁ (integrable_const 1)] at h₂
    change (∫ z, -t*g z ∂μ) + (∫ _ : Ω, (1:ℝ) ∂μ) ≤ mgf g μ (-t) at h₂
    simpa only [integral_const_mul,hz,mul_zero,integral_const,probReal_univ,one_smul,zero_add] using h₂
  exact (le_mul_of_one_le_right (integral_nonneg (fun _ => (exp_pos _).le)) hu).trans ht

end Lloyd.Joint
#print axioms Lloyd.Joint.centered_abs
