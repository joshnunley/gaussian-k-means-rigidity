import JointHeatRate
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat

variable {f g : ℝ → ℝ}

theorem pdf_int (hf : Integrable f γ) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [γ,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa using hf

theorem pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 x * x)) x := by
  change HasDerivAt (fun r => gaussianPDFReal 0 1 r) _ _
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  convert! ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul (√(2*π))⁻¹ using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem normal_ibp (hd : ∀ r : ℝ, HasDerivAt f (g r) r)
    (hf : Integrable f γ) (hg : Integrable g γ) (hi : Integrable (fun x => x*f x) γ) :
    (∫ r, r*f r ∂γ) = ∫ r, g r ∂γ := by
  have hj : Integrable ((fun x => -(gaussianPDFReal 0 1 x*x))*f) := by
    simpa only [Pi.mul_def,Pi.neg_def,neg_mul,mul_assoc] using (pdf_int hi).neg
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun x => -(gaussianPDFReal 0 1 x*x))
    (v := f) (v' := g) (fun x _ => pdf_deriv x) (fun x _ => hd x)
    (pdf_int hg) hj (pdf_int hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa only [neg_mul,mul_assoc,integral_neg,neg_neg,smul_eq_mul] using he.symm

theorem integrable_exp_abs (B : ℝ) : Integrable (fun z : ℝ => exp (B*|z|)) γ := by
  refine (((normal_mgf 1).integrable_exp_mul B).add
    ((normal_mgf 1).integrable_exp_mul (-B))).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact (le_add_of_nonneg_right (exp_pos _).le).trans
    (even_exp (by simp) B)

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.normal_ibp
