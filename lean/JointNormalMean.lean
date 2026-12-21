import JointSample
open Set
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}

theorem half_abs : (∫ x : ℝ in Ioi 0, |x| * exp (-(1/2:ℝ)*x^2)) = 1 := by
  have ht := integral_mul_cexp_neg_mul_sq (b := ((1/2:ℝ):ℂ)) (by norm_num)
  have he : (∫ x : ℝ in Ioi 0, x * exp (-(1/2:ℝ)*x^2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,ht]
    norm_num
  refine Eq.trans ?_ he
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]

theorem full_abs : (∫ x : ℝ, |x| * exp (-(1/2:ℝ)*x^2)) = 2 := by
  let g := fun x : ℝ => |x| * exp (-(1/2:ℝ)*x^2)
  have hi : Integrable g := by
    unfold g
    simpa only [abs_mul,abs_of_pos (exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).abs
  have he : ∫ x : ℝ in Iic 0, g x = ∫ x : ℝ in Ioi 0, g x := by
    simpa [g] using (integral_comp_neg_Ioi 0 g).symm
  change ∫ x, g x = _
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,he]
  unfold g
  rw [half_abs];norm_num

theorem normal_abs : (∫ x : ℝ, |x| ∂gaussianReal 0 1) = center := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (√(2*π))⁻¹ * (|x| * exp (-(1/2:ℝ)*x^2)) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,sub_zero,
      show -x^2/2 = -(1/2:ℝ)*x^2 by ring]
    ring
  simp_rw [h]
  rw [integral_const_mul,full_abs,center,sqrt_div (by norm_num),sqrt_mul (by norm_num)]
  field_simp
  norm_num

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {v : E}

theorem abs_mean (hv : ‖v‖ = 1) :
    (∫ z, |⟪v,z⟫| ∂stdGaussian E) = center := by
  have h := normal_abs
  rwa [←normal_projection hv,integral_map (by fun_prop) (by fun_prop)] at h

end Lloyd.Joint
#print axioms Lloyd.Joint.normal_abs
