import JointKernelLinear
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
namespace Absolute
abbrev γ := gaussianReal 0 1

def rem (q b x : ℝ) := x * (q*x+b)-q

theorem raw_int (q b : ℝ) : Integrable (fun x => x * (q*x+b)) γ := by
  have hi : MemLp (fun x : ℝ => x) 2 γ := by
    change MemLp id 2 (gaussianReal 0 1)
    simpa only [ENNReal.coe_ofNat] using (normal_mgf 1).memLp 2
  exact hi.integrable_mul ((hi.const_mul q).add (memLp_const b))

theorem rem_int (q b : ℝ) : Integrable (rem q b) γ :=
  (raw_int q b).sub (integrable_const q)

theorem rem_zero (q b : ℝ) : (∫ x, rem q b x ∂γ) = 0 := by
  have he := projection_gram (1:ℝ) (1:ℝ)
  have hr (x y : ℝ) : ⟪x,y⟫ = y*x := rfl
  simp only [std_line,hr,mul_one] at he
  have hi : Integrable (fun x : ℝ => x*x) γ := by
    simpa using raw_int 1 0
  have hj : Integrable (fun x : ℝ => x) γ := (normal_mgf 1).integrable
  have ht : (∫ x, x ∂γ) = 0 := integral_id_gaussianReal
  have eq (x : ℝ) : rem q b x = (q * (x*x) + b*x) - q := by unfold rem;ring
  simp_rw [eq]
  change (∫ x, x*x ∂γ) = 1 at he
  have hm : Integrable (fun x => q * (x*x) + b*x) γ := (hi.const_mul q).add (hj.const_mul b)
  rw [integral_sub hm (integrable_const q),
    integral_add (hi.const_mul q) (hj.const_mul b),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,ht,he]
  ring

theorem density_deriv (q b x : ℝ) :
    HasDerivAt (fun t => -(q*t+b)*gaussianPDFReal 0 1 t)
      (gaussianPDFReal 0 1 x * rem q b x) x := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have h := hasDerivAt_id' x
  convert! (((h.const_mul q).add_const b).neg).mul
    ((((h.pow 2).neg.div_const 2).exp).const_mul (√(2*π))⁻¹) using 1
  simp only [Pi.neg_apply,Pi.pow_apply,rem]
  ring

theorem interval_pdf (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x ∂γ) = ∫ x in a..b, gaussianPDFReal 0 1 x * f x := by
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ x in s, f x ∂γ) = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
    rw [←integral_indicator hs,←integral_indicator hs,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul,Set.indicator_mul_right]
  rw [intervalIntegral,intervalIntegral,he _ measurableSet_Ioc,he _ measurableSet_Ioc]

theorem rem_interval (q b t : ℝ) (ht : q*t + b = 0) :
    (∫ x in (0:ℝ)..t, rem q b x ∂γ) = b*gaussianPDFReal 0 1 0 := by
  have hi : Continuous (fun x => gaussianPDFReal 0 1 x * rem q b x) := by
    unfold gaussianPDFReal rem;fun_prop
  rw [interval_pdf,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => density_deriv q b x) (hi.intervalIntegrable _ _),ht]
  ring

end Absolute
end Lloyd.Joint
#print axioms Lloyd.Joint.Absolute.rem_interval
