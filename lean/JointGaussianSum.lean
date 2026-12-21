import JointShiftIID
open scoped ENNReal
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {F : (κ → ℝ) → ℝ≥0∞} {c : ℝ≥0∞}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

def scaledSum (r : ℝ) (z : Fin n → E) := ∑ i, r • z i

theorem sum_gaussian {r : ℝ} (hr : (n:ℝ)*r^2 = 1) :
    (copies (stdGaussian E) n).map (scaledSum r) = stdGaussian E := by
  apply Measure.ext_of_charFunDual
  funext L
  have he (x : Fin n → E) :
      Complex.exp ((L (scaledSum r x):ℂ)*Complex.I) =
        ∏ i, Complex.exp (((r • L) (x i):ℂ)*Complex.I) := by
    simp only [scaledSum,map_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,
      map_smul,smul_apply]
  rw [charFunDual_apply,integral_map (by apply Measurable.aemeasurable;unfold scaledSum;fun_prop) (by fun_prop)]
  simp_rw [he]
  have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := stdGaussian E)
    (fun x => Complex.exp (((r • L) x:ℂ)*Complex.I))
  rw [Fintype.card_fin,←charFunDual_apply] at h
  refine h.trans ?_
  rw [charFunDual_stdGaussian,charFunDual_stdGaussian,←Complex.exp_nat_mul,norm_smul,
    Real.norm_eq_abs,Complex.ofReal_mul,mul_pow,←Complex.ofReal_pow,sq_abs,Complex.ofReal_pow]
  have hc : (n:ℂ)*(r:ℂ)^2 = 1 := by exact_mod_cast hr
  congr 1
  linear_combination -(‖L‖:ℂ)^2/2 * hc

theorem avg_gaussian (hn : 0 < n) :
    MeasurePreserving (scaledSum (√(n:ℝ))⁻¹) (copies (stdGaussian E) n) (stdGaussian E) := by
  refine ⟨by unfold scaledSum;fun_prop,sum_gaussian ?_⟩
  rw [inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.avg_gaussian
