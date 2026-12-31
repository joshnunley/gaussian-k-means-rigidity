import AccessRegion
import JointForecast
/-! Linear functionals of independent Gaussian increments with prescribed covariances. -/
open MeasureTheory ProbabilityTheory Real Matrix
noncomputable section
namespace Lloyd.Joint
open Access (inputs gauss Input char_gauss)

theorem quad_expand {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (h : Aᵀ = A) (a b : Fin r → ℝ)
    (s t : ℝ) : (s•a+t•b) ⬝ᵥ A *ᵥ (s•a+t•b) =
      s^2*(a ⬝ᵥ A *ᵥ a)+t^2*(b ⬝ᵥ A *ᵥ b)+2*s*t*(a ⬝ᵥ A *ᵥ b) := by
  have e : b ⬝ᵥ A *ᵥ a = a ⬝ᵥ A *ᵥ b := by
    rw [dotProduct_mulVec,←mulVec_transpose,h,dotProduct_comm]
  simp only [mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,e]
  ring

variable {r J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}

/-- Two linear functionals of the increments are jointly Gaussian. -/
theorem input_signal (hS : ∀ j < J, (S (j+1) - S j).PosSemidef) (a b : Fin J → Fin r → ℝ) :
    Signal (inputs J S) (fun p => ∑ j, p.2 j ⬝ᵥ a j) (fun p => ∑ j, p.2 j ⬝ᵥ b j)
      (∑ j : Fin J, a j ⬝ᵥ (S (j+1) - S j) *ᵥ a j) (∑ j : Fin J, b j ⬝ᵥ (S (j+1) - S j) *ᵥ b j)
      (∑ j : Fin J, a j ⬝ᵥ (S (j+1) - S j) *ᵥ b j) := by
  have hm (a : Fin J → Fin r → ℝ) : Measurable (fun p : Input r J => ∑ j, p.2 j ⬝ᵥ a j) := by
    unfold dotProduct;fun_prop
  refine ⟨hm a,hm b,fun L => ?_⟩
  rw [charFunDual_apply,integral_map ((hm a).prodMk (hm b)).aemeasurable (by fun_prop)]
  set s := L (1,0) with hs
  set t := L (0,1) with ht
  have hL (x y : ℝ) : L (x,y) = x*s+y*t := by
    have : ((x,y):ℝ×ℝ) = x•((1:ℝ),(0:ℝ))+y•((0:ℝ),(1:ℝ)) := by simp
    rw [this,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have he (p : Input r J) : Complex.exp ((L (∑ j, p.2 j ⬝ᵥ a j,∑ j, p.2 j ⬝ᵥ b j) : ℂ)*Complex.I) =
      ∏ j, Complex.exp ((p.2 j ⬝ᵥ (s•a j+t•b j) : ℝ)*Complex.I) := by
    rw [hL,←Complex.exp_sum,←Finset.sum_mul,←Complex.ofReal_sum]
    congr 3
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [he]
  rw [inputs,integral_fun_snd (f := fun q : Fin J → Fin r → ℝ =>
    ∏ j, Complex.exp ((q j ⬝ᵥ (s•a j+t•b j) : ℝ)*Complex.I)),probReal_univ,one_smul,
    integral_fintype_prod_eq_prod (f := fun (j : Fin J) (x : Fin r → ℝ) =>
      Complex.exp ((x ⬝ᵥ (s•a j+t•b j) : ℝ)*Complex.I)),
    Finset.prod_congr rfl fun (j : Fin J) _ => char_gauss (hS j j.2) (s•a j+t•b j),
    ←Complex.exp_sum,cf]
  congr 1
  rw [←Finset.sum_div,Finset.sum_neg_distrib,←Complex.ofReal_sum]
  congr 3
  rw [varianceForm,←hs,←ht,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quad_expand (by simpa using (hS j j.2).isHermitian.eq)]

end Lloyd.Joint
#print axioms Lloyd.Joint.input_signal
