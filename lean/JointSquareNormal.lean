import JointHeatFinish
import Mathlib.LinearAlgebra.Matrix.SchurComplement
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}

theorem density (hq : 0 < q) (b k z : ℝ) :
    gaussianPDFReal 0 1 z * exp (k+z^2/2-q*(z-b)^2/2) =
      exp (k-log q/2) * gaussianPDFReal b (q⁻¹).toNNReal z := by
  have hs : 0 < √q := sqrt_pos_of_pos hq
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,coe_toNNReal (q⁻¹) (by positivity)]
  have he : exp (log q/2) = √q := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hq]
    congr 1;ring
  rw [exp_sub k,he,show 2*π*q⁻¹ = 2*π/q by ring,sqrt_div (by positivity),
    mul_assoc,←exp_add,show -z^2/2 + (k+z^2/2-q*(z-b)^2/2) =
      k + -(z-b)^2/(2*q⁻¹) by field_simp;ring,exp_add]
  field_simp

theorem square_bound {f : ℝ → ℝ} (hq : 0 < q) (hf : Integrable f γ)
    (h : ∀ z, f z ≤ exp (k+z^2/2-q*(z-b)^2/2)) :
    (∫ z, f z ∂γ) ≤ exp (k-log q/2) := by
  have hq' : (q⁻¹).toNNReal ≠ 0 := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono (Heat.pdf_int hf)
    ((integrable_gaussianPDFReal b (q⁻¹).toNNReal).const_mul (exp (k-log q/2)))
    (fun z => (mul_le_mul_of_nonneg_left (h z) (gaussianPDFReal_nonneg _ _ _)).trans_eq
      (density hq b k z))).trans_eq ?_
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one b hq',mul_one]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.square_bound
