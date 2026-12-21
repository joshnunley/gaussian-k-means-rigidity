import JointSquareInverse
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}

def energy (A : Matrix ι ι ℝ) (x : ι → ℝ) := (x ⬝ᵥ A⁻¹ *ᵥ x)/2

theorem expand (hB : B.PosDef) (x y : ι → ℝ) (z : ℝ) :
    energy B (x+z • y) = energy B x + z*(y ⬝ᵥ B⁻¹ *ᵥ x) + z^2*energy B y := by
  unfold energy
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,symmetric hB.inv x y]
  ring

theorem complete_scalar {x y u : ℝ} (hq : 0 < q) (he : q = 1-a*(2*y)) :
    a*(k+(x+z*u+z^2*y)) =
      a*(k+(x+a*u^2/(2*q)))+z^2/2-q*(z-a*u/q)^2/2 := by
  field_simp
  rw [he]
  ring

theorem complete (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y)
    (x : ι → ℝ) (k z : ℝ) :
    a*(k+energy B (x+z • y)) =
      a*(k+energy A x)+z^2/2-disc B y a*(z-a*(y ⬝ᵥ B⁻¹ *ᵥ x)/disc B y a)^2/2 := by
  have he : energy A x = energy B x + a*(y ⬝ᵥ B⁻¹ *ᵥ x)^2/(2*disc B y a) := by
    unfold energy
    rw [inverse_term hA hB hb]
    ring
  rw [expand hB,he]
  exact complete_scalar (disc_pos hA hB hb) (by unfold disc energy;ring)

theorem integrate (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y)
    {f : ℝ → ℝ} (hf : Integrable f γ)
    (h : ∀ z, f z ≤ exp (a*(k+energy B (x+z • y)))) :
    (∫ z, f z ∂γ) ≤ exp (a*(k+energy A x)+(log B.det-log A.det)/2) := by
  have ht := square_bound (b := a*(y ⬝ᵥ B⁻¹ *ᵥ x)/disc B y a)
    (k := a*(k+energy A x)) (disc_pos hA hB hb) hf
    (fun z => (h z).trans_eq (congrArg exp (complete hA hB hb x k z)))
  rw [log_disc hA hB hb] at ht
  exact ht.trans_eq (congrArg exp (by ring))

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.integrate
