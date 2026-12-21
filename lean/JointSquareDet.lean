import JointSquareNormal
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}

def disc (B : Matrix ι ι ℝ) (y : ι → ℝ) (a : ℝ) := 1-a*(y ⬝ᵥ B⁻¹ *ᵥ y)

omit [DecidableEq ι] in
theorem pos_outer (y : ι → ℝ) : (vecMulVec y y).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [vecMulVec,mul_comm]
  intro x
  have hx : star x = x := by ext i;simp
  have he : vecMulVec y y *ᵥ x = (y ⬝ᵥ x) • y := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [hx,he,dotProduct_smul,dotProduct_comm x,smul_eq_mul]
  exact mul_self_nonneg _

omit [DecidableEq ι] in
theorem pos_step (hA : A.PosDef) (ha : 0 ≤ a) (y : ι → ℝ) :
    (A + a • vecMulVec y y).PosDef :=
  hA.add_posSemidef ((pos_outer _).smul ha)

theorem det_identity (hB : B.PosDef) (hb : B = A+a • vecMulVec y y) :
    A.det = B.det*disc B y a := by
  have he : A = B+replicateCol Unit ((-a) • y)*replicateRow Unit y := by
    rw [hb]
    ext i j
    simp [Matrix.mul_apply,vecMulVec]
    ring
  rw [he,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
    Matrix.mul_assoc]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_apply,
    replicateCol_apply,replicateRow_apply,Pi.smul_apply,smul_eq_mul,disc,mulVec,dotProduct]
  simp only [mul_sum,←sum_neg_distrib,sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem disc_pos (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y) :
    0 < disc B y a :=
  pos_of_mul_pos_right ((det_identity hB hb) ▸ hA.det_pos : 0 < B.det*disc B y a) hB.det_pos.le

theorem log_disc (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y) :
    log (disc B y a) = log A.det-log B.det := by
  rw [det_identity hB hb,log_mul hB.det_pos.ne' (disc_pos hA hB hb).ne',add_sub_cancel_left]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.log_disc
