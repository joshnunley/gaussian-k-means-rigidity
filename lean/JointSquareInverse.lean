import JointSquareDet
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem symmetric (hA : A.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  have h : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [dotProduct_mulVec,←mulVec_transpose,h,dotProduct_comm]

omit [DecidableEq ι] in
theorem vec_apply (x y : ι → ℝ) : vecMulVec y y *ᵥ x = (y ⬝ᵥ x) • y := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem resolvent (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y)
    (x v : ι → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ v = x ⬝ᵥ B⁻¹ *ᵥ v + a*(x ⬝ᵥ A⁻¹ *ᵥ y)*(y ⬝ᵥ B⁻¹ *ᵥ v) := by
  have h : v = A *ᵥ (B⁻¹ *ᵥ v) + a • ((y ⬝ᵥ B⁻¹ *ᵥ v) • y) := by
    rw [←vec_apply,←smul_mulVec,←add_mulVec,←hb,mulVec_mulVec,
      mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),one_mulVec]
  calc
    _ = x ⬝ᵥ A⁻¹ *ᵥ (A *ᵥ (B⁻¹ *ᵥ v) + a • ((y ⬝ᵥ B⁻¹ *ᵥ v) • y)) :=
      congrArg (fun w => x ⬝ᵥ A⁻¹ *ᵥ w) h
    _ = _ := by
      rw [mulVec_add,mulVec_mulVec,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        one_mulVec,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
        smul_eq_mul,smul_eq_mul]
      ring

theorem inverse_term (hA : A.PosDef) (hB : B.PosDef) (hb : B = A+a • vecMulVec y y)
    (x : ι → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ x = x ⬝ᵥ B⁻¹ *ᵥ x + a*(y ⬝ᵥ B⁻¹ *ᵥ x)^2/disc B y a := by
  have h : x ⬝ᵥ A⁻¹ *ᵥ y * disc B y a = y ⬝ᵥ B⁻¹ *ᵥ x := by
    rw [disc,←symmetric hB.inv x y]
    linarith only [resolvent hA hB hb x y]
  rw [resolvent hA hB hb x x,add_right_inj,eq_div_iff (disc_pos hA hB hb).ne']
  linear_combination a*(y ⬝ᵥ B⁻¹ *ᵥ x)*h

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.inverse_term
