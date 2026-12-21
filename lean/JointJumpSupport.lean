import JointMatrixOrder
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}
variable {X Y Z P Q R T : Matrix ι ι ℝ} {w : ι → ℝ}


theorem left_cap (hx : X.PosSemidef) (ha : A.PosDef) (hb : B.PosDef)
    (he : A = B+a • X) (hu : Y = A⁻¹*X*B⁻¹) (hp : 0 ≤ a) :
    ∃ c : ℝ, 0 ≤ c ∧ A*Y*A ≤ c • X := by
  have hf : A*Y*A = X+a • (X*B⁻¹*X) := by
    rw [hu,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),one_mul,he,
      Matrix.mul_add,Matrix.mul_assoc X B⁻¹ B,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),mul_one,Matrix.mul_smul]
  obtain ⟨c,hc,h⟩ := relative_cap hx hb.inv.posSemidef
  refine ⟨1+a*c,by positivity,?_⟩
  rw [hf,add_smul,one_smul,mul_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left h hp)

theorem right_cap (hx : X.PosSemidef) (ha : A.PosDef) (hb : B.PosDef)
    (he : A = B+a • X) (hu : Y = A⁻¹*X*B⁻¹) (hp : 0 ≤ a) :
    B*Y*B ≤ X := by
  have hf : B*Y*B = X-a • (X*A⁻¹*X) := by
    rw [hu,Matrix.mul_assoc B _ B,Matrix.mul_assoc _ B⁻¹ B,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),mul_one,
      show B = A-a • X by rw [he,add_sub_cancel_right],←Matrix.mul_assoc,
      Matrix.sub_mul,Matrix.sub_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),one_mul,
      Matrix.smul_mul,Matrix.smul_mul]
  rw [hf]
  exact sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr
    ((sandwich ha.inv.posSemidef hx.isHermitian).smul hp))

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.left_cap
#print axioms Lloyd.Joint.Trial.Quad.right_cap
