import JointJumpRolle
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
open scoped Matrix.Norms.L2Operator


omit [DecidableEq ι] in
theorem sandwich_mono (h : A ≤ B) (hx : X.IsHermitian) :
    X*A*X ≤ X*B*X := by
  have hp := sandwich (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)) hx
  rw [Matrix.mul_sub,Matrix.sub_mul] at hp
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hp)

theorem op_cap (h : A.IsHermitian) : A ≤ ‖A‖ • (1 : Matrix ι ι ℝ) := by
  rw [←sub_nonneg,Matrix.nonneg_iff_posSemidef]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (star_trivial _)).sub h) (fun x => ?_)
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_nonneg,dotProduct_comm (star x),dotProduct_comm (star x)]
  let u := (EuclideanSpace.equiv ι ℝ).symm x
  let v := (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ x)
  have hm := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  have hu : ‖v‖ ≤ ‖A‖ * ‖u‖ := l2_opNorm_mulVec A u
  have hd : ⟪u,v⟫ ≤ ‖A‖ * ⟪u,u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    linarith only [hm,mul_le_mul_of_nonneg_left hu (norm_nonneg u)]
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct] at hd
  exact hd

theorem relative_cap (hx : X.PosSemidef) (ha : A.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ X*A*X ≤ c • X := by
  let S := CFC.sqrt X
  have he : S*S = X := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hx)
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hm := sandwich_mono (op_cap (sandwich ha hs).isHermitian) hs
  refine ⟨‖S*A*S‖,norm_nonneg _,?_⟩
  rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,he,Matrix.mul_assoc _ S S,he,
     Matrix.mul_smul,mul_one,Matrix.smul_mul,he] at hm

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.relative_cap
