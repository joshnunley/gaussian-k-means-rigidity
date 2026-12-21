import JointNoJump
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


theorem slope_floor (hq : |q| < 1) : scaleK ≤ slopeK q := by
  rw [slopeK,le_div_iff₀ (sqrt_pos_of_pos (inner_pos hq))]
  exact mul_le_of_le_one_right scaleK_pos.le
    (by simpa using sqrt_le_sqrt (sub_le_self (1:ℝ) (sq_nonneg q)))

omit [DecidableEq ι] in
theorem stiffness_floor (hw : ∀ i, 0 < w i) (hp : Inside P) (T : Matrix ι ι ℝ) :
    stiffness w 0 T ≤ stiffness w P T := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : slopeK 0 = scaleK := by simp [slopeK]
  simp only [H,Matrix.of_apply,Matrix.zero_apply,he]
  exact mul_le_mul_of_nonneg_left (slope_floor (hp i j)) (mul_pos (hw i) (hw j)).le

/-- Prepend the origin at rate zero. The test at the first
cell implies the earlier test at the artificial origin. -/
theorem initial_adjacent (hw : ∀ i, 0 < w i)
    (hx : X.PosSemidef) (hi : Inside X) (hb : B.PosDef)
    (he : G w X = B⁻¹*X*B⁻¹) (ht : CellTest w X B X z) :
    Adjacent w 0 X B 0 z := by
  have h₀ : G w 0 = 0 := by ext i j; simp [G,grad,K_zero]
  refine ⟨by intro i j; simp,by simpa,Matrix.nonneg_iff_posSemidef.mp le_rfl,hx,le_rfl,
    hb,by simpa,by simpa [h₀],?_,by simpa⟩
  exact fun T h₁ h₂ => (stiffness_floor hw hi T).trans (ht T h₁ h₂)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.initial_adjacent
