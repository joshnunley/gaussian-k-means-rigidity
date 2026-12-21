import JointStrictDual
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


omit [DecidableEq ι] in
theorem expand_quadratic (A X T : Matrix ι ι ℝ) :
    quadratic A (X-T) = quadratic A X + quadratic A T - 2*Matrix.trace (X*(A*T*A)) := by
  simp only [quadratic,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
  rw [←Matrix.mul_assoc X,←Matrix.mul_assoc X,
    show Matrix.trace (T*A*X*A) = Matrix.trace (X*A*T*A) by
      rw [Matrix.mul_assoc (T*A) X A,Matrix.trace_mul_comm,←Matrix.mul_assoc]]
  ring

theorem cancel_transform (hB : B.PosDef) (Z : Matrix ι ι ℝ) :
    B⁻¹*(B*Z*B)*B⁻¹ = Z := by
  rw [←Matrix.mul_assoc B⁻¹,←Matrix.mul_assoc B⁻¹,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),one_mul,Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),mul_one]

theorem quadratic_transform (hB : B.PosDef) (Z : Matrix ι ι ℝ) :
    quadratic B⁻¹ (B*Z*B) = quadratic B Z := by
  change Matrix.trace (_*_*_*_) = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc B⁻¹,
      cancel_transform hB,←quadratic,quadratic_swap]

theorem endpoint (hw : ∀ i, 0 < w i) (hp : Inside P)
    (hB : B.PosDef) (hz : Z.IsHermitian)
    (ht : stiffness w P (B*Z*B) ≤ quadratic B⁻¹ (B*Z*B)) :
    quadratic B Z ≤ dual w P Z := by
  have h := Young_dual hp hw (B*Z*B) Z
  rw [pair_trace _ hz,←quadratic,quadratic_swap] at h
  rw [quadratic_transform hB] at ht
  linarith only [h,ht]

theorem interior (hB : B.PosDef) (hz : Z.IsHermitian) (hx : X.IsHermitian)
    (ht : quadratic B Z < pairing X Z) :
    pairing X Z < quadratic B⁻¹ X := by
  have h : (B*Z*B).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hB.isHermitian.eq,hz.eq,
        Matrix.mul_assoc]
  have hn := quadratic_nn hB.inv.posSemidef (hx.sub h)
  rw [expand_quadratic,quadratic_transform hB,cancel_transform hB,
    ←pair_trace _ hz] at hn
  linarith only [ht,hn]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.endpoint
#print axioms Lloyd.Joint.Trial.Quad.interior
