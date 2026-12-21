import JointJumpTest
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


def segment (B X : Matrix ι ι ℝ) (a t : ℝ) := B+t • (-(a • X))

omit [Fintype ι] [DecidableEq ι] in
theorem segment_pos (hb : B.PosDef) (hc : (B-a • X).PosDef) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (segment B X a t).PosDef := by
  rw [segment,line_mix,←sub_eq_add_neg]
  rcases ht.2.eq_or_lt with e | h
  · simp [e,hc]
  exact (hb.smul (sub_pos.mpr h)).add_posSemidef (hc.posSemidef.smul ht.1)

theorem segment_solution (hb : B.PosDef) (hx : (segment B X a t).PosDef) :
    B⁻¹ + t • (a • (B⁻¹*X*(segment B X a t)⁻¹)) = (segment B X a t)⁻¹ := by
  have he := inverse_diff hb.det_pos.ne' hx.det_pos.ne'
  rw [show B-segment B X a t = t • (a • X) by
    rw [segment,smul_neg];abel,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul] at he
  rw [add_comm,←eq_sub_iff_add_eq,←neg_sub,he,neg_neg]

theorem segment_deriv (hx : (segment B X a t).PosDef) :
    matDeriv (fun s => (segment B X a s)⁻¹)
      (a • ((segment B X a t)⁻¹ * X * (segment B X a t)⁻¹)) t := by
  have h := (matDeriv.line B (-(a • X)) t).inv hx.det_pos.ne'
  simpa only [segment,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_smul,Matrix.smul_mul] using h

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.segment_deriv
