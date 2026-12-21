import JointClosedCone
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
variable {α : Type} {L : Filter α} {p b' z' u : α → Matrix ι ι ℝ} {e : α → ℝ}


structure Adjacent (w : ι → ℝ) (P X B : Matrix ι ι ℝ) (a e : ℝ) : Prop where
  box₀ : Inside P
  box₁ : Inside (P+X)
  base : P.PosSemidef
  step : X.PosSemidef
  rate : 0 ≤ a
  left : B.PosDef
  right : (B-a • X).PosDef
  stationary : G w (P+X)-G w P = B⁻¹*X*(B-a • X)⁻¹
  earlier : CellTest w P B X e
  later : CellTest w (P+X) (B-a • X) X e

theorem Adjacent.test (h : Adjacent w P X B a z) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    SoftTest w P B (tangent w (P+t • X) X) z ∧
    SoftTest w (P+X) (B-a • X) (tangent w (P+t • X) X) z := by
  have he : B = B-a • X + a • X := (sub_add_cancel _ _).symm
  constructor
  · exact h.earlier.tangent_test h.box₀ h.box₁ h.base h.step ht h.left
      (left_cap h.step h.left h.right he h.stationary h.rate) h.box₀
  · have hh := right_cap h.step h.left h.right he h.stationary h.rate
    exact h.later.tangent_test h.box₀ h.box₁ h.base h.step ht h.right
      ⟨1,zero_le_one,by rw [one_smul];exact hh⟩ h.box₁

omit [Fintype ι] [DecidableEq ι] in
theorem G_limit (hp : Tendsto p L (𝓝 P)) (w : ι → ℝ) :
    Tendsto (fun s => G w (p s)) L (𝓝 (G w P)) :=
  entry_limit.mpr fun i j =>
    ((K_cont.tendsto _).comp (entry_limit.mp hp i j)).const_mul (w i*w j)

theorem SoftTest.exact (h : SoftTest w P B Z 0) : EndTest w P B Z := by
  simpa only [SoftTest,zero_mul,add_zero,EndTest] using h

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Adjacent.test
