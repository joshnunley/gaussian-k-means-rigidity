import JointBudgetLeaf
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}
variable {w : ι → ℝ} {P Q R : ι → ι → ℝ} {H η β p : ℝ}

def residual (V : κ → ι → Space d) (w : ι → ℝ) (Q : ι → ι → ℝ) (i j : κ) :=
  d * cost w Q (cross (V i) (V j))

def bump (w : ι → ℝ) (Q R : ι → ι → ℝ) (i j : ι) :=
  grad w R i j - grad w Q i j

omit [DecidableEq ι] [Fintype κ] in
theorem residual_add (V : κ → ι → Space d) (w : ι → ℝ) (Q R : ι → ι → ℝ) :
    residual V w R + cov V (Matrix.of (bump w Q R)) = residual V w Q := by
  funext i j
  simp only [residual,cov,cost,Pi.add_apply,Trial.pairing,bump,Matrix.of_apply,
    mul_sub,sum_sub_distrib]
  ring

omit [DecidableEq ι] [Fintype κ] in
theorem residual_zero (V : κ → ι → Space d) (w : ι → ℝ) (i j : κ) :
    (d:ℝ)*fieldGram w V i j = residual V w 0 i j := by
  simp [residual,cost,Trial.pairing,grad,K_zero,fieldGram]

omit [DecidableEq ι] in
theorem theta_zero (w : ι → ℝ) : theta w 0 = 0 := by
  simp [theta,Trial.pairing,Xi,chi_zero]

/-- z is the doubled trial bound. L records the part of the estimate
at the linear endpoint. The correction for the current tangent point
will cancel on passing to the preceding layer. -/
def Cert (V : κ → ι → Space d) (w : ι → ℝ) (β a : ℝ) (Q : ι → ι → ℝ)
    (A : Matrix ι ι ℝ) (z : ℝ) : Prop :=
  ∃ (F : Flow κ a) (L : ℝ), (∀ x, F.f (π/2) x = fraction (a/β) (β • x)) ∧
    F.Test (residual V w Q) (d*(z-2*L-a*theta w Q)) ∧ Budget V F A (d*L)

theorem Cert.finish (h : Cert V w β a 0 A z)
    (hb : 0 < β) (hv : ∀ s i, ‖V s i‖ = 1) :
    ∃ u : κ → EuclideanSpace ℝ κ, (∀ s t, ⟪u s,u t⟫ = fieldGram w V s t) ∧
      gaussianMoment d u (a/β) β ≤ ENNReal.ofReal (exp (d*(a/β*β*(z/2)))) := by
  obtain ⟨u,hu⟩ := field_factor w hv
  obtain ⟨G,L,hf,ht,hg⟩ := h
  refine ⟨u,hu,(ht.moment u (fun i j => by rw [hu,residual_zero]) hf).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  refine (mul_le_mul_of_nonneg_left hg.zero (exp_pos _).le).trans_eq ?_
  rw [←exp_add,theta_zero,div_mul_cancel₀ _ hb.ne']
  exact congrArg exp (by ring)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Cert.finish
