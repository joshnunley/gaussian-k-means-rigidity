import JointLogDerivative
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
variable {l : ℝ}
open Filter Topology
variable {t : ℝ}

def tilt (w : ι → ℝ) (Q : ι → ι → ℝ) (A : Matrix ι ι ℝ) (t : ℝ) :=
  A+t • Matrix.of (grad w Q)

def stoppedCost (w : ι → ℝ) (a : ℝ) (Q R : ι → ι → ℝ) (A B : Matrix ι ι ℝ) :=
  if a = 0 then Matrix.trace (A⁻¹*Matrix.of (bump w Q R)) else layerCost w a Q R A B

omit [DecidableEq ι] [Fintype ι] in
theorem bump_sub (w : ι → ℝ) (Q R : ι → ι → ℝ) :
    Matrix.of (bump w Q R) = Matrix.of (grad w R) - Matrix.of (grad w Q) := rfl

omit [DecidableEq ι] [Fintype ι] in
theorem tilt_step (he : B = A+a • Matrix.of (bump w Q R)) (t : ℝ) :
    tilt w R B t = tilt w Q A t + (a+t) • Matrix.of (bump w Q R) := by
  rw [tilt,tilt,he,bump_sub,add_smul,smul_sub,smul_sub]
  abel

theorem log_tilt (hA : A.PosDef) (w : ι → ℝ) (Q : ι → ι → ℝ) :
    Tendsto (fun t => log (tilt w Q A t).det) (𝓝[>] 0) (𝓝 (log A.det)) := by
  have h := (matDeriv.line A (Matrix.of (grad w Q)) 0).logdet (by simpa using hA.det_pos.ne')
  simpa only [tilt,zero_smul,add_zero] using
    h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem stopped_limit (hA : A.PosDef) (hB : B.PosDef)
    (he : B = A+a • Matrix.of (bump w Q R)) :
    Tendsto (fun t => layerCost w (a+t) Q R (tilt w Q A t) (tilt w R B t))
      (𝓝[>] 0) (𝓝 (stoppedCost w a Q R A B)) := by
  have ht : Tendsto (fun t : ℝ => a+t) (𝓝[>] 0) (𝓝 a) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add a
  have hx := ht.mul_const (theta w R-theta w Q)
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul,add_zero] at he
    subst B
    have h := ((logdet_limit hA (Matrix.of (grad w R))).sub
      (logdet_limit hA (Matrix.of (grad w Q)))).sub hx
    simpa only [layerCost,tilt,stoppedCost,if_true,zero_add,zero_mul,sub_zero,←sub_div,
      sub_sub_sub_cancel_right,bump_sub,Matrix.mul_sub,Matrix.trace_sub] using h
  simpa only [stoppedCost,if_neg ha,layerCost,Pi.div_apply] using
    (((log_tilt hB w R).sub (log_tilt hA w Q)).div ht ha).sub hx

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.stopped_limit
