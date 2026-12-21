import JointInverseDerivative
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}

variable {g : ℝ → Matrix ι ι ℝ}
namespace matDeriv

omit [DecidableEq ι] in
theorem mul (hf : matDeriv f A t) (hg : matDeriv g B t) :
    matDeriv (fun s => f s*g s) (A*g t+f t*B) t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,←sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)

omit [DecidableEq ι] in
theorem mul_const (hf : matDeriv f A t) (B : Matrix ι ι ℝ) :
    matDeriv (fun s => f s*B) (A*B) t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul_const _

omit [DecidableEq ι] in
theorem trace (hf : matDeriv f A t) :
    HasDerivAt (fun s => Matrix.trace (f s)) (Matrix.trace A) t :=
  HasDerivAt.fun_sum fun i _ => hf i i

omit [Fintype ι] [DecidableEq ι] in
theorem sub (hf : matDeriv f A t) (hg : matDeriv g B t) :
    matDeriv (fun s => f s-g s) (A-B) t :=
  fun i j => (hf i j).fun_sub (hg i j)

omit [Fintype ι] [DecidableEq ι] in
theorem add (hf : matDeriv f A t) (hg : matDeriv g B t) :
    matDeriv (fun s => f s+g s) (A+B) t :=
  fun i j => (hf i j).fun_add (hg i j)

omit [Fintype ι] [DecidableEq ι] in
theorem smul (hf : matDeriv f A t) {r : ℝ → ℝ} (hr : HasDerivAt r a t) :
    matDeriv (fun s => r s • f s) (a • f t + r t • A) t :=
  fun i j => hr.mul (hf i j)

omit [DecidableEq ι] in
theorem pair (hf : matDeriv f A t) (B : Matrix ι ι ℝ) :
    HasDerivAt (fun s => pairing B (f s)) (pairing B A) t :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hf i j).const_mul (B i j)

end matDeriv

omit [DecidableEq ι] in
theorem pair_trace (A : Matrix ι ι ℝ) (hB : B.IsHermitian) :
    pairing A B = Matrix.trace (A*B) := by
  simp only [pairing,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  have hj : B i j = B j i := by
    simpa only [conjTranspose_apply,star_trivial] using congrArg
      (fun M : Matrix ι ι ℝ => M j i) hB.eq
  rw [hj]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.matDeriv.mul
#print axioms Lloyd.Joint.Trial.Quad.pair_trace
