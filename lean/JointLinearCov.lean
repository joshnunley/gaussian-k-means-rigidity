import JointProfileAll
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

def cov (V : κ → ι → Space d) (A : Matrix ι ι ℝ) (s t : κ) :=
  d * pairing (cross (V s) (V t)) A

omit [DecidableEq ι] [Fintype κ] in
theorem cov_add (V : κ → ι → Space d) (A B : Matrix ι ι ℝ) :
    cov V (A+B) = cov V A + cov V B := by
  ext s t
  simp [cov,pairing,mul_add,sum_add_distrib]

omit [DecidableEq ι] [Fintype κ] in
theorem cov_zero (V : κ → ι → Space d) : cov V 0 = 0 := by
  ext s t;simp [cov,pairing]

omit [DecidableEq ι] [Fintype κ] in
theorem cov_rank (V : κ → ι → Space d) (y : ι → ℝ) (s t : κ) :
    ∑ k, dir V k y s * dir V k y t = cov V (vecMulVec y y) s t := by
  have he (k : Fin d) : dir V k y s * dir V k y t =
      d * (∑ i, ∑ j, V t j k * V s i k * (y i*y j)) := by
    rw [dir,dir,mul_mul_mul_comm,←sq,sq_sqrt (by positivity)]
    unfold dotProduct
    rw [sum_mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [←mul_sum]
  unfold cov Trial.pairing
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [cross,PiLp.inner_apply,show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ => rfl,
    sum_mul,vecMulVec,Matrix.of_apply]

omit [DecidableEq ι] [Fintype κ] in
theorem restore_cov (V : κ → ι → Space d) (D : κ → κ → ℝ) (y : ι → ℝ) :
    restore V D y univ = D + cov V (vecMulVec y y) := by
  ext s t;exact congrArg (D s t + ·) (cov_rank V y s t)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.restore_cov
