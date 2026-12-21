import JointMatrixCalculus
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
theorem sandwich (hA : A.PosSemidef) (hX : X.IsHermitian) :
    (X*A*X).PosSemidef := by
  simpa only [hX.eq] using hA.mul_mul_conjTranspose_same X

omit [DecidableEq ι] in
theorem trace_prod_nn (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A*B) := by
  classical
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hn := (sandwich hB hh).trace_nonneg
  rwa [Matrix.trace_mul_cycle,CFC.sqrt_mul_sqrt_self A
    (Matrix.nonneg_iff_posSemidef.mpr hA)] at hn

def quadratic (A T : Matrix ι ι ℝ) := Matrix.trace (T*A*T*A)

omit [DecidableEq ι] in
theorem quadratic_nn (hA : A.PosSemidef) (hT : T.IsHermitian) :
    0 ≤ quadratic A T :=
  trace_prod_nn (sandwich hA hT) hA

omit [DecidableEq ι] in
theorem quadratic_swap (A B : Matrix ι ι ℝ) : quadratic A B = quadratic B A := by
  rw [quadratic,quadratic,Matrix.trace_mul_cycle,←Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem quadratic_mix (hA : A.PosSemidef) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadratic A ((1-t) • X + t • Y) ≤ (1-t)*quadratic A X + t*quadratic A Y := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1)
    (quadratic_nn hA (hX.sub hY))
  simp only [quadratic,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul] at h ⊢
  linarith only [h]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.quadratic_mix
