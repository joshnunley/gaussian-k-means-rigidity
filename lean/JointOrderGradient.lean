import JointJumpSupport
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


omit [Fintype ι] [DecidableEq ι] in
theorem matSym (ha : A.IsHermitian) : Sym A := by
  intro i j
  simpa only [conjTranspose_apply,star_trivial] using congrArg
    (fun x : Matrix ι ι ℝ => x j i) ha.eq

omit [DecidableEq ι] in
theorem matPSD (ha : A.PosSemidef) : PSD A := by
  intro v
  simpa only [bil,dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,
    mul_assoc,mul_comm,mul_left_comm] using ha.dotProduct_mulVec_nonneg v

omit [DecidableEq ι] in
theorem G_mono (hp : P.PosSemidef) (hle : P ≤ Q) (hq : Inside Q) (w : ι → ℝ) :
    G w P ≤ G w Q := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have hs := (Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.nonneg_iff_posSemidef.mpr hp).trans hle)).isHermitian
  rw [←sub_nonneg]
  refine positive_matrix (P := fun i j => grad w Q i j - grad w P i j) ?_
    (gradient_increases w (matSym hp.isHermitian) (matSym hs) (matPSD hp)
      (matPSD hd) (fun i => (abs_lt.mp (hq i i)).2.le))
  intro i j
  simp only [grad,matSym hs i j,matSym hp.isHermitian i j,mul_comm (w i) (w j)]

omit [DecidableEq ι] in
theorem G_between (hp : Inside P) (hq : Inside (P+X)) (hP : P.PosSemidef)
    (hx : X.PosSemidef) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ι → ℝ) :
    G w P ≤ G w (P+t • X) ∧ G w (P+t • X) ≤ G w (P+X) := by
  have hh : Inside (P+t • X) := by rw [line_mix];exact hp.mix hq ht
  have hd := Matrix.nonneg_iff_posSemidef.mpr hx
  have he : t • X ≤ X := by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right ht.2 hd
  exact ⟨G_mono hP (le_add_of_nonneg_right (smul_nonneg ht.1 hd)) hh w,
    G_mono (hP.add (hx.smul ht.1)) (add_le_add le_rfl he) hq w⟩

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.G_between
