import JointMatrixGradient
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
theorem dual_mix (hw : ∀ i, 0 < w i) (hp : Inside P) (hq : Inside Q)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hx : X ≠ 0) (he : Q = P+X)
    (hr : R = (1-t) • P + t • Q) (hz : Z = tangent w R X) :
    (1-t)*dual w P Z + t*dual w Q Z < dual w R Z := by
  have hh := hp.mix hq (Set.Ioo_subset_Icc_self ht)
  rw [←hr] at hh
  have hi (i j : ι) : R i j = (1-t)*P i j+t*Q i j := by rw [hr];rfl
  have hn : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun i j => h i j)
  obtain ⟨k,l,hl⟩ := hn
  have h₁ : P k l ≠ Q k l := by
    rw [he,Matrix.add_apply]
    exact fun h => hl (by linarith only [h])
  have h₂ : Z k l ≠ 0 := by
    rw [hz];exact mul_ne_zero (hh.positive hw k l).ne' hl
  simp only [dual,mul_sum,←sum_add_distrib,H,of_apply,hi]
  have hm (i j : ι) := weak_recip (mul_pos (hw i) (hw j)) (hp i j) (hq i j) ht (Z i j)
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hm i j)
    ⟨k,mem_univ _,sum_lt_sum (fun j _ => hm k j) ⟨l,mem_univ _,?_⟩⟩
  exact strict_recip (mul_pos (hw k) (hw l)) (hp k l) (hq k l) h₁ h₂ ht

omit [Fintype ι] [DecidableEq ι] in
theorem line_mix (P X : Matrix ι ι ℝ) (t : ℝ) :
    P+t • X = (1-t) • P + t • (P+X) := by
  rw [sub_smul,one_smul,smul_add]
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem tangent_sym (w : ι → ℝ) (hp : P.IsHermitian) (hx : X.IsHermitian) :
    (tangent w P X).IsHermitian := by
  ext i j
  have h (M : Matrix ι ι ℝ) (hM : M.IsHermitian) : M j i = M i j := by
    simpa only [conjTranspose_apply,star_trivial] using congrArg
      (fun L : Matrix ι ι ℝ => L i j) hM.eq
  simp only [tangent,H,of_apply,conjTranspose_apply,star_trivial,h P hp,h X hx,mul_comm (w j) (w i)]

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.dual_mix
