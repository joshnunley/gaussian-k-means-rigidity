import JointDiscreteTrial
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}

omit [Fintype ι] in
theorem dproduct {g : ι → ℝ → ℝ} {g' : ι → ℝ} (S : Finset ι)
    (hg : ∀ i, HasDerivAt (g i) (g' i) t) :
    HasDerivAt (fun s => ∏ i ∈ S, g i s)
      (∑ i ∈ S, g' i * ∏ j ∈ S.erase i, g j t) t := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty];exact hasDerivAt_const _ _
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi,erase_insert hi]
    convert! (hg i).mul ih using 1
    rw [mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hn := ne_of_mem_of_not_mem hj hi
    rw [erase_insert_of_ne hn.symm,prod_insert (mt mem_of_mem_erase hi)]
    ring

theorem other_moved {σ : Equiv.Perm ι} (h : σ ≠ Equiv.refl ι) (i : ι) :
    ∃ j ∈ univ.erase i, σ j ≠ j := by
  by_contra! he
  have hi (j : ι) (hj : j ≠ i) : σ j = j := he j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  apply h
  apply Equiv.Perm.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hm
    exact hm (σ.injective (hi (σ i) hm))
  exact hi j hj

def matDeriv (f : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => f s i j) (A i j) t

theorem matDeriv.det_identity (hf : matDeriv f A t) (he : f t = 1) :
    HasDerivAt (fun s => (f s).det) (Matrix.trace A) t := by
  let d := fun σ : Equiv.Perm ι => (↑(σ.sign : ℤ) : ℝ) *
    ∑ i, A (σ i) i * ∏ j ∈ univ.erase i, f t (σ j) j
  have hp (σ : Equiv.Perm ι) (_ : σ ∈ univ) :
      HasDerivAt (fun s => (↑(σ.sign : ℤ) : ℝ) * ∏ i, f s (σ i) i) (d σ) t :=
    (dproduct (g := fun i s => f s (σ i) i) univ
      (fun i => hf (σ i) i)).const_mul _
  have hz (σ : Equiv.Perm ι) (_ : σ ∈ univ) (hσ : σ ≠ Equiv.refl ι) : d σ = 0 := by
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    obtain ⟨j,hj,hne⟩ := other_moved hσ i
    exact mul_eq_zero_of_right _ (prod_eq_zero hj (by rw [he,Matrix.one_apply_ne hne]))
  have hr := HasDerivAt.fun_sum hp
  rw [sum_eq_single_of_mem (Equiv.refl ι) (mem_univ _) hz] at hr
  simpa [Matrix.det_apply',d,he,Matrix.trace,Matrix.one_apply] using hr

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.matDeriv.det_identity
