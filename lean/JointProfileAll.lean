import JointProfileStep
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

def altered (A B : Matrix ι ι ℝ) (S : Finset (Fin d)) : Profile ι d :=
  fun k => if k ∈ S then A else B

def restore (V : κ → ι → Space d) (D : κ → κ → ℝ) (y : ι → ℝ) (S : Finset (Fin d))
    (s t : κ) := D s t + ∑ k ∈ S, dir V k y s * dir V k y t

theorem Cap.restore_set (h : Cap V F (fun _ => B) r)
    (ht : F.Test D c) (ha : 0 < a) (hA : A.PosDef) (hb : B = A+a • vecMulVec y y)
    (S : Finset (Fin d)) :
    ∃ G : Flow κ a, G.f (π/2) = F.f (π/2) ∧ G.Test (restore V D y S) c ∧
      Cap V G (altered A B S) r := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F,rfl,?_,?_⟩
    · rw [show restore V D y ∅ = D by funext i j;simp [restore]];exact ht
    rw [show altered A B (∅ : Finset (Fin d)) = fun _ => B by funext k;simp [altered]];exact h
  | @insert k S hk ih =>
    obtain ⟨G,hG,hg,hc⟩ := ih
    have he : Flow.adjustD (restore V D y S) false (dir V k y) =
        restore V D y (insert k S) := by
      ext i j
      simp [Flow.adjustD,restore,polarity,sum_insert hk]
      ring
    have hm : Function.update (altered A B S) k A = altered A B (insert k S) := by
      funext i
      by_cases hi : i = k
      · subst i;simp [altered]
      simp [altered,hi]
    refine ⟨G.step false (dir V k y),?_,?_,?_⟩
    · rw [←hG]
      exact funext fun x => G.avg_off _ _ x (by simp [amp])
    · rw [←he];exact hg.step _ _
    rw [←hm]
    exact hc.change_row ha k hA (by simpa [altered,hk] using hb)

theorem Cap.restore_all (h : Cap V F (fun _ => B) r)
    (ht : F.Test D c) (ha : 0 < a) (hA : A.PosDef) (hb : B = A+a • vecMulVec y y) :
    ∃ G : Flow κ a, G.f (π/2) = F.f (π/2) ∧ G.Test (restore V D y univ) c ∧
      Cap V G (fun _ => A) r := by
  have he := h.restore_set ht ha hA hb univ
  rw [show altered A B (univ : Finset (Fin d)) = fun _ => A by funext k;simp [altered]] at he
  exact he

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Cap.restore_all
