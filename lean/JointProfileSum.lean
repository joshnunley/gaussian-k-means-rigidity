import JointLinearCov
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

variable {ν : Type}

def layer (Y : ν → ι → ℝ) (S : Finset ν) := ∑ i ∈ S, vecMulVec (Y i) (Y i)

omit [DecidableEq ι] [Fintype ι] in
theorem layer_insert (Y : ν → ι → ℝ) (S : Finset ν) (i : ν) (hi : i ∉ S)
    [DecidableEq ν] :
    layer Y (insert i S) = layer Y S + vecMulVec (Y i) (Y i) := by
  rw [layer,sum_insert hi,add_comm];rfl

omit [DecidableEq ι] in
theorem pos_layer (hA : A.PosDef) (ha : 0 ≤ a) (Y : ν → ι → ℝ) (S : Finset ν) :
    (A+a • layer Y S).PosDef := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [layer] using hA
  | @insert i S hi ih =>
    rw [layer_insert _ _ _ hi,smul_add,←add_assoc]
    exact pos_step ih ha _

theorem Cap.restore_sum (Y : ν → ι → ℝ) (S : Finset ν)
    (h : Cap V F (fun _ => A+a • layer Y S) r)
    (ht : F.Test D c) (ha : 0 < a) (hA : A.PosDef) :
    ∃ G : Flow κ a, G.f (π/2) = F.f (π/2) ∧ G.Test (D + cov V (layer Y S)) c ∧
      Cap V G (fun _ => A) r := by
  classical
  induction S using Finset.induction_on generalizing F D with
  | empty =>
    refine ⟨F,rfl,?_,?_⟩
    · simp only [layer,sum_empty,cov_zero,add_zero];exact ht
    simpa [layer] using h
  | @insert i S hi ih =>
    rw [layer_insert _ _ _ hi,smul_add,←add_assoc] at h
    obtain ⟨G,hg,hg',hh⟩ := h.restore_all ht ha (pos_layer hA ha.le Y S) (y := Y i) rfl
    rw [restore_cov] at hg'
    obtain ⟨L,hl,hl',hc⟩ := ih hh hg'
    refine ⟨L,hl.trans hg,?_,hc⟩
    rw [layer_insert _ _ _ hi,cov_add,add_comm (cov V (layer Y S)),←add_assoc]
    exact hl'

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Cap.restore_sum
