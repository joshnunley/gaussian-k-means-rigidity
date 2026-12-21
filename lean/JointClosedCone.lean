import JointMatrixLimit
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
variable {α : Type} {L : Filter α} {p b' z' u : α → Matrix ι ι ℝ} {e : α → ℝ}


omit [DecidableEq ι] in
theorem psd_limit [L.NeBot] (hp : Tendsto p L (𝓝 P))
    (hn : ∀ᶠ s in L, (p s).PosSemidef) : P.PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef]
  apply positive_matrix
  · intro i j
    exact tendsto_nhds_unique_of_eventuallyEq (entry_limit.mp hp i j)
      (entry_limit.mp hp j i) (hn.mono fun s hs => matSym hs.isHermitian i j)
  intro v
  have h : Tendsto (fun s => bil (p s) v v) L (𝓝 (bil P v v)) := by
    unfold bil
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (entry_limit.mp hp i j).const_mul _
  exact ge_of_tendsto h (hn.mono fun s hs => matPSD hs v)

omit [DecidableEq ι] in
theorem tangent_pos (hp : Inside P) (hq : Inside (P+X)) (hP : P.PosSemidef)
    (hx : X.PosSemidef) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℝ) :
    (tangent w (P+t • X) X).PosSemidef := by
  apply psd_limit (diffG_limit hp hq ht w)
  filter_upwards [diffG_bounds hp hq hP hx ht w,self_mem_nhdsWithin] with h hf hh
  exact (Matrix.nonneg_iff_posSemidef.mp hf.1).smul (inv_nonneg.mpr (le_of_lt hh))

theorem CellTest.tangent_test (hp : Inside P) (hq : Inside (P+X)) (hP : P.PosSemidef)
    (hx : X.PosSemidef) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hB : B.PosDef)
    (hc : ∃ c : ℝ, 0 ≤ c ∧ B*(G w (P+X)-G w P)*B ≤ c • X)
    (hr : Inside R) (h : CellTest w R B X z) :
    SoftTest w R B (tangent w (P+t • X) X) z := by
  refine soft_limit tendsto_const_nhds hr tendsto_const_nhds hB (diffG_limit hp hq ht w)
    tendsto_const_nhds ?_
  filter_upwards [diffG_bounds hp hq hP hx ht w,self_mem_nhdsWithin] with k hf hk
  exact h.sandwich_test hB hf.1 hf.2 hc (inv_nonneg.mpr (le_of_lt hk))

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.tangent_pos
#print axioms Lloyd.Joint.Trial.Quad.CellTest.tangent_test
