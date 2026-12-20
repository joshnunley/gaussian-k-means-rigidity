import OptimalClassification
import Mathlib.Topology.Sequences
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open OnePoint
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nontrivial ι] [Nontrivial E]

/-- Compactness of all maximizing sequences. No a priori bounds on
separation or on the sizes of sites are assumed. -/
theorem near_compact {A : ℕ → ι → E} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ n (B : ι → E), gain B ≤ gain (A n)+δ n) :
    ∃ C : ι → E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 C) ∧
      ∀ B : ι → E, gain B ≤ gain C := by
  classical
  let : FirstCountableTopology (OnePoint E) := point_countable E
  let Y (n : ℕ) (i : ι) := OnePoint.some (A n i)
  obtain ⟨X,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq Y
  have hb (m : ℕ) (B : ι → E) : gain B ≤ boundedGain m X := by
    have hl := (((bounded_cont m).continuousAt.tendsto.comp ht).add
      (hδ.comp hφ.tendsto_atTop))
    rw [add_zero] at hl
    exact ge_of_tendsto hl (Eventually.of_forall fun k =>
      (h (φ k) B).trans (add_le_add_left (bounded_ge (A (φ k)) m) _))
  have best (C : ι → E) (hC : ∀ i, X i ≠ ∞ → C i = fill (X i)) :
      ∀ B : ι → E, gain B ≤ gain C := by
    intro B
    apply ge_of_tendsto (bounded_limit C)
    refine Eventually.of_forall fun n => (hb n B).trans (bounded_mono fun i x => ?_)
    by_cases hi : X i = ∞
    · rw [hi]
      exact clipped_left ..
    rw [hC i hi]
    exact clipped_fill ..
  let C := fun i => fill (X i)
  have hfin (i : ι) : X i ≠ ∞ := by
    intro he
    obtain ⟨j,hj⟩ := exists_ne i
    let D := Function.update C i (C j)
    have hd : IsLocalMax gain D := by
      apply Eventually.of_forall
      refine best D ?_
      intro k hk
      have hki : k ≠ i := fun hki => hk (hki.symm ▸ he)
      exact Function.update_of_ne hki _ _
    have heq : D j = D i := by simp [D,hj]
    exact hj (distinct_local hd heq)
  refine ⟨C,φ,hφ,?_,best C (fun _ _ => rfl)⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have hc : ContinuousAt fill (X i) := by
    obtain ⟨x,hx⟩ := ne_infty_iff_exists.mp (hfin i)
    rw [← hx,continuousAt_coe]
    exact continuousAt_id
  exact hc.tendsto.comp (tendsto_pi_nhds.mp ht i)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.near_compact
