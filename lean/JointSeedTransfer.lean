import AccessReach
/-! Bounds for simulated transcripts and row data bound the failure of a plan. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal
namespace Access
open Exposure

lemma Exposure.Good.mono {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {q : ℕ → Query ι κ} {N : ℕ} {τ τ' : ℝ} (h0 : 0 < τ) (h : τ ≤ τ')
    {ξ : ℕ → (κ → ℝ) × (ι → ℝ)} (hG : Good q N τ ξ) : Good q N τ' ξ := by
  have hi : τ'⁻¹ ≤ τ⁻¹ := inv_anti₀ h0 h
  refine ⟨fun k hk hl => (hG.len k hk hl).trans ?_,fun a => (hG.col a).trans ?_,
    fun a => (hG.stair a).trans ?_,fun p m s h1 h2 h3 h4 θ hθ a c ha hc =>
      (hG.test p m s h1 h2 h3 h4 θ hθ a c (ha.trans hi) (hc.trans hi)).trans ?_⟩
  · gcongr
  · have : 0 ≤ ∑ k ∈ Finset.range N, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  · have : 0 ≤ ∑ k ∈ Finset.range N, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  · gcongr

namespace Plan
variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ}

theorem transfer {E : Set ((Fin n → unitInterval) × Matrix (Fin n) (Fin d) ℝ)}
    (hE : MeasurableSet E) {B : Set (Fin n → Datum ((m + 1) * w))} (hB : MeasurableSet B)
    {a : ℝ≥0∞} {F : (Fin n → unitInterval) → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ))}
    (hF : ∀ ω, noise (Fin n) (Fin d) (F ω) ≤ a)
    (h : ∀ ω ξ Y, ξ ∉ F ω → (data ω ξ : Fin n → Datum ((m + 1) * w)) ∉ B →
      (ω, fill (sim (p.machine ω) ξ ((m + 1) * w)) Y) ∉ E) :
    ((seeds n).prod (gmat (Fin n) (Fin d))) E ≤
      a + (Measure.pi fun _ : Fin n => datum ((m + 1) * w)) B := by
  rw [Measure.prod_apply hE]
  calc ∫⁻ ω, gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹' E) ∂(seeds n) ≤
      ∫⁻ ω, (a + noise (Fin n) (Fin d) {ξ | (data ω ξ : Fin n → Datum ((m + 1) * w)) ∈ B})
        ∂(seeds n) := by
        refine lintegral_mono fun ω => ?_
        have hE' : MeasurableSet (Prod.mk ω ⁻¹' E) := measurable_prodMk_left hE
        set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
        have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' (Prod.mk ω ⁻¹' E))) (run_joint q ((m + 1) * w))
        rw [Measure.map_apply (by fun_prop) (measurable_snd hE'),
          Measure.map_apply (by fun_prop) (measurable_snd hE')] at h1
        refine (le_of_eq h1).trans ?_
        calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
              ((F ω ∪ {ξ | (data ω ξ : Fin n → Datum ((m + 1) * w)) ∈ B}) ×ˢ Set.univ) := by
              refine measure_mono fun x hx => ⟨?_, Set.mem_univ _⟩
              by_contra hcon
              rw [Set.mem_union, not_or] at hcon
              exact h ω x.1 x.2 hcon.1 hcon.2 hx
          _ = noise (Fin n) (Fin d) (F ω ∪ {ξ | (data ω ξ : Fin n → Datum ((m + 1) * w)) ∈ B}) := by
              rw [Measure.prod_prod, measure_univ, mul_one]
          _ ≤ _ := (measure_union_le _ _).trans (by gcongr; exact hF ω)
    _ = a + ((seeds n).prod (noise (Fin n) (Fin d)))
        ((fun x => (data x.1 x.2 : Fin n → Datum ((m + 1) * w))) ⁻¹' B) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          Measure.prod_apply (measurable_data _ n d hB)]
        rfl
    _ = _ := by rw [← data_law ((m + 1) * w) n d, Measure.map_apply (measurable_data _ n d) hB]

end Plan
end Access
#print axioms Access.Plan.transfer
