import GaussianCuts

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A B C : Set E} {r : ℝ}

/-- Stable membership away from a null set suffices for convergence.
In particular it suffices to control all rows away from their ties. -/
theorem amount_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {S : ι → Set E} (hs : ∀ᶠ i in l, MeasurableSet (S i)) (ha : MeasurableSet A)
    (h : ∀ᵐ x ∂volume, ∀ᶠ i in l, x ∈ S i ↔ x ∈ A) :
    Tendsto (fun i => amount (S i)) l (𝓝 (amount A)) := by
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=l) (F:=fun i => (S i).indicator kernel) (f:=A.indicator kernel) kernel
    (hs.mono fun _ h' => kernel_int.aestronglyMeasurable.indicator h')
    (Eventually.of_forall fun i => Eventually.of_forall fun x => by
      by_cases hx : x ∈ S i
      · rw [indicator_of_mem hx,kernel,Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [indicator_of_notMem hx,norm_zero]
      exact (Real.exp_pos _).le)
    kernel_int (h.mono fun x hx => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with i hi
      by_cases h₀ : x ∈ A <;> simp [hi,h₀])
  rw [integral_indicator ha] at hi
  exact hi.congr' (hs.mono fun _ h' => integral_indicator h')

variable (L : E →L[ℝ] ℝ)

theorem continuous_high (hne : L ≠ 0) (ha : IsClosed A) :
    Continuous fun t => amount (high L A t) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply amount_limit (Eventually.of_forall fun t => (high_closed L ha t).measurableSet)
    (high_closed L ha s).measurableSet
  have hn : ∀ᵐ x ∂volume, L x ≠ s := by
    rw [ae_iff]
    simpa using flat_null L hne s
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [lt_mem_nhds h] with t ht
    simp only [high,mem_inter_iff,mem_ofPred_eq,not_le.mpr ht,not_le.mpr h]
  filter_upwards [gt_mem_nhds h] with t ht
  simp only [high,mem_inter_iff,mem_ofPred_eq,le_of_lt ht,le_of_lt h]

theorem mass_cut (hne : L ≠ 0) (ha : IsClosed A)
    {m : ℝ} (hm : 0 < m) (hm' : m < amount A) :
    ∃ t : ℝ, amount (high L A t) = m := by
  have ha' (t : ℝ) := (high_closed L ha t).measurableSet
  have hhi : Tendsto (fun t => amount (high L A t)) atTop (𝓝 (amount (∅ : Set E))) := by
    apply amount_limit (Eventually.of_forall ha') MeasurableSet.empty
    exact Eventually.of_forall fun x => by
      filter_upwards [eventually_gt_atTop (L x)] with t ht
      simp [high,not_le.mpr ht]
  have hlo : Tendsto (fun t => amount (high L A t)) atBot (𝓝 (amount A)) := by
    apply amount_limit (Eventually.of_forall ha') ha.measurableSet
    exact Eventually.of_forall fun x => by
      filter_upwards [eventually_le_atBot (L x)] with t ht
      simp [high,ht]
  rw [show amount (∅ : Set E) = 0 from setIntegral_empty] at hhi
  obtain ⟨a,ha₁⟩ := (hhi.eventually (gt_mem_nhds hm)).exists
  obtain ⟨b,hb₁⟩ := (hlo.eventually (lt_mem_nhds hm')).exists
  exact intermediate_value_univ a b (continuous_high L hne ha)
    ⟨le_of_lt ha₁,le_of_lt hb₁⟩

end Lloyd.Gauss
#print axioms Lloyd.Gauss.amount_limit
#print axioms Lloyd.Gauss.mass_cut
