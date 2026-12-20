import GridLimit
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- A truncation form of the lower integral bound. -/
theorem through_min_strict {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {b : ℝ}
    (hF : ∀ t, Integrable (F t)) (h : ∀ t, t ≠ 0 → ∀ y, 0 ≤ F t y)
    (hg : Integrable g) (ht : ∀ y, Tendsto (fun t => min (F t y) (g y)) (𝓝[≠] 0) (𝓝 (g y)))
    (hb : b < ∫ y, g y) : ∀ᶠ t in 𝓝[≠] (0:ℝ), b < ∫ y, F t y := by
  have hh (t : ℝ) (hne : t ≠ 0) (x : ℝ) : ‖min (F t x) (g x)‖ ≤ ‖g x‖ := by
    rcases le_total (F t x) (g x) with he|he
    · rw [min_eq_left he,Real.norm_of_nonneg (h t hne x),Real.norm_of_nonneg ((h t hne x).trans he)]
      exact he
    rw [min_eq_right he]
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => min (F t x) (g x)) :=
    ((hF t).aemeasurable.min hg.aemeasurable).aestronglyMeasurable
  have hl := tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (F:=fun t x => min (F t x) (g x)) (Eventually.of_forall hm)
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ x ∂volume, ‖min (F t x) (g x)‖ ≤ ‖g x‖ from
      (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).mono fun t ht => Eventually.of_forall (hh t ht))
    hg.norm (Eventually.of_forall ht)
  filter_upwards [hl.eventually (lt_mem_nhds hb),self_mem_nhdsWithin] with t ht hn
  exact lt_of_lt_of_le ht (integral_mono (hg.norm.mono' (hm t) (Eventually.of_forall (hh t hn)))
    (hF t) (fun _ => min_le_left ..))

theorem through_min {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {b : ℝ}
    (hF : ∀ t, Integrable (F t)) (h : ∀ t, t ≠ 0 → ∀ y, 0 ≤ F t y)
    (hg : Integrable g) (ht : ∀ y, Tendsto (fun t => min (F t y) (g y)) (𝓝[≠] 0) (𝓝 (g y)))
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫ y, F t y) ≤ b) : (∫ y, g y) ≤ b := by
  by_contra! hh
  obtain ⟨_,ht,hu⟩ := (hb.and (through_min_strict hF h hg ht hh)).exists
  exact not_lt.mpr ht hu

theorem pass_grid {a b : ℝ}
    (h : ∀ n : ℕ, gridCount n*a ≤ -(n:ℝ)^2*b) : a ≤ -2*b := by
  by_contra! hh
  have hp : 0 < a+2*b := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (a/(a+2*b)) 0)
  have hg := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have hN := lt_of_le_of_lt (le_max_right _ _) hn
  have hb := h n
  rw [gridCount_eq] at hb
  linarith only [hb,mul_lt_mul_of_pos_left hg hN]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.through_min
