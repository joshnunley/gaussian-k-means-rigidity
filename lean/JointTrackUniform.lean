import AccessReach
/-! On good transcripts every left direction follows its row function, uniformly. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal
namespace Access
open Exposure
namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

theorem lefts_uniform (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n d : ℕ, 0 < n →
    δ⁻¹ ≤ d → |√(d / n : ℝ) - u| ≤ δ → ∀ (ω : Fin n → unitInterval)
      (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ (data ω ξ) →
      (p.combine (rgt (p.machine ω) ξ))ᵀ * p.combine (rgt (p.machine ω) ξ) = 1 ∧
      (∀ k < (m + 1) * w, p.Active k → rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1) ∧
      ∀ k < (m + 1) * w, ip (√(n : ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a))
        (√(n : ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a)) ≤ ε := by
  by_contra hcon
  push Not at hcon
  let τ : ℕ → ℝ := fun t => ((t : ℝ) + 2)⁻¹
  have h0 : ∀ t, 0 < τ t := fun t => by positivity
  have h1 : ∀ t, τ t < 1 := fun t => inv_lt_one_of_one_lt₀ (by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith)
  choose n d hn hd hu ω ξ hG hT hbad using fun t => hcon (τ t) (h0 t) (h1 t)
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsq : ∀ {f : ℕ → ℝ} {x : ℝ}, (∀ t, |f t - x| ≤ τ t) → Tendsto f atTop (𝓝 x) := by
    intro f x h
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) h hτ)
  have H : p.Track u τ ω ξ := by
    refine ⟨hG, hτ, Eventually.of_forall hn, ?_, hsq hu, fun k hk l hl hkl => ?_,
      fun k hk h => ?_⟩
    · refine tendsto_atTop.2 fun D => ?_
      filter_upwards [eventually_ge_atTop D] with t ht
      have h2 := hd t
      simp only [τ, inv_inv] at h2
      have h3 : (D : ℝ) ≤ t := by exact_mod_cast ht
      exact_mod_cast (show (D : ℝ) ≤ d t by linarith)
    · refine hsq fun t => ?_
      rw [sub_zero]
      exact ((hT t).1 k hk l hl hkl).le
    · exact hsq fun t => ((hT t).2.1 k hk h).le
  have h4 : ∀ᶠ t in atTop, ∀ k ∈ Finset.range ((m + 1) * w), p.Active k →
      rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ rgt (p.machine (ω t)) (ξ t) k = 1 := by
    rw [Finset.eventually_all]
    intro k hk
    by_cases hA : p.Active k
    · filter_upwards [((H.follow k (Finset.mem_range.1 hk)).2 hA).1] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h => absurd h hA
  have h5 : ∀ᶠ t in atTop, ∀ k ∈ Finset.range ((m + 1) * w),
      ip (√(n t : ℝ) • lft (p.machine (ω t)) (ξ t) k - fun a => p.φ k (data (ω t) (ξ t) a))
        (√(n t : ℝ) • lft (p.machine (ω t)) (ξ t) k - fun a => p.φ k (data (ω t) (ξ t) a)) ≤ ε := by
    rw [Finset.eventually_all]
    intro k hk
    exact (H.follow k (Finset.mem_range.1 hk)).1.eventually_le_const hε
  obtain ⟨t, h2, h6, h7⟩ := (H.framed.and (h4.and h5)).exists
  obtain ⟨k, hk, h8⟩ := hbad t h2 fun k hk => h6 k (Finset.mem_range.2 hk)
  exact absurd (h7 k (Finset.mem_range.2 hk)) (not_le.2 h8)

end Plan
end Access
#print axioms Access.Plan.lefts_uniform
