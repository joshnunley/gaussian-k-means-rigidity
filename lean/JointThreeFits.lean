import JointThreeFitsUpper
import JointSampleTheorems
/-! The theorem on three fits. -/
open Finset Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ}

/-- **Three fits, lower bound for the deficit.** For every small fixed `ε` the bound holds with
probability tending to one for all triples of unit vectors with scores at least `M-ε`. The labels
`i`, `j`, `l` name the pairs in the order of the absolute sign correlations. -/
theorem three_fits_necessary {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ),
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n d : ℕ → ℕ, Regime n d →
      Typically n d (fun k X => ∀ V : Fin 3 → Space (d k), (∀ i, ‖V i‖ = 1) → (∀ i, M-ε ≤ score X (V i)) →
        ∀ i j l, |K ⟪V j,V l⟫| ∈ Set.Icc α β → |K ⟪V j,V l⟫| ≤ |K ⟪V i,V l⟫| →
          |K ⟪V i,V l⟫| ≤ |K ⟪V i,V j⟫| →
            (|K ⟪V i,V j⟫|-|K ⟪V j,V l⟫|)*(|K ⟪V i,V l⟫|-|K ⟪V j,V l⟫|)^2 ≤ C*ε) := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := three_fits_bound hα hβ
  exact ⟨C,hC,ε₀,h₀,fun ε hε hε₀ n d a => h ε hε hε₀ n d (upper a)⟩

/-- **Three fits, attainability.** Prescribed correlations in the interval with a small lower gap are
attained exactly within every product budget tending to infinity. -/
theorem three_fits_sufficient {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : ∃ C > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ x y z : ℝ, α ≤ z → z ≤ y → y ≤ x → x ≤ β → y-z ≤ δ →
      ∀ n d : ℕ → ℕ, Regime n d → ∀ cap : ℕ → ℕ, Tendsto cap atTop atTop →
        ∃ A : ∀ k, Algorithm (n k) (d k) (Fin 3), (∀ k, (A k).products ≤ cap k) ∧
          (∀ k, 3 ≤ d k → ∀ X, (∀ i, ‖(A k).run X i‖ = 1) ∧ K ⟪(A k).run X 0,(A k).run X 1⟫ = x ∧
            K ⟪(A k).run X 0,(A k).run X 2⟫ = y ∧ K ⟪(A k).run X 1,(A k).run X 2⟫ = z) ∧
          ∀ η > 0, Typically n d (fun k X => ∀ i,
            M-C*((x-z)*(y-z)^2)-η ≤ score X ((A k).run X i)) := by
  obtain ⟨C,hC,δ,hδ,h⟩ := triple_attained hα hβ
  refine ⟨C,hC,δ,hδ,fun x y z h₁ h₂ h₃ h₄ h₅ n d a cap hcap => ?_⟩
  obtain ⟨P,hx,hy,hz,hP⟩ := h x y z h₁ h₂ h₃ h₄ h₅
  obtain ⟨A,hA,hG,hs⟩ := limited_products a hP hcap
  refine ⟨A,hA,fun k hk X => ?_,fun η hη => (hs η hη).mono fun k X hX i => ?_⟩
  · have e (i j : Fin 3) : ⟪(A k).run X i,(A k).run X j⟫ = P i j :=
      congrFun (congrFun (hG k (by rwa [Fintype.card_fin]) X) i) j
    refine ⟨fun i => ?_,by rw [e]; exact hx,by rw [e]; exact hy,by rw [e]; exact hz⟩
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [←real_inner_self_eq_norm_sq,one_pow,e]; exact hP.unit.diag i
  · have : M-C*((x-z)*(y-z)^2)-score X ((A k).run X i) ≤ η := hX i
    linarith

end Lloyd.Joint
#print axioms Lloyd.Joint.three_fits_necessary
#print axioms Lloyd.Joint.three_fits_sufficient
