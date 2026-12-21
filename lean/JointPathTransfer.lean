import JointTypical
open Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ} {P Q : ∀ k, Sample (n k) (d k) → Prop}

def Upper (n d : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∀ η : ℝ, 0 < η → Typically n d (fun k X =>
    ∀ V : Fin (m+1) → Space (d k), (∀ i, ‖V i‖ = 1) →
      NearRegion (listGram V) (score X ∘ V) η)

def Lower (n d : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (P : Fin (m+1) → Fin (m+1) → ℝ) (z : Fin (m+1) → ℝ),
    Region P z → ∀ η : ℝ, 0 < η → Typically n d (fun _ X => Hits (score X) P z η)

variable {b ε : ℝ}

theorem exclusion_uniform (hb : 0 < b) (hb' : b < 1) :
    ∃ c > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n d : ℕ → ℕ, Upper n d → Typically n d (fun _ X => ¬ShortPath (score X) b ε (exp (c/√ε))) := by
  obtain ⟨c,hc,ε₀,h₀,h⟩ := path_witness hb hb'
  refine ⟨c,hc,ε₀,h₀,fun ε he he' n d a => ?_⟩
  obtain ⟨m,η,hη,hp⟩ := h ε he he'
  apply (a m η hη).mono
  intro k X hX hγ
  obtain ⟨V,hV,hc'⟩ := hp _ _ hγ
  exact hc' (hX V hV)

theorem construction_uniform :
    ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ n d : ℕ → ℕ, Lower n d → Regime n d → Typically n d (fun _ X => ShortPath (score X) 0 ε (exp (C/√ε))) := by
  obtain ⟨C,hC,h⟩ := path_target
  refine ⟨C,hC,fun ε he he' n d a hr => ?_⟩
  obtain ⟨r,hδ,hm⟩ := hr.modulus (show 0 < ε/2 by positivity)
  obtain ⟨m,P,z,hz,hp⟩ := h ε he he' r hδ
  apply ((a m P z hz (ε/4) (by positivity)).and hm).mono
  exact fun _ _ hx => hp _ _ hx.1 hx.2 0 le_rfl

theorem ShortPath.weaken {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {s L L' : ℝ} (h : ShortPath F b ε L) (hb : b ≤ s) (hl : L ≤ L') :
    ShortPath F s ε L' := by
  obtain ⟨γ,hγ,hL,hg,he⟩ := h
  exact ⟨γ,hγ,fun t ht hu m => (hL t ht hu m).trans hl,hg,he.trans hb⟩

def PathBounds (b : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ n d : ℕ → ℕ, Regime n d → Upper n d → Lower n d → Typically n d (fun _ X =>
      (¬ShortPath (score X) b ε (exp (c/√ε))) ∧ ShortPath (score X) b ε (exp (C/√ε)))

/-- Transfer from both joint feasibility assertions. The modulus
for the actual high-sample Gaussian law is proved independently. -/
theorem transfer_paths (hb : 0 < b) (hb' : b < 1) : PathBounds b := by
  obtain ⟨c,hc,ε₀,h₀,h⟩ := exclusion_uniform hb hb'
  obtain ⟨C,hC,h'⟩ := construction_uniform
  refine ⟨c,C+c,hc,by linarith,min ε₀ 1,by positivity,fun ε he he' n d hr hu hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he'
  apply (h ε he h₁ n d hu).and
  apply (h' ε he h₂ n d hl hr).mono
  exact fun _ _ hγ => hγ.weaken hb.le
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)))

end Lloyd.Joint
#print axioms Lloyd.Joint.transfer_paths
