import JointConvex
import JointAngleTransfer
import JointListObstruction
import Mathlib.Topology.EMetricSpace.BoundedVariation
/-! The joint sample theorems without conditional hypotheses. The only assumption on the
dimensions is `Regime n d`, where `d` and `n/d` tend to infinity. -/
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ}

/-- The region as a set of pairs of a Gram matrix and a score vector. -/
def regionSet (m : ℕ) : Set ((Fin (m+1) → Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)) :=
  {p | Region p.1 p.2}

/-- **Simultaneous gains.** All lists are uniformly close to the region. Every point of the region
is reached with the exact Gram matrix within any product caps tending to infinity. At a fixed Gram
matrix the lower targets form a convex set. -/
theorem simultaneous_gains (a : Regime n d) (m : ℕ) :
    (∀ η > 0, Typically n d (fun k X => ∀ V : Fin (m+1) → Space (d k), (∀ i, ‖V i‖ = 1) →
      Metric.infDist (listGram V,fun i => score X (V i)) (regionSet m) ≤ η)) ∧
    (∀ P z, Region P z → ∀ cap : ℕ → ℕ, Tendsto cap atTop atTop →
      ∃ A : ∀ k, Algorithm (n k) (d k) (Fin (m+1)), (∀ k, (A k).products ≤ cap k) ∧
        (∀ k, m+1 ≤ d k → ∀ X, listGram ((A k).run X) = P) ∧
        ∀ ε > 0, Typically n d (fun k X => ∀ i, z i - score X ((A k).run X i) ≤ ε)) ∧
    ∀ P : Fin (m+1) → Fin (m+1) → ℝ, Convex ℝ {z | Region P z} := by
  refine ⟨fun η hη => (upper a m η hη).mono fun k X hX V hV => ?_,fun P z h cap hcap => ?_,
    region_convex⟩
  · obtain ⟨Q,y,hy,hg,hz⟩ := hX V hV
    have hm : (Q,fun i => min (y i) (score X (V i))) ∈ regionSet m :=
      hy.down fun i => min_le_left _ _
    refine (Metric.infDist_le_dist_of_mem hm).trans ?_
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff hη.le).2 fun i => (dist_pi_le_iff hη.le).2 fun j => ?_)
      ((dist_pi_le_iff hη.le).2 fun i => ?_)
    · rw [dist_comm,Real.dist_eq];exact hg i j
    · have h := hz i
      rw [Function.comp_apply] at h
      change dist (score X (V i)) (min (y i) (score X (V i))) ≤ η
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
      rcases min_cases (y i) (score X (V i)) with ⟨h',_⟩|⟨h',_⟩ <;> rw [h'] <;> linarith
  · obtain ⟨A,h₁,h₂,h₃⟩ := limited_products a h hcap
    exact ⟨A,h₁,fun k hk => h₂ k (by simpa using hk),h₃⟩

/-- The best score converges in probability to `M`. -/
theorem best_score (a : Regime n d) {η : ℝ} (hη : 0 < η) :
    Typically n d (fun k X => |sSup (score X '' {v : Space (d k) | ‖v‖ = 1}) - M| ≤ η) := by
  refine (transfer_ceiling (upper a) (lower a) hη).mono ?_
  rintro k X ⟨h₁,v,hv,h₂⟩
  have hb : BddAbove (score X '' {v : Space (d k) | ‖v‖ = 1}) := by
    refine ⟨M+η,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact h₁ w hw
  have h₃ : score X v ≤ sSup (score X '' {v : Space (d k) | ‖v‖ = 1}) := le_csSup hb ⟨v,hv,rfl⟩
  have h₄ : sSup (score X '' {v : Space (d k) | ‖v‖ = 1}) ≤ M+η := by
    refine csSup_le ⟨_,v,hv,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact h₁ w hw
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- `P` is the limit in probability of the Gram matrices of lists, chosen with full access to the
sample, whose scores all converge in probability to `M`. -/
def Arises (n d : ℕ → ℕ) {m : ℕ} (P : Fin (m+1) → Fin (m+1) → ℝ) : Prop :=
  ∃ V : ∀ k, Sample (n k) (d k) → Fin (m+1) → Space (d k),
    (∀ᶠ k in atTop, ∀ X i, ‖V k X i‖ = 1) ∧
    (∀ η > 0, Typically n d (fun k X => ∀ i j, |⟪V k X i,V k X j⟫ - P i j| ≤ η)) ∧
    ∀ η > 0, Typically n d (fun k X => ∀ i, |score X (V k X i) - M| ≤ η)

/-- **Angles at maximal gain.** The limiting Gram matrices are the signed hierarchies. -/
theorem optimal_angles (a : Regime n d) {m : ℕ} (P : Fin (m+1) → Fin (m+1) → ℝ) :
    Arises n d P ↔ UnitData P ∧ Hierarchy P := by
  constructor
  · rintro ⟨V,hV,hg,hs⟩
    refine (transfer_angles (upper a) (lower a)).1 fun η hη => ?_
    refine ((hg η hη).and (hs η hη)).mono_ev ?_
    filter_upwards [hV] with k hk X hX
    exact ⟨V k X,hk X,hX.1,fun i => by rw [abs_sub_comm];exact hX.2 i⟩
  · intro h
    obtain ⟨A,_,h₂,h₃⟩ := limited_products a (optimal_region.2 h) tendsto_id
    have hk := a.dim.eventually_ge_atTop (m+1)
    have hu : ∀ᶠ k in atTop, ∀ X i, ‖(A k).run X i‖ = 1 := by
      filter_upwards [hk] with k hk X i
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [←real_inner_self_eq_norm_sq,one_pow]
      exact (congrFun (congrFun (h₂ k (by simpa using hk) X) i) i).trans (h.1.diag i)
    refine ⟨fun k => (A k).run,hu,fun η hη => ?_,fun η hη => ?_⟩
    · refine (h₃ η hη).mono_ev ?_
      filter_upwards [hk] with k hk X _ i j
      have := congrFun (congrFun (h₂ k (by simpa using hk) X) i) j
      rw [listGram] at this
      rw [this,sub_self,abs_zero]
      exact hη.le
    · refine ((h₃ η hη).and ((upper a).ceiling hη)).mono_ev ?_
      filter_upwards [hu] with k hk X hX i
      exact abs_le.2 ⟨by linarith [hX.1 i],by linarith [hX.2 _ (hk X i)]⟩

/-- Every such matrix is imposed exactly by algorithms within any product caps tending to
infinity. -/
theorem optimal_construction (a : Regime n d) {m : ℕ} {P : Fin (m+1) → Fin (m+1) → ℝ}
    (h : UnitData P ∧ Hierarchy P) {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    ∃ A : ∀ k, Algorithm (n k) (d k) (Fin (m+1)), (∀ k, (A k).products ≤ cap k) ∧
      (∀ k, m+1 ≤ d k → ∀ X, listGram ((A k).run X) = P) ∧
      ∀ ε > 0, Typically n d (fun k X => ∀ i, M - score X ((A k).run X i) ≤ ε) :=
  (simultaneous_gains a m).2.1 P _ (optimal_region.2 h) cap hcap

/-- The rounding of all lists of near-optimal directions to signed hierarchies, simultaneously for
all finite sizes and all deficits between a fixed positive floor and an absolute ceiling. -/
theorem optimal_rounding : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ξ : ℝ, 0 < ξ → ∀ n d : ℕ → ℕ,
    Regime n d → Typically n d (fun k X => ∀ ε : ℝ, ξ ≤ ε → ε ≤ ε₀ → ∀ m : ℕ,
      ∀ V : Fin (m+1) → Space (d k), (∀ i, ‖V i‖ = 1) → (∀ i, M-score X (V i) ≤ ε) →
        RoundedAt (listGram V) (C*((Nat.clog 2 (m+1):ℝ)+2)*ε^(1/6:ℝ))) := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := transfer_rounding
  exact ⟨C,hC,ε₀,h₀,fun ξ hξ n d a => h ξ hξ n d (upper a)⟩

/-- Curves on the unit sphere with endpoint absolute inner product at most `b` and score at least
`M - ε` everywhere. -/
def GoodPaths {n d : ℕ} (X : Sample n d) (b ε : ℝ) : Set (ℝ → Space d) :=
  {γ | ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ t‖ = 1 ∧ M-ε ≤ score X (γ t)) ∧ |⟪γ 0,γ 1⟫| ≤ b}

/-- The infimum of the lengths of these curves. It is infinite if there is no rectifiable one. -/
def goodLength {n d : ℕ} (X : Sample n d) (b ε : ℝ) : ℝ≥0∞ :=
  ⨅ γ ∈ GoodPaths X b ε, eVariationOn γ (Set.Icc 0 1)

theorem length_variation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ → E} {L : ℝ} (hL : 0 ≤ L) :
    LengthLe f L ↔ eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal L := by
  have hs (t : ℕ → ℝ) (m : ℕ) : ∑ k ∈ Finset.range m, edist (f (t (k+1))) (f (t k)) =
      ENNReal.ofReal (∑ k ∈ Finset.range m, dist (f (t k)) (f (t (k+1)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
    exact Finset.sum_congr rfl fun k _ => by rw [edist_dist,dist_comm]
  constructor
  · intro h
    refine iSup_le fun p => ?_
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (h p.2.1 p.2.2.1 p.2.2.2 p.1)
  · intro h t ht hu m
    have := (eVariationOn.sum_le (f := f) (n := m) ht hu).trans h
    rwa [hs,ENNReal.ofReal_le_ofReal_iff hL] at this

/-- **Length of good paths.** -/
theorem good_length {b : ℝ} (hb : 0 < b) (hb' : b < 1) : ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n d : ℕ → ℕ, Regime n d →
      Typically n d (fun _ X => ENNReal.ofReal (exp (c/√ε)) ≤ goodLength X b ε ∧
        goodLength X b ε ≤ ENNReal.ofReal (exp (C/√ε))) := by
  obtain ⟨c,C,hc,hC,ε₀,h₀,h⟩ := transfer_paths hb hb'
  refine ⟨c,C,hc,hC,ε₀,h₀,fun ε he he' n d a => (h ε he he' n d a (upper a) (lower a)).mono ?_⟩
  rintro k X ⟨h₁,h₂⟩
  constructor
  · refine le_iInf₂ fun γ hγ => ?_
    by_contra! hlt
    exact h₁ ⟨γ,hγ.1,(length_variation (exp_pos _).le).2 hlt.le,
      fun t ht => ⟨(hγ.2.1 t ht).1,by linarith [(hγ.2.1 t ht).2]⟩,hγ.2.2⟩
  · obtain ⟨γ,hγ,hL,hs,hi⟩ := h₂
    exact (iInf₂_le γ ⟨hγ,fun t ht => ⟨(hs t ht).1,by linarith [(hs t ht).2]⟩,hi⟩).trans
      ((length_variation (exp_pos _).le).1 hL)

/-- **Dependence on the list size.** At a fixed deficit some near-optimal lists of many directions
stay far from every signed hierarchy. -/
theorem size_matters : ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n d : ℕ → ℕ, Regime n d →
    Typically n d (fun _ X => ∀ ρ : ℝ, 0 < ρ → ∀ m : ℕ, exp (C/√ε) < m*ρ →
      FarList m (score X) ε ρ) := by
  obtain ⟨C,hC,h⟩ := transfer_obstruction
  exact ⟨C,hC,fun ε h₀ h₁ n d a => h ε h₀ h₁ n d (lower a) a⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.size_matters
#print axioms Lloyd.Joint.simultaneous_gains
#print axioms Lloyd.Joint.best_score
#print axioms Lloyd.Joint.optimal_angles
#print axioms Lloyd.Joint.optimal_construction
#print axioms Lloyd.Joint.optimal_rounding
#print axioms Lloyd.Joint.good_length
