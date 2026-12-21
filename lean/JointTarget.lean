import JointTypicalFinite
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {P : ι → ι → ℝ}
    {n d : ℕ → ℕ} {U η τ β p r δ : ℝ}
abbrev Target (ι : Type) := (ι → ι → ℝ) × (ι → ℝ)

variable {e : ℝ}

def observed {n d : ℕ} (X : Sample n d) (V : ι → Space d) : Target ι :=
  (listGram V, score X ∘ V)

theorem observed_bound {n d : ℕ} {X : Sample n d} (hx : ∀ v, ‖v‖ = 1 → |score X v| ≤ 224)
    {V : ι → Space d} (hv : ∀ i, ‖V i‖ = 1) :
    observed X V ∈ Metric.closedBall (0 : Target ι) 224 := by
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  simp only [observed,Prod.fst_zero,Prod.snd_zero,dist_zero_right]
  have hp : (0:ℝ) ≤ 224 := by norm_num
  rw [pi_norm_le_iff_of_nonneg hp,pi_norm_le_iff_of_nonneg hp]
  constructor
  · intro i
    rw [pi_norm_le_iff_of_nonneg hp]
    intro j
    rw [Real.norm_eq_abs]
    exact (cross_bound hv hv i j).trans (by norm_num)
  exact fun i => (Real.norm_eq_abs _).le.trans (hx _ (hv i))

theorem observed_near {n d : ℕ} {X : Sample n d} {V : ι → Space d} {T : Target ι}
    (h : dist (observed X V) T ≤ e) :
    (∀ i j, |listGram V i j - T.1 i j| ≤ e) ∧ (∀ i, |score X (V i)-T.2 i| ≤ e) := by
  rw [Prod.dist_eq,max_le_iff] at h
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · rw [←Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans h.1)
  rw [←Real.dist_eq]
  exact (dist_le_pi_dist _ _ i).trans h.2

def LocalTest (T : Target ι) (e r : ℝ) {n d : ℕ} (X : Sample n d) :=
  ∀ V : ι → Space d, (∀ i, ‖V i‖ = 1) → dist (observed X V) T < r →
    NearRegion (listGram V) (score X ∘ V) e

theorem test_exists (h : ∀ (P : ι → ι → ℝ) z, Persistent n d P z → Region P z)
    (he : 0 < e) (T : Target ι) :
    ∃ r > (0:ℝ), Typically n d (fun _ X => LocalTest T e r X) := by
  by_cases hp : Persistent n d T.1 T.2
  · refine ⟨e,he,?_⟩
    have hx (k : ℕ) (X : Sample (n k) (d k)) : LocalTest T e e X := by
      intro V hv hV
      obtain ⟨hg,hs⟩ := observed_near hV.le
      refine ⟨T.1,T.2,h _ _ hp,fun i j => ?_,fun i => (le_abs_self _).trans (hs i)⟩
      rw [abs_sub_comm];exact hg _ _
    simp [Typically,hx]
  unfold Persistent at hp
  push Not at hp
  obtain ⟨r,hr,ha⟩ := hp
  refine ⟨r,hr,squeeze_zero (fun _ => measureReal_nonneg) ?_ ha⟩
  intro k
  refine measureReal_mono ?_
  intro X hX
  by_contra hb
  apply hX
  intro V hv hV
  obtain ⟨hg,hs⟩ := observed_near hV.le
  exact (hb ⟨V,⟨hv,hg⟩,fun i => by linarith only [(abs_le.mp (hs i)).1]⟩).elim

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.test_exists
