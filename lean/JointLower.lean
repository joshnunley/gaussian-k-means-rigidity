import JointLowerFixed
import JointFitTransfer
/-! The second assertion of the joint sample theorem. Every target of the region is reached by
algorithms with any number of products tending to infinity, with the exact Gram matrix. -/
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {z : ι → ℝ} {n d : ℕ → ℕ}

theorem Region.list (h : Region P z) {l : ℕ} (hl : Fintype.card ι ≤ l) :
    ∃ v : ι → Space l, listGram v = P := by
  obtain ⟨c,hc,_⟩ := near_factor hl h.unit.sym h.psd (fun _ => (0 : Space l)) (e := 1)
    fun i j => by simpa using h.unit.bound i j
  exact ⟨c,funext fun i => funext fun j => hc i j⟩

/-- For every sequence of product caps tending to infinity there are algorithms within the caps
which return lists with Gram matrix exactly `P`, whenever the dimension permits one, and whose
scores fall below the targets by amounts tending to zero in probability. -/
theorem limited_products (a : Regime n d) (h : Region P z) {cap : ℕ → ℕ}
    (hcap : Tendsto cap atTop atTop) : ∃ A : ∀ k, Algorithm (n k) (d k) ι,
      (∀ k, (A k).products ≤ cap k) ∧
      (∀ k, Fintype.card ι ≤ d k → ∀ X, listGram ((A k).run X) = P) ∧
      ∀ ε > 0, Typically n d (fun k X => ∀ i, z i - score X ((A k).run X i) ≤ ε) := by
  classical
  have hj (j : ℕ) : (0:ℝ) < 1/(j+1) := by positivity
  choose C κ hκ D hA using fun j : ℕ => fixed_algorithm h (hj j) (hj j)
  let good (k j : ℕ) : Prop := 0 < n k ∧ D j ≤ d k ∧ √(d k/n k : ℝ) ≤ κ j ∧ C j ≤ cap k
  have hratio : Tendsto (fun k => √(d k/n k : ℝ)) atTop (𝓝 0) := by
    have h := (a.ratio.inv_tendsto_atTop).sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr fun k => by simp [inv_div]
  have hgood (j : ℕ) : ∀ᶠ k in atTop, good k j := by
    filter_upwards [a.positive,a.dim.eventually_ge_atTop (D j),
      hratio.eventually_le_const (hκ j),hcap.eventually_ge_atTop (C j)] with k h₁ h₂ h₃ h₄
    exact ⟨h₁.1,h₂,h₃,h₄⟩
  let J (k : ℕ) : ℕ := Nat.findGreatest (good k) k
  have key (k : ℕ) : ∃ A : Algorithm (n k) (d k) ι, A.products ≤ cap k ∧
      (Fintype.card ι ≤ d k → ∀ X, listGram (A.run X) = P) ∧
      (good k (J k) → (dataLaw (n k) (d k)).real {X | ∃ i, 1/((J k:ℕ)+1:ℝ) <
        z i - score X (A.run X i)} ≤ 1/((J k:ℕ)+1:ℝ)) := by
    by_cases hg : good k (J k)
    · obtain ⟨A,h₁,h₂,h₃⟩ := hA (J k) (n k) (d k) hg.1 hg.2.1 hg.2.2.1
      exact ⟨A,h₁.trans hg.2.2.2,fun _ => h₂,fun _ => h₃⟩
    by_cases hd : Fintype.card ι ≤ d k
    · obtain ⟨v,hv⟩ := h.list hd
      exact ⟨Algorithm.fixed _ _ v,by simp [Algorithm.products,Algorithm.fixed],
        fun _ _ => hv,fun h => absurd h hg⟩
    · exact ⟨Algorithm.fixed _ _ fun _ => 0,by simp [Algorithm.products,Algorithm.fixed],
        fun h => absurd h hd,fun h => absurd h hg⟩
  choose A h₁ h₂ h₃ using key
  refine ⟨A,h₁,h₂,fun ε hε => ?_⟩
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun k => hb.trans_le measureReal_nonneg,
    fun b hb => ?_⟩
  obtain ⟨j,hj'⟩ := exists_nat_one_div_lt (lt_min hε hb)
  filter_upwards [hgood j,eventually_ge_atTop j] with k hk hjk
  have hJ : j ≤ J k := Nat.le_findGreatest hjk hk
  have hle : 1/((J k:ℕ)+1:ℝ) ≤ 1/((j:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hJ)
  refine lt_of_le_of_lt (measureReal_mono ?_) ((h₃ k (Nat.findGreatest_spec hjk hk)).trans_lt
    ((hle.trans_lt hj').trans_le (min_le_right _ _)))
  intro X hX
  rw [Set.mem_ofPred_eq,not_forall] at hX
  obtain ⟨i,hi⟩ := hX
  exact ⟨i,((hle.trans_lt hj').trans_le (min_le_left _ _)).trans (not_le.1 hi)⟩

/-- The lower half of the joint sample theorem. -/
theorem lower (a : Regime n d) : Lower n d := by
  intro m P z h η hη
  obtain ⟨A,_,h₂,h₃⟩ := limited_products a h tendsto_id
  refine (h₃ η hη).mono_ev ?_
  filter_upwards [a.dim.eventually_ge_atTop (m+1)] with k hk X hX
  have hG := h₂ k (by simpa using hk) X
  refine ⟨(A k).run X,fun i => ?_,hG,hX⟩
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [←real_inner_self_eq_norm_sq,one_pow]
  exact (congrFun (congrFun hG i) i).trans (h.unit.diag i)

end Lloyd.Joint
#print axioms Lloyd.Joint.limited_products
#print axioms Lloyd.Joint.lower
