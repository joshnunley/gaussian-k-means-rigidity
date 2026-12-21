import JointUniformScore
open Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ} {P Q : ∀ k, Sample (n k) (d k) → Prop}

/-- All sequences of dimensions and sample sizes in the high-sample limit. -/
structure Regime (n d : ℕ → ℕ) : Prop where
  dim : Tendsto d atTop atTop
  ratio : Tendsto (fun k => (n k:ℝ)/d k) atTop atTop

theorem Regime.positive (a : Regime n d) : ∀ᶠ k in atTop, 0 < n k ∧ 0 < d k := by
  filter_upwards [a.dim.eventually (eventually_gt_atTop 0),
    a.ratio.eventually (eventually_gt_atTop 0)] with k hd he
  exact ⟨Nat.pos_of_ne_zero (by intro h;simp [h] at he),hd⟩

/-- Outer probability of failure tends to zero. -/
def Typically (n d : ℕ → ℕ) (P : ∀ k, Sample (n k) (d k) → Prop) :=
  Tendsto (fun k => (dataLaw (n k) (d k)).real {X | ¬P k X}) atTop (𝓝 0)

theorem Typically.mono_ev (hp : Typically n d P)
    (h : ∀ᶠ k in atTop, ∀ X, P k X → Q k X) : Typically n d Q := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hp
  filter_upwards [h] with k hk
  exact measureReal_mono (fun X hn hp' => hn (hk X hp'))

theorem Typically.mono (hp : Typically n d P) (h : ∀ k X, P k X → Q k X) :
    Typically n d Q := hp.mono_ev (Eventually.of_forall h)

theorem Typically.and (hp : Typically n d P) (hq : Typically n d Q) :
    Typically n d (fun k X => P k X ∧ Q k X) := by
  unfold Typically at *
  have ht := hp.add hq
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) ht
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro X h
  exact not_and_or.mp h

theorem Typically.eventually_exists (hp : Typically n d P) :
    ∀ᶠ k in atTop, ∃ X, P k X := by
  filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with k hk
  by_contra! hn
  have he : {X | ¬P k X} = Set.univ := Set.eq_univ_of_forall hn
  simp only [he,probReal_univ,lt_self_iff_false] at hk

theorem Typically.exists (hp : Typically n d P) : ∃ k X, P k X := hp.eventually_exists.exists

theorem Regime.modulus (a : Regime n d) {τ : ℝ} (ht : 0 < τ) :
    ∃ r > (0:ℝ), Typically n d (fun _ X => Arc.Modulus (score X) r τ) := by
  obtain ⟨r,hr,hm⟩ := score_modulus ht
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp a.dim
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul 6
  rw [mul_zero] at he
  refine ⟨r,hr,squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ he⟩
  filter_upwards [a.positive] with k hk
  exact hm _ _ hk.1 hk.2

end Lloyd.Joint
#print axioms Lloyd.Joint.Regime.modulus
