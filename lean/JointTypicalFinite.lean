import JointTrialTransfer
import JointFitTransfer
import JointScoreBound
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w z : ι → ℝ} {P : ι → ι → ℝ}
    {n d : ℕ → ℕ} {U η τ β p r δ : ℝ}

theorem typical_finset {α : Type} (S : Finset α)
    (F : α → ∀ k, Sample (n k) (d k) → Prop)
    (hf : ∀ i ∈ S, Typically n d (F i)) :
    Typically n d (fun k X => ∀ i ∈ S, F i k X) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [Typically]
  | @insert i S hi ih =>
    apply ((hf i (mem_insert_self _ _)).and
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))).mono
    rintro k X ⟨hx,hy⟩ j hj
    rcases mem_insert.mp hj with rfl|he
    · exact hx
    exact hy _ he

theorem score_bounded (a : Regime n d) :
    Typically n d (fun _ X => ∀ v, ‖v‖ = 1 → |score X v| ≤ 224) := by
  have hδ : 0 < (2:ℝ)^2 := by norm_num
  have h := (exp_dim a hδ).const_mul 8
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ h
  filter_upwards [a.positive] with k hk
  simpa only [show 112*(2:ℝ) = 224 by norm_num,neg_mul,mul_comm ((2:ℝ)^2)] using
    score_uniform_bound hk.1 hk.2 le_rfl

omit [Fintype ι] in
theorem Persistent.meets (a : Persistent n d P z) (hη : 0 < η)
    {F : ∀ k, Sample (n k) (d k) → Prop} (hf : Typically n d F) :
    ∃ k X, F k X ∧ achieves P z η X := by
  by_contra! h
  apply a η hη
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hf
  exact fun k => measureReal_mono fun X hx hx' => h k X hx' hx

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.score_bounded
