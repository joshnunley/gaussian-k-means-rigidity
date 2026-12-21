import JointRegionChain
open Finset
noncomputable section
namespace Lloyd.Joint

variable {E : Type} [MetricSpace E] {f : ℝ → E} {L h : ℝ}

/-- The supremum of the lengths of inscribed polygonal lines is
at most L. Parameters range over the closed unit interval. -/
def LengthLe (f : ℝ → E) (L : ℝ) : Prop :=
  ∀ (t : ℕ → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
    ∀ m : ℕ, (∑ k ∈ range m, dist (f (t k)) (f (t (k+1)))) ≤ L

theorem next_point (hf : ContinuousOn f (Set.Icc 0 1)) (hh : 0 < h)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ y ∈ Set.Icc x (1:ℝ), dist (f x) (f y) ≤ h ∧
      (y < 1 → dist (f x) (f y) = h) := by
  rcases le_or_gt (dist (f x) (f 1)) h with he|he
  · exact ⟨1,⟨hx.2,le_rfl⟩,he,fun hy => (lt_irrefl _ hy).elim⟩
  have hc : ContinuousOn (fun t => dist (f x) (f t)) (Set.Icc x (1:ℝ)) := by
    exact (continuous_const.dist continuous_id).comp_continuousOn
      (hf.mono (Set.Icc_subset_Icc hx.1 le_rfl))
  obtain ⟨y,hy,he'⟩ := intermediate_value_Icc hx.2 hc
    (show h ∈ Set.Icc (dist (f x) (f x)) (dist (f x) (f 1)) from
      ⟨by rw [dist_self];exact hh.le,he.le⟩)
  exact ⟨y,hy,he'.le,fun _ => he'⟩

/-- A bounded length and continuity alone suffice to sample this
many chords, padding by the last endpoint as needed. -/
theorem sample_curve (hf : ContinuousOn f (Set.Icc 0 1)) (hc : LengthLe f L) (hh : 0 < h)
    {m : ℕ} (hm : L < m*h) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = 1 ∧ (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ i, dist (f (t i)) (f (t (i+1))) ≤ h := by
  choose g hg hle hlt using next_point hf hh
  let step := fun x : Set.Icc (0:ℝ) 1 =>
    (⟨g x.val x.property,x.property.1.trans (hg _ _).1,(hg _ _).2⟩ : Set.Icc (0:ℝ) 1)
  let y := fun n : ℕ => step^[n] (⟨0,le_rfl,zero_le_one⟩ : Set.Icc (0:ℝ) 1)
  let t := fun n => (y n).val
  have ht (n : ℕ) : t n ∈ Set.Icc (0:ℝ) 1 := (y n).property
  have hs (n : ℕ) : t (n+1) = g (t n) (ht n) := by
    unfold t y
    rw [Function.iterate_succ_apply']
  have hmon : Monotone t := monotone_nat_of_le_succ fun n => by
    rw [hs];exact (hg _ _).1
  refine ⟨t,rfl,?_,ht,fun i => by rw [hs];exact hle _ _⟩
  by_contra hn
  have hu := lt_of_le_of_ne (ht m).2 hn
  have he : ∑ k ∈ range m, dist (f (t k)) (f (t (k+1))) = m*h := by
    calc
      _ = ∑ _ ∈ range m, h := sum_congr rfl fun k hk => by
        have hkm := (hmon (Nat.succ_le_of_lt (mem_range.mp hk))).trans_lt hu
        rw [hs] at hkm ⊢
        exact hlt _ _ hkm
      _ = _ := by simp
  exact hm.not_ge (he.symm.le.trans (hc t hmon ht m))

end Lloyd.Joint
#print axioms Lloyd.Joint.sample_curve
