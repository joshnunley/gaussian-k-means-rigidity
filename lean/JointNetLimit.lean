import JointNetScales
open MeasureTheory Real Finset Filter Topology
noncomputable section
namespace Lloyd.Joint
namespace Cover
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

variable {S : ℕ → Finset E} {F : E → ℝ}

def Checks (S : ℕ → Finset E) (F : E → ℝ) (r L : ℝ) : Prop :=
  Good F (S 0) (S 0) (3*rad r 0) (scale L 0) ∧
  ∀ i, Good F (S i) (S (i+1)) (3*rad r i) (scale L i)

theorem tracking (hr : 0 < r) (hl : 1 ≤ L) (a : Checks S F r L)
    (hc : Continuous F) (hs : ∀ i, Net A (rad r i) d (S i)) {x : E} (hx : x ∈ A) :
    ∃ y ∈ S 0, dist x y ≤ r ∧ |F x - F y| ≤ cost r L 0 := by
  choose u hu hd using fun i => (hs i).covers x hx
  have hh (i : ℕ) : |F (u i) - F (u 0)| + cost r L i ≤ cost r L 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : dist (u i) (u (i+1)) ≤ 3*rad r i := by
        have hm := hd (i+1)
        rw [rad_step] at hm
        have hm' := hd i
        rw [dist_comm] at hm'
        linarith only [hm,hm',dist_triangle (u i) x (u (i+1)),rad_pos hr i]
      have hv := a.2 i (u i) (hu i) (u (i+1)) (hu (i+1)) he
      rw [abs_sub_comm] at hv
      linarith only [ih,hv,cost_step r L i,abs_sub_le (F (u (i+1))) (F (u i)) (F (u 0))]
  have hlim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun i => dist_nonneg)
      (fun i => (dist_comm _ _).le.trans (hd i)) (rad_lim r)
  refine ⟨u 0,hu 0,(hd 0).trans_eq (rad_zero _),?_⟩
  apply le_of_tendsto (((hc.tendsto x).comp hlim).sub_const (F (u 0))).abs
  filter_upwards with i
  have hp := rad_pos hr i
  have hl' : 0 < L := by linarith
  have hm : 0 ≤ cost r L i := by unfold cost;positivity
  exact (le_add_of_nonneg_right hm).trans (hh i)

theorem modulus (hr : 0 < r) (hl : 1 ≤ L) (a : Checks S F r L)
    (hc : Continuous F) (hs : ∀ i, Net A (rad r i) d (S i)) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r → |F x-F y| ≤ 108*r*L := by
  intro x hx y hy hd
  obtain ⟨p,hp,hpx,h₁⟩ := tracking hr hl a hc hs hx
  obtain ⟨q,hq,hqy,h₂⟩ := tracking hr hl a hc hs hy
  have h₃ := a.1 p hp q hq (by
    rw [rad_zero]
    rw [dist_comm] at hpx
    linarith only [dist_triangle p x q,dist_triangle x y q,hpx,hqy,hd])
  rw [abs_sub_comm] at h₂
  simp only [cost,scale,rad_zero,Nat.cast_zero,add_zero] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hl hr.le,
    abs_sub_le (F x) (F p) (F y),abs_sub_le (F p) (F q) (F y)]

end Cover
end Lloyd.Joint
#print axioms Lloyd.Joint.Cover.modulus
