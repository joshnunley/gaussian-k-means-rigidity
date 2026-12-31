import JointWalk
/-! Walks with constant directions. The gain is the increase of the potential up to the misalignment
of the feature increments and an arbitrarily small error. -/
open Finset Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

theorem upper_area {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    potential y-potential x ≤ D y*(y-x) := by
  rw [potential_sub hx hxy hy.le]
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hxy (D_int hx hxy hy.le)
    (intervalIntegrable_const (c := D y)) (fun _ hz => D_mono (hx.trans hz.1.le) hz.2.le hy)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi

theorem potential_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : potential x ≤ potential y := by
  have h₁ := lower_area hx hxy hy
  have h₂ := mul_nonneg (D_nonneg x) (sub_nonneg.mpr hxy)
  linarith

theorem potential_left {y η : ℝ} (hy₀ : 0 < y) (hy : y ≤ 1) (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ x, 0 ≤ x → x ≤ y → y-ρ ≤ x → potential y-potential x ≤ η := by
  have hc : ContinuousOn potential (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff' (μ := volume) (a := (0:ℝ)) (b := 1)).mp (D_int le_rfl zero_le_one le_rfl))
  have h₁ := hc y (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hy₀.le,hy⟩)
  obtain ⟨ρ,hρ,h₂⟩ := Metric.continuousWithinAt_iff.mp h₁ η hη
  refine ⟨ρ/2,by positivity,fun x hx hxy hρx => ?_⟩
  have h₃ := h₂ (x := x) (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx,hxy.trans hy⟩) (by
    rw [Real.dist_eq,abs_of_nonpos (by linarith)]; linarith)
  rw [Real.dist_eq] at h₃
  linarith [(abs_lt.mp h₃).1]

/-- The increment of the kernel over a step dominates the density. -/
theorem step_gain {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hy : x+h ≤ 1) : h*D x ≤ √(h*(K (x+h)-K x)) := by
  refine le_sqrt_of_sq_le ?_
  have h₁ := kernel_lower hx (by linarith : x ≤ x+h) hy
  rw [mul_pow,D_sq]
  rw [add_sub_cancel_left] at h₁
  nlinarith

/-- The Riemann sum with one missing step at the end. -/
theorem step_sum {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) : ∀ m : ℕ, u+(m+1:ℕ)*h ≤ 1 → u+(m:ℝ)*h < 1 →
    potential (u+m*h)-potential u ≤ ∑ n ∈ range (m+1), √(h*(K (u+(n+1:ℕ)*h)-K (u+(n:ℝ)*h))) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_self]
    exact sum_nonneg fun _ _ => sqrt_nonneg _
  | succ m ih =>
    intro h₁ h₂
    push_cast at h₁ h₂
    have h₃ := ih (by push_cast; linarith) (by linarith)
    have hm : 0 ≤ (m:ℝ)*h := by positivity
    have h₄ := upper_area (x := u+m*h) (y := u+(m+1)*h) (by linarith) (by linarith) h₂
    have h₅ := step_gain (x := u+(m+1)*h) (h := h) (by linarith) hh (by linarith)
    rw [sum_range_succ]
    push_cast at h₃ ⊢
    have e₁ : u+(m+1)*h-(u+m*h) = h := by ring
    have e₂ : u+(m+1)*h+h = u+(m+1+1)*h := by ring
    rw [e₁] at h₄
    rw [e₂] at h₅
    linarith

/-- **Straight walks.** The outputs move in the fixed directions `w`. The features use directions
which may change with the step and keep at least the fraction `1-κ` of the pairing. -/
theorem segment {ι : Type} {r : ℕ} {P : ι → ι → ℝ} {w : ι → Space r} {u v κ : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (hκ : κ ≤ 1) (hκ₀ : 0 ≤ κ)
    (hs : ∀ x h : ℝ, 0 ≤ x → 0 < h → x+h ≤ v-u → ∃ w' : ι → Space r,
      (∀ i j, (K (u+x+h)-K (u+x))*⟪w' i,w' j⟫ =
        K (P i j+(x+h)*⟪w i,w j⟫)-K (P i j+x*⟪w i,w j⟫)) ∧ ∀ i, 1-κ ≤ ⟪w i,w' i⟫)
    {η : ℝ} (hη : 0 < η) : ∃ g : ι → ℝ, Walk r P (fun i j => P i j+(v-u)*⟪w i,w j⟫) g ∧
      ∀ i, (1-κ)*(potential v-potential u)-η ≤ g i := by
  obtain ⟨ρ,hρ,hpot⟩ := potential_left (hu.trans_lt huv) hv hη
  have hl : 0 < v-u := sub_pos.mpr huv
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(v-u)/ρ)
  let N : ℕ := m+2
  have hN : (0:ℝ) < N := by positivity
  let h := (v-u)/N
  have hh : 0 < h := by positivity
  have hNh : (N:ℝ)*h = v-u := by simp only [h]; field_simp
  have hx (n : ℕ) (hn : n < N) : (n:ℝ)*h+h ≤ v-u := by
    rw [←hNh]
    have : ((n+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hn
    push_cast at this; nlinarith
  choose! w' hw₁ hw₂ using fun (n : ℕ) (hn : n < N) =>
    hs ((n:ℝ)*h) h (by positivity) hh (hx n hn)
  let dK : ℕ → ℝ := fun n => K (u+(n+1:ℕ)*h)-K (u+(n:ℝ)*h)
  have hdK (n : ℕ) : 0 ≤ dK n := sub_nonneg.mpr (K_monotone (by push_cast; nlinarith))
  let R : ℕ → ι → Space r := fun n i => if n < N then √h • w i else 0
  let S : ℕ → ι → Space r := fun n i => √(dK n) • w' n i
  have hg (n : ℕ) (hn : n ≤ N) (i j : ι) : gram R n i j = n*h*⟪w i,w j⟫ := by
    have h₁ : gram R n i j = ∑ k ∈ range n, h*⟪w i,w j⟫ := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < N := (mem_range.mp hk).trans_le hn
      simp only [R,if_pos hk',real_inner_smul_left,real_inner_smul_right]
      rw [←mul_assoc,mul_self_sqrt hh.le]
    rw [h₁,sum_const,card_range,nsmul_eq_mul]; ring
  refine ⟨gain R S N,⟨N,R,S,fun n hn i => if_neg (by omega),fun i j => ?_,fun n hn i j => ?_,fun i => rfl⟩,
    fun i => ?_⟩
  · rw [hg N le_rfl,hNh]
  · rw [hg n hn.le,hg (n+1) hn]
    simp only [S,real_inner_smul_left,real_inner_smul_right]
    rw [←mul_assoc,mul_self_sqrt (hdK n)]
    have h₁ := hw₁ n hn i j
    have e₁ : dK n = K (u+(n:ℝ)*h+h)-K (u+(n:ℝ)*h) := by
      simp only [dK]; push_cast; ring_nf
    rw [e₁,h₁]; push_cast; ring_nf
  · have h₁ : gain R S N i = ∑ n ∈ range (m+1), √(h*dK n)*⟪w i,w' n i⟫ := by
      rw [gain,show N = m+1+1 from rfl,sum_range_succ]
      have e₁ : R (m+1+1) i = 0 := if_neg (by omega)
      rw [e₁,inner_zero_left,add_zero]
      refine sum_congr rfl fun n hn => ?_
      have hn' : n+1 < N := by have := mem_range.mp hn; omega
      simp only [R,S,if_pos hn',real_inner_smul_left,real_inner_smul_right]
      rw [sqrt_mul hh.le]; ring
    have h₂ : (1-κ)*∑ n ∈ range (m+1), √(h*dK n) ≤ gain R S N i := by
      rw [h₁,mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hw₂ n (by have := mem_range.mp hn; omega) i) (sqrt_nonneg _)
    have hNm : (N:ℝ) = m+2 := by simp [N]
    rw [hNm] at hNh
    have h₃ := step_sum hu hh.le m (by push_cast; nlinarith) (by nlinarith)
    have hm₀ : 0 ≤ (m:ℝ)*h := by positivity
    have h₄ := hpot (u+m*h) (by linarith) (by nlinarith) (by
      have h₅ : 2*h ≤ ρ := by
        rw [div_lt_iff₀ hρ] at hm
        have : 2*((m+2)*h) < m*ρ := by rw [hNh]; exact hm
        by_contra! hc
        nlinarith [mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α := ℝ) m)]
      nlinarith)
    have h₆ : potential v-potential u-η ≤ ∑ n ∈ range (m+1), √(h*dK n) := by
      simp only [dK]; linarith
    have h₇ := mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr hκ)
    have h₈ : (1-κ)*η ≤ 1*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

/-- A straight walk in which moving entries agree with the diagonal has no loss. -/
theorem segment_plain {ι : Type} {r : ℕ} {P : ι → ι → ℝ} {w : ι → Space r} {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (hd : ∀ i, ⟪w i,w i⟫ = 1)
    (hw : ∀ i j, ⟪w i,w j⟫ = 0 ∨ ⟪w i,w j⟫ = 1 ∧ P i j = u) {η : ℝ} (hη : 0 < η) :
    ∃ g : ι → ℝ, Walk r P (fun i j => P i j+(v-u)*⟪w i,w j⟫) g ∧
      ∀ i, potential v-potential u-η ≤ g i := by
  obtain ⟨g,hg,h⟩ := segment (P := P) (w := w) (κ := 0) hu huv hv zero_le_one le_rfl
    (fun x h _ _ _ => ⟨w,fun i j => by
      rcases hw i j with h₁|⟨h₁,h₂⟩
      · rw [h₁]; simp
      · rw [h₁,h₂,mul_one,mul_one,mul_one,add_assoc],fun i => by rw [hd,sub_zero]⟩) hη
  exact ⟨g,hg,fun i => by simpa using h i⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.segment
