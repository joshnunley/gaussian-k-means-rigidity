import JointSettle
/-! Consequences of the energy estimate up to a time when the entry still has room `ℓ` to grow. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R S : ℕ → ι → E} {N T : ℕ}
  {h X e ℓ B : ℝ} {i j : ι}

theorem clock_nn (R : ℕ → ι → E) (i j : ι) (n : ℕ) : 0 ≤ clock R i j n := by
  have := mass_nn R i n
  have := mass_nn R j n
  rw [clock]; positivity

theorem room_clock (_ : 0 ≤ X) (n : ℕ) (hc : clock R i j n ≤ X) :
    X*(X-clock R i j n) ≤ room X (gram R n i j) := by
  have h₁ := gap_nn R i j n
  rw [gap_clock] at h₁
  have h₂ : max (gram R n i j) 0 ≤ clock R i j n := max_le (by linarith) (clock_nn R i j n)
  refine le_trans ?_ (le_max_left _ _)
  have h₃ := pow_le_pow_left₀ (le_max_right _ _) h₂ 2
  nlinarith [clock_nn R i j n]

/-- The energy up to time `T` in terms of the clock. -/
theorem early_energy (hW : ∑ n ∈ range N, room X (gram R n i j)^2*‖R n i-R n j‖^2 ≤ e) (hX : 0 ≤ X)
    (hT : T ≤ N) (hc : ∀ k < T, clock R i j k ≤ X) :
    ∑ k ∈ range T, (X*(X-clock R i j k))^2*‖R k i-R k j‖^2 ≤ e := by
  refine le_trans (sum_le_sum fun k hk => ?_) ((sum_le_sum_of_subset_of_nonneg (range_mono hT)
    fun k _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hW)
  have h₁ := hc k (mem_range.mp hk)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hX (sub_nonneg.mpr h₁))
    (room_clock hX k h₁) 2) (sq_nonneg _)

theorem near_gap (hW : ∑ n ∈ range N, room X (gram R n i j)^2*‖R n i-R n j‖^2 ≤ e) (hX : 0 < X)
    (hℓ : 0 < ℓ) (hT : T ≤ N) (hc : ∀ k < T, clock R i j k ≤ X-ℓ) : (X*ℓ)^2*gap R i j T ≤ e := by
  refine le_trans ?_ (early_energy hW hX.le hT fun k hk => by linarith [hc k hk])
  have h₁ := sum_range_sub (gap R i j) T
  rw [gap_zero,sub_zero] at h₁
  rw [←h₁,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [gap_step]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hX.le) 2)
    (sq_nonneg _)
  linarith [hc k (mem_range.mp hk)]

theorem near_pair (hW : ∑ n ∈ range N, room X (gram R n i j)^2*‖R n i-R n j‖^2 ≤ e) (hX : 0 < X)
    (hℓ : 0 < ℓ) (hT : T ≤ N) (hc : ∀ k < T, clock R i j k ≤ X-ℓ) (V : ℕ → E)
    (hB : ∑ k ∈ range T, ‖V k‖^2/(X-clock R i j k)^2 ≤ B) :
    X^2*(∑ k ∈ range T, ⟪R k i-R k j,V k⟫)^2 ≤ e*B := by
  have h₁ := early_energy hW hX.le hT fun k hk => by linarith [hc k hk]
  have hp (k : ℕ) (hk : k ∈ range T) : 0 < X-clock R i j k := by linarith [hc k (mem_range.mp hk)]
  have h₂ : |∑ k ∈ range T, X*⟪R k i-R k j,V k⟫| ≤
      ∑ k ∈ range T, (X*(X-clock R i j k)*‖R k i-R k j‖)*(‖V k‖/(X-clock R i j k)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul,abs_of_pos hX]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hX.le).trans_eq ?_
    have := (hp k hk).ne'
    field_simp
  have h₃ := sum_mul_sq_le_sq_mul_sq (range T) (fun k => X*(X-clock R i j k)*‖R k i-R k j‖)
    (fun k => ‖V k‖/(X-clock R i j k))
  have h₄ : (∑ k ∈ range T, X*⟪R k i-R k j,V k⟫)^2 = X^2*(∑ k ∈ range T, ⟪R k i-R k j,V k⟫)^2 := by
    rw [←mul_sum]; ring
  rw [←h₄,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h₂ 2).trans (h₃.trans ?_)
  simp only [mul_pow,div_pow] at h₁ ⊢
  exact mul_le_mul h₁ hB (sum_nonneg fun k _ => by positivity)
    ((sum_nonneg fun k _ => by positivity).trans h₁)

theorem clock_sum (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hℓ : 0 < ℓ) (hh : h ≤ ℓ/2)
    (hc : ∀ k < T, clock R i j k ≤ X-ℓ) :
    ∑ k ∈ range T, (clock R i j (k+1)-clock R i j k)/(X-clock R i j k)^2 ≤ 2/ℓ := by
  rcases Nat.eq_zero_or_pos T with rfl|hT
  · simp; positivity
  have hs (k : ℕ) (hk : k < T) : ℓ/2 ≤ X-clock R i j (k+1) := by
    have h₁ := clock_step R i j k
    have := hm k i
    have := hm k j
    linarith [hc k hk]
  have h₁ : ∑ k ∈ range T, (clock R i j (k+1)-clock R i j k)/(X-clock R i j k)^2 ≤
      ∑ k ∈ range T, (1/(X-clock R i j (k+1))-1/(X-clock R i j k)) := by
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.mp hk
    have h₂ : 0 < X-clock R i j k := by linarith [hc k hk]
    have h₃ : 0 < X-clock R i j (k+1) := by linarith [hs k hk]
    have h₄ := clock_mono R i j (Nat.le_succ k)
    rw [div_sub_div _ _ h₃.ne' h₂.ne',show 1*(X-clock R i j k)-(X-clock R i j (k+1))*1 =
      clock R i j (k+1)-clock R i j k by ring]
    refine div_le_div_of_nonneg_left (sub_nonneg.mpr h₄) (mul_pos h₃ h₂) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h₂.le
  refine h₁.trans ?_
  rw [sum_range_sub (fun k => 1/(X-clock R i j k))]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have h₂ := one_div_le_one_div_of_le (by positivity) (hs m (Nat.lt_succ_self m))
  have h₃ : 0 ≤ 1/(X-clock R i j 0) := by
    have := hc 0 hT
    exact one_div_nonneg.mpr (by linarith)
  have e₁ : 1/(ℓ/2) = 2/ℓ := by field_simp
  rw [e₁] at h₂
  linarith

theorem mass_diff (R : ℕ → ι → E) (i j : ι) (T : ℕ) :
    mass R i T-mass R j T = ∑ k ∈ range T, ⟪R k i-R k j,R k i+R k j⟫ := by
  rw [mass,mass,gram,gram,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_comm (R k i) (R k j)]; ring

theorem gram_diff (R : ℕ → ι → E) (i j l : ι) (T : ℕ) :
    gram R T i l-gram R T j l = ∑ k ∈ range T, ⟪R k i-R k j,R k l⟫ := by
  rw [gram,gram,←sum_sub_distrib]
  exact sum_congr rfl fun k _ => (inner_sub_left _ _ _).symm

/-- The two clocks agree. -/
theorem near_skew (hW : ∑ n ∈ range N, room X (gram R n i j)^2*‖R n i-R n j‖^2 ≤ e) (hX : 0 < X)
    (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hℓ : 0 < ℓ) (hh : h ≤ ℓ/2) (hT : T ≤ N)
    (hc : ∀ k < T, clock R i j k ≤ X-ℓ) : X^2*(mass R i T-mass R j T)^2 ≤ e*(8/ℓ) := by
  rw [mass_diff]
  refine near_pair hW hX hℓ hT hc _ ?_
  have h₁ := clock_sum hm hℓ hh hc
  calc _ ≤ ∑ k ∈ range T, 4*((clock R i j (k+1)-clock R i j k)/(X-clock R i j k)^2) := by
        refine sum_le_sum fun k _ => ?_
        rw [clock_step,←mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have h₂ := sq_nonneg ‖R k i-R k j‖
        rw [norm_sub_sq_real] at h₂
        rw [norm_add_sq_real]; linarith
    _ ≤ 4*(2/ℓ) := by rw [←mul_sum]; linarith
    _ = 8/ℓ := by ring

/-- Growth of the distance between two times, in a linear form of Minkowski's inequality. -/
theorem gap_split (R : ℕ → ι → E) (i j : ι) {c : ℝ} (hc : 0 < c) {U : ℕ} (hU : U ≤ T) :
    (1-c)*(mass R i T-mass R i U)+(1-1/c)*(mass R j T-mass R j U) ≤ gap R i j T-gap R i j U := by
  induction T, hU using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have h₁ := gap_step R i j k
    have h₂ := mass_step R i k
    have h₃ := mass_step R j k
    have h₄ : 2*⟪R k i,R k j⟫ ≤ c*‖R k i‖^2+1/c*‖R k j‖^2 := by
      have h₅ := sq_nonneg (c*‖R k i‖-‖R k j‖)
      have h₆ := real_inner_le_norm (R k i) (R k j)
      have e₁ : c*‖R k i‖^2+1/c*‖R k j‖^2-2*(‖R k i‖*‖R k j‖) = 1/c*(c*‖R k i‖-‖R k j‖)^2 := by
        field_simp; ring
      have h₇ := mul_nonneg (one_div_pos.mpr hc).le h₅
      linarith
    rw [norm_sub_sq_real] at h₁
    have e₂ : (1-c)*(mass R i (k+1)-mass R i U)+(1-1/c)*(mass R j (k+1)-mass R j U) =
        (1-c)*(mass R i k-mass R i U)+(1-1/c)*(mass R j k-mass R j U)+
        ((1-c)*‖R k i‖^2+(1-1/c)*‖R k j‖^2) := by rw [←h₂,←h₃]; ring
    rw [e₂]
    linarith

theorem gram_split (R : ℕ → ι → E) (i j : ι) {U : ℕ} (hU : U ≤ T) :
    -((mass R i T-mass R i U)+(mass R j T-mass R j U))/2 ≤ gram R T i j-gram R U i j := by
  have h₁ : gap R i j T-gap R i j U ≤ 2*((mass R i T-mass R i U)+(mass R j T-mass R j U)) := by
    induction T, hU using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have h₁ := gap_step R i j k
      have h₂ := mass_step R i k
      have h₃ := mass_step R j k
      have h₄ := sq_nonneg ‖R k i+R k j‖
      rw [norm_add_sq_real] at h₄
      rw [norm_sub_sq_real] at h₁
      linarith
  rw [gap_clock,gap_clock,clock,clock] at h₁
  linarith

end Lloyd.Joint
#print axioms Lloyd.Joint.near_skew
