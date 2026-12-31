import JointNear
/-! The sharp estimate for three labels in block form. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R S : ℕ → ι → E} {N : ℕ}
  {h e z Z Δ : ℝ} {i j l : ι}

theorem small_gap {X g : ℝ} (hz : 0 < z) (hΔ : 0 < Δ) (hX : z ≤ X)
    (he : e ≤ (z/10^6)^2*Δ^3) (hg : (X*(Δ/2))^2*g ≤ e) : g ≤ Δ/1000 := by
  by_contra! hc
  have h₁ : (z*(Δ/2))^2 ≤ (X*(Δ/2))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hX (by positivity)) 2
  have h₂ : (z*(Δ/2))^2*(Δ/1000) < (X*(Δ/2))^2*g :=
    mul_lt_mul' h₁ hc (by positivity) (lt_of_lt_of_le (by positivity) h₁)
  have h₃ : (z*(Δ/2))^2*(Δ/1000) = z^2*Δ^3/4000 := by ring
  have h₄ : (z/10^6)^2*Δ^3 = z^2*Δ^3/10^12 := by ring
  have h₅ : 0 < z^2*Δ^3 := by positivity
  rw [h₄] at he
  rw [h₃] at h₂
  norm_num at he
  linarith

theorem small_skew {X d : ℝ} (hz : 0 < z) (hΔ : 0 < Δ) (hX : z ≤ X)
    (he : e ≤ (z/10^6)^2*Δ^3) (hd : X^2*d^2 ≤ e*(8/(Δ/2))) : |d| ≤ Δ/1000 := by
  have h₁ : z^2*d^2 ≤ X^2*d^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hX 2) (sq_nonneg _)
  have h₂ : e*(8/(Δ/2)) ≤ (z/10^6)^2*Δ^3*(8/(Δ/2)) := mul_le_mul_of_nonneg_right he (by positivity)
  have h₃ : (z/10^6)^2*Δ^3*(8/(Δ/2)) = z^2*(16*Δ^2/10^12) := by field_simp; ring
  have h₄ : d^2 ≤ 16*Δ^2/10^12 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < z^2 by positivity)
    linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine h₄.trans ?_
  rw [div_pow]; norm_num
  nlinarith [sq_nonneg Δ]

/-- At the end of the common phase a label is apart from the third one, or their entry is already
too large. -/
theorem side_case {U T : ℕ} (hU : U ≤ T) (hΔ : 0 < Δ) (hh : h ≤ Δ/1000)
    (h₁ : |mass R i T-clock R i j T| ≤ Δ/1000) (h₂ : |mass R i U-mass R l U| ≤ Δ/1000)
    (_ : gap R i l U ≤ Δ/1000) (h₄ : clock R i j T ≤ Z+Δ/2+h) (h₅ : mass R l T ≤ Z+10*Δ+h)
    (h₆ : Z-Δ-Δ/500 ≤ mass R l U) (_ : mass R l U ≤ Z-Δ+Δ/500)
    (h₈ : Z+Δ/2 ≤ clock R i j T ∨ Z+10*Δ ≤ mass R l T) :
    Z-8*Δ ≤ gram R T i l ∧ (Δ/100 ≤ gap R i l T ∨ Z+Δ/4 ≤ gram R T i l) := by
  have k₁ := abs_le.mp h₁
  have k₂ := abs_le.mp h₂
  have k₃ := gram_split R i l hU
  have k₄ := gap_clock R i l U
  have k₅ := gap_clock R i l T
  rw [clock] at k₄ k₅
  have k₇ := gap_nn R i l U
  refine ⟨by linarith,?_⟩
  by_contra! hc
  rcases h₈ with h₈|h₈
  · have k₆ := gap_split R i l (show (0:ℝ) < 9/10 by norm_num) hU
    norm_num at k₆
    linarith
  · have k₆ := gap_split R i l (show (0:ℝ) < 2 by norm_num) hU
    norm_num at k₆
    linarith

theorem first_time {p : ℕ → Prop} (hp : p N) : ∃ T ≤ N, p T ∧ ∀ k < T, ¬p k := by
  classical
  exact ⟨Nat.find ⟨N,hp⟩,Nat.find_min' _ hp,Nat.find_spec ⟨N,hp⟩,fun k hk => Nat.find_min _ hk⟩

/-- The third label moves at a comparable speed as long as the first entry has room. -/
theorem third_sum {X : ℝ} {U T : ℕ} (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hΔ : 0 < Δ) (hhl : h ≤ Δ/2/2)
    (hUT : U ≤ T) (hc : ∀ k < T, clock R i j k ≤ X-Δ/2) (hg : gap R i l U ≤ Δ/1000)
    (hl : mass R l T-mass R l U ≤ 11*Δ+Δ/100) :
    ∑ k ∈ range T, ‖R k l‖^2/(X-clock R i j k)^2 ≤ 64/Δ := by
  have h₂ := clock_sum (i := i) (j := j) (X := X) (T := U) hm (by positivity : 0 < Δ/2) hhl
    fun k hk => hc k (hk.trans_le hUT)
  have hr (k : ℕ) (hk : k < T) : (Δ/2)^2 ≤ (X-clock R i j k)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [hc k hk]) 2
  have h₃ : ∑ k ∈ range U, ‖R k l‖^2/(X-clock R i j k)^2 ≤ 17/Δ := by
    calc _ ≤ ∑ k ∈ range U, (4*((clock R i j (k+1)-clock R i j k)/(X-clock R i j k)^2)+
          8/Δ^2*(gap R i l (k+1)-gap R i l k)) := by
          refine sum_le_sum fun k hk => ?_
          have hk := (mem_range.mp hk).trans_le hUT
          have h₄ := hr k hk
          have h₅ : 0 < (X-clock R i j k)^2 := lt_of_lt_of_le (by positivity) h₄
          rw [clock_step,gap_step]
          have h₆ : ‖R k l‖^2 ≤ 2*(‖R k i‖^2+‖R k j‖^2)+2*‖R k i-R k l‖^2 := by
            have h₈ : ‖R k l‖ ≤ ‖R k i‖+‖R k i-R k l‖ := by
              have := norm_sub_le (R k i) (R k i-R k l); rwa [sub_sub_cancel] at this
            have h₉ := pow_le_pow_left₀ (norm_nonneg _) h₈ 2
            nlinarith [sq_nonneg (‖R k i‖-‖R k i-R k l‖),sq_nonneg ‖R k j‖]
          have h₇ : 2*‖R k i-R k l‖^2/(X-clock R i j k)^2 ≤ 8/Δ^2*‖R k i-R k l‖^2 := by
            refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h₄).trans_eq ?_
            field_simp; ring
          refine (div_le_div_of_nonneg_right h₆ h₅.le).trans ?_
          rw [add_div]
          refine add_le_add (le_of_eq ?_) h₇
          field_simp; ring
      _ ≤ 4*(2/(Δ/2))+8/Δ^2*(Δ/1000) := by
          rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub (gap R i l),gap_zero,sub_zero]
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hg (by positivity))
      _ ≤ 17/Δ := by
          rw [show 4*(2/(Δ/2))+8/Δ^2*(Δ/1000) = (16+8/1000)/Δ by field_simp; ring]
          exact div_le_div_of_nonneg_right (by norm_num) hΔ.le
  have h₄ : ∑ k ∈ Ico U T, ‖R k l‖^2/(X-clock R i j k)^2 ≤ 45/Δ := by
    calc _ ≤ ∑ k ∈ Ico U T, 4/Δ^2*(mass R l (k+1)-mass R l k) := by
          refine sum_le_sum fun k hk => ?_
          rw [mass_step]
          refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (hr k (mem_Ico.mp hk).2)).trans_eq ?_
          field_simp; ring
      _ ≤ 4/Δ^2*(11*Δ+Δ/100) := by
          rw [←mul_sum,sum_Ico_sub (mass R l) hUT]
          exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ 45/Δ := by
          rw [show 4/Δ^2*(11*Δ+Δ/100) = (4*(11+1/100))/Δ by field_simp]
          exact div_le_div_of_nonneg_right (by norm_num) hΔ.le
  rw [←sum_range_add_sum_Ico _ hUT]
  have e₁ : 64/Δ = 17/Δ+45/Δ+2/Δ := by ring
  have : 0 < 2/Δ := by positivity
  rw [e₁]; linarith

/-- The end of the phase before the third label can leave, and the end of the common phase. -/
theorem two_times (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hh : 0 ≤ h) (hone : ∀ p, mass R p N = 1) (hΔ : 0 < Δ)
    (hZ : Δ ≤ Z) (hX : Z+Δ ≤ 1) : ∃ T ≤ N, ∃ U ≤ T,
      (∀ k < T, clock R i j k ≤ Z+Δ/2) ∧ (clock R i j T ≤ Z+Δ/2+h ∧ mass R l T ≤ Z+10*Δ+h) ∧
      (Z+Δ/2 ≤ clock R i j T ∨ Z+10*Δ ≤ mass R l T) ∧
      (∀ k < U, clock R i j k ≤ Z-Δ ∧ mass R l k ≤ Z-Δ) ∧
      (clock R i j U ≤ Z-Δ+h ∧ mass R l U ≤ Z-Δ+h) ∧
      (Z-Δ ≤ clock R i j U ∨ Z-Δ ≤ mass R l U) := by
  obtain ⟨T,hTN,hT,hT'⟩ := first_time (N := N) (p := fun k => Z+Δ/2 ≤ clock R i j k ∨ Z+10*Δ ≤ mass R l k)
    (Or.inl (by rw [clock,hone,hone]; linarith))
  obtain ⟨U,hUT,hU,hU'⟩ := first_time (N := T) (p := fun k => Z-Δ ≤ clock R i j k ∨ Z-Δ ≤ mass R l k)
    (hT.imp (fun h => by linarith) (fun h => by linarith))
  simp only [not_or,not_le] at hT' hU'
  have hstep (p : ι) (k : ℕ) : mass R p (k+1) ≤ mass R p k+h := by
    have := mass_step R p k; have := hm k p; linarith
  have hcstep (k : ℕ) : clock R i j (k+1) ≤ clock R i j k+h := by
    have := hstep i k; have := hstep j k; rw [clock,clock]; linarith
  refine ⟨T,hTN,U,hUT,fun k hk => (hT' k hk).1.le,?_,hT,fun k hk => ⟨(hU' k hk).1.le,(hU' k hk).2.le⟩,?_,hU⟩
  · rcases Nat.eq_zero_or_pos T with h₀|h₀
    · rw [h₀,clock,mass_zero,mass_zero,mass_zero]; constructor <;> linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      have h₁ := hT' k (Nat.lt_succ_self k)
      exact ⟨(hcstep k).trans (by linarith [h₁.1]),(hstep l k).trans (by linarith [h₁.2])⟩
  · rcases Nat.eq_zero_or_pos U with h₀|h₀
    · rw [h₀,clock,mass_zero,mass_zero,mass_zero]; constructor <;> linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      have h₁ := hU' k (Nat.lt_succ_self k)
      exact ⟨(hcstep k).trans (by linarith [h₁.1]),(hstep l k).trans (by linarith [h₁.2])⟩

/-- An entry which is too large before the end and small at the end comes back at a time when the two
labels are apart. -/
theorem return_time {T : ℕ} (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hΔ : 0 < Δ) (hTN : T ≤ N)
    (hb : Z+Δ/5 ≤ gram R T j l) (he : gram R N j l ≤ Z) :
    ∃ V ≤ N, Z+Δ/10-h ≤ gram R V j l ∧ Δ/100 ≤ gap R j l V := by
  have hh₀ := (sq_nonneg ‖R 0 j‖).trans (hm 0 j)
  obtain ⟨m,hmN⟩ := Nat.exists_eq_add_of_le hTN
  obtain ⟨V,hVm,hV,hV'⟩ := first_time (N := m) (p := fun k => gram R (T+k) j l ≤ Z+Δ/10)
    (by rw [←hmN]; linarith)
  refine ⟨T+V,by omega,?_,?_⟩
  · rcases Nat.eq_zero_or_pos V with h₀|h₀
    · rw [h₀,add_zero]; linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      have h₁ := hV' k (Nat.lt_succ_self k)
      have h₂ := abs_le.mp (gram_jump R hm j l (T+k))
      rw [not_le] at h₁
      change _ ≤ gram R (T+k+1) j l
      linarith [h₂.1]
  · have h₂ := clock_mono R j l (Nat.le_add_right T V)
    have h₃ := gap_nn R j l T
    rw [gap_clock] at h₃ ⊢
    linarith

namespace Blocks
variable (a : Blocks R S N) [Fintype ι]
include a

/-- **Three labels.** If the first entry exceeds the third by `Δ`, then the second exceeds the
third by at most a multiple of `√(e/Δ)`. -/
theorem triple (hm : ∀ k l, ‖R k l‖^2 ≤ h) (hh : 0 < h) (hh' : h ≤ 1)
    (hE : 544*(∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S j n^2+
      ∑ n ∈ range N, mismatch R S l n^2)+208*√h ≤ e) (hz : 0 < z) (hZ : z ≤ gram R N j l)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ z/20) (hX : gram R N j l+Δ ≤ gram R N i j)
    (hY : gram R N j l ≤ gram R N i l) (he : e ≤ (z/10^6)^2*Δ^3) :
    gram R N i l-gram R N j l ≤ 1200*√(e/Δ)/z := by
  have hp := a.path
  let Z := gram R N j l
  have hs (p : ι) : 0 ≤ ∑ n ∈ range N, mismatch R S p n^2 := sum_nonneg fun n _ => sq_nonneg _
  have hsi := hs i
  have hsj := hs j
  have hsl := hs l
  have hhs : h ≤ √h := le_sqrt_of_sq_le (by nlinarith)
  have hhe : h ≤ e := by linarith
  have he₀ : 0 < e := hh.trans_le hhe
  have hX₁ : gram R N i j ≤ 1 := (abs_le.mp (hp.bound N i j)).2
  have hz₁ : z ≤ 1 := by linarith
  have hΔ₁ : Δ ≤ 1 := by linarith
  have hZz : z ≤ Z := hZ
  have hhΔ : h ≤ Δ/1000 := by
    have h₁ : (z/10^6)^2*Δ^3 ≤ 1/10^12*Δ := by
      have h₂ : z^2 ≤ 1 := pow_le_one₀ hz.le hz₁
      have h₃ : Δ^2 ≤ 1 := pow_le_one₀ hΔ.le hΔ₁
      have h₄ : z^2*Δ^2 ≤ 1 := mul_le_one₀ h₂ (sq_nonneg _) h₃
      calc _ = 1/10^12*(z^2*Δ^2*Δ) := by ring
        _ ≤ 1/10^12*(1*Δ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ hΔ.le) (by positivity)
        _ = _ := by ring
    have : 1/10^12*Δ ≤ Δ/1000 := by norm_num; linarith
    linarith
  let σ := √(e/Δ)
  have hσ₀ : 0 ≤ σ := sqrt_nonneg _
  have hσ₂ : σ^2 = e/Δ := sq_sqrt (by positivity)
  have hσ : σ ≤ z*Δ/10^6 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_le_iff₀ hΔ]
    refine he.trans_eq ?_
    ring
  have hσ' : σ/z ≤ Δ/10^6 := by
    rw [div_le_iff₀ hz]; refine hσ.trans_eq ?_; ring
  have hσz : 0 ≤ σ/z := by positivity
  -- energies of the three pairs
  have hW₁ := (a.near_energy i j hm hh' (by linarith : 0 ≤ Z+Δ) hX).trans (show _ ≤ e by linarith)
  have hW₂ := (a.near_energy i l hm hh' (by linarith : 0 ≤ Z) hY).trans (show _ ≤ e by linarith)
  have hW₃ := (a.near_energy j l hm hh' (by linarith : 0 ≤ Z) le_rfl).trans (show _ ≤ e by linarith)
  have hone (p : ι) : mass R p N = 1 := a.unit p
  obtain ⟨T,hTN,U,hUT,hT',hT₀,hT,hU',hU₀,hU⟩ := two_times (i := i) (j := j) (l := l) (Z := Z) hm hh.le hone hΔ
    (by linarith) (by linarith)
  have hhl : h ≤ Δ/2/2 := by linarith
  have hc₁ : ∀ k < T, clock R i j k ≤ Z+Δ-Δ/2 := fun k hk => by linarith [hT' k hk]
  -- the first two labels stay together
  have hsk (k : ℕ) (hk : k ≤ T) : |mass R i k-mass R j k| ≤ Δ/1000 :=
    small_skew hz hΔ (by linarith : z ≤ Z+Δ) he (near_skew hW₁ (by linarith) hm (by positivity) hhl
      (hk.trans hTN) fun m hm => hc₁ m (hm.trans_le hk))
  have hi (k : ℕ) (hk : k ≤ T) : |mass R i k-clock R i j k| ≤ Δ/1000 := by
    have h₁ := abs_le.mp (hsk k hk)
    rw [clock]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hj (k : ℕ) (hk : k ≤ T) : |mass R j k-clock R i j k| ≤ Δ/1000 := by
    have h₁ := abs_le.mp (hsk k hk)
    rw [clock]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  -- the third label is with them until `U`
  have hcU {p : ι} (hp : ∀ k ≤ T, |mass R p k-clock R i j k| ≤ Δ/1000) :
      ∀ k < U, clock R p l k ≤ Z-Δ/2 := fun k hk => by
    have h₁ := abs_le.mp (hp k (hk.le.trans hUT))
    have h₂ := hU' k hk
    rw [clock]; linarith [h₂.1,h₂.2]
  have hUN := hUT.trans hTN
  have hgi := small_gap hz hΔ hZz he (near_gap hW₂ (by linarith) (by positivity) hUN (hcU hi))
  have hgj := small_gap hz hΔ hZz he (near_gap hW₃ (by linarith) (by positivity) hUN (hcU hj))
  have hsi := small_skew hz hΔ hZz he (near_skew hW₂ (by linarith) hm (by positivity) hhl hUN (hcU hi))
  have hsj := small_skew hz hΔ hZz he (near_skew hW₃ (by linarith) hm (by positivity) hhl hUN (hcU hj))
  have hlU : Z-Δ-Δ/500 ≤ mass R l U ∧ mass R l U ≤ Z-Δ+Δ/500 := by
    refine ⟨?_,by linarith [hU₀.2]⟩
    rcases hU with h₁|h₁
    · have h₂ := abs_le.mp (hi U hUT)
      have h₃ := abs_le.mp hsi
      linarith
    · linarith
  obtain ⟨hli,hci⟩ := side_case hUT hΔ hhΔ (hi T le_rfl) hsi hgi hT₀.1 hT₀.2 hlU.1 hlU.2 hT
  have hcomm : clock R j i = clock R i j := by funext k; rw [clock,clock,add_comm]
  obtain ⟨hlj,hcj⟩ := side_case (j := i) hUT hΔ hhΔ (by rw [hcomm]; exact hj T le_rfl) hsj hgj
    (by rw [hcomm]; exact hT₀.1) hT₀.2 hlU.1 hlU.2 (by rw [hcomm]; exact hT)
  -- the two entries agree at time `T`
  have hΦ : |gram R T i l-gram R T j l| ≤ 8*(σ/z) := by
    rw [gram_diff]
    have h₁ := near_pair (B := 64/Δ) hW₁ (by linarith) (by positivity) hTN hc₁ (fun k => R k l)
      (third_sum hm hΔ hhl hUT hc₁ hgi (by linarith only [hlU.1,hT₀.2,hhΔ,hΔ]))
    have h₂ : z^2*(∑ k ∈ range T, ⟪R k i-R k j,R k l⟫)^2 ≤ (8*σ)^2 := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le (by linarith : z ≤ Z+Δ) 2)
        (sq_nonneg _)).trans (h₁.trans_eq ?_)
      rw [mul_pow,hσ₂]; ring
    rw [←mul_pow] at h₂
    have h₃ := abs_le_of_sq_le_sq h₂ (by positivity)
    rw [abs_mul,abs_of_pos hz] at h₃
    rw [←mul_div_assoc,le_div_iff₀ hz]; linarith
  have hΦ' := abs_le.mp hΦ
  -- settling
  have hsml : 28*√(e/(Δ/100))/(z/2) = 560*(σ/z) := by
    have h₁ : √(e/(Δ/100)) = 10*σ := by
      rw [show e/(Δ/100) = 10^2*(e/Δ) by field_simp; ring,sqrt_mul (by positivity),
        sqrt_sq (by norm_num)]
    rw [h₁]; field_simp; ring
  have hsml' : 28*√(e/(Δ/100))/(z/2) ≤ Δ/100/8 := by rw [hsml]; norm_num at hσ' ⊢; linarith
  have hset {p : ι} (hps : ∑ n ∈ range N, mismatch R S p n^2+∑ n ∈ range N, mismatch R S l n^2 ≤ e)
      {V : ℕ} (hV : V ≤ N) (h₁ : z/2+Δ/100 ≤ gram R V p l) (h₂ : Δ/100 ≤ gap R p l V) :
      |gram R N p l-gram R V p l| ≤ 560*(σ/z) := by
    rw [←hsml]
    exact a.settled p l hm hps hh hhe (by positivity) (by linarith) (by positivity) (by linarith) hV
      h₁ h₂ hsml'
  have hpi : ∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S l n^2 ≤ e := by linarith
  have hpj : ∑ n ∈ range N, mismatch R S j n^2+∑ n ∈ range N, mismatch R S l n^2 ≤ e := by linarith
  have hσΔ : σ/z ≤ Δ/1000000 := by norm_num at hσ'; exact hσ'
  -- the entry of the third pair cannot be too large at time `T`
  have hbig : ¬Z+Δ/5 ≤ gram R T j l := by
    intro hb
    obtain ⟨V,hVN,hV,hg⟩ := return_time hm hΔ hTN hb le_rfl
    have h₂ := abs_le.mp (hset hpj hVN (by linarith) hg)
    have h₃ : gram R N j l = Z := rfl
    linarith [h₂.1]
  have hgi' : Δ/100 ≤ gap R i l T := hci.resolve_right fun h₁ => hbig (by linarith [hΦ'.2])
  have hgj' : Δ/100 ≤ gap R j l T := hcj.resolve_right fun h₁ => hbig (by linarith)
  have h₁ := abs_le.mp (hset hpi hTN (by linarith) hgi')
  have h₂ := abs_le.mp (hset hpj hTN (by linarith) hgj')
  rw [mul_div_assoc]
  change _ ≤ 1200*(σ/z)
  linarith [h₁.2,h₂.1,hΦ'.2]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.triple
