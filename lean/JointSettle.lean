import JointEnergy
/-! Once two labels are apart, their Gram entry hardly changes any more. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

theorem weighted_telescope {u b ρ : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hb : ∀ k, 0 < b k) (hm : Monotone b) :
    ∀ m : ℕ, (∀ k < m, b k*u k ≤ u k-u (k+1)+ρ k) →
      ∑ k ∈ range m, u k+u m/b m ≤ u 0/b 0+∑ k ∈ range m, ρ k/b k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h₁ := ih fun k hk => h k (by omega)
    have h₂ : u (m+1)/b (m+1) ≤ u (m+1)/b m :=
      div_le_div_of_nonneg_left (hu _) (hb _) (hm (Nat.le_succ m))
    have h₃ : u m+u (m+1)/b m ≤ u m/b m+ρ m/b m := by
      have := h m (Nat.lt_succ_self m)
      rw [←add_div,le_div_iff₀ (hb m),add_mul,div_mul_cancel₀ _ (hb m).ne']
      linarith
    rw [sum_range_succ,sum_range_succ]
    linarith

theorem inverse_sum {r : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (h₀ : L ≤ r 0) (hr : Monotone r)
    (hd : ∀ k, r (k+1) ≤ 2*r k) (m : ℕ) : ∑ k ∈ range m, (r (k+1)-r k)/r k^2 ≤ 2/L := by
  have hp (k : ℕ) : 0 < r k := hL.trans_le (h₀.trans (hr (Nat.zero_le k)))
  have h₁ : ∑ k ∈ range m, (r (k+1)-r k)/r k^2 ≤ ∑ k ∈ range m, 2*(1/r k-1/r (k+1)) := by
    refine sum_le_sum fun k _ => ?_
    have e : 2*(1/r k-1/r (k+1)) = (r (k+1)-r k)*(2/(r k*r (k+1))) := by
      field_simp [(hp k).ne',(hp (k+1)).ne']
    rw [e,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hr (Nat.le_succ k)))
    rw [inv_eq_one_div,div_le_div_iff₀ (pow_pos (hp k) 2) (mul_pos (hp k) (hp _))]
    nlinarith [hd k,hp k]
  refine h₁.trans ?_
  rw [←mul_sum,sum_range_sub' (fun k => 1/r k)]
  have h₂ := one_div_pos.mpr (hp m)
  have h₃ := one_div_le_one_div_of_le hL h₀
  have e : 2/L = 2*(1/L) := by ring
  rw [e]; linarith

/-- Half the sum of two masses. -/
def clock {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℕ → ι → E) (i j : ι) (n : ℕ) : ℝ :=
  (mass R i n+mass R j n)/2

section
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R S : ℕ → ι → E} {N : ℕ} {h : ℝ}

theorem clock_step (R : ℕ → ι → E) (i j : ι) (n : ℕ) :
    clock R i j (n+1)-clock R i j n = (‖R n i‖^2+‖R n j‖^2)/2 := by
  rw [←mass_step,←mass_step,clock,clock]; ring

theorem clock_mono (R : ℕ → ι → E) (i j : ι) : Monotone (clock R i j) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [clock_step]; positivity)

theorem gap_clock (R : ℕ → ι → E) (i j : ι) (n : ℕ) :
    gap R i j n = 2*(clock R i j n-gram R n i j) := by
  rw [gap,clock,mass,mass]; ring

theorem gram_jump (R : ℕ → ι → E) (hm : ∀ k l, ‖R k l‖^2 ≤ h) (i j : ι) (n : ℕ) :
    |gram R (n+1) i j-gram R n i j| ≤ h := by
  rw [gram_step]
  have h₁ := abs_real_inner_le_norm (R n i) (R n j)
  have h₂ := hm n i
  have h₃ := hm n j
  nlinarith [sq_nonneg (‖R n i‖-‖R n j‖)]

namespace Blocks
variable (a : Blocks R S N) [Fintype ι]
include a

/-- **Settling.** After two labels have separated, the total variation of their Gram entry is
controlled by the energy of the mismatches. -/
theorem settle (i j : ι) (hm : ∀ k l, ‖R k l‖^2 ≤ h) {e : ℝ}
    (he : ∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S j n^2 ≤ e) (hh : 0 < h)
    (hhe : h ≤ e) {ℓ c : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hc : 0 < c) (hc' : c ≤ 1) {T : ℕ}
    (hC : c+ℓ ≤ gram R T i j) (hg : ℓ ≤ gap R i j T) (hs : 28*√(e/ℓ)/c ≤ ℓ/8) :
    ∀ m, T+m ≤ N → ∑ k ∈ range m, |gram R (T+k+1) i j-gram R (T+k) i j| ≤ 28*√(e/ℓ)/c := by
  have hp := a.path
  have he₀ : 0 < e := hh.trans_le hhe
  let σ := √(e/ℓ)
  have hσ : 0 < σ := sqrt_pos_of_pos (div_pos he₀ hℓ)
  have hσ₂ : σ^2 = e/ℓ := sq_sqrt (div_pos he₀ hℓ).le
  have hσe : e = σ^2*ℓ := by rw [hσ₂]; field_simp
  have hσ₁ : σ ≤ ℓ/224 := by
    rw [div_le_iff₀ hc] at hs
    change 28*σ ≤ _ at hs
    nlinarith
  have heσ : e ≤ σ*ℓ := by rw [hσe]; nlinarith [mul_pos hσ hℓ]
  have hhl : h ≤ ℓ/224 := hhe.trans (heσ.trans (by nlinarith))
  let r : ℕ → ℝ := fun k => clock R i j (T+k+1)-clock R i j T+ℓ/4
  let b : ℕ → ℝ := fun k => c/2*r k
  let u : ℕ → ℝ := fun k => |gram R (T+k+1) i j-gram R (T+k) i j|
  let ρ : ℕ → ℝ := fun k => residual (gram R) i j (T+k)
  have hcm := clock_mono R i j
  have hrm : Monotone r := fun k l hkl => by
    have := hcm (show T+k+1 ≤ T+l+1 by omega)
    simp only [r]; linarith
  have hr₀ (k : ℕ) : ℓ/4 ≤ r k := by
    have := hcm (show T ≤ T+k+1 by omega)
    simp only [r]; linarith
  have hrp (k : ℕ) : 0 < r k := (by positivity : 0 < ℓ/4).trans_le (hr₀ k)
  have hrs (k : ℕ) : r (k+1)-r k = (‖R (T+k+1) i‖^2+‖R (T+k+1) j‖^2)/2 := by
    rw [←clock_step]; simp only [r]; rw [←add_assoc T k 1]; ring
  have hb (k : ℕ) : 0 < b k := mul_pos (by positivity) (hrp k)
  have hbm : Monotone b := fun k l hkl => mul_le_mul_of_nonneg_left (hrm hkl) (by positivity)
  have hu (k : ℕ) : 0 ≤ u k := abs_nonneg _
  have huh (k : ℕ) : u k ≤ h := gram_jump R hm i j (T+k)
  have hdouble (k : ℕ) : r (k+1) ≤ 2*r k := by
    have h₁ := hrs k
    have h₂ := hm (T+k+1) i
    have h₃ := hm (T+k+1) j
    have h₄ := hr₀ k
    linarith
  have hsum (m : ℕ) (hmN : T+m ≤ N) : ∑ k ∈ range m, ρ k/b k ≤ 20*σ/c := by
    have hsq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : ∑ k ∈ range m, f (T+k) ≤ ∑ n ∈ range N, f n := by
      rw [←sum_range_add_sub_sum_range f T m]
      have h₁ : ∑ n ∈ range (T+m), f n ≤ ∑ n ∈ range N, f n :=
        sum_le_sum_of_subset_of_nonneg (range_mono hmN) fun n _ _ => hf n
      have h₂ : 0 ≤ ∑ n ∈ range T, f n := sum_nonneg fun n _ => hf n
      linarith
    have hi := hsq (f := fun n => mismatch R S i n^2) fun n => sq_nonneg _
    have hj := hsq (f := fun n => mismatch R S j n^2) fun n => sq_nonneg _
    have hi₀ : 0 ≤ ∑ n ∈ range N, mismatch R S i n^2 := sum_nonneg fun n _ => sq_nonneg _
    have hj₀ : 0 ≤ ∑ n ∈ range N, mismatch R S j n^2 := sum_nonneg fun n _ => sq_nonneg _
    have hinv := inverse_sum (by positivity : 0 < ℓ/4) (hr₀ 0) hrm hdouble m
    let B := 8*σ/(c*√e)
    have hse : √e^2 = e := sq_sqrt he₀.le
    have hsp : 0 < √e := sqrt_pos_of_pos he₀
    have hB : B^2 = 64/(c^2*ℓ) := by
      simp only [B]; rw [div_pow,mul_pow,mul_pow,hse,hσ₂]; field_simp; norm_num
    have hcol {l : ι} (hl : ∀ k, ‖R (T+k+1) l‖^2 ≤ 2*(r (k+1)-r k)) :
        ∑ k ∈ range m, (‖R (T+k+1) l‖/b k)^2 ≤ B^2 := by
      calc _ ≤ ∑ k ∈ range m, 8/c^2*((r (k+1)-r k)/r k^2) := by
            refine sum_le_sum fun k _ => ?_
            rw [div_pow,div_le_iff₀ (pow_pos (hb k) 2)]
            refine (hl k).trans_eq ?_
            have := (hrp k).ne'
            simp only [b]; field_simp; ring
        _ ≤ 8/c^2*(2/(ℓ/4)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = B^2 := by rw [hB]; field_simp; norm_num
    have h₁ := cs_total (N := m) (x := fun k => mismatch R S i (T+k)) (y := fun k => ‖R (T+k+1) j‖/b k)
      hsp.le (by positivity : 0 ≤ B) (by rw [hse]; linarith)
      (hcol fun k => by rw [hrs]; linarith [sq_nonneg ‖R (T+k+1) i‖])
    have h₂ := cs_total (N := m) (x := fun k => mismatch R S j (T+k)) (y := fun k => ‖R (T+k+1) i‖/b k)
      hsp.le (by positivity : 0 ≤ B) (by rw [hse]; linarith)
      (hcol fun k => by rw [hrs]; linarith [sq_nonneg ‖R (T+k+1) j‖])
    have e₁ : √e*B = 8*σ/c := by simp only [B]; field_simp
    rw [e₁] at h₁ h₂
    have h₃ : ∑ k ∈ range m, mismatch R S i (T+k)*mismatch R S j (T+k)/b k ≤ 4*σ/c := by
      calc _ ≤ ∑ k ∈ range m, 4/(c*ℓ)*(mismatch R S i (T+k)^2+mismatch R S j (T+k)^2) := by
            refine sum_le_sum fun k _ => ?_
            have hbk : c*ℓ/8 ≤ b k := by
              have := mul_le_mul_of_nonneg_left (hr₀ k) (by positivity : 0 ≤ c/2)
              simp only [b]; linarith
            rw [div_le_iff₀ (hb k)]
            have h₄ : mismatch R S i (T+k)*mismatch R S j (T+k) ≤
                (mismatch R S i (T+k)^2+mismatch R S j (T+k)^2)/2 := by
              nlinarith [sq_nonneg (mismatch R S i (T+k)-mismatch R S j (T+k))]
            refine h₄.trans ?_
            have h₅ := mul_le_mul_of_nonneg_left hbk (by positivity :
              0 ≤ 4/(c*ℓ)*(mismatch R S i (T+k)^2+mismatch R S j (T+k)^2))
            refine le_trans (le_of_eq ?_) h₅
            field_simp; ring
        _ ≤ 4/(c*ℓ)*(σ*ℓ) := by
            rw [←mul_sum,sum_add_distrib]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4*σ/c := by field_simp
    have h₄ : ∑ k ∈ range m, ρ k/b k ≤ ∑ k ∈ range m, (mismatch R S i (T+k)*(‖R (T+k+1) j‖/b k)+
        mismatch R S j (T+k)*(‖R (T+k+1) i‖/b k)+mismatch R S i (T+k)*mismatch R S j (T+k)/b k) := by
      refine sum_le_sum fun k hk => ?_
      have h₅ := a.residual_step i j (show T+k < N by have := mem_range.mp hk; omega)
      have h₆ : ‖target R S i (T+k)‖ ≤ ‖R (T+k+1) i‖+mismatch R S i (T+k) := by
        have := norm_sub_le (R (T+k+1) i) (R (T+k+1) i-target R S i (T+k))
        rwa [sub_sub_cancel] at this
      have h₇ := mul_le_mul_of_nonneg_right h₆ (show 0 ≤ mismatch R S j (T+k) from norm_nonneg _)
      rw [←mul_div_assoc,←mul_div_assoc,←add_div,←add_div]
      refine div_le_div_of_nonneg_right ?_ (hb k).le
      simp only [ρ]; linarith
    refine h₄.trans ?_
    rw [sum_add_distrib,sum_add_distrib]
    have e₂ : 20*σ/c = 8*σ/c+8*σ/c+4*σ/c := by ring
    rw [e₂]; linarith
  have hstart : u 0/b 0 ≤ 8*σ/c := by
    have h₁ : c*ℓ/8 ≤ b 0 := by
      have := mul_le_mul_of_nonneg_left (hr₀ 0) (by positivity : 0 ≤ c/2)
      simp only [b]; linarith
    rw [div_le_iff₀ (hb 0)]
    refine (huh 0).trans ((hhe.trans heσ).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*σ/c))
    field_simp
  change 28*σ/c ≤ ℓ/8 at hs
  intro m
  induction m with
  | zero => intro _; simp only [range_zero,sum_empty]; positivity
  | succ m ih =>
    intro hmN
    have hbd := ih (by omega)
    have hdev (k : ℕ) (hk : k ≤ m) : |gram R (T+k) i j-gram R T i j| ≤ ℓ/8 := by
      have h₁ := sum_range_sub (fun k => gram R (T+k) i j) k
      simp only [add_zero] at h₁
      rw [←h₁]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hbd.trans hs))
      exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => abs_nonneg _
    have hrec (k : ℕ) (hk : k < m+1) : b k*u k ≤ u k-u (k+1)+ρ k := by
      have h₁ := hdev k (by omega)
      have h₂ := huh k
      have h₃ : |gram R (T+k+1) i j-gram R T i j| ≤ ℓ/4 := by
        have h₄ := abs_add_le (gram R (T+k+1) i j-gram R (T+k) i j) (gram R (T+k) i j-gram R T i j)
        rw [sub_add_sub_cancel] at h₄
        change u k ≤ h at h₂
        change _ ≤ u k+_ at h₄
        linarith
      have h₄ := abs_le.mp h₁
      have h₅ := abs_le.mp h₃
      have h₆ := a.damp_linear i j (T+k)
      have h₇ := hp.recurrence i j (T+k)
      let z := radius (entry (gram R) i j) (T+k)
      have hz₁ : c ≤ z := by
        refine le_trans ?_ ((le_abs_self _).trans (le_max_left _ _))
        simp only [entry]; linarith
      have hz₂ : z ≤ gram R T i j+ℓ/4 := by
        refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;> simp only [entry] <;> linarith
      have h₈ : b k ≤ 1-damping (gram R) i j (T+k) := by
        have h₉ : 2*r k ≤ gram R (T+k+1) i i+gram R (T+k+1) j j-2*z := by
          rw [gap_clock] at hg
          have : gram R (T+k+1) i i+gram R (T+k+1) j j = 2*clock R i j (T+k+1) := by
            rw [clock,mass,mass]; ring
          rw [this]; simp only [r]; linarith
        have h₁₀ := mul_le_mul hz₁ h₉ (by have := hrp k; positivity) (hc.le.trans hz₁)
        change _ ≤ 4*(1-damping (gram R) i j (T+k)) at h₆
        simp only [b]
        change z*(gram R (T+k+1) i i+gram R (T+k+1) j j-2*z) ≤ _ at h₆
        linarith
      have h₉ := mul_le_mul_of_nonneg_right h₈ (hu k)
      change u (k+1) ≤ damping (gram R) i j (T+k)*u k+ρ k at h₇
      linarith
    have h₁ := weighted_telescope hu hb hbm (m+1) hrec
    have h₂ := hsum (m+1) hmN
    have h₃ : 0 ≤ u (m+1)/b (m+1) := div_nonneg (hu _) (hb _).le
    change ∑ k ∈ range (m+1), u k ≤ 28*σ/c
    have e₂ : 28*σ/c = 8*σ/c+20*σ/c := by ring
    rw [e₂]; linarith

theorem settled (i j : ι) (hm : ∀ k l, ‖R k l‖^2 ≤ h) {e : ℝ}
    (he : ∑ n ∈ range N, mismatch R S i n^2+∑ n ∈ range N, mismatch R S j n^2 ≤ e) (hh : 0 < h)
    (hhe : h ≤ e) {ℓ c : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hc : 0 < c) (hc' : c ≤ 1) {T : ℕ} (hT : T ≤ N)
    (hC : c+ℓ ≤ gram R T i j) (hg : ℓ ≤ gap R i j T) (hs : 28*√(e/ℓ)/c ≤ ℓ/8) :
    |gram R N i j-gram R T i j| ≤ 28*√(e/ℓ)/c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hT
  have h₁ := a.settle i j hm he hh hhe hℓ hℓ' hc hc' hC hg hs m le_rfl
  have h₂ := sum_range_sub (fun k => gram R (T+k) i j) m
  simp only [add_zero] at h₂
  rw [←h₂]
  exact (abs_sum_le_sum_abs _ _).trans h₁

end Blocks
end
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.settled
