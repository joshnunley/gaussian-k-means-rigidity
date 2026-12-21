import JointBandSelection
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}
open Real
variable {r a : ℝ}

theorem clog_estimate {m : ℕ} (hm : 1 < m) :
    (Nat.clog 2 m : ℝ)*log 2 ≤ 2 * log m := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hm
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm
  have he : (2:ℝ)^(Nat.clog 2 m).pred ≤ (m : ℝ) := by exact_mod_cast h.le
  have hl := log_le_log (by positivity) he
  rw [log_pow,Nat.pred_eq_sub_one,Nat.cast_sub hp,Nat.cast_one] at hl
  linarith only [hl,log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ m by exact_mod_cast hm)]

theorem convert_dyadic (hh : 0 < h) (hr : 0 < r) (ha : 0 < A)
    (m : ℕ) (hc : ∀ k : ℕ, m ≤ 2^k → r/8 ≤ A*k*h) :
    exp ((r * log 2 / (16*A))/h) ≤ m := by
  have hm : 1 < m := by
    by_contra! he
    have h0 := hc 0 (by simpa)
    norm_num at h0
    linarith
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hk := hc _ (Nat.le_pow_clog (by decide : 1 < 2) m)
  have hl := mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have he := mul_le_mul_of_nonneg_left (clog_estimate hm) (mul_pos ha hh).le
  rw [← le_log_iff_exp_le hp,div_le_iff₀ hh,div_le_iff₀ (by positivity)]
  linarith only [hl,he]

namespace Blocks
variable (w : Blocks R S N)
include w

theorem chain_of_gain (hr : r ≤ 1/4) (hh : 0 < h) (hu : h ≤ 1/2)
    (he : ∀ i, 64*(M-gain R S N i) ≤ D 0 * (r/8*h^2))
    (hedge : ∀ k, sep R (f k) (f (k+1)) N ≤ h^2) :
    Chain R S N f h := by
  refine ⟨w,hh,hu,?_,hedge⟩
  intro i n hn hi
  have hj := (w.mass_jump i hn).trans (he i)
  rw [mul_assoc] at hj
  have hi' := le_of_mul_le_mul_left hj D_zero_pos
  by_contra! hf
  have hx := pow_lt_pow_left₀ hf hh.le (by decide : (2:ℕ) ≠ 0)
  linarith only [hi',hx,mul_le_mul_of_nonneg_right hi (sq_nonneg (‖R n i‖^2)),
    mul_le_mul_of_nonneg_right hr (sq_nonneg h),sq_nonneg h]

variable [Fintype ι]
theorem exponential (hr : 0 < r) (hr' : r ≤ 1/4)
    (hh : 0 < h) (hu : h ≤ 1/2) (hs : h ≤ r^2/256) (sc : ChainScale (1-r) A)
    (he : ∀ i, 64*(M-gain R S N i) ≤ D 0 * (r/8*h^2))
    (hedge : ∀ k, sep R (f k) (f (k+1)) N ≤ h^2)
    (hst : s ≤ t) (hend : gram R N (f s) (f t) ≤ 1-16*r) :
    exp ((r * log 2 / (16*A))/h) ≤ ((t-s:ℕ) : ℝ) := by
  have c := w.chain_of_gain hr' hh hu he hedge
  exact convert_dyadic hh hr (by linarith only [sc.large]) _ fun _ hlen =>
    c.edge_count hr hr' hs sc he hst hend hlen

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.exponential
