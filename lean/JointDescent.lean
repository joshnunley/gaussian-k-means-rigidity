import JointExpensive
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}

theorem grow_product {a b x y : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hd : a/64 ≤ b) (he : 4096*x ≤ y) : a^2*x ≤ b^2*y := by
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) hx
  linarith only [hu,mul_le_mul_of_nonneg_left he (sq_nonneg b)]

namespace Obstruction
variable [Fintype ι]
variable (o : Obstruction R S N f b h A M₀ k s t lo)
include o

theorem descent (m : ℕ) :
    ∀ u v, s ≤ u → u ≤ v → v ≤ t → v-u = m → v-u ≤ 2^k →
    ∀ n L, Stop R S N f b h A M₀ lo u v n L →
    A*h^3/16 ≤ (sep R (f u) (f v) lo)^2*L → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u v hs huv ht hm hlen n L w hmin
    obtain ⟨x,y,hx,hxy,hy,hlen',hsep,hpay⟩ := o.cut hs huv ht w hmin
    have hsv := hs.trans hx
    have hvt := hy.trans ht
    obtain ⟨n',L',w'⟩ := o.stop hsv hxy hvt (by omega : y-x ≤ 2^k)
    have hn : n ≤ n' := le_of_not_gt (fun hl =>
      w.before _ w'.lower hl (hit_sub hx hy w'.hit))
    have hh := o.chain.pos
    have ha : 0 < A*h := lt_of_lt_of_le (by positivity)
      (mul_le_mul_of_nonneg_right o.scale.large hh.le)
    have he : 4096*L ≤ L' := by
      obtain ⟨q,hq,hc⟩ := w'.witness
      have h' := (hpay q hq).trans (o.chain.cost_mono _ w.lower hn w'.upper)
      have he := (le_div_iff₀ (pow_pos hh 2)).mpr h'
      linarith only [ha,hc,he]
    have hl := ha.trans (o.rise_bounds hs ht w).1
    exact ih (y-x) (by omega) x y hsv hxy hvt rfl (by omega) n' L' w'
      (hmin.trans (grow_product hl.le (sep_nn R _ _ _) hsep he))

theorem no_half (hs : s ≤ u) (huv : u ≤ v) (ht : v ≤ t) (hlen : v-u ≤ 2^k) :
    sep R (f u) (f v) lo < h/4 := by
  by_contra! he
  obtain ⟨n,L,w⟩ := o.stop hs huv ht hlen
  apply o.descent (v-u) u v hs huv ht rfl hlen n L w
  have hh := o.chain.pos
  have ha : 0 ≤ A := by linarith only [o.scale.large]
  have hx := mul_le_mul (pow_le_pow_left₀ (by positivity) he 2)
    (o.rise_bounds hs ht w).1.le (by positivity) (sq_nonneg _)
  linarith only [hx]

theorem no_hit_pair (hlen : t-s ≤ 2^(k+1)) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) :
    sep R (f u) (f v) lo < h := by
  rw [pow_succ] at hlen
  rw [mem_Icc] at hu hv
  let j := min t (s+2^k)
  have he (z : ℕ) (hz : s ≤ z ∧ z ≤ t) : sep R (f z) (f j) lo < h/4 := by
    rcases le_total z j with h|h
    · exact o.no_half hz.1 h (min_le_left _ _) (by unfold j;omega)
    rw [sep_symm]
    exact o.no_half (by unfold j;omega) h hz.2 (by unfold j;omega)
  have hx := he v hv
  rw [sep_symm] at hx
  linarith only [sep_triangle R (f u) (f j) (f v) lo,he u hu,hx]

end Obstruction
end Lloyd.Joint
#print axioms Lloyd.Joint.Obstruction.no_hit_pair
