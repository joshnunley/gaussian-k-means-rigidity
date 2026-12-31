import JointAlignment
import JointChiConvex
/-! Energy estimate for two labels whose Gram entry still has to grow. In the variable
`L = X² - (Q₊)²` the weighted sum of the squared differences of the output increments is at most a
constant times the mismatch energy, up to an error which vanishes with the mesh. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

/-- The slope ratio deviates from one at least linearly in the squared distance. -/
theorem ratio_linear {x u b r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hbu : b^2 ≤ x*u) (hr : SlopeRatio x u b r) : b*(x+u-2*b) ≤ 4*(1-r) := by
  have h₁ := (ratio_gap hx hx' hb hb' hbu hr).1
  have hs : b ≤ (x+u)/2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (x-u)]
  rcases hb'.eq_or_lt with h|h
  · rw [hr.2.1 h,h]; linarith
  have hp : 0 < 1-b^2 := by nlinarith
  have hxu : x*u ≤ 1 := mul_le_one₀ hx' hu hu'
  have h₂ : (1-b^2)*(b*(x+u-2*b)) ≤ (1-b^2)^2*(1-r^4) := by
    have e : (1-b^2)^2*(1-r^4) = (x-u)^2+(x*u-b^2)*(2-x*u-b^2) := by linear_combination -hr.2.2
    have h₃ : b*(x+u-2*b) ≤ ((x+u)/2)^2-b^2 := by nlinarith [sq_nonneg ((x+u)/2-b)]
    have h₄ : (1-b^2)*(((x+u)/2)^2-b^2) ≤ (x-u)^2+(x*u-b^2)*(2-x*u-b^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbu) (sub_nonneg.mpr hxu),
        mul_nonneg (sq_nonneg (x-u)) (sq_nonneg b),sq_nonneg (x-u)]
    rw [e]
    exact (mul_le_mul_of_nonneg_left h₃ hp.le).trans h₄
  have h₃ : 1-r^4 ≤ 4*(1-r) := by nlinarith [mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ r^2+2*r+3 by nlinarith [hr.1])]
  have h₄ : b*(x+u-2*b) ≤ (1-b^2)*(1-r^4) := by
    refine le_of_mul_le_mul_left (h₂.trans_eq ?_) hp
    ring
  have h₅ : 0 ≤ 1-r^4 := by
    have := pow_le_one₀ (n := 4) hr.1 h₁
    linarith
  nlinarith [mul_nonneg (sq_nonneg b) h₅]

/-- The loss of a normalized feature increment on the diagonal telescopes with the root of the mesh. -/
theorem self_loss {x y h : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hh : y-x ≤ h) :
    (y-x)-weight y^2*(K y-K x) ≤ 3*√h*(√(1-x)-√(1-y)) := by
  rcases (hxy.trans hy).eq_or_lt with e|e
  · obtain rfl : x = y := le_antisymm hxy (by rw [e]; exact hy)
    simp
  have hs := scaleK_pos
  have h₁ := mul_le_mul_of_nonneg_left (kernel_lower hx hxy hy) (sq_nonneg (weight y))
  let s := √(1-x^2)
  let s' := √(1-y^2)
  have hs₀ : 0 < s := sqrt_pos_of_pos (by nlinarith)
  have hs₁ : 0 ≤ s' := sqrt_nonneg _
  have e₁ : weight y^2*(slopeK x*(y-x)) = s'/s*(y-x) := by
    rw [weight_sq,slopeK]
    change s'/scaleK*(scaleK/s*(y-x)) = _
    field_simp
  have hsq : s^2 = 1-x^2 := sq_sqrt (by nlinarith)
  have hsq' : s'^2 = 1-y^2 := sq_sqrt (by nlinarith)
  let t := √(1-x)
  let t' := √(1-y)
  have ht : 0 < t := sqrt_pos_of_pos (by linarith)
  have ht' : 0 ≤ t' := sqrt_nonneg _
  have htq : t^2 = 1-x := sq_sqrt (by linarith)
  have htq' : t'^2 = 1-y := sq_sqrt (by linarith)
  have htt : t' ≤ t := sqrt_le_sqrt (by linarith)
  have hts : t ≤ s := sqrt_le_sqrt (by nlinarith)
  let r := 1-s'/s
  have hr₁ : r ≤ 1 := by have := div_nonneg hs₁ hs₀.le; simp only [r]; linarith
  have hss : s' ≤ s := sqrt_le_sqrt (by nlinarith)
  have hr₀ : 0 ≤ r := by have := (div_le_one hs₀).mpr hss; simp only [r]; linarith
  have hr₂ : r*t^2 ≤ 2*(y-x) := by
    have h₂ : r*s^2 = s*(s-s') := by simp only [r]; field_simp
    have h₃ : s*(s-s') ≤ s^2-s'^2 := by nlinarith
    calc r*t^2 ≤ r*s^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hr₀
      _ ≤ 2*(y-x) := by rw [h₂]; refine h₃.trans ?_; rw [hsq,hsq']; nlinarith
  have hrt : r*t ≤ √(2*h) := by
    refine le_sqrt_of_sq_le ?_
    calc (r*t)^2 = r*(r*t^2) := by ring
      _ ≤ 1*(2*(y-x)) := mul_le_mul hr₁ hr₂ (by positivity) zero_le_one
      _ ≤ 2*h := by linarith
  have h₂ : √(2*h) ≤ 3/2*√h := by
    rw [sqrt_mul zero_le_two]
    refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
    exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ : y-x = (t-t')*(t+t') := by linear_combination -htq+htq'
  calc _ ≤ (y-x)*r := by rw [e₁] at h₁; simp only [r]; linarith
    _ ≤ (t-t')*(2*t)*r := by
        rw [h₃]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hr₀
    _ = 2*(t-t')*(r*t) := by ring
    _ ≤ 2*(t-t')*(3/2*√h) := mul_le_mul_of_nonneg_left (hrt.trans h₂) (by linarith)
    _ = _ := by simp only [t,t']; ring

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared distance, except that obtuse pairs are treated as orthogonal. -/
def apart (u v : E) : ℝ := ‖u‖^2+‖v‖^2-2*max ⟪u,v⟫ 0

theorem apart_le (u v : E) : apart u v ≤ ‖u-v‖^2 := by
  rw [apart,norm_sub_sq_real]; linarith [le_max_left ⟪u,v⟫ 0]

theorem apart_le' (u v : E) : apart u v ≤ ‖u‖^2+‖v‖^2 := by
  rw [apart]; linarith [le_max_right ⟪u,v⟫ 0]

theorem apart_nn (u v : E) : 0 ≤ apart u v := by
  rcases le_total ⟪u,v⟫ 0 with h|h
  · rw [apart,max_eq_right h]; nlinarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖]
  · rw [apart,max_eq_left h]
    have := sq_nonneg ‖u-v‖
    rw [norm_sub_sq_real] at this; linarith

theorem apart_move (u v p q : E) : apart p q ≤
    apart u v+2*(‖u-p‖+‖v-q‖)*√(apart u v)+(‖u-p‖+‖v-q‖)^2 := by
  have ha := norm_nonneg (u-p)
  have hb := norm_nonneg (v-q)
  have hr := sqrt_nonneg (apart u v)
  have hs := sq_sqrt (apart_nn u v)
  rcases le_total ⟪u,v⟫ 0 with h|h
  · have e : apart u v = ‖u‖^2+‖v‖^2 := by rw [apart,max_eq_right h]; ring
    have h₁ : ‖u‖ ≤ √(apart u v) := le_sqrt_of_sq_le (by rw [e]; linarith [sq_nonneg ‖v‖])
    have h₂ : ‖v‖ ≤ √(apart u v) := le_sqrt_of_sq_le (by rw [e]; linarith [sq_nonneg ‖u‖])
    have h₃ : ‖p‖ ≤ ‖u‖+‖u-p‖ := by
      have := norm_sub_le u (u-p); rwa [sub_sub_cancel] at this
    have h₄ : ‖q‖ ≤ ‖v‖+‖v-q‖ := by
      have := norm_sub_le v (v-q); rwa [sub_sub_cancel] at this
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
    have h₆ := pow_le_pow_left₀ (norm_nonneg _) h₄ 2
    have h₇ := apart_le' p q
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,mul_nonneg ha hb]
  · have e : apart u v = ‖u-v‖^2 := by rw [apart,max_eq_left h,norm_sub_sq_real]; ring
    have h₁ : √(apart u v) = ‖u-v‖ := by rw [e,sqrt_sq (norm_nonneg _)]
    have h₂ : ‖p-q‖ ≤ ‖u-v‖+(‖u-p‖+‖v-q‖) := by
      have e₁ : p-q = (u-v)-((u-p)-(v-q)) := by abel
      rw [e₁]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    have h₄ := apart_le p q
    rw [h₁,e]
    nlinarith

end

/-- The room that is left for the Gram entry, in squares. -/
def room (X c : ℝ) : ℝ := max (X^2-(max c 0)^2) 0

theorem room_nn (X c : ℝ) : 0 ≤ room X c := le_max_right _ _

theorem room_le {X c : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 1) : room X c ≤ 1 :=
  max_le (by nlinarith [sq_nonneg (max c 0)]) zero_le_one

theorem room_end {X c : ℝ} (hX : 0 ≤ X) (h : X ≤ c) : room X c = 0 := by
  rw [room,max_eq_right]
  have := pow_le_pow_left₀ hX (h.trans (le_max_left c 0)) 2
  linarith

theorem room_lip {X c c' : ℝ} (hc : c ≤ 1) (hc' : c' ≤ 1) : |room X c-room X c'| ≤ 2*|c-c'| := by
  have h₁ : |room X c-room X c'| ≤ |(max c 0)^2-(max c' 0)^2| := by
    have := abs_max_sub_max_le_abs (X^2-(max c 0)^2) (X^2-(max c' 0)^2) 0
    refine this.trans_eq ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  have h₂ := abs_max_sub_max_le_abs c c' 0
  have h₃ : (max c 0)^2-(max c' 0)^2 = (max c 0+max c' 0)*(max c 0-max c' 0) := by ring
  refine h₁.trans ?_
  have h₄ := le_max_right c 0
  have h₅ := le_max_right c' 0
  have h₆ : max c 0 ≤ 1 := max_le hc zero_le_one
  have h₇ : max c' 0 ≤ 1 := max_le hc' zero_le_one
  rw [h₃,abs_mul,abs_of_nonneg (by linarith)]
  exact mul_le_mul (by linarith) h₂ (abs_nonneg _) zero_le_two

/-- The decrease of the squared room is paid by the slope defect. -/
theorem room_drop {X c c' s θ : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (hs : s ≤ 2) (hg : 0 ≤ s-2*c')
    (hθ : 0 ≤ θ) (hX : 0 ≤ X) (hX' : X ≤ 1) (h : max |c| |c'| * (s-2*max |c| |c'|) ≤ 4*θ) :
    (room X c^2-room X c'^2)*(s-2*c') ≤ 16*θ*max (c'-c) 0*room X c'+24*max (c'-c) 0^2 := by
  have hr := room_nn X c'
  have hr₀ := room_nn X c
  have hr' := room_le (c := c') hX hX'
  have hp : 0 ≤ max (c'-c) 0 := le_max_right _ _
  have hrhs : 0 ≤ 16*θ*max (c'-c) 0*room X c'+24*max (c'-c) 0^2 := by positivity
  have hneg {b : ℝ} (hb : room X b ≤ room X c') (e : room X b = room X c) :
      (room X c^2-room X c'^2)*(s-2*c') ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hg
    rw [←e]
    linarith [pow_le_pow_left₀ (room_nn X b) hb 2]
  have hmono {u v : ℝ} (huv : u ≤ v) : room X v ≤ room X u := by
    refine max_le_max ?_ le_rfl
    have := pow_le_pow_left₀ (le_max_right u 0) (max_le_max huv (le_refl (0:ℝ))) 2
    linarith
  rcases le_total c' c with hcc|hcc
  · exact (hneg (hmono hcc) rfl).trans hrhs
  rcases le_total c' 0 with h₀|h₀
  · refine (hneg (b := c) ?_ rfl).trans hrhs
    rw [room,room,max_eq_right h₀,max_eq_right (hcc.trans h₀)]
  rw [max_eq_left (sub_nonneg.mpr hcc)] at hp hrhs ⊢
  let p := c'-c
  have hp : 0 ≤ p := hp
  change _ ≤ 16*θ*p*room X c'+24*p^2
  have hc₁ := (abs_le.mp hc').2
  have hc₂ := abs_le.mp hc
  have hg₂ : s-2*c' ≤ 2 := by linarith
  have h₁ : room X c-room X c' ≤ 2*c'*p := by
    have h₂ : room X c-room X c' ≤ max ((X^2-(max c 0)^2)-(X^2-(max c' 0)^2)) 0 := by
      have := le_max_left (X^2-(max c' 0)^2) 0
      have := le_max_right (X^2-(max c' 0)^2) 0
      have := le_max_left ((X^2-(max c 0)^2)-(X^2-(max c' 0)^2)) 0
      have := le_max_right ((X^2-(max c 0)^2)-(X^2-(max c' 0)^2)) 0
      rw [sub_le_iff_le_add]
      exact max_le (by unfold room; linarith) (by unfold room; linarith)
    refine h₂.trans (max_le ?_ (by positivity))
    rw [max_eq_left h₀]
    have h₃ : c'-max c 0 ≤ p := by simp only [p]; linarith [le_max_left c 0]
    have h₄ := le_max_right c 0
    have h₅ : max c 0 ≤ c' := max_le hcc h₀
    nlinarith
  have h₂ : room X c^2-room X c'^2 ≤ 4*c'*p*room X c'+4*c'^2*p^2 := by
    have h₃ : room X c ≤ room X c'+2*c'*p := by linarith
    have h₄ := pow_le_pow_left₀ hr₀ h₃ 2
    linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ hg
  have h₅ : 4*c'^2*p^2*(s-2*c') ≤ 8*p^2 := by
    have : c'^2*(s-2*c') ≤ 1*2 := mul_le_mul (pow_le_one₀ h₀ hc₁) hg₂ hg zero_le_one
    nlinarith [sq_nonneg p]
  have h₄ : 4*c'*p*room X c'*(s-2*c') ≤ 16*θ*p*room X c'+16*p^2 := by
    rcases le_or_gt |c| c' with hz|hz
    · rw [abs_of_nonneg h₀,max_eq_right hz] at h
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hp hr),sq_nonneg p]
    · have h₆ : 2*c' ≤ p := by
        rcases abs_cases c with ⟨e,_⟩|⟨e,_⟩
        · rw [e] at hz; linarith
        · rw [e] at hz; simp only [p]; linarith
      have h₇ : c'*(s-2*c') ≤ p := by nlinarith
      have h₈ : room X c'*(c'*(s-2*c')) ≤ 1*p := mul_le_mul hr' h₇ (mul_nonneg h₀ hg) zero_le_one
      have : 0 ≤ 16*θ*p*room X c' := by positivity
      nlinarith
  linarith

end Lloyd.Joint
