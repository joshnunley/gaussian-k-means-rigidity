import JointChainMetric

noncomputable section
namespace Lloyd.Joint

/-- A constant fixed before the choice of h. -/
structure ChainScale (b A : ℝ) : Prop where
  band : 1/2 ≤ b
  top : b < 1
  large : 65536 ≤ A
  main : 2^20 * (336*8192 + 16*(highRate b)^2) ≤ (lowRate b)^2*A

variable {b A h d L H : ℝ}

theorem low_rate_pos (hb : 1/2 ≤ b) (hb' : b < 1) : 0 < lowRate b := by
  unfold lowRate
  nlinarith

theorem scale_exists (hb : 1/2 ≤ b) (hb' : b < 1) : ∃ A, ChainScale b A := by
  let p := 2^20 * (336*8192 + 16*(highRate b)^2)
  refine ⟨max 65536 (p/(lowRate b)^2),hb,hb',le_max_left _ _,?_⟩
  rw [mul_comm ((lowRate b)^2)]
  exact (div_le_iff₀ (pow_pos (low_rate_pos hb hb') 2)).mp (le_max_right _ _)

namespace ChainScale
variable (c : ChainScale b A)
include c

theorem step_small (hh : 0 < h) (hu : h ≤ 1/2) (hd : 0 ≤ d)
    (hl : L ≤ 1) (hmin : A*h^3/16 ≤ d^2*L) : h^2 ≤ d/64 := by
  have ha := mul_le_mul_of_nonneg_right c.large (pow_nonneg hh.le 3)
  have hb := mul_le_mul_of_nonneg_left hl (sq_nonneg d)
  have he := mul_le_mul_of_nonneg_left (show h ≤ 1 by linarith) (pow_nonneg hh.le 3)
  by_contra! ht
  have hp : d^2 < (64*h^2)^2 := pow_lt_pow_left₀ (by linarith) hd (by decide)
  linarith only [ha,hb,he,hmin,hp]

theorem pressure (hh : 0 < h) (hd : 0 ≤ d) (hl : A*h < L)
    (hmin : A*h^3/16 ≤ d^2*L) (hH : L/4 ≤ H) :
    4*highRate b*h^2 ≤ (lowRate b*(d/64))*H ∧
    336*h*(8192*L*h^2) ≤ ((lowRate b*(d/64))*H)^2 := by
  have ha : 1 ≤ A := by linarith only [c.large]
  have hlh : h ≤ L := by linarith only [hl,mul_le_mul_of_nonneg_right ha hh.le]
  have hL := hh.le.trans hlh
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hp := low_rate_pos c.band c.top
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ L/4 by positivity) hH 2)
    (sq_nonneg (lowRate b*(d/64)))
  have h₂ := mul_le_mul_of_nonneg_right hmin (mul_nonneg (sq_nonneg (lowRate b)) hL)
  have h₃ := mul_le_mul_of_nonneg_right c.main (mul_nonneg (pow_nonneg hh.le 3) hL)
  have h₄ : (336*8192+16*(highRate b)^2)*L*h^3 ≤ ((lowRate b*(d/64))*H)^2 := by
    linarith only [h₁,h₂,h₃]
  constructor
  · have hs : (4*highRate b*h^2)^2 ≤ ((lowRate b*(d/64))*H)^2 := by
      linarith only [h₄,mul_nonneg hL (pow_nonneg hh.le 3),
        mul_le_mul_of_nonneg_right hlh (mul_nonneg (sq_nonneg (highRate b)) (pow_nonneg hh.le 3))]
    exact le_of_sq_le_sq hs (by positivity)
  linarith only [h₄,mul_nonneg (sq_nonneg (highRate b))
    (mul_nonneg hL (pow_nonneg hh.le 3))]

end ChainScale
end Lloyd.Joint
#print axioms Lloyd.Joint.ChainScale.pressure
