import JointRiemannLoss

open MeasureTheory
noncomputable section
namespace Lloyd.Joint
variable {x u y z b r : ℝ}

theorem kernel_support (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z < 1) :
    K y - K z ≤ slopeK y * (y-z) := by
  rcases le_total y z with h|h
  · linarith only [kernel_lower hy h hz'.le]
  exact kernel_upper hz h hy'

/-- Bounds valid throughout the band, including signed increments
whose final cross entry is nonnegative. -/
theorem band_control (hx : 1/2 ≤ x) (hxb : x ≤ b) (hu : 1/2 ≤ u) (hub : u ≤ b)
    (hb : b < 1) (hy : 0 ≤ y) (hxy : y^2 ≤ x*u) (hr : SlopeRatio x u y r) :
    (1-b^2)/16 * (x+u-2*y) ≤ 1-r ∧
    1-r ≤ 4/(1-b^2)^2 * (x+u-2*y) := by
  have hx0 : 0 ≤ x := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hb0 := hx0.trans hxb
  have hp : 0 < 1-b^2 := by nlinarith
  have hxu : x*u ≤ b^2 := by simpa [sq] using mul_le_mul hxb hub hu0 hb0
  have hyb := hxy.trans hxu
  have hy' : y ≤ 1 := by nlinarith
  have hle := (ratio_gap hx0 (hxb.trans hb.le) hy hy' hxy hr).1
  have hd := sub_nonneg.mpr hxy
  have ht : 0 ≤ x+u-2*y := by
    by_contra! he
    have hs : (x+u)^2 < (2*y)^2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    nlinarith [sq_nonneg (x-u)]
  have ht' : (x-u)^2 + 4*(x*u-y^2) = (x+u-2*y)*(x+u+2*y) := by ring
  have hi : (1-r^4)*(1-y^2)^2 =
      (x-u)^2 + (x*u-y^2)*(2-y^2-x*u) := by linarith only [hr.2.2]
  constructor
  · have h1 := mul_nonneg ht (show 0 ≤ x+u+2*y-1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 2*(1-b^2) ≤ 2-y^2-x*u by linarith) hd
    have h3 := mul_le_mul_of_nonneg_left
      (show x+u-2*y ≤ (x-u)^2 + 4*(x*u-y^2) by linarith only [h1,ht']) hp.le
    have h4 := mul_nonneg (sq_nonneg b) (sq_nonneg (x-u))
    have h5 := mul_le_of_le_one_right (sub_nonneg.mpr (show r^4 ≤ 1 from pow_le_one₀ hr.1 hle))
      (show (1-y^2)^2 ≤ 1 from pow_le_one₀ (by linarith) (by nlinarith))
    have h6 := fourth_upper hr.1 hle
    linarith only [hle,h2,h3,h4,h5,h6,hi, sq_nonneg (x-u)]
  · have h1 := mul_le_mul_of_nonneg_left (show x+u+2*y ≤ 4 by linarith) ht
    have h2 := mul_le_mul_of_nonneg_left (show 2-y^2-x*u ≤ 4 by
      linarith only [sq_nonneg y,mul_nonneg hx0 hu0]) hd
    have h3 : r^4 ≤ r := by
      have hr3 : r^3 ≤ 1 := pow_le_one₀ hr.1 hle
      linarith only [mul_le_mul_of_nonneg_right hr3 hr.1]
    have h4 := mul_le_mul (sub_le_sub_left h3 1)
      (pow_le_pow_left₀ hp.le (sub_le_sub_left hyb 1) 2)
      (sq_nonneg _) (sub_nonneg.mpr (show r^4 ≤ 1 from pow_le_one₀ hr.1 hle))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hp 2)).mpr
    linarith only [h1,h2,h4,ht',hi]

end Lloyd.Joint
#print axioms Lloyd.Joint.kernel_support
#print axioms Lloyd.Joint.band_control
