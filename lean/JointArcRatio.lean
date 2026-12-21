import JointArcGain
open MeasureTheory
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Arc
variable {N i : ℕ}

variable {x y t r : ℝ}

theorem shifted (hxy : x ≤ y) (hy : y < 1) (ht : 0 ≤ t) (ht' : t ≤ x)
    (hr : 1 ≤ r) (he : 1-x = r^2*(1-y)) : slopeK (y-t) ≤ r*slopeK (x-t) := by
  have hy' : |y-t| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hx' : |x-t| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hh : 1-(x-t) ≤ r^2*(1-(y-t)) := by
    linarith only [he, mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) ht]
  have he' : 1-(x-t)^2 ≤ r^2*(1-(y-t)^2) := by
    have ha := mul_le_mul hh (show 1+(x-t) ≤ 1+(y-t) by linarith)
      (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
    linarith only [ha]
  have hp := inner_pos hy'
  have hb := sqrt_le_sqrt he'
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by linarith : 0 ≤ r)] at hb
  rw [slopeK,slopeK,←mul_div_assoc,div_le_div_iff₀
    (sqrt_pos_of_pos hp) (sqrt_pos_of_pos (inner_pos hx'))]
  linarith only [mul_le_mul_of_nonneg_left hb scaleK_pos.le]

theorem loss_int (ht : 0 ≤ t) (ht' : t ≤ x) (hu : x ≤ 1) :
    IntervalIntegrable (fun u => slopeK (x-u)) volume 0 t ∧
      (∫ u in (0:ℝ)..t, slopeK (x-u)) = K x - K (x-t) := by
  have hi := slopeK_int (sub_nonneg.mpr ht') (sub_le_self x ht) hu
  constructor
  · simpa only [sub_self,sub_sub_cancel] using hi.symm.comp_sub_left x
  rw [intervalIntegral.integral_comp_sub_left,sub_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_le_self x ht)
    K_cont.continuousOn (fun z hz => K_deriv (x := z) (by
      rw [abs_of_nonneg ((sub_nonneg.mpr ht').trans hz.1.le)]
      exact hz.2.trans_le hu)) hi

theorem loss_ratio (hxy : x ≤ y) (hy : y < 1) (ht : 0 ≤ t)
    (ht' : t ≤ x) (hr : 1 ≤ r) (he : 1-x = r^2*(1-y)) :
    K y - K (y-t) ≤ r*(K x - K (x-t)) := by
  obtain ⟨hx',e⟩ := loss_int ht ht' (hxy.trans hy.le)
  obtain ⟨hy',e'⟩ := loss_int ht (ht'.trans hxy) hy.le
  rw [←e,←e',←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht hy' (hx'.const_mul r)
    (fun _ hk => shifted hxy hy hk.1 (hk.2.trans ht') hr he)

theorem ratio_step (hi : i+1 < N) :
    1-level N i = (1+1/left N (i+1))^2*(1-level N (i+1)) := by
  have hN : 0 < N := by omega
  have hj : 0 < left N (i+1) := zero_lt_one.trans_le (left_pos hi)
  unfold level
  rw [left_step (show i < N by omega)]
  field_simp
  ring

end Lloyd.Joint.Arc
#print axioms Lloyd.Joint.Arc.loss_ratio
