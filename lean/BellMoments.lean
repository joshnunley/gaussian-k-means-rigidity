import PlaneEstimates
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Set Filter Topology MeasureTheory
noncomputable section
namespace Lloyd.Gauss

theorem bell_first_int : Integrable (fun x => x * bell x) :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

theorem bell_second_int : Integrable (fun x => x^2 * bell x) := by
  simpa only [Real.rpow_two,bell] using
    integrable_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)
      (show (-1:ℝ) < 2 by norm_num)

theorem bell_first : (∫ x, x*bell x) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * bell x) volume
  simp only [bell,neg_sq,neg_mul,integral_neg] at h
  simp only [bell,neg_mul]
  linarith

theorem bell_high : Tendsto (fun x => x*bell x) atTop (𝓝 0) := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  have h : Tendsto (fun x => x^2*bell x) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,zero_mul,mul_zero,bell,neg_mul,
      ← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using hl.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx (bell_pos _).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact mul_le_mul_of_nonneg_right (by nlinarith : x ≤ x^2) (bell_pos x).le

theorem bell_low : Tendsto (fun x => x*bell x) atBot (𝓝 0) := by
  simpa only [Function.comp_def,bell,neg_sq,neg_mul,neg_neg,neg_zero] using
    (bell_high.comp tendsto_neg_atBot_atTop).neg

theorem bell_second : (∫ x, x^2*bell x) = ∫ x, bell x := by
  have hd (x : ℝ) : HasDerivAt (fun y => y*bell y) (bell x-x^2*bell x) x := by
    have h := hasDerivAt_id' x
    unfold bell
    convert! h.mul (((h.pow 2).const_mul (-(1/2))).exp) using 1
    norm_num
    ring
  have he := integral_of_hasDerivAt_of_tendsto hd (bell_int.sub bell_second_int) bell_low bell_high
  rw [integral_sub bell_int bell_second_int,sub_self,sub_eq_zero] at he
  exact he.symm

end Lloyd.Gauss
#print axioms Lloyd.Gauss.bell_second
