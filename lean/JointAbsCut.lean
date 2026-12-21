import JointAbsInterval
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
namespace Absolute

theorem cut (q b t x : ℝ) (hq : q ≠ 0) (ht : q*t + b = 0)
    (hx : x ≠ 0) (hy : x ≠ t) :
    phase x * phase (q*x+b) * rem q b x =
      phase q * rem q b x + 2*phase b*((Ioi 0).indicator (rem q b) x -
        (Ioi t).indicator (rem q b) x) := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · rw [indicator_of_notMem (notMem_Ioi.mpr h.le),indicator_of_notMem (notMem_Ioi.mpr k.le)]
    rcases lt_or_gt_of_ne hq with m|m
    · simp [phase,h,m,show ¬q*x+b < 0 by nlinarith]
    simp [phase,h,m.not_gt,show q*x+b < 0 by nlinarith]
  · rw [indicator_of_notMem (notMem_Ioi.mpr h.le),indicator_of_mem (mem_Ioi.mpr k)]
    rcases lt_or_gt_of_ne hq with m|m
    · rw [phase,phase,phase,phase]
      simp only [h,m,show q*x+b < 0 by nlinarith,show b < 0 by nlinarith,if_true];ring
    simp only [phase,h,m.not_gt,show ¬q*x+b < 0 by nlinarith,show ¬b < 0 by nlinarith,
      if_true,if_false];ring
  · rw [indicator_of_mem (mem_Ioi.mpr h),indicator_of_notMem (notMem_Ioi.mpr k.le)]
    rcases lt_or_gt_of_ne hq with m|m
    · simp only [phase,h.not_gt,m,show ¬q*x+b < 0 by nlinarith,show ¬b < 0 by nlinarith,
        if_true,if_false];ring
    simp only [phase,h.not_gt,m.not_gt,show q*x+b < 0 by nlinarith,show b < 0 by nlinarith,
      if_true,if_false];ring
  rw [indicator_of_mem (mem_Ioi.mpr h),indicator_of_mem (mem_Ioi.mpr k)]
  rcases lt_or_gt_of_ne hq with m|m
  · simp [phase,h.not_gt,m,show q*x+b < 0 by nlinarith]
  simp [phase,h.not_gt,m.not_gt,show ¬q*x+b < 0 by nlinarith]

theorem density_center : 2*gaussianPDFReal 0 1 0 = center := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,zero_pow (by decide : 2 ≠ 0),
    neg_zero,zero_div,exp_zero]
  rw [center,sqrt_div (by norm_num),sqrt_mul (by norm_num)]
  field_simp
  norm_num

theorem noAtom (a : ℝ) : ∀ᵐ x ∂γ, x ≠ a := by
  have ht : γ {a} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact ht

theorem cut_integral (q b : ℝ) (hq : q ≠ 0) :
    (∫ x, phase x * phase (q*x+b) * rem q b x ∂γ) = center*|b| := by
  let t := -b/q
  have ht : q*t+b = 0 := by unfold t; field_simp;ring
  have hi := rem_int q b
  have h (a : ℝ) : Integrable ((Ioi a).indicator (rem q b)) γ :=
    hi.indicator measurableSet_Ioi
  have hj : Integrable (fun x => 2*phase b*((Ioi 0).indicator (rem q b) x -
      (Ioi t).indicator (rem q b) x)) γ := ((h 0).sub (h t)).const_mul _
  have he := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t)
    hi.integrableOn hi.integrableOn
  have hs := rem_interval q b t ht
  have hr : (∫ x in Ioi 0, rem q b x ∂γ) - (∫ x in Ioi t, rem q b x ∂γ) =
      b*gaussianPDFReal 0 1 0 := (eq_sub_of_add_eq he).symm.trans hs
  have hc : (fun x => phase x * phase (q*x+b) * rem q b x) =ᵐ[γ]
      fun x => phase q * rem q b x + 2*phase b*((Ioi 0).indicator (rem q b) x -
        (Ioi t).indicator (rem q b) x) := by
    filter_upwards [noAtom 0,noAtom t] with x hx hy
    exact cut q b t x hq ht hx hy
  rw [integral_congr_ae hc,integral_add (hi.const_mul _) hj,integral_const_mul,
    integral_const_mul,integral_sub (h 0) (h t),integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi,hr,rem_zero,←density_center,←phase_mul b]
  ring

end Absolute
end Lloyd.Joint
