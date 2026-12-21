import JointHeatTest
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

namespace Flow

theorem fixed_deriv (F : Flow κ a) (t : ℝ) (x : κ → ℝ) :
    HasDerivAt (fun s => F.f s x) (F.T t x) t := by
  simpa only [curve,smul_zero,add_zero,vel,sub_zero,Pi.zero_apply,mul_zero,sum_const_zero] using
    F.time x 0 0 t

theorem Test.endpoints {c : ℝ} (h : F.Test 0 c) (x : κ → ℝ) :
    F.f (π/2) x ≤ exp (a*c/2)*F.f 0 x := by
  let w := fun t => exp (-(a*c/2)*sin t^2)
  let G := fun t => F.f t x * w t
  let g := fun t => (F.T t x - speed t*(a*c*F.f t x))*w t
  have hd (t : ℝ) : HasDerivAt G (g t) t := by
    convert! (F.fixed_deriv t x).mul
      ((((hasDerivAt_sin t).pow 2).const_mul (-(a*c/2))).exp) using 1
    simp only [g,w,Pi.pow_apply,speed]
    ring
  have hp : 0 ≤ π/2 := by positivity
  have he : AntitoneOn G (Set.Icc 0 (π/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) (π/2) := interior_subset ht
    have hs : 0 ≤ speed t := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht'.1
      (ht'.2.trans (by linarith [Real.pi_pos]))) (cos_nonneg_of_mem_Icc
        ⟨by linarith [ht'.1],ht'.2⟩)
    have hb := h t x hs
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,add_zero] at hb
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (exp_pos _).le
  have hl := he (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simp only [G,w,sin_pi_div_two,sin_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_one,mul_zero,exp_zero,exp_neg,←div_eq_mul_inv] at hl
  rw [mul_comm]
  exact (div_le_iff₀ (exp_pos _)).mp hl

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.Test.endpoints
