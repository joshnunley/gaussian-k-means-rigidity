import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The midpoint deficit in the directional derivative

H is the log of the transverse Gaussian content along the segment
from (0,s) to (t,0).  The log of the remaining factor is exactly
quadratic. Its linear and constant terms can be arbitrary.
-/
open Set Filter Topology
noncomputable section
namespace Lloyd.Face

def gap (H : ℝ → ℝ) : ℝ := 2*H (1/2) - H 0 - H 1

theorem concave_gap {H : ℝ → ℝ} {d : ℝ}
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) H) (hd : HasDerivAt H d 0) :
    0 ≤ gap H ∧ H 1 - H 0 ≤ d - gap H := by
  have ha : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hb : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h := hc.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
  have h' := hc.neg.le_slope_of_hasDerivAt ha hm (by norm_num) hd.neg
  rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, sub_zero] at h'
  unfold gap
  constructor <;> linarith

/-- Directional tangent inequality. The input on F is just its endpoint
values, its directional derivative at the initial point, and the
factorization into a normal and transverse factor. -/
theorem tangent {s t l f g v w c a : ℝ} {H F : ℝ → ℝ}
    (hf : 0 < f) (hg : 0 < g) (hl : 0 < l)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) H)
    (h0 : F 0 = f) (h1 : F 1 = g) (hd : HasDerivAt F (t*v-s*w) 0)
    (hh : ∀ z, H z = Real.log (F z) - c - a*z + (s+t)^2/(2*l^2)*z^2) :
    0 ≤ gap H ∧ Real.log (g/f) ≤
      ((t-s)*w + t*(v-w-2*s*f/l^2))/f - (s-t)^2/(2*l^2) - gap H := by
  have hd' : HasDerivAt H ((t*v-s*w)/f - a) 0 := by
    have hp := (hd.log (by rw [h0]; exact hf.ne')).sub_const c
    have hz := hasDerivAt_id' (0:ℝ)
    have hq := (hp.sub (hz.const_mul a)).add
      ((hz.pow 2).const_mul ((s+t)^2/(2*l^2)))
    rw [show H = _ from funext hh]
    simp [h0] at hq
    exact hq
  obtain ⟨hp, hv⟩ := concave_gap hc hd'
  rw [hh 1, hh 0, h0, h1] at hv
  refine ⟨hp, ?_⟩
  rw [Real.log_div hg.ne' hf.ne']
  have he : ((t-s)*w+t*(v-w-2*s*f/l^2))/f - (s-t)^2/(2*l^2) =
      (t*v-s*w)/f - (s+t)^2/(2*l^2) := by
    field_simp
    ring
  rw [he]
  linarith

end Lloyd.Face
#print axioms Lloyd.Face.tangent
