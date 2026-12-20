import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set Filter Topology
noncomputable section
namespace Lloyd.Soft

def σ (m : ℕ) (x : ℝ) := (1 + Real.exp (-(m*x)))⁻¹
def gradient (m : ℕ) (x : ℝ) := (m:ℝ)*σ m x*(1-σ m x)

theorem positive (m : ℕ) (x : ℝ) : 0 < σ m x := by unfold σ; positivity
theorem bounded (m : ℕ) (x : ℝ) : σ m x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem gradient_bound (m : ℕ) (x : ℝ) : |gradient m x| ≤ m := by
  have hp := (positive m x).le
  have hl := bounded m x
  rw [gradient,abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (sub_nonneg.mpr hl))]
  exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hp) (sub_le_self _ hp)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

theorem deriv_at (m : ℕ) (x : ℝ) : HasDerivAt (σ m) (gradient m x) x := by
  have hp : 0 < 1 + Real.exp (-(m*x)) := by positivity
  have hd := (((((hasDerivAt_id' x).const_mul (m:ℝ)).neg).exp).const_add 1).inv hp.ne'
  convert! hd using 1
  unfold gradient σ
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem cont (m : ℕ) : Continuous (σ m) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_at m x).continuousAt

theorem grad_cont (m : ℕ) : Continuous (gradient m) :=
  (continuous_const.mul (cont m)).mul (continuous_const.sub (cont m))

theorem midpoint (m : ℕ) (x y : ℝ) :
    σ m x * σ m y ≤ σ m ((x+y)/2)^2 := by
  let u := Real.exp (-(m*x)/2)
  let v := Real.exp (-(m*y)/2)
  have hu : u^2 = Real.exp (-(m*x)) := by unfold u;rw [sq,← Real.exp_add,add_halves]
  have hv : v^2 = Real.exp (-(m*y)) := by unfold v;rw [sq,← Real.exp_add,add_halves]
  have ht : u*v = Real.exp (-(m*((x+y)/2))) := by
    unfold u v
    rw [← Real.exp_add]
    congr 1
    ring
  unfold σ
  rw [← mul_inv,inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← hu,← hv,← ht]
  linarith only [sq_nonneg (u-v)]

theorem to_one {α : Type*} {L : Filter α} {m : α → ℕ} {x : α → ℝ} {r : ℝ}
    (hm : Tendsto m L atTop) (hx : Tendsto x L (𝓝 r)) (hr : 0 < r) :
    Tendsto (fun p => σ (m p) (x p)) L (𝓝 1) := by
  have ht : Tendsto (fun p => (m p:ℝ)*x p) L atTop := by
    have hl := (tendsto_natCast_atTop_atTop.comp hm).atTop_mul_const (half_pos hr)
    exact tendsto_atTop_mono' _ (by
      filter_upwards [hx.eventually (lt_mem_nhds (half_lt_self hr))] with p hp
      exact mul_le_mul_of_nonneg_left (le_of_lt hp) (Nat.cast_nonneg _)) hl
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_add 1
  rw [add_zero] at h
  simpa only [inv_one,Function.comp_apply,σ] using h.inv₀ one_ne_zero

theorem to_zero {α : Type*} {L : Filter α} {m : α → ℕ} {x : α → ℝ} {r : ℝ}
    (hm : Tendsto m L atTop) (hx : Tendsto x L (𝓝 r)) (hr : r < 0) :
    Tendsto (fun p => σ (m p) (x p)) L (𝓝 0) := by
  have he (m : ℕ) (x : ℝ) : σ m x = 1-σ m (-x) := by
    have hp := Real.exp_pos (m*x)
    unfold σ
    rw [mul_neg,neg_neg,Real.exp_neg]
    field_simp
    ring
  have h := (to_one hm hx.neg (neg_pos.mpr hr)).const_sub 1
  rw [sub_self] at h
  exact h.congr' (Eventually.of_forall fun _ => (he _ _).symm)

end Lloyd.Soft
#print axioms Lloyd.Soft.deriv_at
#print axioms Lloyd.Soft.midpoint
