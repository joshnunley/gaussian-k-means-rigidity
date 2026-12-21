import JointExpTaylor
import JointPowerGlobal
open Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ]

structure Weights (κ : Type) [Fintype κ] where
  mass : κ → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Weights
variable (w : Weights κ) {f g : κ → ℝ}

def avg (f : κ → ℝ) := ∑ i, w.mass i * f i

theorem const (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [avg,←sum_mul,w.total,one_mul]

theorem add (f g : κ → ℝ) : w.avg (fun i => f i+g i) = w.avg f + w.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem sub (f g : κ → ℝ) : w.avg (fun i => f i-g i) = w.avg f - w.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem scale (c : ℝ) (f : κ → ℝ) : w.avg (fun i => c*f i) = c*w.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mono (h : ∀ i, f i ≤ g i) : w.avg f ≤ w.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem abs_le_avg (h : ∀ i, |f i| ≤ g i) : |w.avg f| ≤ w.avg g := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (w.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem cube (hf : ∀ i, 0 ≤ f i) : (w.avg f)^3 ≤ w.avg (fun i => f i^3) := by
  let m := w.avg f
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hf i)
  have h := w.mono (f := fun i => m^3 + 3*m^2*(f i-m)) (g := fun i => f i^3)
    (fun i => by
      linarith only [mul_nonneg (sq_nonneg (f i-m)) (add_nonneg (hf i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm))])
  rw [w.add,w.const,w.scale,w.sub,w.const,show w.avg f = m from rfl,
    sub_self,mul_zero,add_zero] at h
  exact h

theorem exp_avg (f : κ → ℝ) : exp (w.avg f) ≤ w.avg (fun i => exp (f i)) := by
  let m := w.avg f
  have h := w.mono (f := fun i => exp m * (f i-m+1)) (g := fun i => exp (f i))
    (fun i => (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos m).le).trans_eq
      (by rw [←exp_add,add_sub_cancel]))
  rw [w.scale,w.add,w.sub,w.const,w.const,show w.avg f = m from rfl,
    sub_self,zero_add,mul_one] at h
  exact h

end Weights
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Weights.exp_avg
#print axioms Lloyd.Joint.Trial.Weights.cube
