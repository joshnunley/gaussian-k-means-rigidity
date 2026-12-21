import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Function
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {i j k : ι} {r s t : ℝ}

def bil (G : ι → ι → ℝ) (v w : ι → ℝ) :=
  ∑ i, ∑ j, v i * w j * G i j

def PSD (G : ι → ι → ℝ) := ∀ v, 0 ≤ bil G v v

def Sym (G : ι → ι → ℝ) := ∀ i j, G i j = G j i

theorem bil_swap (h : Sym G) (v w : ι → ℝ) : bil G v w = bil G w v := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i,mul_comm (v j)]

theorem bil_ax (G : ι → ι → ℝ) (v w z : ι → ℝ) (a : ℝ) :
    bil G (fun i => v i + a*w i) z = bil G v z + a*bil G w z := by
  simp only [bil,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem null_space (h : Sym G) (hg : PSD G) {v : ι → ℝ} (hv : bil G v v = 0) (w : ι → ℝ) :
    bil G v w = 0 := by
  have he (a : ℝ) : 0 ≤ 2*a*bil G v w + a^2 * bil G w w := by
    have hx := hg (fun i => v i + a*w i)
    rw [bil_ax,bil_swap h v,bil_swap h w,bil_ax,bil_ax,hv,bil_swap h w] at hx
    linarith only [hx]
  have hp := hg w
  have hx := he (-bil G v w / (bil G w w + 1))
  have hn : 0 < bil G w w + 1 := by linarith
  field_simp at hx
  nlinarith only [hx,mul_nonneg (sq_nonneg (bil G v w)) hp]

variable [DecidableEq ι]
def unitVec (i j : ι) : ℝ := if i=j then 1 else 0

theorem bil_entry (G : ι → ι → ℝ) (i j : ι) :
    bil G (unitVec i) (unitVec j) = G i j := by
  simp [bil, unitVec, ite_mul, mul_ite]

theorem coincide (h : Sym G) (hg : PSD G) (h₁ : G i i = r) (h₂ : G j j = r)
    (h₃ : G i j = s*r) (hs : s*s = 1) (k : ι) : G i k = s * G j k := by
  let v := fun a => unitVec i a + (-s)*unitVec j a
  have hv : bil G v v = 0 := by
    unfold v
    rw [bil_ax,bil_swap h (unitVec i),bil_swap h (unitVec j),bil_ax,bil_ax]
    simp only [bil_entry,h₁,h₂,h j i,h₃]
    linarith only [congrArg (fun x : ℝ => x*r) hs]
  have hx := null_space h hg hv (unitVec k)
  unfold v at hx
  rw [bil_ax,bil_entry,bil_entry] at hx
  linarith only [hx]

end Lloyd.Joint
#print axioms Lloyd.Joint.null_space
#print axioms Lloyd.Joint.coincide

