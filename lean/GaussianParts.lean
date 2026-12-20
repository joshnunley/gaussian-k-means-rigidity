import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Lloyd.Gauss

theorem compare_parts {a b c a₁ a₂ b₁ b₂ c₁ c₂ t : ℝ}
    (ha : a₁ + a₂ = a) (hb : b₁ + b₂ = b) (hc : c₁ + c₂ = c)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : a₂ = t*a) (hu : b₂ = t*b)
    (hl : a₁*b₁ ≤ c₁^2) (hh : a₂*b₂ < c₂^2)
    (he : a*b = c^2) : False := by
  have ha' : a₁ = (1-t)*a := by linarith only [ha,ht]
  have hb' : b₁ = (1-t)*b := by linarith only [hb,hu]
  rw [ha',hb',mul_mul_mul_comm,he,← sq,← mul_pow] at hl
  rw [ht,hu,mul_mul_mul_comm,he,← sq,← mul_pow] at hh
  have h₁ : (1-t)*c ≤ c₁ := le_of_sq_le_sq hl hc₁
  have h₂ : t*c < c₂ := lt_of_not_ge (fun h => not_lt.mpr (pow_le_pow_left₀ hc₂ h 2) hh)
  linarith only [h₁,h₂,hc]

end Lloyd.Gauss
