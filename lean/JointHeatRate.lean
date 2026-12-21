import JointHeatRaise
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat

namespace Flow
variable {D : κ → κ → ℝ} {c h : ℝ} {F : Flow κ a}

theorem pair_floor (F : Flow κ a) (hd : ∀ i j, -h ≤ D i j) (t : ℝ) (x : κ → ℝ) :
    -h*(a*F.f t x)^2 ≤ ∑ i, ∑ j, D i j*F.g i t x*F.g j t x := by
  rw [←F.total,sq,sum_mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _ _) (F.nonneg _ _ _))
    (F.nonneg _ _ _)

theorem raise_trace (ha : 0 < a) (hp : 0 < p) (t : ℝ) (x : κ → ℝ)
    (D : κ → κ → ℝ) :
    (∑ i, ∑ j, D i j * (F.raise ha hp).H i j t x) = coeff p (F.f t x) *
      ((∑ i, ∑ j, D i j * F.H i j t x) - (1-p)*
        (∑ i, ∑ j, D i j * F.g i t x * F.g j t x) / F.f t x) := by
  simp only [raise,adjust,mul_sum,sum_div,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Test.rate (hf : F.Test D c) (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : ∀ i j, -h ≤ D i j) :
    (F.raise ha hp).Test D (c+(a-p*a)*h) := by
  intro t x ht
  rw [raise_trace]
  have hz := F.pos t x
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (F.pair_floor hd t x) (sub_nonneg.mpr hp')) hz.le) ht
  have he : speed t*((1-p)*(-h*(a*F.f t x)^2)/F.f t x) =
      -(speed t*(a*((a-p*a)*h)*F.f t x)) := by field_simp
  rw [he] at hb
  have hl := mul_le_mul_of_nonneg_left (sub_le_sub (hf t x ht) hb) (coeff_pos hp hz).le
  change coeff p (F.f t x)*F.T t x + _ ≤ speed t*(p*a*(c+(a-p*a)*h)*(F.f t x)^p)
  have hr := coeff_mul hz p
  linear_combination hl + speed t*a*(c+(a-p*a)*h)*hr

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.Test.rate
