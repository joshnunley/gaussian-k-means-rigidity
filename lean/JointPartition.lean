import JointRowReplace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}

def part (v : κ → ℝ) := ∑ i, exp (v i)
def fraction (p : ℝ) (v : κ → ℝ) := (part v)^p

theorem fraction_meas (p : ℝ) : Measurable (fraction (κ := κ) p) := by
  unfold fraction part;fun_prop

theorem part_pos [Nonempty κ] (v : κ → ℝ) : 0 < part v :=
  sum_pos (fun i _ => exp_pos (v i)) univ_nonempty

def gibbs [Nonempty κ] (v : κ → ℝ) : Weights κ where
  mass i := exp (v i)/part v
  nonneg i := div_nonneg (exp_pos _).le (part_pos v).le
  total := by rw [←sum_div];exact div_self (part_pos v).ne'

theorem fraction_insert [Nonempty κ] (p t : ℝ) (v y : κ → ℝ) :
    fraction p (v + t • y) = fraction p v * (gibbs v).insertRow p t y := by
  have he : part (v+t • y) = part v * (gibbs v).avg (fun i => exp (t*y i)) := by
    rw [Weights.avg,mul_sum]
    unfold part
    apply sum_congr rfl
    intro i _
    change exp (v i + t*y i) = part v * (exp (v i)/part v * exp (t*y i))
    rw [exp_add,←mul_assoc,mul_div_cancel₀ _ (part_pos v).ne']
  have h : 0 ≤ (gibbs v).avg (fun i => exp (t*y i)) :=
    sum_nonneg fun i _ => mul_nonneg ((gibbs v).nonneg i) (exp_pos _).le
  rw [fraction,he,mul_rpow (part_pos v).le h];rfl

theorem fraction_bound (hp : 0 ≤ p) (v : κ → ℝ) (i : κ) :
    exp (p*v i) ≤ fraction p v := by
  rw [mul_comm,exp_mul]
  exact rpow_le_rpow (exp_pos _).le
    (single_le_sum (f := fun i => exp (v i)) (fun j _ => (exp_pos _).le) (mem_univ i)) hp

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.fraction_insert
