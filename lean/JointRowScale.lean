import JointGaussianSum
import JointRowSubgaussian
import JointRowGaussian
open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {d : ℕ} {V : ι → Space d}
    {A : κ → ι → Space d}
variable {n : ℕ} {u : κ → EuclideanSpace ℝ κ} {β : ℝ}

def ratioND (n d : ℕ) : ℝ := √((d:ℝ)/n)

theorem ratioND_pos (hn : 0 < n) (hd : 0 < d) : 0 < ratioND n d := by
  unfold ratioND;positivity

theorem ratioND_cube (hn : 0 < n) (d : ℕ) : n * ratioND n d ^3 = d * ratioND n d := by
  rw [pow_succ _ 2,←mul_assoc]
  congr 1
  unfold ratioND
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

omit [Fintype κ] in
theorem sample_scale (hn : 0 < n) (hd : 0 < d) (w : ι → ℝ) (A : κ → ι → Space d)
    (β : ℝ) (X : Sample n d) :
    totalRow (fun z => (β*ratioND n d) • (fun s => row w (A s) z)) n X =
      fun s => β*(d * weighted w (A s) X) := by
  funext s
  rw [field_scale hn hd]
  simp only [totalRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←mul_sum,ratioND,mul_assoc]

theorem normal_scale (d : ℕ) (u : κ → EuclideanSpace ℝ κ) (β : ℝ)
    (X : Fin n → EuclideanSpace ℝ κ) :
    totalRow (fun z => (β*ratioND n d) • (fun s => ⟪u s,z⟫)) n X =
      fun s => β*√(d:ℝ) * ⟪u s,scaledSum (√(n:ℝ))⁻¹ X⟫ := by
  funext s
  simp only [totalRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,scaledSum,
    inner_sum,real_inner_smul_right,←mul_sum,ratioND,sqrt_div (Nat.cast_nonneg _)]
  ring

theorem replacement_factor (hn : 0 < n) (hd : 0 < d) (hb : 0 ≤ β) (hB : 0 ≤ B) :
    (ENNReal.ofReal (1+68*(β*ratioND n d)^3*B))^n ≤
      ENNReal.ofReal (exp ((d:ℝ)*(68*β^3*B*ratioND n d))) := by
  have hr := ratioND_pos hn hd
  rw [←ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := add_one_le_exp (68*(β*ratioND n d)^3*B)
  rw [add_comm] at he
  apply (pow_le_pow_left₀ (by positivity) he n).trans
  rw [←exp_nat_mul]
  apply le_of_eq
  congr 1
  linear_combination 68*β^3*B * ratioND_cube hn d

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.sample_scale
#print axioms Lloyd.Joint.Trial.normal_scale
#print axioms Lloyd.Joint.Trial.replacement_factor
