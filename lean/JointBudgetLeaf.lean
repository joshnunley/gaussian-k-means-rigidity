import JointMatrixYoung
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}

variable {P Q : ι → ι → ℝ} {H η : ℝ}

def mass (A : Matrix ι ι ℝ) := ∑ i, ∑ j, |A i j|

omit [DecidableEq ι] in
theorem mass_nn (A : Matrix ι ι ℝ) : 0 ≤ mass A := by
  unfold mass;positivity

omit [DecidableEq ι] in
theorem pairing_window (h : ∀ i j, |Q i j-P i j| ≤ η) (A : Matrix ι ι ℝ) :
    pairing Q A ≤ pairing P A + η*mass A := by
  unfold Trial.pairing mass
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he := (le_abs_self ((Q i j-P i j)*A i j)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)))
  linarith only [he]

theorem leaf_budget [Nonempty κ] [DecidableEq κ] (ha : 0 < a) (hA : A.PosDef)
    (hc : (Fintype.card κ:ℝ) ≤ exp (d*H)) (hw : ∀ s, V s ∈ window P η d) :
    Budget V (leaf κ ha) A (d*((pairing P A + η*mass A)/2 + H/a)) := by
  intro W
  let K := d*(pairing P A + η*mass A)/2 + ∑ k, energy A (W k)
  have he (s : κ) : exp (a*input V W s) ≤ exp (a*K) := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact (young_sum hA V s W).trans (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pairing_window (hw s).2 A) (Nat.cast_nonneg _))
      (by norm_num)) le_rfl)
  change (∑ s, exp (a*input V W s)) ≤ _
  refine (sum_le_sum (fun i (_ : i ∈ univ) => he i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  apply congrArg exp
  unfold K
  field_simp
  ring

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.leaf_budget
