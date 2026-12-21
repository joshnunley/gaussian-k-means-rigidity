import JointHeat
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat

variable [Nonempty κ] [DecidableEq κ]

omit [Nonempty κ] [DecidableEq κ] in
theorem leaf_scale (a : ℝ) (x : κ → ℝ) (i : κ) :
    exp (a*x i) ≤ part (a • x) := by
  exact single_le_sum (f := fun j => exp (a*x j)) (fun j _ => (exp_pos _).le) (mem_univ i)

def leaf (κ : Type) [Fintype κ] [Nonempty κ] [DecidableEq κ] (ha : 0 < a) : Flow κ a where
  f _ x := part (a • x)
  T _ _ := 0
  g i _ x := a*exp (a*x i)
  H i j _ x := if i = j then a^2*exp (a*x i) else 0
  pos _ _ := part_pos _
  nonneg i t x := by positivity
  total t x := by rw [←mul_sum];rfl
  cf := by unfold Function.uncurry part;fun_prop
  cT := by exact continuous_const
  cg i := by unfold Function.uncurry;fun_prop
  cH i j := by split <;> unfold Function.uncurry <;> fun_prop
  time x u v t := by
    rw [zero_add]
    apply HasDerivAt.fun_sum
    intro i _
    convert! ((curve_deriv x u v t i).const_mul a).exp using 1
    ring
  shift t x y r := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := (((hasDerivAt_id' r).mul_const (y i)).const_add (x i)).const_mul a
    convert! h.exp using 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  grad i t x y r := by
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    have h := (((hasDerivAt_id' r).mul_const (y i)).const_add (x i)).const_mul a
    convert! h.exp.const_mul a using 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  growth := by
    refine ⟨Fintype.card κ,a,by positivity,ha.le,fun t x => ?_⟩
    have h (i : κ) : exp (a*x i) ≤ exp (a*‖x‖) := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm x i))) ha.le
    simpa only [part,Pi.smul_apply,smul_eq_mul,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (fun i (_ : i ∈ univ) => h i))
  tbound := ⟨0,le_rfl,fun _ _ => by simp⟩
  hbound := by
    refine ⟨a^2,by positivity,fun i j t x => ?_⟩
    split
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (leaf_scale a x i) (by positivity)
    rw [abs_zero]
    exact mul_nonneg (sq_nonneg _) (part_pos _).le

theorem leaf_test (ha : 0 < a) {D : κ → κ → ℝ} {e : ℝ} (he : ∀ i, D i i ≤ e) :
    (leaf κ ha).Test D (a*e) := by
  intro t x ht
  simp only [leaf,zero_add,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [part,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (he i) (by positivity : 0 ≤ a^2*exp (a*x i))).trans_eq
    (by ring)

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.leaf_test
