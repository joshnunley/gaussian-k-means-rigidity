import JointHeatAlgebra
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

structure Controlled (f : Field κ) : Prop where
  cont : Continuous (Function.uncurry f)
  growth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t x, |f t x| ≤ A*exp (B*‖x‖)

theorem Flow.control (F : Flow κ a) {C : ℝ} (hc : 0 ≤ C)
    (hf : Continuous (Function.uncurry f)) (h : ∀ t x, |f t x| ≤ C*F.f t x) :
    Controlled f := by
  obtain ⟨A,B,hA,hB,hg⟩ := F.growth
  refine ⟨hf,C*A,B,by positivity,hB,fun t x => ?_⟩
  rw [mul_assoc]
  exact (h t x).trans (mul_le_mul_of_nonneg_left (hg t x) hc)

theorem Flow.reg (F : Flow κ a) : Controlled F.f :=
  F.control zero_le_one F.cf (fun t x => by rw [abs_of_pos (F.pos t x),one_mul])

theorem Flow.regT (F : Flow κ a) : Controlled F.T := by
  obtain ⟨C,hC,h⟩ := F.tbound
  exact F.control hC F.cT h

theorem Flow.regG (F : Flow κ a) (i : κ) : Controlled (F.g i) :=
  F.control (abs_nonneg a) (F.cg i) (fun t x => (F.gb i t x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (F.pos _ _).le))

theorem Flow.regH (F : Flow κ a) (i j : κ) : Controlled (F.H i j) := by
  obtain ⟨C,hC,h⟩ := F.hbound
  exact F.control hC (F.cH i j) (h i j)

def amp (q : Bool) (t : ℝ) := if q then sin t else cos t
def changeAmp (q : Bool) (t : ℝ) := if q then cos t else -sin t
def polarity (q : Bool) : ℝ := if q then 1 else -1
def move (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) (z : ℝ) :=
  x + z • (amp q t • y)

theorem amp_prod (q : Bool) (t : ℝ) :
    changeAmp q t * amp q t = speed t * polarity q := by
  cases q <;> simp [amp,changeAmp,speed,polarity,mul_comm]

theorem move_norm (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) (z : ℝ) :
    ‖move q y t x z‖ ≤ ‖x‖+‖y‖*|z| := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm ‖y‖]
  have h : |amp q t| ≤ 1 := by cases q;exact abs_cos_le_one _;exact abs_sin_le_one _
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h) (abs_nonneg _)

theorem Controlled.move_bound (hf : Controlled f) (q : Bool) (y : κ → ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t x z, |f t (move q y t x z)| ≤
      (A*exp (B*‖x‖))*exp (B*‖y‖*|z|) := by
  obtain ⟨A,B,hA,hB,h⟩ := hf.growth
  refine ⟨A,B,hA,hB,fun t x z => (h _ _).trans ?_⟩
  rw [mul_assoc A,←exp_add, mul_assoc B,←mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (move_norm q y t x z) hB)) hA

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Controlled.move_bound
