import JointHeatGrowth
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

def avg (q : Bool) (y : κ → ℝ) (f : Field κ) : Field κ :=
  fun t x => ∫ z, f t (move q y t x z) ∂γ

namespace Controlled

theorem regular (hf : Controlled f) (q : Bool) (y : κ → ℝ) :
    Regular (fun w : ℝ × (κ → ℝ) => fun z => f w.1 (move q y w.1 w.2 z)) := by
  have ha : Continuous (amp q) := by cases q;exact continuous_cos;exact continuous_sin
  refine ⟨fun z => hf.cont.comp (show Continuous (fun w : ℝ × (κ → ℝ) =>
    (w.1,move q y w.1 w.2 z)) by unfold move;fun_prop),fun w =>
    hf.cont.comp (show Continuous (fun z => (w.1,move q y w.1 w.2 z)) by unfold move;fun_prop),
    fun w => ?_⟩
  obtain ⟨A,B,hA,hB,h⟩ := hf.move_bound q y
  refine ⟨A*exp (B*(‖w.2‖+1)),B*‖y‖,by positivity,?_⟩
  have hv : Continuous (fun u : ℝ × (κ → ℝ) => ‖u.2‖) := by fun_prop
  filter_upwards [hv.continuousAt.eventually (ge_mem_nhds
    (show ‖w.2‖ < ‖w.2‖+1 by linarith))] with u hu z
  exact (h u.1 u.2 z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hB)) hA) (exp_pos _).le)

theorem moved (hf : Controlled f) (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) :
    Integrable (fun z => f t (move q y t x z)) γ :=
  (hf.regular q y).int (t,x)

theorem average (hf : Controlled f) (q : Bool) (y : κ → ℝ) :
    Controlled (avg q y f) := by
  obtain ⟨A,B,hA,hB,h⟩ := hf.move_bound q y
  let J := ∫ z : ℝ, exp (B*‖y‖*|z|) ∂γ
  have hj : 0 ≤ J := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨(hf.regular q y).continuous,A*J,B,by positivity,hB,fun t x => ?_⟩
  unfold avg
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hf.moved q y t x).norm ((integrable_exp_abs (B*‖y‖)).const_mul (A*exp (B*‖x‖)))
    (fun z => (Real.norm_eq_abs _).le.trans (h t x z))).trans_eq ?_)
  rw [integral_const_mul]
  change A*exp _ * J = _
  ring

theorem avg_bound {g : Field κ} (hf : Controlled f) (hg : Controlled g)
    {C : ℝ} (h : ∀ t x, |f t x| ≤ C*g t x) (q : Bool) (y : κ → ℝ) (t : ℝ) (x : κ → ℝ) :
    |avg q y f t x| ≤ C*avg q y g t x := by
  rw [avg,avg,←Real.norm_eq_abs,←integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hf.moved q y t x).norm
    ((hg.moved q y t x).const_mul _) (fun z => (Real.norm_eq_abs _).le.trans (h _ _)))

end Controlled
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Controlled.average
