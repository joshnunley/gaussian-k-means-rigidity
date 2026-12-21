import JointHeatStep
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

namespace Flow

def adjustD (D : κ → κ → ℝ) (q : Bool) (y : κ → ℝ) :=
  fun i j => D i j - polarity q*y i*y j

theorem Test.step {D : κ → κ → ℝ} {c : ℝ} (h : F.Test D c) (q : Bool) (y : κ → ℝ) :
    (F.step q y).Test (adjustD D q y) c := by
  intro t x ht
  have hi (i : κ) (_ : i ∈ univ) (j : κ) (_ : j ∈ univ) :
      Integrable (fun z => D i j * F.H i j t (move q y t x z)) γ :=
    ((F.regH i j).moved q y t x).const_mul _
  have hj i h' := integrable_finsetSum _ (hi i h')
  have hk := (integrable_finsetSum _ hj).const_mul (speed t)
  have ha := integral_mono ((F.regT.moved q y t x).add hk)
    (((F.reg.moved q y t x).const_mul (a*c)).const_mul (speed t))
    (fun z => h t (move q y t x z) ht)
  simp only [Pi.add_apply] at ha
  rw [integral_add (F.regT.moved q y t x) hk,integral_const_mul,
    integral_finsetSum _ hj] at ha
  have he (i : κ) := integral_finsetSum _ (hi i (mem_univ _))
  simp_rw [he,integral_const_mul] at ha
  refine le_trans (le_of_eq ?_) ha
  simp only [Flow.step,nextT,adjustD,sub_mul,sum_sub_distrib,avg]
  ring

theorem avg_off (F : Flow κ a) (q : Bool) (y x : κ → ℝ) (ht : amp q t = 0) :
    (F.step q y).f t x = F.f t x := by
  simp [step,avg,move,ht]

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.Test.step
