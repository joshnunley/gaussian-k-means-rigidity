import JointHeatTime
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat
variable {q : Bool} {F : Flow κ a} {f : Field κ}

namespace Flow
variable (F : Flow κ a)

theorem nextT_cont (q : Bool) (y : κ → ℝ) :
    Continuous (Function.uncurry (F.nextT q y)) := by
  refine (F.regT.average q y).cont.add
    ((show Continuous (fun w : ℝ × (κ → ℝ) => speed w.1) by unfold speed;fun_prop).mul ?_)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((F.regH i j).average q y).cont

theorem nextT_bound (q : Bool) (y : κ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |F.nextT q y t x| ≤ C*avg q y F.f t x := by
  obtain ⟨K,hK,h⟩ := F.tbound
  obtain ⟨L,hL,k⟩ := F.hbound
  refine ⟨K+(∑ i, ∑ j, |polarity q*y i*y j| *L),by positivity,fun t x => ?_⟩
  have hs : |speed t| ≤ 1 := by
    rw [speed,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)
  rw [nextT,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (F.regT.avg_bound F.reg h q y t x) ?_)
  rw [abs_mul,sum_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => ?_))
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_assoc _ L]
  exact mul_le_mul_of_nonneg_left ((F.regH i j).avg_bound F.reg (k i j) q y t x)
    (abs_nonneg _)

def step (q : Bool) (y : κ → ℝ) : Flow κ a where
  f := avg q y F.f
  T := F.nextT q y
  g i := avg q y (F.g i)
  H i j := avg q y (F.H i j)
  pos := F.avg_pos q y
  nonneg i t x := integral_nonneg fun _ => F.nonneg _ _ _
  total := F.avg_sum q y
  cf := (F.reg.average q y).cont
  cT := F.nextT_cont q y
  cg i := ((F.regG i).average q y).cont
  cH i j := ((F.regH i j).average q y).cont
  time := F.next_time q y
  shift := average_shift F.reg F.regG F.shift q y
  grad i := average_shift (F.regG i) (F.regH i) (F.grad i) q y
  growth := by
    obtain ⟨A,B,hA,hB,h⟩ := (F.reg.average q y).growth
    exact ⟨A,B,hA,hB,fun t x => (le_abs_self _).trans (h t x)⟩
  tbound := F.nextT_bound q y
  hbound := by
    obtain ⟨C,hC,h⟩ := F.hbound
    exact ⟨C,hC,fun i j => (F.regH i j).avg_bound F.reg (h i j) q y⟩

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.step
