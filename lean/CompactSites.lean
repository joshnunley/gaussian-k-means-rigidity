import GaussianObjective
import Mathlib.Topology.Compactification.OnePoint.Basic
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open OnePoint

def clippedScore (n : ℕ) (a : OnePoint E) (x : E) :=
  a.elim (-(n:ℝ)) (fun b => max (-(n:ℝ)) (score b x))

def fill (a : OnePoint E) : E := a.elim 0 id

theorem score_distance (a x : E) :
    score a x = ‖x‖^2/2 - dist x a ^ 2 / 2 := by
  rw [score,dist_eq_norm,norm_sub_sq_real,real_inner_comm a x]
  ring

theorem score_le (a x : E) : score a x ≤ ‖x‖^2/2 := by
  rw [score_distance]
  exact sub_le_self _ (by positivity)

theorem clipped_left (n : ℕ) (a : OnePoint E) (x : E) : -(n:ℝ) ≤ clippedScore n a x := by
  induction a using OnePoint.rec with
  | infty => exact le_rfl
  | coe a => exact le_max_left _ _

theorem clipped_right (n : ℕ) (a : OnePoint E) (x : E) : clippedScore n a x ≤ ‖x‖^2/2 := by
  have hn : -(n:ℝ) ≤ ‖x‖^2/2 := by linarith [sq_nonneg ‖x‖,Nat.cast_nonneg (α:=ℝ) n]
  induction a using OnePoint.rec with
  | infty => exact hn
  | coe a => exact max_le hn (score_le ..)

theorem clipped_down (n : ℕ) (a : OnePoint E) (x : E) :
    clippedScore (n+1) a x ≤ clippedScore n a x := by
  have hn : -((n+1:ℕ):ℝ) ≤ -(n:ℝ) := by push_cast; linarith
  induction a using OnePoint.rec with
  | infty => exact hn
  | coe a => exact max_le_max hn le_rfl

theorem clipped_fill (n : ℕ) (a : OnePoint E) (x : E) :
    clippedScore n a x ≤ clippedScore n (OnePoint.some (fill a)) x := by
  induction a using OnePoint.rec with
  | infty => exact clipped_left .. 
  | coe a => exact le_rfl

theorem clipped_sample (n : ℕ) (a : OnePoint E) : Continuous (clippedScore n a) := by
  induction a using OnePoint.rec with
  | infty => exact continuous_const
  | coe a =>
    change Continuous (fun x => max (-(n:ℝ)) (score a x))
    unfold score
    fun_prop

variable [FiniteDimensional ℝ E]

theorem point_countable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : FirstCountableTopology (OnePoint E) := by
  constructor
  intro a
  induction a using OnePoint.rec with
  | infty =>
    rw [nhds_infty_eq,coclosedCompact_eq_cocompact,← comap_dist_left_atTop_eq_cocompact (0:E)]
    infer_instance
  | coe a =>
    rw [nhds_coe_eq]
    infer_instance

theorem clipped_site (n : ℕ) (x : E) : Continuous (fun a : OnePoint E => clippedScore n a x) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  constructor
  · apply tendsto_const_nhds.congr'
    have hh := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_dist_left_cocompact_atTop x)
    filter_upwards [hh.eventually (eventually_ge_atTop (‖x‖^2+2*n))] with b hb
    change ‖x‖^2+2*n ≤ dist x b ^2 at hb
    change -(n:ℝ) = max (-(n:ℝ)) (score b x)
    rw [score_distance,max_eq_left (by linarith)]
  change Continuous (fun b : E => max (-(n:ℝ)) (score b x))
  unfold score
  fun_prop

end Lloyd.Geometry
#print axioms Lloyd.Geometry.clipped_site
