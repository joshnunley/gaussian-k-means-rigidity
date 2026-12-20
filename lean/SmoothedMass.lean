import SmoothAxis
import HalfComparison
import SupportingSlopes
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def weightN (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) :=
  Gauss.tail (smoothTie A i j m v) 0

def weightSlope (A : ι → E) (i j : ι) (m : ℕ) :=
  ∫ s in Ioi (0:ℝ), partialV A i j m 0 s

theorem weightN_pos (h : A i ≠ A j) (m : ℕ) (v : ℝ) :
    0 < weightN A i j m v := ((smooth_line h m v).interior 0).1

theorem weightN_mid (h : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    weightN A i j m v * weightN A i j m w ≤ weightN A i j m ((v+w)/2)^2 :=
  half_comparison (smooth_line h m v) (smooth_line h m w) (smooth_line h m _)
    (fun x y => smooth_mid h m v x w y)

theorem weightN_cont (h : A i ≠ A j) (m : ℕ) :
    Continuous (weightN A i j m) := by
  refine continuous_iff_continuousAt.mpr fun c => ?_
  have hnb : ∀ᶠ v : ℝ in 𝓝 c, |v-c| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds c (by norm_num : (0:ℝ)<1)] with v hv
    exact (show |v-c| < 1 by simpa only [Metric.mem_ball,Real.dist_eq] using hv).le
  have hi : Integrable (fun s => box (A i) (A j) (s-c)) := by
    simpa only [sub_eq_add_neg] using (box_int h).comp_add_right (-c)
  refine tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun v => smoothTie A i j m v)
    (fun s => box (A i) (A j) (s-c))
    (Eventually.of_forall fun v => (smooth_line h m v).cont.aestronglyMeasurable)
    ?_ hi.integrableOn ?_
  · filter_upwards [hnb] with v hv
    filter_upwards with s
    rw [Real.norm_of_nonneg (smooth_pos h ..).le]
    exact (smooth_le h m v s).trans (by
      simpa only [sub_sub_sub_cancel_right] using plane_le h (s-c) hv)
  exact Eventually.of_forall fun s => (smooth_v h m c s).continuousAt

theorem weightN_deriv (h : A i ≠ A j) (m : ℕ) :
    HasDerivAt (weightN A i j m) (weightSlope A i j m) 0 := by
  have hn : {v : ℝ | |v| ≤ 1} ∈ 𝓝 (0:ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with v hv
    exact (show |v| < 1 by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hv).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (x₀:=0)
    (F:=smoothTie A i j m) (F':=partialV A i j m)
    hn (Eventually.of_forall fun v => (smooth_line h m v).cont.aestronglyMeasurable)
    (smooth_line h m 0).int.integrableOn (partialV_cont ..).aestronglyMeasurable
    (Eventually.of_forall fun s v hv => partialV_bound h m hv s)
    (slopeBox_int h _).integrableOn (Eventually.of_forall fun s v _ => smooth_v h m v s)).2

end Lloyd.Geometry
#print axioms Lloyd.Geometry.weightN_cont
#print axioms Lloyd.Geometry.weightN_deriv
