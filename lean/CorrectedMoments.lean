import SmoothedMass
import SmoothedEvents
import StripDerivative
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


theorem observed_identity (h : A i ≠ A j) (m : ℕ) (v : ℝ)
    {f : E → ℝ} {g : ℝ → ℝ} (hf : Continuous f)
    (hi : Integrable (fun x => kernel x * f x))
    (he : ∀ s x, f (projectTie (A i) (A j) v s x) = g s) :
    expectG (fun x => f x * trim A i j m v x) =
      ∫ s in Ioi (0:ℝ), g s * smoothTie A i j m v s := by
  rw [disintegrate h v (observed_int A i j m v hf hi),
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with s
  have hx : (fun x => f x * trim A i j m v x) ∘ projectTie (A i) (A j) v s =
      fun x => (g s * (Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) s) * screen A i j m v s x := by
    funext x
    rw [Function.comp_apply,he,trim_project h,mul_assoc]
  rw [hx,expectG_const_mul]
  by_cases hs : s ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hs,indicator_of_mem hs,mul_one,smoothTie,softT]
    ring
  rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero,zero_mul,mul_zero]

theorem weightN_limit (ha : Function.Injective A) (hij : i ≠ j) (v : ℝ) :
    Tendsto (fun m => weightN A i j m v) atTop (𝓝 (shiftedMass A i v)) := by
  have hi : Integrable (fun x : E => kernel x * (1:ℝ)) := kernel_int.mul_const _
  have ht := observed_limit ha hij v continuous_const hi
  simp_rw [observed_identity (ha.ne hij) _ v continuous_const hi
    (g:=fun _ => 1) (fun _ _ => rfl),one_mul,probG_indicator (win_closed A i v).measurableSet] at ht
  exact ht

theorem weightSlope_limit (ha : Function.Injective A) (hij : i ≠ j) :
    Tendsto (weightSlope A i j) atTop (𝓝 (perimeter A i)) := by
  have hp : 0 < strip A i 0 := by rw [strip_zero]; exact win_pos ha _
  exact derivative_limit (F:=weightN A i j)
    (weightN_cont (ha.ne hij)) (weightN_pos (ha.ne hij))
    (weightN_mid (ha.ne hij)) (weightN_deriv (ha.ne hij))
    (weightN_limit ha hij) hp (strip_deriv ha i) (strip_lower A i) (strip_zero A i)

theorem momentN_limit (ha : Function.Injective A) (hij : i ≠ j) (hc : Centroidal A) :
    Tendsto (fun m => ∫ s in Ioi (0:ℝ), s * smoothTie A i j m 0 s) atTop
      (𝓝 (‖A i-A j‖^2 / 2 * cellMass A i)) := by
  have ht := observed_limit ha hij 0 (margin_cont (A i) (A j)) (gap_int ..)
  have hs (s : ℝ) (x : E) : margin (A i) (A j) (projectTie (A i) (A j) 0 s x) = s :=
    (projected_margin (ha.ne hij) 0 s x).trans (sub_zero _)
  simp_rw [observed_identity (ha.ne hij) _ 0 (margin_cont ..) (gap_int ..)
    (g:=fun s => s) hs,winning_moment hc] at ht
  exact ht

theorem axis_limit (ha : Function.Injective A) (hij : i ≠ j) (hc : Centroidal A) :
    Tendsto (fun m => (smoothAxis (ha.ne hij) m).E ‖A i-A j‖) atTop
      (𝓝 (cellMass A i - perimeter A i)) := by
  have h := ((momentN_limit ha hij hc).const_mul (2/‖A i-A j‖^2)).sub (weightSlope_limit ha hij)
  have hl := length_pos (ha.ne hij)
  rw [show 2 / ‖A i - A j‖ ^ 2 * (‖A i - A j‖ ^ 2 / 2 * cellMass A i) =
    cellMass A i by field_simp] at h
  exact h

end Lloyd.Geometry
#print axioms Lloyd.Geometry.axis_limit
