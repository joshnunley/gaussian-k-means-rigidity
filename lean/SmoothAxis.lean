import SoftDensity
import FromDensities
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


theorem partialV_cont (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) :
    Continuous (partialV A i j m v) :=
  ((((continuous_id.sub continuous_const).add continuous_const).div_const _).mul
    (smooth_cont _ _ _ _ continuous_const continuous_id)).add
      (((plane_cont ..).comp (continuous_id.sub continuous_const)).mul
        (dT_cont _ _ _ _ _ continuous_const continuous_id))

theorem partialW_cont (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) :
    Continuous (partialW A i j m v) :=
  ((((continuous_id.sub continuous_const).add continuous_const).div_const _).mul
    (smooth_cont _ _ _ _ continuous_const continuous_id)).neg.add
      (((plane_cont ..).comp (continuous_id.sub continuous_const)).mul
        (dT_cont _ _ _ _ _ continuous_const continuous_id))

theorem partialV_bound (h : A i ≠ A j) (m : ℕ) {v : ℝ} (hv : |v| ≤ 1) (s : ℝ) :
    ‖partialV A i j m v s‖ ≤ slopeBox (A i) (A j) (Soft.cost m (slopeV A i j)) s := by
  rw [Real.norm_eq_abs]
  exact slopeBox_bound h hv ((abs_of_pos (softT_pos ..)).trans_le (softT_le ..)) (dT_bound ..)

theorem partialW_bound (h : A i ≠ A j) (m : ℕ) {v : ℝ} (hv : |v| ≤ 1) (s : ℝ) :
    ‖partialW A i j m v s‖ ≤ slopeBox (A i) (A j) (Soft.cost m (slopeW A i j)) s := by
  rw [Real.norm_eq_abs,← abs_neg,partialW,neg_add,neg_neg,← mul_neg]
  exact slopeBox_bound h hv ((abs_of_pos (softT_pos ..)).trans_le (softT_le ..))
    ((abs_neg _).trans_le (dT_bound ..))

theorem smooth_line (h : A i ≠ A j) (m : ℕ) (v : ℝ) : Line (smoothTie A i j m v) := by
  have hc : Continuous (smoothTie A i j m v) :=
    smooth_cont A i j m continuous_const continuous_id
  refine ⟨hc,smooth_pos h m v,(plane_int h v).mono' hc.aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun s =>
    (Real.norm_of_nonneg (smooth_pos h m v s).le).trans_le (smooth_le h m v s)

theorem smooth_decay (h : A i ≠ A j) (m : ℕ) :
    Tendsto (smoothTie A i j m 0) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (plane_decay h)
    (fun x => (smooth_pos h m 0 x).le) ?_
  exact fun x => by simpa only [sub_zero] using smooth_le h m 0 x

theorem profile_int {f : ℝ → ℝ} (hi : Integrable f) (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => f s / s) (Ioi a) := by
  refine ((hi.norm.div_const a).integrableOn (s:=Ioi a)).mono'
    (hf.measurable.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_div,Real.norm_of_nonneg (ha.trans hs).le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha (le_of_lt hs)

theorem partialV_int (h : A i ≠ A j) (m : ℕ) :
    Integrable (partialV A i j m 0) :=
  (slopeBox_int h _).mono' (partialV_cont ..).aestronglyMeasurable
    (Eventually.of_forall (partialV_bound h m (by simp)))

theorem partialW_int (h : A i ≠ A j) (m : ℕ) :
    Integrable (partialW A i j m 0) :=
  (slopeBox_int h _).mono' (partialW_cont ..).aestronglyMeasurable
    (Eventually.of_forall (partialW_bound h m (by simp)))

theorem smooth_moment_int (h : A i ≠ A j) (m : ℕ) :
    Integrable (fun s => s*smoothTie A i j m 0 s) := by
  refine (box_moment h).mono'
    (continuous_id.mul (smooth_line h m 0).cont).aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (smooth_pos h ..).le]
  exact mul_le_mul_of_nonneg_left ((smooth_le h m 0 s).trans (plane_le h s (by simp))) (abs_nonneg _)

def smoothAxis (h : A i ≠ A j) (m : ℕ) : Axis where
  D := {
    f := smoothTie A i j m 0
    pos0 := smooth_pos h m 0 0
    nonneg := fun s _ => (smooth_pos h m 0 s).le
    initial := fun a _ _ _ _ => smooth_pos h m 0 a
    cont := (smooth_line h m 0).cont
    integ := fun _ ha => profile_int (smooth_line h m 0).int (smooth_line h m 0).cont ha
    pos := fun s _ => smooth_pos h m 0 s }
  v := partialV A i j m 0
  w := partialW A i j m 0
  deriv := fun s _ => smooth_w h m 0 s
  vanishes := smooth_decay h m
  cv := partialV_cont ..
  cw := partialW_cont ..
  iv := (partialV_int h m).integrableOn
  iw := (partialW_int h m).integrableOn
  moment := (smooth_moment_int h m).integrableOn

end Lloyd.Geometry
#print axioms Lloyd.Geometry.smoothAxis
