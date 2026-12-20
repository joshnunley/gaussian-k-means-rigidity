import PlaneDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E]

variable {a b : E}

theorem length_pos (h : a ≠ b) : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)

theorem plane_deriv (h : a ≠ b) {f : ℝ → ℝ} {d t : ℝ} (h' : HasDerivAt f d t) :
    HasDerivAt (fun z => planeDensity a b (f z))
      (-(f t+offset a b)/‖a-b‖^2*d*planeDensity a b (f t)) t := by
  have hl := length_pos h
  have hd := (((((h'.add_const (offset a b)).div_const ‖a-b‖).pow 2).const_mul
    (-(1/2))).exp).div_const (‖a-b‖*normalMass)
  unfold planeDensity bell
  convert! hd using 1
  norm_num
  field_simp
  ring

theorem plane_decay (h : a ≠ b) : Tendsto (planeDensity a b) atTop (𝓝 0) := by
  have hm : Tendsto (fun s : ℝ => ((s+offset a b)/‖a-b‖)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      ((tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (length_pos h))
  have hd := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hm.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  unfold planeDensity bell
  simpa only [Function.comp_def,neg_mul,zero_div] using
    hd.div_const (‖a-b‖*normalMass)

theorem plane_mid (h : a ≠ b) (x y : ℝ) :
    planeDensity a b x * planeDensity a b y ≤ planeDensity a b ((x+y)/2)^2 := by
  have hl := length_pos h
  rw [planeDensity,planeDensity,planeDensity,div_mul_div_comm,div_pow,← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [bell,bell,bell,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  field_simp
  nlinarith [sq_nonneg (x-y)]

def boxC (a b : E) :=
  Real.exp ((|offset a b|+1)^2/(2*‖a-b‖^2))/(‖a-b‖*normalMass)
def box (a b : E) (s : ℝ) :=
  boxC a b * Real.exp (-(1/(4*‖a-b‖^2))*s^2)

theorem box_int (h : a ≠ b) : Integrable (box a b) := by
  have := length_pos h
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*‖a-b‖^2))).const_mul _

theorem box_moment (h : a ≠ b) : Integrable (fun s => |s| * box a b s) := by
  have := length_pos h
  have hi := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1/(4*‖a-b‖^2))).norm.const_mul (boxC a b)
  refine hi.congr (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),box]
  ring

theorem offset_bound (a b : E) {v : ℝ} (hv : |v| ≤ 1) :
    |offset a b - v| ≤ |offset a b|+1 :=
  (abs_sub ..).trans (add_le_add_right hv _)

theorem plane_le (h : a ≠ b) (s : ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    planeDensity a b (s-v) ≤ box a b s := by
  have hl := length_pos h
  rw [planeDensity,bell,box,boxC,div_mul_eq_mul_div,← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_pos hl normalMass_pos).le
  have he := sq_le_sq.mpr ((offset_bound a b hv).trans (le_abs_self _))
  field_simp
  nlinarith [sq_nonneg (s+2*(offset a b-v))]

def slopeBox (a b : E) (K s : ℝ) := ((|s|+(|offset a b|+1))/‖a-b‖^2 + K)*box a b s

theorem slopeBox_int (h : a ≠ b) (K : ℝ) : Integrable (slopeBox a b K) := by
  have hi := (((box_moment h).add ((box_int h).const_mul (|offset a b|+1))).div_const
    (‖a-b‖^2)).add ((box_int h).const_mul K)
  refine hi.congr (Eventually.of_forall fun s => ?_)
  simp only [slopeBox,Pi.add_apply]
  ring

theorem slopeBox_bound (h : a ≠ b) {s v f g K : ℝ} (hv : |v| ≤ 1)
    (hf : |f| ≤ 1) (hg : |g| ≤ K) :
    |(s-v+offset a b)/‖a-b‖^2*(planeDensity a b (s-v)*f) + planeDensity a b (s-v)*g| ≤
      slopeBox a b K s := by
  have hp := (plane_pos h (s-v)).le
  have he : |s-v+offset a b| ≤ |s|+(|offset a b|+1) := by
    rw [show s-v+offset a b=s+(offset a b-v) by ring]
    exact (abs_add_le ..).trans (add_le_add_right (offset_bound _ _ hv) _)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg (sq_nonneg ‖a-b‖),abs_of_nonneg hp,
    slopeBox,add_mul,mul_comm K]
  exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right he (sq_nonneg _))
    ((mul_le_of_le_one_right hp hf).trans (plane_le h s hv)) (by positivity) (by positivity))
    (mul_le_mul (plane_le h s hv) hg (abs_nonneg _) (hp.trans (plane_le h s hv)))

end Lloyd.Geometry
#print axioms Lloyd.Geometry.plane_decay
#print axioms Lloyd.Geometry.slopeBox_bound
