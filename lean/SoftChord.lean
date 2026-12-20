import SoftSections
import GaussianChord
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem mul_mid {a b c d e f : ℝ} (h : a*b ≤ c^2) (h' : d*e ≤ f^2) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (a*d)*(b*e) ≤ (c*f)^2 := by
  rw [mul_mul_mul_comm,mul_pow]
  exact mul_le_mul h h' (mul_nonneg hd he) (sq_nonneg c)

theorem log_mid {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a*b ≤ c^2) :
    Real.log a + Real.log b ≤ 2 * Real.log c := by
  have hl := Real.log_le_log (mul_pos ha hb) h
  rwa [Real.log_mul ha.ne' hb.ne',Real.log_pow,Nat.cast_ofNat] at hl

theorem kernel_mid (x y : E) : kernel x * kernel y ≤ kernel (half x y)^2 := by
  rw [kernel,kernel,kernel,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  linarith [midpoint_cost x y,sq_nonneg ‖x-y‖]

variable [Fintype ι] [DecidableEq ι]

theorem screen_mid (A : ι → E) (i j : ι) (m : ℕ) (v w r t : ℝ) (x y : E) :
    screen A i j m v w x * screen A i j m r t y ≤
      screen A i j m ((v+r)/2) ((w+t)/2) (half x y)^2 := by
  apply Soft.mask_midpoint
  intro k
  unfold rows
  rw [half,smul_add,show (v+r)/2 = 1/2*v+1/2*r by ring,
    show (w+t)/2 = 1/2*w+1/2*t by ring,row_interpolate _ _ _ (by norm_num)]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem softT_mid (A : ι → E) (i j : ι) (m : ℕ) (v w r t : ℝ) :
    softT A i j m v w * softT A i j m r t ≤ softT A i j m ((v+r)/2) ((w+t)/2)^2 := by
  let a (p q : ℝ) (x : E) := kernel x * screen A i j m p q x
  have hc (p q : ℝ) : Continuous (a p q) := kernel_cont.mul (screen_cont ..)
  have hp (p q : ℝ) (x : E) : 0 < a p q x := mul_pos (kernel_pos _) (Soft.mask_pos ..)
  have hb (p q : ℝ) (x : E) : a p q x ≤ kernel x :=
    mul_le_of_le_one_right (kernel_pos _).le (Soft.mask_le ..)
  rw [softT,softT,softT,expectG,expectG,expectG,div_mul_div_comm,div_pow,sq (normalizer E)]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (normalizer_pos E).le (normalizer_pos E).le)
  exact Gauss.comparison (hc v w) (hc r t) (hc _ _) (hp _ _) (hp _ _) (hp _ _)
    (hb _ _) (hb _ _) (hb _ _) (fun x y => mul_mid (kernel_mid x y) (screen_mid ..)
      (Soft.mask_pos ..).le (Soft.mask_pos ..).le)

def softPath (A : ι → E) (i j : ι) (m : ℕ) (s t z : ℝ) :=
  Real.log (softT A i j m (z*t) ((1-z)*s))

theorem softPath_concave (A : ι → E) (i j : ι) (m : ℕ) (s t : ℝ) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (softPath A i j m s t) := by
  apply log_chord
  · exact (softT_cont A i j m (continuous_id.mul continuous_const)
      ((continuous_const.sub continuous_id).mul continuous_const)).log
      fun _ => (softT_pos ..).ne'
  intro x y
  unfold softPath
  rw [show (x+y)/2*t=(x*t+y*t)/2 by ring,
    show (1-(x+y)/2)*s=((1-x)*s+(1-y)*s)/2 by ring]
  exact log_mid (softT_pos ..) (softT_pos ..) (softT_mid ..)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.softPath_concave
