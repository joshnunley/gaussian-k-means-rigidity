import SpareDirection
import BellMoments
import GridLimit
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nonempty ι] {A : ι → E} {i j : ι}

variable {u : E}

omit [Nonempty ι] in
theorem mean_scale (A : ι → E) (h : ι → ℝ) (y : ℝ) : meanBid A (y • h) = y*meanBid A h := by
  rw [meanBid,meanBid,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

def weightedChange (A : ι → E) (h : ι → ℝ) (n : ℕ) (t y : ℝ) :=
  bell y * excess A (y • h) (penalty h) n t

theorem change_formula (A : ι → E) (h : ι → ℝ) (n : ℕ) (t y : ℝ) :
    weightedChange A h n t y =
      ((bell y * revenue A (tiltedBids (y • h) (penalty h) n t) - bell y * gain A)
        - y*bell y*(n*t*meanBid A h))/t^2 - bell y*((n:ℝ)^2*meanBid A (penalty h)) := by
  rw [weightedChange,excess,mean_scale]
  ring

theorem change_int (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t : ℝ) :
    Integrable (weightedChange A h n t) := by
  rw [funext (change_formula A h n t)]
  exact ((((push_int hs h n t).sub (bell_int.mul_const _)).sub
    (bell_first_int.mul_const _)).div_const _).sub (bell_int.mul_const _)

theorem change_integral (hs : Spare A u) (h : ι → ℝ) (n : ℕ) (t : ℝ) :
    (∫ y, weightedChange A h n t y) =
      (gain (pushSites A u h (n*t)) - gain A) * normalMass/t^2 -
        normalMass*((n:ℝ)^2*meanBid A (penalty h)) := by
  have hi : Integrable (fun y => bell y * revenue A (tiltedBids (y • h) (penalty h) n t) -
      bell y * gain A) := (push_int hs h n t).sub (bell_int.mul_const _)
  have hj : Integrable (fun y => bell y * revenue A (tiltedBids (y • h) (penalty h) n t) -
      bell y * gain A - y*bell y*(n*t*meanBid A h)) := hi.sub (bell_first_int.mul_const _)
  simp_rw [change_formula]
  rw [integral_sub (hj.div_const _) (bell_int.mul_const _),integral_div,
    integral_sub hi (bell_first_int.mul_const _),
    integral_sub (push_int hs h n t) (bell_int.mul_const _),
    integral_mul_const,integral_mul_const,integral_mul_const,bell_first,
    push_integral hs,normalMass]
  ring

omit [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  in
theorem push_cont (A : ι → E) (u : E) (h : ι → ℝ) (n : ℕ) :
    Tendsto (fun t : ℝ => pushSites A u h (n*t)) (𝓝 0) (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hc : Continuous (fun t : ℝ => pushSites A u h (n*t) i) := by
    unfold pushSites; fun_prop
  simpa only [pushSites,mul_zero,zero_mul,zero_smul,add_zero] using hc.continuousAt (x:=0) |>.tendsto

theorem change_local (hm : IsLocalMax gain A) (hs : Spare A u) (h : ι → ℝ) (n : ℕ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫ y, weightedChange A h n t y) ≤
      -normalMass*((n:ℝ)^2*meanBid A (penalty h)) := by
  filter_upwards [((push_cont A u h n).mono_left nhdsWithin_le_nhds).eventually hm] with t ht
  rw [change_integral hs,neg_mul]
  have hh : gain (pushSites A u h (n*t)) - gain A ≤ 0 := sub_nonpos.mpr ht
  have he := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hh normalMass_pos.le) (sq_nonneg t)
  linarith only [he]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.change_local
