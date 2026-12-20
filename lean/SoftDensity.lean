import SoftChord
import SoftDerivative
import PlaneEstimates
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def smoothTie (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :=
  planeDensity (A i) (A j) (w-v) * softT A i j m v w

def partialV (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :=
  (w-v+offset (A i) (A j))/‖A i-A j‖^2*smoothTie A i j m v w +
    planeDensity (A i) (A j) (w-v)*dT A i j m (slopeV A i j) v w

def partialW (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :=
  -((w-v+offset (A i) (A j))/‖A i-A j‖^2*smoothTie A i j m v w) +
    planeDensity (A i) (A j) (w-v)*dT A i j m (slopeW A i j) v w

theorem smooth_pos (h : A i ≠ A j) (m : ℕ) (v w : ℝ) : 0 < smoothTie A i j m v w :=
  mul_pos (plane_pos h _) (softT_pos ..)
theorem smooth_le (h : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    smoothTie A i j m v w ≤ planeDensity (A i) (A j) (w-v) :=
  mul_le_of_le_one_right (plane_pos h _).le (softT_le ..)

theorem smooth_cont (A : ι → E) (i j : ι) (m : ℕ) {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] {v w : X → ℝ}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t => smoothTie A i j m (v t) (w t)) :=
  ((plane_cont ..).comp (hw.sub hv)).mul (softT_cont A i j m hv hw)

theorem smooth_flip (h : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    smoothTie A j i m w v = smoothTie A i j m v w := by
  rw [smoothTie,smoothTie,softT_flip h,← neg_sub w v,plane_swap]

theorem smooth_mid (h : A i ≠ A j) (m : ℕ) (v w r t : ℝ) :
    smoothTie A i j m v w * smoothTie A i j m r t ≤
      smoothTie A i j m ((v+r)/2) ((w+t)/2)^2 := by
  unfold smoothTie
  rw [show (w+t)/2-(v+r)/2=(w-v+(t-r))/2 by ring]
  exact mul_mid (plane_mid h ..) (softT_mid ..) (softT_pos ..).le (softT_pos ..).le

theorem smooth_deriv (h : A i ≠ A j) (m : ℕ) {v w : ℝ → ℝ}
    {p q : ℝ} (hv : ∀ t, HasDerivAt v p t) (hw : ∀ t, HasDerivAt w q t) (t : ℝ) :
    HasDerivAt (fun z => smoothTie A i j m (v z) (w z))
      (p*partialV A i j m (v t) (w t) + q*partialW A i j m (v t) (w t)) t := by
  convert! (plane_deriv h ((hw t).sub (hv t))).mul (softT_deriv A i j m hv hw t) using 1
  simp only [partialV,partialW,smoothTie,Pi.sub_apply]
  ring

theorem smooth_v (h : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    HasDerivAt (fun t => smoothTie A i j m t w) (partialV A i j m v w) v := by
  simpa only [zero_mul,one_mul,add_zero] using
    smooth_deriv h m hasDerivAt_id' (fun t => hasDerivAt_const t w) v

theorem smooth_w (h : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    HasDerivAt (smoothTie A i j m v) (partialW A i j m v w) w := by
  simpa only [zero_mul,one_mul,zero_add] using
    smooth_deriv h m (fun t => hasDerivAt_const t v) hasDerivAt_id' w

theorem smooth_limit {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {m : α → ℕ} {v w : ℝ} {v' w' : α → ℝ}
    (hab : A i ≠ A j) (hr : RegularRows A i j v w)
    (hm : Tendsto m L atTop) (hv : Tendsto v' L (𝓝 v)) (hw : Tendsto w' L (𝓝 w)) :
    Tendsto (fun t => smoothTie A i j (m t) (v' t) (w' t)) L (𝓝 (tie A i j v w)) :=
  ((plane_cont ..).continuousAt.tendsto.comp (hw.sub hv)).mul (softT_limit hab hr hm hv hw)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.smooth_deriv
#print axioms Lloyd.Geometry.smooth_limit
