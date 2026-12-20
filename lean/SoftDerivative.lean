import SoftSections
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def slopeV (A : ι → E) (i j : ι) (k : Rival i j) :=
  1 - ⟪A i-A k.val,A i-A j⟫ / ‖A i-A j‖^2

def slopeW (A : ι → E) (i j : ι) (k : Rival i j) :=
  ⟪A i-A k.val,A i-A j⟫ / ‖A i-A j‖^2

theorem rows_deriv (A : ι → E) (i j : ι) (k : Rival i j) {v w : ℝ → ℝ}
    {p q t : ℝ} (hv : HasDerivAt v p t) (hw : HasDerivAt w q t) (x : E) :
    HasDerivAt (fun z => rows A i j (v z) (w z) x k)
      (p*slopeV A i j k + q*slopeW A i j k) t := by
  simp only [rows,rowSlack,projectTie,margin_line,slopeV,slopeW]
  convert! (((((hw.sub hv).sub_const (margin (A i) (A j) x)).div_const (‖A i-A j‖^2)).mul_const
    ⟪A i-A k.val,A i-A j⟫).const_add (margin (A i) (A k.val) x)).add hv using 1
  ring

variable [Fintype ι] [DecidableEq ι]

def gradientAt (A : ι → E) (i j : ι) (m : ℕ) (d : Rival i j → ℝ) (v w : ℝ) (x : E) :=
  Soft.flux m (rows A i j v w x) d

theorem gradient_cont (A : ι → E) (i j : ι) (m : ℕ) (d : Rival i j → ℝ) (v w : ℝ) :
    Continuous (gradientAt A i j m d v w) :=
  (Soft.flux_cont m d).comp (rows_cont A i j continuous_const continuous_const continuous_id)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def dT (A : ι → E) (i j : ι) (m : ℕ) (d : Rival i j → ℝ) (v w : ℝ) :=
  expectG (gradientAt A i j m d v w)

theorem dT_bound (A : ι → E) (i j : ι) (m : ℕ) (d : Rival i j → ℝ) (v w : ℝ) :
    |dT A i j m d v w| ≤ Soft.cost m d :=
  expect_bound (fun _ => Soft.flux_bound ..)

theorem dT_cont (A : ι → E) (i j : ι) (m : ℕ) (d : Rival i j → ℝ) {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] {v w : X → ℝ}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t => dT A i j m d (v t) (w t)) := by
  refine expect_cont (F:=fun t => gradientAt A i j m d (v t) (w t)) ?_
    (fun _ _ => Soft.flux_bound ..)
  exact (Soft.flux_cont m d).comp
    (rows_cont A i j (hv.comp continuous_fst) (hw.comp continuous_fst) continuous_snd)

theorem dT_linear (A : ι → E) (i j : ι) (m : ℕ) (d e : Rival i j → ℝ) (v w p q : ℝ) :
    dT A i j m (fun k => p*d k+q*e k) v w =
      p*dT A i j m d v w + q*dT A i j m e v w := by
  have hi (f : Rival i j → ℝ) : Integrable (fun x => kernel x*gradientAt A i j m f v w x) :=
    expect_int (gradient_cont ..).measurable (fun _ => Soft.flux_bound ..)
  have he (x : E) : kernel x * gradientAt A i j m (fun k => p*d k+q*e k) v w x =
      p*(kernel x*gradientAt A i j m d v w x)+q*(kernel x*gradientAt A i j m e v w x) := by
    simp only [gradientAt,Soft.flux_linear]
    ring
  simp only [dT,expectG,he]
  rw [integral_add ((hi d).const_mul p) ((hi e).const_mul q),integral_const_mul,integral_const_mul]
  ring

theorem softT_deriv (A : ι → E) (i j : ι) (m : ℕ) {v w : ℝ → ℝ}
    {p q : ℝ} (hv : ∀ t, HasDerivAt v p t) (hw : ∀ t, HasDerivAt w q t) (t : ℝ) :
    HasDerivAt (fun z => softT A i j m (v z) (w z))
      (p*dT A i j m (slopeV A i j) (v t) (w t) +
       q*dT A i j m (slopeW A i j) (v t) (w t)) t := by
  rw [← dT_linear]
  refine expect_deriv (F:=fun r => screen A i j m (v r) (w r))
    (G:=fun r => gradientAt A i j m (fun k => p*slopeV A i j k + q*slopeW A i j k) (v r) (w r))
    (fun _ => screen_cont ..) (fun _ => gradient_cont ..)
    (fun _ _ => screen_bound ..) (fun _ _ => Soft.flux_bound ..) ?_ t
  intro r x
  exact Soft.mask_deriv m (x:=fun z => rows A i j (v z) (w z) x)
    (fun k => rows_deriv A i j k (hv r) (hw r) x)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.softT_deriv
