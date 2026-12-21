import JointWeighted
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {P Q : ι → ι → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V W : ι → E}

def cross (V W : ι → E) (i j : ι) := ⟪V i,W j⟫

def row (w : ι → ℝ) (V : ι → E) (z : E) := ∑ i, w i * centered (V i) z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem cross_bound (hv : ∀ i, ‖V i‖ = 1) (hw : ∀ i, ‖W i‖ = 1) (i j : ι) :
    |cross V W i j| ≤ 1 := by
  simpa only [cross,hv,hw,mul_one] using abs_real_inner_le_norm (V i) (W j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem row_continuous (w : ι → ℝ) (V : ι → E) : Continuous (row w V) := by
  unfold row centered;fun_prop

theorem row_integrable (w : ι → ℝ) (V : ι → E) :
    Integrable (row w V) (stdGaussian E) :=
  integrable_finsetSum _ fun i _ => (centered_int (V i)).const_mul _

theorem row_zero (w : ι → ℝ) (hv : ∀ i, ‖V i‖ = 1) :
    (∫ z, row w V z ∂stdGaussian E) = 0 := by
  unfold row
  rw [integral_finsetSum _ (fun i _ => (centered_int (V i)).const_mul _)]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul,centered_zero (hv i),mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem row_pair (w : ι → ℝ) (V W : ι → E) (z : E) :
    row w V z * row w W z =
      ∑ i, ∑ j, w i * w j * (centered (V i) z * centered (W j) z) := by
  rw [row,row,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem row_pair_int (w : ι → ℝ) (V W : ι → E) :
    Integrable (fun z => row w V z * row w W z) (stdGaussian E) := by
  simp_rw [row_pair]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (centered_prod_int (V i) (W j)).const_mul _

theorem row_cov (w : ι → ℝ) (hv : ∀ i, ‖V i‖ = 1) (hw : ∀ i, ‖W i‖ = 1) :
    (∫ z, row w V z * row w W z ∂stdGaussian E) = Xi w (cross V W) := by
  let F := fun i j z => w i * w j * (centered (V i) z * centered (W j) z)
  have hi (i j : ι) : Integrable (F i j) (stdGaussian E) :=
    (centered_prod_int (V i) (W j)).const_mul _
  have hj (i : ι) : Integrable (fun z => ∑ j, F i j z) (stdGaussian E) :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [row_pair]
  change (∫ z, ∑ i, ∑ j, F i j z ∂stdGaussian E) = _
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold F cross
  rw [integral_const_mul,chi_cov (hv i) (hw j)]

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.row_zero
#print axioms Lloyd.Joint.Trial.row_cov
