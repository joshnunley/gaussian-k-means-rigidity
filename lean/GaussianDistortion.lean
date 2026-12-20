import GaussianExistence
import BellMoments
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem projected_variance {u : E} (hu : ‖u‖ = 1) :
    (∫ x, kernel x * ⟪u,x⟫^2) = normalizer E := by
  let g (p : E × ℝ) := kernel p.1 * (p.2^2 * bell p.2)
  have he (p : E × ℝ) : g (exchange u p) = kernel p.1 * ⟪u,p.1⟫^2 * bell p.2 := by
    unfold g
    rw [mul_left_comm,exch_kernel hu]
    change ⟪u,p.1⟫^2 * (kernel p.1 * bell p.2) = _
    ring
  have h := (exch_volume hu).integral_comp (exch_embedding hu) g
  simp_rw [he] at h
  unfold g at h
  rw [integral_prod_mul (fun x => kernel x*⟪u,x⟫^2) bell,
    integral_prod_mul kernel (fun y => y^2 * bell y),bell_second,kernel_total] at h
  exact mul_right_cancel₀ normalMass_pos.ne' h

theorem kernel_sq_int : Integrable (fun x : E => kernel x * ‖x‖^2) := by
  have hi := (kernel_int (E:=E)).comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  refine (hi.const_mul 4).mono' (kernel_cont.mul (continuous_norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos x).le (sq_nonneg _))]
  linarith only [kernel_quadratic x]

theorem total_variance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (∫ x : E, kernel x * ‖x‖^2) = (Module.finrank ℝ E:ℝ)*normalizer E := by
  let b := stdOrthonormalBasis ℝ E
  have hi (j) : Integrable (fun x => kernel x * ⟪b j,x⟫^2) := by
    by_contra hh
    have he := projected_variance (b.orthonormal.norm_eq_one j)
    rw [integral_undef hh] at he
    exact (normalizer_pos E).ne he
  simp_rw [← b.sum_sq_inner_right,Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [projected_variance (b.orthonormal.norm_eq_one _)]
  simp

variable [Fintype ι] [Nonempty ι]

def nearest (A : ι → E) (x : E) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => dist x (A i)^2)

def distortion (A : ι → E) := expectG (nearest A)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem nearest_le (A : ι → E) (x : E) (i : ι) : nearest A x ≤ dist x (A i)^2 :=
  Finset.inf'_le (f:=fun j => dist x (A j)^2) (Finset.mem_univ i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem nearest_identity (A : ι → E) (x : E) :
    nearest A x = ‖x‖^2 - 2*topScore A 0 x := by
  apply le_antisymm
  · obtain ⟨i,he⟩ := top_attained A 0 x
    rw [he,Pi.zero_apply,score_distance]
    linarith only [nearest_le A x i]
  refine Finset.le_inf' _ _ fun i _ => ?_
  have h := le_top_zero A x i
  rw [score_distance] at h
  linarith only [h]

theorem distortion_identity (A : ι → E) :
    distortion A = (Module.finrank ℝ E:ℝ) - 2*gain A := by
  simp only [distortion,gain,revenue,expectG,nearest_identity,mul_sub,mul_left_comm (kernel _) 2]
  rw [integral_sub kernel_sq_int ((top_int ..).const_mul _),
    integral_const_mul,total_variance,sub_div,mul_div_cancel_right₀ _ (normalizer_pos E).ne',
    mul_div_assoc]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.distortion_identity
