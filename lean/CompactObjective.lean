import CompactSites
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem kernel_quadratic (x : E) : kernel x * (‖x‖^2/2) ≤ 2*kernel ((1/2:ℝ) • x) := by
  have he : kernel ((1/2:ℝ) • x) = kernel x * Real.exp (3/8*‖x‖^2) := by
    rw [kernel,kernel,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      ← Real.exp_add]
    congr 1
    ring
  rw [he,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (kernel_pos x).le
  linarith [Real.add_one_le_exp (3/8*‖x‖^2),sq_nonneg ‖x‖]

variable [Fintype ι] [Nonempty ι]

def boundedScore (n : ℕ) (A : ι → OnePoint E) (x : E) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => clippedScore n (A i) x)

theorem bd_mono {n m : ℕ} {A B : ι → OnePoint E} {x : E}
    (h : ∀ i, clippedScore n (A i) x ≤ clippedScore m (B i) x) :
    boundedScore n A x ≤ boundedScore m B x :=
  Finset.sup'_le _ _ fun i _ => (h i).trans
    (Finset.le_sup' (f:=fun j => clippedScore m (B j) x) (Finset.mem_univ i))

theorem bd_value (n : ℕ) (A : ι → E) (x : E) :
    boundedScore n (fun i => OnePoint.some (A i)) x = max (-(n:ℝ)) (topScore A 0 x) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    exact max_le_max le_rfl (le_top_zero ..)
  obtain ⟨i,he⟩ := top_attained A 0 x
  rw [he,Pi.zero_apply,add_zero]
  exact Finset.le_sup' (f:=fun j => clippedScore n (OnePoint.some (A j)) x)
    (Finset.mem_univ i)

theorem bd_sample (n : ℕ) (A : ι → OnePoint E) : Continuous (boundedScore n A) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => clipped_sample n (A i)

theorem bd_envelope (n : ℕ) (A : ι → OnePoint E) (x : E) :
    ‖kernel x * boundedScore n A x‖ ≤ kernel x*n + 2*kernel ((1/2:ℝ) • x) := by
  let i := Classical.arbitrary ι
  have hl : -(n:ℝ) ≤ boundedScore n A x :=
    (clipped_left n (A i) x).trans
      (Finset.le_sup' (f:=fun j => clippedScore n (A j) x) (Finset.mem_univ i))
  have hu : boundedScore n A x ≤ ‖x‖^2/2 := Finset.sup'_le _ _ fun j _ => clipped_right ..
  rw [Real.norm_eq_abs,abs_le]
  have hp := kernel_pos x
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)
    rw [mul_neg]
    exact neg_le_neg (le_add_of_nonneg_right (by have := kernel_pos ((1/2:ℝ) • x); positivity))
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans ((kernel_quadratic x).trans
    (le_add_of_nonneg_left (by positivity)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def boundedGain (n : ℕ) (A : ι → OnePoint E) := expectG (boundedScore n A)

omit [Fintype ι] [Nonempty ι] in
theorem env_int (n : ℕ) :
    Integrable (fun x : E => kernel x*n + 2*kernel ((1/2:ℝ) • x)) :=
  (kernel_int.mul_const _).add ((kernel_int.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).const_mul _)

theorem bd_int (n : ℕ) (A : ι → OnePoint E) :
    Integrable (fun x => kernel x*boundedScore n A x) :=
  (env_int n).mono' (kernel_cont.mul (bd_sample ..)).aestronglyMeasurable
    (Eventually.of_forall (bd_envelope n A))

theorem bounded_mono {n m : ℕ} {A B : ι → OnePoint E}
    (h : ∀ i x, clippedScore n (A i) x ≤ clippedScore m (B i) x) :
    boundedGain n A ≤ boundedGain m B :=
  div_le_div_of_nonneg_right (integral_mono (bd_int ..) (bd_int ..)
    (fun x => mul_le_mul_of_nonneg_left (bd_mono (fun i => h i x)) (kernel_pos x).le))
    (normalizer_pos E).le

theorem bounded_cont (n : ℕ) : Continuous (boundedGain n (ι:=ι) (E:=E)) := by
  let : FirstCountableTopology (OnePoint E) := point_countable E
  refine continuous_iff_continuousAt.mpr fun A => ?_
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun B => (bd_int n B).aestronglyMeasurable)
    (Eventually.of_forall fun B => Eventually.of_forall (bd_envelope n B)) (env_int n) ?_
  refine Eventually.of_forall fun x => Tendsto.const_mul _ ?_
  have hc : Continuous (fun B : ι → OnePoint E => boundedScore n B x) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
      (clipped_site n x).comp (continuous_apply j)
  exact hc.continuousAt

end Lloyd.Geometry
#print axioms Lloyd.Geometry.bounded_cont
