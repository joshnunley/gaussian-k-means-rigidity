import SoftDensity
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}

def readings (A : ι → E) (i j : ι) (v : ℝ) (x : E) (k : Rival i j) :=
  margin (A i) (A k.val) x+v

def trim (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) (x : E) :=
  (Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) (margin (A i) (A j) x + v) *
    Soft.mask m (readings A i j v x)

theorem trim_bound (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) (x : E) :
    |trim A i j m v x| ≤ 1 := by
  unfold trim
  by_cases hx : margin (A i) (A j) x + v ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hx,one_mul,abs_of_pos (Soft.mask_pos ..)]
    exact Soft.mask_le ..
  simp [hx]

theorem trim_project (hab : A i ≠ A j) (m : ℕ) (v s : ℝ) (x : E) :
    trim A i j m v (projectTie (A i) (A j) v s x) =
    (Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) s * screen A i j m v s x := by
  rw [trim,projected_margin hab,sub_add_cancel]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [FiniteDimensional ℝ E] in
theorem trim_meas (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ) :
    Measurable (trim A i j m v) := by
  have h : Continuous (readings A i j v) :=
    continuous_pi fun k => (margin_cont ..).add continuous_const
  exact ((measurable_const.indicator measurableSet_Ici).comp
    ((margin_cont ..).add continuous_const).measurable).mul ((Soft.mask_cont m).comp h).measurable

theorem trim_limit (ha : Function.Injective A) (hij : i ≠ j) (v : ℝ) :
    ∀ᵐ x ∂volume, Tendsto (fun m => trim A i j m v x) atTop (𝓝 (mark (win A i v) x)) := by
  have hn : ∀ᵐ x ∂volume, ∀ k, readings A i j v x k ≠ 0 :=
    ae_all_iff.mpr fun k => margin_ae (ha.ne k.property.1) v
  filter_upwards [hn] with x hx
  have hl := Soft.mask_limit (x:=fun _ => readings A i j v x)
    tendsto_id (fun k => tendsto_const_nhds) hx
  have he : x ∈ win A i v ↔ 0 ≤ margin (A i) (A j) x + v ∧
      ∀ k, 0 ≤ readings A i j v x k := by
    refine ⟨fun h => ⟨h j hij,fun k => h k.val k.property.1⟩,?_⟩
    intro h k hk
    by_cases he : j = k
    · exact he ▸ h.1
    exact h.2 ⟨k,hk,he⟩
  have hh := hl.const_mul ((Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) (margin (A i) (A j) x+v))
  have hr : (Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) (margin (A i) (A j) x+v) *
      (if ∀ k, 0 ≤ readings A i j v x k then (1:ℝ) else 0) = mark (win A i v) x := by
    by_cases h : 0 ≤ margin (A i) (A j) x + v
    · by_cases h' : ∀ k, 0 ≤ readings A i j v x k <;> simp [mark,indicator,he,h,h']
    simp [mark,indicator,he,h]
  rw [hr] at hh
  exact hh

theorem observed_limit (ha : Function.Injective A) (hij : i ≠ j) (v : ℝ)
    {f : E → ℝ} (hf : Continuous f) (hi : Integrable (fun x => kernel x * f x)) :
    Tendsto (fun m => expectG (fun x => f x * trim A i j m v x)) atTop
      (𝓝 (expectG ((win A i v).indicator f))) := by
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun x => ‖kernel x * f x‖)
    (fun m => (kernel_cont.measurable.mul (hf.measurable.mul (trim_meas ..))).aestronglyMeasurable)
    hi.norm (fun m => Eventually.of_forall fun x => ?_) ?_
  · rw [← mul_assoc,norm_mul,Real.norm_eq_abs (trim ..)]
    exact mul_le_of_le_one_right (norm_nonneg _) (trim_bound ..)
  filter_upwards [trim_limit ha hij v] with x hx
  have hl := (hx.const_mul (f x)).const_mul (kernel x)
  by_cases h : x ∈ win A i v <;> simpa only [mark,indicator,h,if_true,if_false,mul_one,mul_zero] using hl

theorem observed_int (A : ι → E) (i j : ι) (m : ℕ) (v : ℝ)
    {f : E → ℝ} (hf : Continuous f) (hi : Integrable (fun x => kernel x * f x)) :
    Integrable (fun x => kernel x * (f x * trim A i j m v x)) := by
  refine hi.norm.mono' (kernel_cont.measurable.mul
    (hf.measurable.mul (trim_meas ..))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [← mul_assoc,norm_mul,Real.norm_eq_abs (trim ..)]
  exact mul_le_of_le_one_right (norm_nonneg _) (trim_bound ..)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.observed_limit
