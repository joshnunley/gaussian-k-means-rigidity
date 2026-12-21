import JointRowMoment
open scoped NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {d : ℕ} {V : ι → Space d}
    {A : κ → ι → Space d}

theorem row_mgf (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (hv : ∀ i, ‖V i‖ = 1) :
    HasSubgaussianMGF (row w V) (2*(∑ i, w i)^2).toNNReal (stdGaussian (Space d)) := by
  let a := normalize hw hs
  let μ := stdGaussian (Space d)
  let Y := fun (t : ℝ) z i => exp (t*(∑ j, w j)*centered (V i) z)
  have hi (t : ℝ) (i : ι) : Integrable (fun z => Y t z i) μ :=
    (abs_single (hv i)).integrable_exp_mul _
  have he (t : ℝ) (z : Space d) : exp (t*row w V z) ≤ a.avg (Y t z) := by
    have h := a.exp_avg (fun i => t*(∑ j, w j)*centered (V i) z)
    rw [show a = normalize hw hs by rfl,normalized_linear hw hs t (fun i => centered (V i) z)] at h
    exact h
  have hj (t : ℝ) : Integrable (fun z => exp (t*row w V z)) μ := by
    apply (a.avg_int (Y := Y t) (hi t)).mono'
      ((measurable_const.mul (row_continuous w V).measurable).exp.aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact he t z
  refine ⟨hj,fun t => ?_⟩
  apply (integral_mono (hj t) (a.avg_int (Y := Y t) (hi t)) (he t)).trans
  rw [a.avg_integral (Y := Y t) (hi t)]
  have h := a.mono (f := fun i => ∫ z, Y t z i ∂μ)
    (g := fun _ => exp ((↑(2:ℝ≥0) : ℝ) * (t*(∑ j, w j))^2/2))
    (fun i => (abs_single (hv i)).mgf_le _)
  rw [a.const,NNReal.coe_ofNat] at h
  refine h.trans_eq ?_
  rw [coe_toNNReal _ (by positivity)]
  congr 1
  ring

omit [Fintype κ] in
theorem sample_row_law (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (ha : ∀ s i, ‖A s i‖ = 1) :
    RowLaw (stdGaussian (Space d)) (fun z s => row w (A s) z) (fieldGram w A)
      (momentBound (∑ i, w i)) := by
  have h (i : κ) := abs_moment (row_continuous w (A i)).measurable (row_mgf hw hs (ha i))
  exact ⟨measurable_pi_lambda _ (fun i => (row_continuous w (A i)).measurable),
    fun i => row_integrable _ _,fun i j => row_pair_int _ _ _,fun i => row_zero w (ha i),
    fun i j => row_cov w (ha i) (ha j),fun i => (h i).1,fun i => (h i).2⟩

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.sample_row_law
