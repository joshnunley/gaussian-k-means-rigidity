import JointRowScale
open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Lloyd.Joint.Trial
variable {Ω Λ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → κ → ℝ} {Z : Λ → κ → ℝ} {C : κ → κ → ℝ} {B p t : ℝ}
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {d : ℕ} {V : ι → Space d}
    {A : κ → ι → Space d}
variable {n : ℕ} {u : κ → EuclideanSpace ℝ κ} {β : ℝ}

def gaussianMoment (d : ℕ) (u : κ → EuclideanSpace ℝ κ) (p β : ℝ) :=
  ∫⁻ z, fracNN p (fun i => β*√(d:ℝ) * ⟪u i,z⟫) ∂stdGaussian (EuclideanSpace ℝ κ)

def sampleMoment (n : ℕ) (w : ι → ℝ) (A : κ → ι → Space d) (p β : ℝ) :=
  ∫⁻ X, fracNN p (fun i => β*(d * weighted w (A i) X)) ∂dataLaw n d

def replacementLoss (w : ι → ℝ) (β : ℝ) :=
  68 * β^3 * momentBound (∑ i, w i)

/-- The comparison has a uniform exponent error for every nonempty
finite net. The variance is set by the actual Gaussian absolute scores. -/
theorem replacement [Nonempty κ] (hn : 0 < n) (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (ha : ∀ s i, ‖A s i‖ = 1)
    (hu : ∀ s t, ⟪u s,u t⟫ = fieldGram w A s t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β) (ht : β*ratioND n d ≤ 1) :
    sampleMoment n w A p β ≤ ENNReal.ofReal (exp (d*(replacementLoss w β*ratioND n d))) *
      gaussianMoment d u p β := by
  have a := sample_row_law hw hs ha
  have b := gaussian_row_law hw ha hu
  have he := a.shift b (moment_pos _).le hp hp' (mul_nonneg hb (ratioND_pos hn hd).le) ht
  have c := he.iid (fracNN_meas p) (a.meas.const_smul (β*ratioND n d))
    (b.meas.const_smul (β*ratioND n d)) ENNReal.ofReal_ne_top n 0
  have hφ : Measurable (fun z => fracNN p (fun i => β*√(d:ℝ) * ⟪u i,z⟫)) :=
    (fracNN_meas p).comp (by fun_prop)
  simp only [zero_add,sample_scale hn hd,normal_scale] at c
  unfold gaussianMoment
  rw [←(avg_gaussian hn).lintegral_comp hφ]
  refine le_trans c ?_
  exact mul_le_mul_left (replacement_factor hn hd hb (moment_pos _).le) _

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.replacement
