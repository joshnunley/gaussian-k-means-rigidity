import JointReplacement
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

theorem weighted_meas (w : ι → ℝ) (V : ι → Space d) :
    Measurable (fun X : Sample n d => weighted w V X) :=
  Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (score_meas _))

theorem markov_exp {G : Ω → ℝ≥0∞} (hg : Measurable G) {a b : ℝ}
    (h : (∫⁻ z, G z ∂μ) ≤ ENNReal.ofReal (exp b)) {S : Set Ω}
    (hs : ∀ z ∈ S, ENNReal.ofReal (exp a) ≤ G z) :
    μ.real S ≤ exp (b-a) := by
  have hx := (mul_meas_ge_le_lintegral (μ := μ) hg (ENNReal.ofReal (exp a))).trans h
  have hy := (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr hx
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le] at hy
  refine (measureReal_mono (show S ⊆ {z | ENNReal.ofReal (exp a) ≤ G z} from hs)).trans ?_
  rw [exp_sub,le_div_iff₀' (exp_pos _)]
  exact hy

theorem sample_upper [Nonempty κ] (hn : 0 < n) (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (ha : ∀ s i, ‖A s i‖ = 1)
    (hu : ∀ s t, ⟪u s,u t⟫ = fieldGram w A s t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β) (ht : β*ratioND n d ≤ 1) {U : ℝ}
    (h : gaussianMoment d u p β ≤ ENNReal.ofReal (exp (d*U))) (s : ℝ) :
    (dataLaw n d).real {X | ∃ i, s ≤ weighted w (A i) X} ≤
      exp (d*(replacementLoss w β*ratioND n d + U - p*β*s)) := by
  have he := (replacement hn hd hw hs ha hu hp hp' hb ht).trans
    (mul_le_mul_right h (ENNReal.ofReal (exp (d*(replacementLoss w β*ratioND n d)))))
  rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add] at he
  have hm : Measurable (fun X : Sample n d =>
      fracNN p (fun i => β*(d*weighted w (A i) X))) :=
    (fracNN_meas p).comp (measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.mul (weighted_meas _ _)))
  rw [show (d:ℝ)*(replacementLoss w β*ratioND n d+U-p*β*s) =
      (d*(replacementLoss w β*ratioND n d)+d*U)-p*(β*(d*s)) by ring]
  apply markov_exp hm he
  rintro X ⟨i,hi⟩
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (fraction_bound hp (fun j => β*(d*weighted w (A j) X)) i)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) hb) hp

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.sample_upper
