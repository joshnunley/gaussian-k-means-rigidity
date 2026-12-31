import JointPlanSignal
import JointScoreMGF
import JointSampleTail
import AccessReach
/-! Limits for the independent row data of a plan. -/
open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
open Access (Plan Datum datum average_prob)
open Access.Exposure (gv)

/-- The absolute value of one unit projection of a row is subgaussian around its mean. -/
theorem row_mgf_abs {K : ℕ} {t : Fin K → ℝ} (ht : ∑ k, t k^2 = 1) :
    HasSubgaussianMGF (fun y : Datum K => |∑ k, t k*y.2 k|-center) 2 (datum K) := by
  have hx : ‖(WithLp.toLp 2 t : Space K)‖ = 1 := by
    have h : ‖(WithLp.toLp 2 t : Space K)‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa using ht
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h,one_pow])
  have h := abs_single hx
  rw [←map_pi_eq_stdGaussian] at h
  have h₁ : HasSubgaussianMGF (fun y : Fin K → ℝ => |∑ k, t k*y k|-center) 2 (gv (Fin K)) := by
    have := HasSubgaussianMGF.of_map (by fun_prop) h
    refine this.congr (Eventually.of_forall fun y => ?_)
    have he : ⟪(WithLp.toLp 2 t : Space K),WithLp.toLp 2 y⟫ = ∑ k, t k*y k := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    change |⟪(WithLp.toLp 2 t : Space K),WithLp.toLp 2 y⟫|-center = _
    rw [he]
  have hs : (datum K).map Prod.snd = gv (Fin K) :=
    (measurePreserving_snd (μ := (volume : Measure unitInterval)) (ν := gv (Fin K))).map_eq
  rw [←hs] at h₁
  exact HasSubgaussianMGF.of_map measurable_snd.aemeasurable h₁

theorem row_tail {K n d : ℕ} (hn : 0 < n) (hd : 0 < d) {t : Fin K → ℝ} (ht : ∑ k, t k^2 = 1)
    {s : ℝ} (hs : 0 ≤ s) : (Measure.pi fun _ : Fin n => datum K)
      {x | (√((n:ℝ)*d))⁻¹*∑ a, (|∑ k, t k*(x a).2 k|-center) ≤ -s} ≤
      ENNReal.ofReal (2*exp (-s^2*d/4)) := by
  have hi := (iid_mgf (by fun_prop) (row_mgf_abs ht) n).const_mul (√((n:ℝ)*d))⁻¹
  have hj : HasSubgaussianMGF (fun x : Fin n → Datum K =>
      (√((n:ℝ)*d))⁻¹*∑ a, (|∑ k, t k*(x a).2 k|-center)) (2/(d:ℝ)).toNNReal
      (Measure.pi fun _ : Fin n => datum K) := by
    apply mgf_enlarge hi
    change (√((n:ℝ)*d))⁻¹ ^ 2 * (↑(∑ _ : Fin n, (2:ℝ≥0)) : ℝ) ≤ _
    rw [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      NNReal.coe_ofNat,coe_toNNReal _ (by positivity),inv_pow,sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  have h := two_tail hj hs
  rw [coe_toNNReal _ (by positivity)] at h
  have he : 2*exp (-s^2/(2*(2/(d:ℝ)))) = 2*exp (-s^2*d/4) := by
    congr 2;field_simp;ring
  rw [he] at h
  rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun x hx => ?_) h)
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact le_abs.mpr (Or.inr (by linarith))

variable {r m w : ℕ} (p : Plan r m w) (q : Fin r → ℝ)

theorem planSignal_meas : Measurable (planSignal p q) := by
  have h (k : ℕ) : Measurable (p.φ k) := (p.cont k).continuous.measurable
  have h₁ : Measurable (fun x : Datum ((m+1)*w) => ∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*p.φ k x) :=
    Finset.measurable_sum _ fun k _ => (h k).const_mul _
  have h₂ : Measurable (fun x : Datum ((m+1)*w) => ∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*x.2 k) :=
    Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp measurable_snd).const_mul _
  exact h₁.mul (phase_measurable.comp h₂)

theorem planSignal_int : Integrable (planSignal p q) (datum ((m+1)*w)) := by
  have h : MemLp (fun x => ∑ k : Fin ((m+1)*w), (p.c k ⬝ᵥ q)*p.φ k x) 2 (datum ((m+1)*w)) :=
    memLp_finsetSum Finset.univ fun k _ => (p.memLp_φ k).const_mul _
  refine (h.integrable (by norm_num)).mul_bdd (c := 1) ?_ (Eventually.of_forall fun z => ?_)
  · exact (phase_measurable.comp (Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).const_mul _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_phase]

/-- Averages of the row correlations converge in probability. -/
theorem planSignal_prob {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => datum ((m+1)*w))
      {x | δ ≤ |(n:ℝ)⁻¹*∑ a, planSignal p q (x a) - ∫ y, planSignal p q y ∂(datum ((m+1)*w))|})
      atTop (𝓝 0) :=
  average_prob (datum ((m+1)*w)) (planSignal_meas p q) (planSignal_int p q) hδ

/-- The coefficients of a unit reading vector have length one. -/
theorem reading_sq (hq : q ⬝ᵥ q = 1) :
    ∑ k ∈ Finset.range ((m+1)*w), (p.c k ⬝ᵥ q)^2 = 1 := by
  have h := Access.quad_gram (Finset.range ((m+1)*w)) p.c q
  rw [p.frame,one_mulVec,hq] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_comm]

theorem reading_abs (hq : q ⬝ᵥ q = 1) {k : ℕ} (hk : k < (m+1)*w) : |p.c k ⬝ᵥ q| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => (p.c k ⬝ᵥ q)^2) (fun k _ => sq_nonneg _)
    (Finset.mem_range.2 hk)
  rw [reading_sq p q hq] at h
  exact abs_le_of_sq_le_sq (by simpa using h) zero_le_one

end Lloyd.Joint
#print axioms Lloyd.Joint.row_tail
#print axioms Lloyd.Joint.planSignal_prob
#print axioms Lloyd.Joint.reading_sq
