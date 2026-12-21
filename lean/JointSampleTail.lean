import JointSample
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {n d : ℕ} {x y : Space d}

theorem score_increment (hn : 0 < n) (hd : 0 < d)
    (he : ‖x‖ = ‖y‖) {r : ℝ} (hr : dist x y ≤ r) :
    HasSubgaussianMGF (fun X => score X x - score X y) (r^2/d).toNNReal (dataLaw n d) := by
  have hi := (iid_mgf (rowDiff_meas x y) (rowDiff_mgf he) n).const_mul (√((n:ℝ)*d))⁻¹
  simp_rw [score_diff]
  apply mgf_enlarge hi
  change (√((n:ℝ)*d))⁻¹ ^ 2 * ↑(∑ _ : Fin n, (dist x y^2).toNNReal : ℝ≥0) ≤ _
  rw [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,coe_toNNReal _ (by positivity),coe_toNNReal _ (by positivity),
    inv_pow,sq_sqrt (by positivity)]
  field_simp
  exact pow_le_pow_left₀ dist_nonneg hr _

theorem two_tail [IsProbabilityMeasure μ] (a : HasSubgaussianMGF f c μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z | t ≤ |f z|} ≤ 2*exp (-t^2/(2*c)) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (a.measure_ge_le ht) (a.neg.measure_ge_le ht)))
  intro z hz
  exact le_abs.mp (show t ≤ |f z| from hz)

theorem score_both (hn : 0 < n) (hd : 0 < d)
    (he : ‖x‖ = ‖y‖) {r A : ℝ} (hr : dist x y ≤ r) (hr' : 0 < r) (ha : 0 ≤ A) :
    (dataLaw n d).real {X | r*A ≤ |score X x - score X y|} ≤ 2*exp (-A^2*d/2) := by
  have h := two_tail (score_increment hn hd he hr) (mul_nonneg hr'.le ha)
  rw [coe_toNNReal _ (by positivity)] at h
  refine h.trans_eq (congrArg (fun z => 2*exp z) ?_)
  field_simp

end Lloyd.Joint
#print axioms Lloyd.Joint.score_both
