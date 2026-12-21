import JointAbsMGF
import JointUniformScore
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {n d : ℕ} {x y : Space d}

theorem abs_single (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun z => |⟪x,z⟫|-center) 2 (stdGaussian (Space d)) := by
  have hi := proj_mgf x
  have h := centered_abs ((innerSL ℝ x).measurable) hi
  change HasSubgaussianMGF (fun z => |⟪x,z⟫|-(∫ w, |⟪x,w⟫| ∂stdGaussian (Space d))) _ _ at h
  rw [abs_mean hx,hx,one_pow,toNNReal_one,one_add_one_eq_two] at h
  exact h

theorem score_mgf (hn : 0 < n) (hd : 0 < d) (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun X => score X x) (2/(d:ℝ)).toNNReal (dataLaw n d) := by
  have hi := (iid_mgf (by fun_prop) (abs_single hx) n).const_mul (√((n:ℝ)*d))⁻¹
  apply mgf_enlarge hi
  change (√((n:ℝ)*d))⁻¹ ^ 2 * (↑(∑ _ : Fin n, (2:ℝ≥0)) : ℝ) ≤ _
  rw [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_ofNat,coe_toNNReal _ (by positivity),inv_pow,sq_sqrt (by positivity)]
  field_simp
  exact le_rfl

theorem score_fixed (hn : 0 < n) (hd : 0 < d) (hx : ‖x‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (dataLaw n d).real {X | t ≤ |score X x|} ≤ 2*exp (-t^2*d/4) := by
  have h := two_tail (score_mgf hn hd hx) ht
  rw [coe_toNNReal _ (by positivity)] at h
  exact h.trans_eq (congrArg (fun z => 2*exp z)
    (show -t^2/(2*(2/(d:ℝ))) = -t^2*d/4 by field_simp;ring))

end Lloyd.Joint
#print axioms Lloyd.Joint.score_fixed
