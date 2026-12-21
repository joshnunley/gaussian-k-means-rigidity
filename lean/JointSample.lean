import JointMGFRow
open ProbabilityTheory Real MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {c : ℝ≥0}
variable {n d : ℕ} {x y : Space d}

theorem mgf_enlarge {b : ℝ≥0} (a : HasSubgaussianMGF f c μ) (h : (c:ℝ) ≤ b) :
    HasSubgaussianMGF f b μ where
  integrable_exp_mul := a.integrable_exp_mul
  mgf_le t := (a.mgf_le t).trans (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by norm_num)))

theorem iid_mgf [IsProbabilityMeasure μ] (hf : Measurable f)
    (a : HasSubgaussianMGF f c μ) (n : ℕ) :
    HasSubgaussianMGF (fun z : Fin n → Ω => ∑ i, f (z i))
      (∑ _ : Fin n, c) (Measure.pi (fun _ => μ)) := by
  have hi := iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f)
    (fun _ => hf.aemeasurable)
  apply HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => c)
  intro i _
  have he := measurePreserving_eval (fun _ : Fin n => μ) i
  have ha := a
  rw [←he.map_eq] at ha
  exact HasSubgaussianMGF.of_map he.measurable.aemeasurable ha

abbrev Sample (n d : ℕ) := Fin n → Space d
abbrev dataLaw (n d : ℕ) : Measure (Sample n d) := Measure.pi (fun _ => stdGaussian (Space d))

def center := √(2/π)

def score (X : Sample n d) (v : Space d) :=
  (√((n:ℝ)*d))⁻¹ * ∑ i, (|⟪v,X i⟫|-center)

theorem score_formula (hn : 0 < n) (X : Sample n d) (v : Space d) :
    score X v = ((∑ i, |⟪v,X i⟫|)/n - √(2/π)) / √((d:ℝ)/n) := by
  rw [score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,center,sqrt_div (x := (d:ℝ)) (by positivity),sqrt_mul (by positivity)]
  have hp : 0 < (n:ℝ) := by positivity
  have hx := sqrt_pos_of_pos hp
  rw [div_div_eq_mul_div,inv_mul_eq_div,div_mul_eq_div_div]
  congr 1
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem score_cont (X : Sample n d) : Continuous (score X) := by
  unfold score;fun_prop

theorem score_meas (v : Space d) : Measurable (fun X : Sample n d => score X v) := by
  unfold score;fun_prop

theorem score_diff (X : Sample n d) (x y : Space d) :
    score X x - score X y = (√((n:ℝ)*d))⁻¹ * ∑ i, rowDiff x y (X i) := by
  simp only [score,←mul_sub,←Finset.sum_sub_distrib,sub_sub_sub_cancel_right,rowDiff]

end Lloyd.Joint
#print axioms Lloyd.Joint.iid_mgf
#print axioms Lloyd.Joint.score_formula
