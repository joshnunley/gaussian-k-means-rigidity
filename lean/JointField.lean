import JointRow
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {P Q : ι → ι → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V W : ι → E}
variable {κ : Type} [Fintype κ] {A : κ → ι → E}

def fieldGram (w : ι → ℝ) (A : κ → ι → E) (s t : κ) := Xi w (cross (A s) (A t))

theorem field_psd (w : ι → ℝ) (ha : ∀ s i, ‖A s i‖ = 1) :
    PSD (fieldGram w A) := by
  have h := integral_gram_psd (μ := stdGaussian E) (fun s => row w (A s))
    (fun s t => row_pair_int w (A s) (A t))
  have he (s t : κ) : (∫ z, row w (A s) z * row w (A t) z ∂stdGaussian E) =
      fieldGram w A s t := row_cov w (ha s) (ha t)
  simp_rw [he] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype κ] in
theorem field_sym (w : ι → ℝ) (A : κ → ι → E) :
    Sym (fieldGram w A) := by
  intro s t
  unfold fieldGram Xi cross
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [real_inner_comm,mul_comm (w j)]

/-- A concrete Gaussian realization on every finite list of lists, even
if two weighted scores coincide exactly. -/
theorem field_factor (w : ι → ℝ) (ha : ∀ s i, ‖A s i‖ = 1) :
    ∃ u : κ → EuclideanSpace ℝ κ, ∀ s t, ⟪u s,u t⟫ = fieldGram w A s t :=
  factor_euclidean (field_sym w A) (field_psd w ha)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem field_norm (hw : ∀ i, 0 ≤ w i) (hA : ∀ s i, ‖A s i‖ = 1)
    {u : κ → EuclideanSpace ℝ κ} (hu : ∀ s t, ⟪u s,u t⟫ = fieldGram w A s t)
    (s : κ) : ‖u s‖ ≤ ∑ i, w i := by
  apply le_of_sq_le_sq _ (sum_nonneg (fun i _ => hw i))
  rw [←real_inner_self_eq_norm_sq,hu,fieldGram,Xi,sq,sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_of_le_one_right (mul_nonneg (hw i) (hw j)) ?_
  have hc := cross_bound (hA s) (hA s) i j
  have hh := chi_lip (x := 0) (by simp) hc
  rw [chi_zero,sub_zero,sub_zero] at hh
  exact (le_abs_self _).trans (hh.trans hc)

variable {n d : ℕ}

def weighted (w : ι → ℝ) (V : ι → Space d) (X : Sample n d) := ∑ i, w i * score X (V i)

theorem field_scale (hn : 0 < n) (hd : 0 < d) (w : ι → ℝ)
    (V : ι → Space d) (X : Sample n d) :
    d * weighted w V X = √((d:ℝ)/n) * ∑ j, row w V (X j) := by
  have he : (d:ℝ)*(√((n:ℝ)*d))⁻¹ = √((d:ℝ)/n) := by
    rw [sqrt_div (by positivity),sqrt_mul (by positivity)]
    have ha := sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
    have hb : 0 < √(d:ℝ) := by positivity
    field_simp
    linarith
  unfold weighted score row centered
  rw [sum_comm (s := (univ : Finset (Fin n))),mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_sum,←he];ring

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.field_factor
#print axioms Lloyd.Joint.Trial.field_scale
