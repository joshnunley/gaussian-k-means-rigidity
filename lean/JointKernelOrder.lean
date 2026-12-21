import JointIntegralGram
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P Q : ι → ι → ℝ}

theorem PSD.entry_le (a : PSD P) (hs : Sym P) (hu : ∀ i, P i i ≤ 1) (i j : ι) :
    |P i j| ≤ 1 := by
  have he := (a.entries hs i j).trans
    (mul_le_mul (hu i) (hu j) (a.diagonal j) zero_le_one)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem PSD.up (a : PSD P) (b : PSD (fun i j => Q i j - P i j)) : PSD Q := by
  intro c
  have h := b c
  simp only [bil,mul_sub,Finset.sum_sub_distrib] at h
  exact (a c).trans (sub_nonneg.mp h)

theorem signal_factor (hs : Sym P) (hp : PSD P) :
    ∃ f : ι → EuclideanSpace ℝ ι → ℝ, ∀ i j,
      Signal (stdGaussian (EuclideanSpace ℝ ι)) (f i) (f j) (P i i) (P j j) (P i j) := by
  obtain ⟨v,hv⟩ := factor_euclidean hs hp
  refine ⟨fun i z => ⟪v i,z⟫, fun i j => ?_⟩
  have he := signal_proj (v i) (v j)
  rwa [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,hv,hv,hv] at he

/-- Monotonicity in positive semidefinite order of the arcsine
kernel on partial Grams, including singular and signed inputs. -/
theorem kernel_order (hs : Sym P) (ht : Sym Q) (hp : PSD P)
    (hb : PSD (fun i j => Q i j - P i j)) (hu : ∀ i, Q i i ≤ 1) :
    PSD (fun i j => K (Q i j) - K (P i j)) := by
  let B := fun i j => Q i j - P i j
  have hB : Sym B := by intro i j;unfold B;rw [hs i j,ht i j]
  have hc (i : ι) : 0 ≤ B i i := hb.diagonal _
  have ha (i : ι) : P i i + B i i ≤ 1 := by unfold B;rw [add_sub_cancel];exact hu _
  have hv (i : ι) : P i i ≤ 1 := (le_add_of_nonneg_right (hc i)).trans (ha i)
  obtain ⟨f,hf⟩ := signal_factor hs hp
  obtain ⟨u,hu'⟩ := signal_factor hB hb
  let E := EuclideanSpace ℝ ι
  let m := (stdGaussian E).prod (stdGaussian E)
  let a := fun (i : ι) (z : E × E) => advance (P i i) (B i i) (f i z.1) (u i z.2)
  have hi (i j : ι) : Integrable (fun z => a i z * a j z) m :=
    advance_prod_integrable (hf i j).first (hf i j).second
      (hu' i j).first (hu' i j).second _ _ _ _
  have he (i j : ι) : (∫ z, a i z * a j z ∂m) = K (Q i j) - K (P i j) := by
    have hji := hu' j i
    rw [hB j i] at hji
    have heq : P i j + B i j = Q i j := add_sub_cancel _ _
    have h := innovation_gram (hf i j) (hu' i j) hji (hc i) (hc j) (ha i) (ha j)
      (hp.entry_le hs hv i j) (by rw [heq];exact (hp.up hb).entry_le ht hu _ _)
    rw [heq] at h
    exact h
  have h := integral_gram_psd a hi
  simp_rw [he] at h
  exact h

end Lloyd.Joint
#print axioms Lloyd.Joint.kernel_order
