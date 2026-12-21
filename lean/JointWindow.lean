import JointField
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {P Q : ι → ι → ℝ}
variable {n d : ℕ} {η r τ : ℝ} {z : ι → ℝ}

def window (P : ι → ι → ℝ) (η : ℝ) (d : ℕ) : Set (ι → Space d) :=
  {V | (∀ i, ‖V i‖ = 1) ∧ ∀ i j, |cross V V i j - P i j| ≤ η}

def achieves (P : ι → ι → ℝ) (z : ι → ℝ) (η : ℝ) (X : Sample n d) : Prop :=
  ∃ V ∈ window P η d, ∀ i, z i - score X (V i) ≤ η

theorem window_net (P : ι → ι → ℝ) (η : ℝ) (d : ℕ)
    (hr : 0 < r) (hu : r ≤ 1) :
    ∃ S, Net (window P η d) r (Fintype.card ι * d) S := by
  have h (V : ι → Space d) (hv : V ∈ window P η d) : ‖V‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hv.1 i).le
  have he := net_exists (volume : Measure (ι → Space d)) hr hu h
  have hf : Module.finrank ℝ (ι → Space d) = Fintype.card ι * d := by
    rw [Module.finrank_pi_fintype]
    simp [Space]
  rwa [hf] at he

theorem window_transfer (hw : ∀ i, 0 ≤ w i) {X : Sample n d}
    {S : Finset (ι → Space d)} (hs : Net (window P η d) r (Fintype.card ι * d) S)
    (hm : Arc.Modulus (score X) r τ) (ha : achieves P z η X) :
    ∃ U ∈ S, (∑ i, w i*z i) - (∑ i, w i)*(η+τ) ≤ weighted w U X := by
  obtain ⟨V,hv,h⟩ := ha
  obtain ⟨U,hu,he⟩ := hs.covers V hv
  refine ⟨U,hu,?_⟩
  rw [sum_mul,←sum_sub_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [←mul_sub]
  have hx := hm (V i) (U i) (hv.1 i) ((hs.inside U hu).1 i) ((dist_le_pi_dist V U i).trans he)
  exact mul_le_mul_of_nonneg_left (by linarith only [h i,hx]) (hw i)

theorem window_bad (hw : ∀ i, 0 ≤ w i) (hn : 0 < n) (hd : 0 < d)
    (hr : 0 < r) (hu : r ≤ 1) {S : Finset (ι → Space d)}
    (hs : Net (window P η d) r (Fintype.card ι * d) S) :
    (dataLaw n d).real {X | achieves P z η X} ≤
      6*exp (-(d:ℝ)) + (dataLaw n d).real {X | ∃ U ∈ S,
        (∑ i, w i*z i) - (∑ i, w i)*(η+216*r*√(log (exp 1/r))) ≤ weighted w U X} := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (score_log_modulus hn hd hr hu) le_rfl))
  intro X hX
  exact or_iff_not_imp_left.mpr fun hh => window_transfer hw hs (not_not.mp hh) hX

end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.window_net
#print axioms Lloyd.Joint.Trial.window_bad
