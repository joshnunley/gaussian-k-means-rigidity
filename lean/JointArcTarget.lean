import JointArcScale
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ε δ b : ℝ} {m N : ℕ}

def Hits (score : E → ℝ) (P : ι → ι → ℝ) (z : ι → ℝ) (tol : ℝ) : Prop :=
  ∃ V : ι → E, (∀ i, ‖V i‖ = 1) ∧ listGram V = P ∧ (∀ i, z i - score (V i) ≤ tol)

open Arc
theorem Arc.realized (hN : 0 < N) (hm : 0 < m) {V : Fin (m+1) → E}
    (hu : ∀ i, ‖V i‖ = 1) (hp : listGram V = mesh N m) (hs : bound N/m ≤ 1/2) :
    Chords m (V ∘ index m) (bound N/m) := by
  have hb := bound_pos N
  refine ⟨by positivity,hs,fun i _ => hu _,fun i hi => ?_⟩
  have he := mesh_edge hN hi
  rw [←hp,listGram] at he
  rw [Function.comp_apply,Function.comp_apply,dist_eq_norm]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [norm_sub_sq_real,hu,hu]
  linarith only [he]

/-- A finite, dimension-independent target for an upper bound on
path length. Both the target and the tolerance are chosen before
the dimension and score function. -/
theorem path_target :
    ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, ∃ (P : Fin (m+1) → Fin (m+1) → ℝ) (z : Fin (m+1) → ℝ), Region P z ∧
        ∀ (d : ℕ) (score : Space d → ℝ), Hits score P z (ε/4) →
          Modulus score δ (ε/2) → ∀ b : ℝ, 0 ≤ b →
          ShortPath score b ε (exp (C/√ε)) := by
  refine ⟨Arc.constant,constant_pos,?_⟩
  intro ε he he' δ hd
  obtain ⟨N,hN,hp,hL⟩ := choose_blocks he he'
  obtain ⟨m,hm,hs,hδ,hL'⟩ := Arc.choose_edges N hd
  refine ⟨m,mesh N m,fun _ => M-4/N,mesh_region hN m,?_⟩
  rintro d score ⟨V,hu,hV,hg⟩ hc b hb
  apply Arc.join (realized hN hm hu hV hs) _ _ hc hδ (hL'.trans hL)
  · have hend := mesh_end N hm
    rw [←hV,listGram] at hend
    simpa only [Function.comp_apply,hend,abs_zero] using hb
  intro i _
  simp only [Function.comp_apply]
  linarith only [hp,hg (index m i)]

end Lloyd.Joint
#print axioms Lloyd.Joint.path_target
