import JointBottleneck
open Finset
noncomputable section
namespace Lloyd.Joint

variable {ι : Type} [Fintype ι] {P U : ι → ι → ℝ} {θ η : ℝ}

structure Ultra (U : ι → ι → ℝ) : Prop where
  unit : UnitData U
  nn : ∀ i j, 0 ≤ U i j
  tri : ∀ i j k, min (U i k) (U k j) ≤ U i j

omit [Fintype ι] in
theorem Ultra.hierarchy (u : Ultra U) : Hierarchy U := by
  refine ⟨fun _ => 1,fun _ => one_mul _,fun i j => ?_,fun i j k => ?_⟩
  · rw [one_mul,one_mul,abs_of_nonneg (u.nn _ _)]
  simp only [abs_of_nonneg (u.nn _ _)]
  exact u.tri _ _ _

theorem Ultra.psd (u : Ultra U) : PSD U := by
  have h := hierarchy_increments u.unit u.hierarchy (0:ℝ) 1 le_rfl zero_le_one le_rfl
  have he : (fun i j => clip U 1 i j - clip U 0 i j) = U := by
    funext i j
    rw [clip,clip,min_eq_right (u.unit.bound _ _),min_eq_left (abs_nonneg _),
      phase_abs,mul_zero,sub_zero]
  rwa [he] at h

def keep (P : ι → ι → ℝ) (θ : ℝ) (i j : ι) : Prop := i=j ∨ θ < bottle P i j

open scoped Classical in
def rounded (P : ι → ι → ℝ) (θ : ℝ) (i j : ι) := if keep P θ i j then bottle P i j else 0

theorem keep_sym (hp : UnitData P) (i j : ι) : keep P θ i j ↔ keep P θ j i := by
  rw [keep,keep,bottle_sym hp,eq_comm]

theorem keep_trans (i j k : ι) (ha : keep P θ i j) (hb : keep P θ j k) : keep P θ i k := by
  rcases ha with h|h
  · rwa [h]
  rcases hb with he|he
  · rw [←he];exact Or.inr h
  exact Or.inr ((lt_min h he).trans_le (bottle_min P i k j))

theorem rounded_ultra (hp : UnitData P) (θ : ℝ) : Ultra (rounded P θ) := by
  classical
  have hn (i j : ι) : 0 ≤ rounded P θ i j := by
    unfold rounded; split
    · exact bottle_nn P _ _
    exact le_rfl
  refine ⟨⟨?_,?_,?_⟩,hn,?_⟩
  · intro i j
    rw [rounded,rounded,keep_sym hp i j,bottle_sym hp i j]
  · intro i
    rw [rounded,if_pos (show keep P θ i i from Or.inl rfl),bottle_diag hp]
  · intro i j
    rw [abs_of_nonneg (hn i j),rounded]
    split
    · exact bottle_le hp _ _
    exact zero_le_one
  intro i j k
  by_cases hi : keep P θ i k
  · by_cases hj : keep P θ k j
    · simp only [rounded,if_pos hi,if_pos hj,if_pos (keep_trans i k j hi hj)]
      exact bottle_min _ _ _ _
    exact (min_le_right _ _).trans (by rw [rounded,if_neg hj];exact hn _ _)
  exact (min_le_left _ _).trans (by rw [rounded,if_neg hi];exact hn _ _)

theorem large_direct (hp : UnitData P) (a : ApproxAngles P η) (he : 0 ≤ η)
    (ht : θ = ((depth ι:ℝ)+2)*η) (ht' : θ < 1) (i j : ι) (h : keep P θ i j) :
    η < |P i j| := by
  have h' : θ < bottle P i j := by
    rcases h with e|e
    · rwa [e,bottle_diag hp]
    exact e
  linarith only [bottle_close hp a i j,h',ht,he]

def RoundedAt (P : ι → ι → ℝ) (θ : ℝ) : Prop :=
  ∃ (σ : ι → ℝ) (U : ι → ι → ℝ), (∀ i, σ i * σ i = 1) ∧ Ultra U ∧ PSD U ∧
    ∀ i j, |σ i * σ j * P i j - U i j| ≤ θ

theorem round_angles (hp : UnitData P) (a : ApproxAngles P η) (he : 0 ≤ η) :
    RoundedAt P (((depth ι:ℝ)+2)*η) := by
  classical
  let θ := ((depth ι:ℝ)+2)*η
  have ht : 0 ≤ θ := by unfold θ;positivity
  obtain ⟨v,hv,hk⟩ := anchors (keep P θ) (fun _ => Or.inl rfl)
    (fun i j => (keep_sym hp i j).mp) keep_trans
  let σ := fun i => phase (P i (v i))
  have hσ (i : ι) : σ i * σ i = 1 := phase_sq _
  have hu := rounded_ultra hp θ
  refine ⟨σ,rounded P θ,hσ,hu,hu.psd,fun i j => ?_⟩
  change _ ≤ θ
  rw [rounded]
  split
  next h =>
    by_cases hij : i = j
    · rw [hij,hσ,hp.diag,bottle_diag hp,one_mul,sub_self,abs_zero];exact ht
    have hlt : θ < 1 := (h.resolve_left hij).trans_le (bottle_le hp i j)
    have h₁ := large_direct hp a he rfl hlt i (v i) (hv i)
    have h₂ := large_direct hp a he rfl hlt (v i) j
      (by rw [(hk i j).mp h];exact (keep_sym hp _ _).mp (hv j))
    have eq : σ i * σ j = phase (P i j) := by
      rw [(a i j (v i)).2 (lt_min h₁ h₂),hp.sym (v i) j]
      unfold σ
      rw [(hk i j).mp h]
    have hz : phase (P i j) * P i j = |P i j| := by
      nth_rw 2 [←phase_abs (P i j)]
      rw [←mul_assoc,phase_sq,one_mul]
    rw [eq,hz,abs_of_nonpos (sub_nonpos.mpr (bottle_ge P i j))]
    unfold θ
    linarith only [bottle_close hp a i j,he]
  next h =>
    rw [sub_zero,abs_mul,abs_mul]
    unfold σ
    rw [abs_phase,abs_phase,one_mul,one_mul]
    exact (bottle_ge P i j).trans (le_of_not_gt fun he => h (Or.inr he))

end Lloyd.Joint
#print axioms Lloyd.Joint.round_angles
