import JointPathTransfer
import JointModulus
import JointOptimal
open Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ} {m : ℕ} {P : Fin (m+1) → Fin (m+1) → ℝ} {z : Fin (m+1) → ℝ}

theorem list_unit {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : ι → E} (hv : ∀ i, ‖V i‖ = 1) : UnitData (listGram V) := by
  refine ⟨fun i j => real_inner_comm _ _,fun i => ?_,fun i j => ?_⟩
  · rw [listGram,real_inner_self_eq_norm_sq,hv,one_pow]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hv,hv,one_mul])

/-- Feasible lower targets up to any fixed tolerance, with full sample access. -/
def InLimit (n d : ℕ → ℕ) (P : Fin (m+1) → Fin (m+1) → ℝ) (z : Fin (m+1) → ℝ) :=
  ∀ η : ℝ, 0 < η → Typically n d (fun k X => ∃ V : Fin (m+1) → Space (d k),
    (∀ i, ‖V i‖ = 1) ∧ (∀ i j, |listGram V i j - P i j| ≤ η) ∧
    (∀ i, z i - score X (V i) ≤ η))

theorem Upper.necessary (a : Upper n d) (b : InLimit n d P z) : Region P z := by
  intro η hη
  have he : 0 < η/3 := by positivity
  obtain ⟨k,X,hX,V,hv,hg,hz⟩ := ((a m (η/3) he).and (b (η/3) he)).exists
  obtain ⟨r,N,R,S,hb,hg',hz'⟩ := (hX V hv).blocks he
  refine ⟨r,N,R,S,hb,fun i j => ?_,fun i => ?_⟩
  · linarith only [hg i j,hg' i j,abs_sub_le (gram R N i j) (listGram V i j) (P i j)]
  have hi := hz' i
  rw [Function.comp_apply] at hi
  linarith only [hz i,hi]

theorem Lower.sufficient (a : Lower n d) (b : Region P z) : InLimit n d P z := by
  intro η hη
  apply (a m _ _ b η hη).mono
  rintro k X ⟨V,hv,hg,hz⟩
  exact ⟨V,hv,fun i j => by rw [hg,sub_self,abs_zero]; exact hη.le,hz⟩

theorem transfer_region (hu : Upper n d) (hl : Lower n d) :
    InLimit n d P z ↔ Region P z := ⟨hu.necessary,hl.sufficient⟩

theorem Upper.ceiling (hu : Upper n d) {η : ℝ} (hη : 0 < η) :
    Typically n d (fun _ X => ∀ v, ‖v‖ = 1 → score X v ≤ M+η) := by
  apply (hu 0 η hη).mono
  intro k X hX v hv
  obtain ⟨Q,y,hy,_,h⟩ := hX (fun _ => v) (fun _ => hv)
  have hi := h 0
  simp only [Function.comp_apply] at hi
  linarith only [hi,hy.ceiling 0]

theorem transfer_ceiling (hu : Upper n d) (hl : Lower n d) {η : ℝ} (hη : 0 < η) :
    Typically n d (fun _ X => (∀ v, ‖v‖ = 1 → score X v ≤ M+η) ∧
      ∃ v, ‖v‖ = 1 ∧ M-score X v ≤ η) := by
  let P := fun (_ _ : Fin (0+1)) => (1:ℝ)
  have hs : UnitData P := ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => abs_one.le⟩
  have he : Hierarchy P := ⟨fun _ => 1,fun _ => one_mul _,fun _ _ => by simp [P],
    fun _ _ _ => by simp [P]⟩
  apply (hu.ceiling hη).and
  apply (hl 0 _ _ (hierarchy_region hs he) η hη).mono
  rintro _ _ ⟨V,hv,_,hz⟩
  exact ⟨V 0,hv 0,hz 0⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.transfer_region
#print axioms Lloyd.Joint.transfer_ceiling
