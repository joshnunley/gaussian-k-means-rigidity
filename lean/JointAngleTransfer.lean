import JointFitTransfer
open Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ → ℕ} {m : ℕ} {P : Fin (m+1) → Fin (m+1) → ℝ} {z : Fin (m+1) → ℝ}

/-- Full-sample existence at each positive tolerance. Both the
entry errors and the absolute score errors are two-sided. -/
def OptimalLimit (n d : ℕ → ℕ) (P : Fin (m+1) → Fin (m+1) → ℝ) :=
  ∀ η : ℝ, 0 < η → Typically n d (fun k X => ∃ V : Fin (m+1) → Space (d k),
    (∀ i, ‖V i‖ = 1) ∧ (∀ i j, |listGram V i j - P i j| ≤ η) ∧
    (∀ i, |M-score X (V i)| ≤ η))

theorem Upper.optimal (a : Upper n d) (b : OptimalLimit n d P) : UnitData P ∧ Hierarchy P := by
  apply optimal_region.mp
  apply a.necessary
  intro η he
  apply (b η he).mono
  rintro k X ⟨V,hv,hg,hz⟩
  exact ⟨V,hv,hg,fun i => (le_abs_self _).trans (hz i)⟩

theorem transfer_exact (hu : Upper n d) (hl : Lower n d) (hp : UnitData P)
    (hh : Hierarchy P) {η : ℝ} (he : 0 < η) :
    Typically n d (fun k X => ∃ V : Fin (m+1) → Space (d k),
      (∀ i, ‖V i‖ = 1) ∧ listGram V = P ∧ (∀ i, |M-score X (V i)| ≤ η)) := by
  apply ((hu.ceiling he).and (hl m _ _ (hierarchy_region hp hh) η he)).mono
  rintro k X ⟨hX,V,hv,hg,hz⟩
  exact ⟨V,hv,hg,fun i => abs_le.mpr ⟨by linarith only [hX _ (hv i)],hz i⟩⟩

theorem transfer_angles (hu : Upper n d) (hl : Lower n d) :
    OptimalLimit n d P ↔ UnitData P ∧ Hierarchy P := by
  refine ⟨hu.optimal,?_⟩
  rintro ⟨hp,hh⟩ η he
  apply (transfer_exact hu hl hp hh he).mono
  rintro k X ⟨V,hv,hg,hz⟩
  exact ⟨V,hv,fun i j => by rw [hg,sub_self,abs_zero];exact he.le,hz⟩

/-- One triple event controls every finite list and every deficit between
a fixed positive floor and an absolute ceiling. -/
theorem transfer_rounding :
    ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ e : ℝ, 0 < e →
      ∀ n d : ℕ → ℕ, Upper n d → Typically n d (fun k X =>
        ∀ ε : ℝ, e ≤ ε → ε ≤ ε₀ → ∀ m : ℕ, ∀ V : Fin (m+1) → Space (d k),
          (∀ i, ‖V i‖ = 1) → (∀ i, M-score X (V i) ≤ ε) →
          RoundedAt (listGram V) (C*((Nat.clog 2 (m+1):ℝ)+2)*ε^(1/6:ℝ))) := by
  obtain ⟨C,hC,ε₀,h₀,h⟩ := uniform_pivot
  refine ⟨C,hC,ε₀,h₀,fun e he n d hu => ?_⟩
  obtain ⟨δ,hδ,h'⟩ := h e he
  apply (hu 2 δ hδ).mono
  intro k X hX ε hl he' m V hv hs
  have ha : ApproxAngles (listGram V) (C*ε^(1/6:ℝ)) := by
    intro i j l
    let f : Fin 3 → Fin (m+1) := fun s => if s = 0 then i else if s = 1 then j else l
    have hf := fun s => hv (f s)
    have ht := h' ε hl he' (Fin 3) _ _ (list_unit (V := V ∘ f) hf) (hX (V ∘ f) hf)
      (fun s => hs (f s))
    exact ht 0 1 2
  have hp := he.trans_le hl
  have ht := round_angles (list_unit hv) ha (by positivity)
  simp only [depth,Fintype.card_fin] at ht
  convert ht using 1
  ring

end Lloyd.Joint
#print axioms Lloyd.Joint.transfer_exact
#print axioms Lloyd.Joint.transfer_angles
#print axioms Lloyd.Joint.transfer_rounding
