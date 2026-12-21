import JointCertStart
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Heat
variable {d : ℕ} {κ : Type} [Fintype κ] {V : κ → ι → Space d}
    {F : Flow κ a} {D : κ → κ → ℝ} {c r : ℝ}
variable {w : ι → ℝ} {P Q R : ι → ι → ℝ} {H η β p : ℝ}
variable {l : ℝ}

/-- Starting rate l, current rate a, current tangent Q, current
precision A, accumulated doubled correction r. Only the weighted
gradient increments are required to be positive semidefinite. -/
inductive Schedule (w : ι → ℝ) (l : ℝ) :
    ℝ → (ι → ι → ℝ) → Matrix ι ι ℝ → ℝ → Prop
  | start (hl : 0 < l) (A : Matrix ι ι ℝ) (hA : A.PosDef) :
      Schedule w l l 0 A 0
  | push {a b : ℝ} {Q R : ι → ι → ℝ} {A B : Matrix ι ι ℝ} {r : ℝ}
      (old : Schedule w l a Q A r) (order : a ≤ b)
      (box : ∀ i j, |R i j| ≤ 1) (sym : Sym (bump w Q R)) (inc : PSD (bump w Q R))
      (step : B = A+b • Matrix.of (bump w Q R)) :
      Schedule w l b R B (r+layerCost w b Q R A B)

namespace Schedule

theorem facts (h : Schedule w l a Q A r) :
    0 < l ∧ l ≤ a ∧ (∀ i j, |Q i j| ≤ 1) ∧ A.PosDef := by
  induction h with
  | start hl B hb => exact ⟨hl,le_rfl,by simp,hb⟩
  | push old order box sym inc step ih =>
    refine ⟨ih.1,ih.2.1.trans order,box,?_⟩
    rw [step]
    exact ih.2.2.2.add_posSemidef ((Matrix.nonneg_iff_posSemidef.mp
      (positive_matrix sym inc)).smul (ih.1.le.trans (ih.2.1.trans order)))

theorem reduce (h : Schedule w l a Q A r) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ s i, ‖V s i‖ = 1) (hf : Cert V w β a Q A z) :
    ∃ B, Cert V w β l 0 B (z+r) := by
  induction h generalizing z with
  | start hl B hb => exact ⟨B,by simpa using hf⟩
  | @push a b Q R A B r old order box sym inc step ih =>
    obtain ⟨hl,hle,hq,hA⟩ := old.facts
    have ha := hl.trans_le hle
    have hh := hf.integrate (ha.trans_le order) hA sym inc step
    rw [add_comm r,←add_assoc]
    exact ih (hh.lower hw hq hv ha order)

theorem gaussian [Nonempty κ] (h : Schedule w l a P A r) (hw : ∀ i, 0 ≤ w i)
    (hb : a ≤ β) (hc : (Fintype.card κ:ℝ) ≤ exp (d*H)) (hv : ∀ s, V s ∈ window P η d) :
    ∃ u : κ → EuclideanSpace ℝ κ, (∀ s t, ⟪u s,u t⟫ = fieldGram w V s t) ∧
      gaussianMoment d u (l/β) β ≤ ENNReal.ofReal (exp (d*(l/β*β*
        ((pairing P A+slack w β H η A+r)/2)))) := by
  obtain ⟨hl,hle,hp,hA⟩ := h.facts
  have ha := hl.trans_le hle
  have he := cert_start (ha.trans_le hb) hA hw hp hc hv
  have hx := fun s => (hv s).1
  obtain ⟨B,hB⟩ := h.reduce hw hx (he.lower hw hp hx ha hb)
  exact hB.finish (ha.trans_le hb) hx

end Schedule
end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Schedule.gaussian
