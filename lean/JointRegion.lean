import JointPivot
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lloyd.Joint
variable {ι : Type}

abbrev Space (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- Simultaneous lower targets. The number of heights and the block
dimension are finite and may depend on the tolerance. -/
def Region (P : ι → ι → ℝ) (z : ι → ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ r N, ∃ R S : ℕ → ι → Space r, Blocks R S N ∧
    (∀ i j, |gram R N i j - P i j| ≤ h) ∧ (∀ i, z i - gain R S N i ≤ h)

variable {P : ι → ι → ℝ} {z : ι → ℝ}

theorem Region.ceiling (a : Region P z) (i : ι) : z i ≤ M := by
  by_contra! h
  obtain ⟨r,N,R,S,hb,_,he⟩ := a ((z i-M)/2) (by linarith)
  linarith only [he i,hb.ceiling i,h]

theorem Region.down (a : Region P z) {w : ι → ℝ} (hw : ∀ i, w i ≤ z i) :
    Region P w := by
  intro h hh
  obtain ⟨r,N,R,S,hb,hg,he⟩ := a h hh
  exact ⟨r,N,R,S,hb,hg,fun i => by linarith only [hw i,he i]⟩

variable [Fintype ι]

theorem Region.unit (a : Region P z) : UnitData P := by
  constructor
  · intro i j
    by_contra h
    have hh := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨r,N,R,S,hb,hg,_⟩ := a (|P i j - P j i|/3) (by positivity)
    have hv := hg i j
    rw [hb.path.sym N i j,abs_sub_comm] at hv
    linarith only [hv,hg j i,hh,abs_sub_le (P i j) (gram R N j i) (P j i)]
  · intro i
    by_contra h
    have hh := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨r,N,R,S,hb,hg,_⟩ := a (|P i i - 1|/2) (by positivity)
    have hv := hg i i
    rw [hb.path.diag i,abs_sub_comm] at hv
    linarith
  intro i j
  by_contra! h
  obtain ⟨r,N,R,S,hb,hg,_⟩ := a ((|P i j|-1)/2) (by linarith)
  have hv := hg i j
  rw [abs_sub_comm] at hv
  linarith only [h,hv,hb.path.bound N i j,abs_sub_abs_le_abs_sub (P i j) (gram R N i j)]

/-- Necessity at the ceiling for the entire closed downward block
region. No assumptions on clocks, signs, mesh or recurrence errors. -/
theorem Region.hierarchy (a : Region P (fun _ => M)) : Hierarchy P := by
  have approx (h : ℝ) (hh : 0 < h) (hu : h ≤ 1) : ApproxAngles P (12*(41*h)) := by
    have hd := D_zero_pos
    obtain ⟨r,N,R,S,hb,hg,he⟩ := a (min h (D 0*h^6/64)) (by positivity)
    exact angles_of_blocks hb a.unit hh hu (fun i j => (hg i j).trans (min_le_left _ _))
      (fun i => (he i).trans (min_le_right _ _))
  apply aligned a.unit
  intro i j k hi hj
  let z := min |P i k| |P k j|
  have hz : 0 < z := lt_min hi hj
  have hu : z ≤ 1 := (min_le_left _ _).trans (a.unit.bound i k)
  constructor
  · by_contra! hf
    have hf' : |P i j| < z := hf
    have h := (approx ((z-|P i j|)/1000) (by linarith)
      (by linarith only [hu,abs_nonneg (P i j)]) i j k).1
    unfold z at *
    linarith only [h,hf']
  exact (approx (z/1000) (by positivity) (by linarith) i j k).2
    (show _ < z by linarith)

end Lloyd.Joint
#print axioms Lloyd.Joint.Region.ceiling
#print axioms Lloyd.Joint.Region.hierarchy
