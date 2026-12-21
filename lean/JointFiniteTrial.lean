import JointStoppedCost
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
open Filter Topology
variable {t : ℝ}

/-- A finite comparison recovered by adding a common positive
increment to all rates and letting this increment decrease to zero. -/
structure Plan (w : ι → ℝ) (a : ℝ) (Q : ι → ι → ℝ) (A : Matrix ι ι ℝ) (r : ℝ) : Prop where
  rate : 0 ≤ a
  precision : A.PosDef
  approx : ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) (𝓝 r) ∧
    ∀ t, 0 < t → Schedule w t (a+t) Q (tilt w Q A t) (u t)

namespace Plan

theorem start (w : ι → ℝ) (hA : A.PosDef) : Plan w 0 0 A 0 := by
  refine ⟨le_rfl,hA,fun _ => 0,tendsto_const_nhds,fun t ht => ?_⟩
  have hg : Matrix.of (grad w 0) = 0 := by ext i j;simp [grad,K_zero]
  rw [tilt,hg,smul_zero,add_zero,zero_add]
  exact Schedule.start ht A hA

theorem push (h : Plan w a Q A r) (order : a ≤ b) (hr : ∀ i j, |R i j| ≤ 1)
    (hs : Sym (bump w Q R)) (hu : PSD (bump w Q R))
    (he : B = A+b • Matrix.of (bump w Q R)) :
    Plan w b R B (r+stoppedCost w b Q R A B) := by
  have hb := h.rate.trans order
  have hB : B.PosDef := by
    rw [he]
    exact h.precision.add_posSemidef
      ((Matrix.nonneg_iff_posSemidef.mp (positive_matrix hs hu)).smul hb)
  obtain ⟨u,ht,hp⟩ := h.approx
  exact ⟨hb,hB,_,ht.add (stopped_limit h.precision hB he),fun t hp' =>
    (hp t hp').push (by linarith only [order]) hr hs hu (tilt_step he t)⟩

variable {n N : ℕ → ℕ} {y : ι → ℝ}

/-- Nonnegative nondecreasing rates, including any number of initial
zero layers. Only the gradient increments need be PSD. -/
theorem upper (h : Plan w a P A r) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (hr : Regime n N) (hy : Persistent n N P y) :
    2*(∑ i, w i*y i) ≤ pairing P A+r := by
  obtain ⟨u,ht,hp⟩ := h.approx
  have hc : Continuous (fun t : ℝ => pairing P (tilt w P A t)) := by
    unfold Trial.pairing tilt
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz : tilt w P A 0 = A := by simp [tilt]
  simp only [hz] at he
  apply ge_of_tendsto (he.add ht)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (hp t ht').upper hw hs hr hy

end Plan
end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.Plan.upper
