import JointEndpointTest
open MeasureTheory ProbabilityTheory Real Finset Matrix
open Lloyd.Joint.Absolute
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b z k q : ℝ} {x y : ι → ℝ}
    {A B : Matrix ι ι ℝ}
open Filter Topology
variable {f : ℝ → Matrix ι ι ℝ} {t : ℝ}
variable {X Y Z P Q R T : Matrix ι ι ℝ} {w : ι → ℝ}


def EndTest (w : ι → ℝ) (P B Z : Matrix ι ι ℝ) :=
  stiffness w P (B*Z*B) ≤ quadratic B⁻¹ (B*Z*B)

theorem jump_strict (hw : ∀ i, 0 < w i) (hp : Inside P) (hq : Inside (P+X))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hx : X ≠ 0) (hs : X.IsHermitian)
    (hr : R = P+t • X) (hsr : R.IsHermitian) (hz : Z = tangent w R X)
    (hn : Z.PosSemidef) (ha : A.PosDef) (hb : B.PosDef) (hy : Y = (1-t) • A + t • B) (hY : Y.PosDef)
    (h₁ : EndTest w P A Z) (h₂ : EndTest w (P+X) B Z) :
    pairing X Z < quadratic Y⁻¹ X := by
  have hm := hr.trans (line_mix P X t)
  have hR : Inside R := hm.symm ▸ hp.mix hq (Set.Ioo_subset_Icc_self ht)
  have hZ : Z.IsHermitian := hz.symm ▸ tangent_sym w hsr hs
  apply interior hY hZ hs
  have h₃ := dual_mix hw hp hq ht hx rfl hm hz
  rw [hz,dual_tangent hR hw,←hz] at h₃
  apply lt_of_le_of_lt _ h₃
  rw [hy,quadratic_swap _ Z]
  refine le_trans (quadratic_mix hn ha.isHermitian hb.isHermitian
    (Set.Ioo_subset_Icc_self ht)) ?_
  · rw [quadratic_swap Z A,quadratic_swap Z B]
    exact add_le_add (mul_le_mul_of_nonneg_left (endpoint hw hp ha hZ h₁)
      (sub_nonneg.mpr ht.2.le))
      (mul_le_mul_of_nonneg_left (endpoint hw hq hb hZ h₂) ht.1.le)

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.jump_strict
