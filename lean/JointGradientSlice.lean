import JointOrderGradient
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


def diffG (w : ι → ℝ) (P X : Matrix ι ι ℝ) (t h : ℝ) :=
  G w (P+(t+h) • X)-G w (P+t • X)

omit [DecidableEq ι] in
theorem diffG_bounds (hp : Inside P) (hq : Inside (P+X)) (hP : P.PosSemidef)
    (hx : X.PosSemidef) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ diffG w P X t h ∧ diffG w P X t h ≤ G w (P+X)-G w P := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr ht.2))] with h hh hl
  change 0 < h at hh
  change h < 1-t at hl
  have hu : t+h ∈ Set.Icc (0 : ℝ) 1 := ⟨(add_pos ht.1 hh).le,by linarith only [hl]⟩
  have hh' : Inside (P+(t+h) • X) := by rw [line_mix];exact hp.mix hq hu
  have he := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hh.le (a := t))
    (Matrix.nonneg_iff_posSemidef.mpr hx)
  exact ⟨sub_nonneg.mpr (G_mono (hP.add (hx.smul ht.1.le)) (add_le_add le_rfl he) hh' w),
    sub_le_sub (G_between hp hq hP hx hu w).2
      (G_between hp hq hP hx (Set.Ioo_subset_Icc_self ht) w).1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem diffG_limit (hp : Inside P) (hq : Inside (P+X))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • diffG w P X t h) (𝓝[>] 0)
      (𝓝 (tangent w (P+t • X) X)) := by
  have hm : Inside (P+t • X) := by rw [line_mix];exact hp.mix hq (Set.Ioo_subset_Icc_self ht)
  exact ((matDeriv.line P X t).gradient hm w).slope.mono_left (nhdsGT_le_nhdsNE _)

def CellTest (w : ι → ℝ) (P B X : Matrix ι ι ℝ) (e : ℝ) :=
  ∀ T : Matrix ι ι ℝ, 0 ≤ T → (∃ c : ℝ, 0 ≤ c ∧ T ≤ c • X) →
    stiffness w P T ≤ quadratic B⁻¹ T + e*pairing T T

def SoftTest (w : ι → ℝ) (P B Z : Matrix ι ι ℝ) (e : ℝ) :=
  let T := B*Z*B
  stiffness w P T ≤ quadratic B⁻¹ T + e*pairing T T

theorem CellTest.sandwich_test (h : CellTest w P B X z) (hb : B.PosDef)
    (hy : 0 ≤ Y) (hle : Y ≤ Z) (hc : ∃ c : ℝ, 0 ≤ c ∧ B*Z*B ≤ c • X)
    (ha : 0 ≤ a) : SoftTest w P B (a • Y) z := by
  apply h
  · exact Matrix.nonneg_iff_posSemidef.mpr
      (sandwich (Matrix.nonneg_iff_posSemidef.mp (smul_nonneg ha hy)) hb.isHermitian)
  obtain ⟨c,hn,hm⟩ := hc
  refine ⟨a*c,mul_nonneg ha hn,?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_smul]
  exact smul_le_smul_of_nonneg_left ((sandwich_mono hle hb.isHermitian).trans hm) ha

end Lloyd.Joint.Trial.Quad
#print axioms Lloyd.Joint.Trial.Quad.diffG_bounds
#print axioms Lloyd.Joint.Trial.Quad.CellTest.sandwich_test
