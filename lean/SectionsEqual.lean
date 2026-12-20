import TieContent

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : ι → E} {i j : ι} {s : ℝ}

theorem cylinder_transfer
    (he : cylinder A i j 0 s = cylinder A i j s 0)
    (hm : cylinder A i j (s/2) (s/2) = cylinder A i j 0 s) :
    SectionInclusions A i j s := by
  intro x hx
  have first (k : Rival i j) :
      rowSlack (A i) (A j) (A k.val) 0 s x = margin (A i) (A k.val) x := by
    rw [rowSlack,projected_eq hx,add_zero]
  constructor
  · intro hb k
    have h : x ∈ cylinder A i j 0 s := fun l => by rw [first]; exact hb l
    rw [he] at h
    have ht := h k
    rw [opposite_endpoint _ hx] at ht
    exact ht
  intro hm' k
  have h : x ∈ cylinder A i j (s/2) (s/2) := by
    intro l
    have h := row_interpolate (A i) (A j) (A l.val) (show (1/2:ℝ)+1/2=1 by norm_num)
      0 s s 0 x x
    rw [mul_zero,zero_add,add_zero,show (1/2:ℝ)*s=s/2 by ring,← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul,first,opposite_endpoint _ hx] at h
    rw [h]
    linarith only [show 0 ≤ margin (A i) (A l.val) x +
      nextSlack (A i) (A j) (A l.val) x s from hm' l]
  rw [hm] at h
  have ht := h k
  rw [first] at ht
  exact ht

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Zero log gap, at an equal positive pair of arguments in the
singular-tail argument, gives the two actual transverse inclusions. -/
theorem zero_gap_sections (hf : 0 < content A i j 0 s) (hg : 0 < content A i j s 0)
    (hz : gap (logPath A i j s s) = 0) : SectionInclusions A i j s := by
  have h := content_equality hf hg
  rw [zero_add,add_zero] at h
  have ha : 1-(1/2:ℝ) = 1/2 := by norm_num
  simp only [gap,logPath,zero_mul,sub_zero,one_mul,sub_self,ha,show (1/2:ℝ)*s=s/2 by ring] at hz
  obtain ⟨h₁,h₂⟩ := h (by linarith only [hz])
  exact cylinder_transfer h₁ h₂

end Lloyd.Geometry
#print axioms Lloyd.Geometry.zero_gap_sections
