import GaussianEquality
import TieCylinders

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalizer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  amount (univ : Set E)

theorem normalizer_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < normalizer E := amount_open isOpen_univ univ_nonempty

/-- Definition of transverse content by the ambient Gaussian integral
of the cylinder, with the normalizing constant divided out. -/
def content (A : ι → E) (i j : ι) (v w : ℝ) :=
  amount (cylinder A i j v w) / normalizer E

def logPath (A : ι → E) (i j : ι) (s t z : ℝ) :=
  Real.log (content A i j (z*t) ((1-z)*s))

variable {A : ι → E} {i j : ι}

theorem content_pos_iff {v w : ℝ} :
    0 < content A i j v w ↔ 0 < amount (cylinder A i j v w) :=
  lt_div_iff₀ (normalizer_pos E) |>.trans (by rw [zero_mul])

theorem content_bounds (A : ι → E) (i j : ι) (v w : ℝ) :
    0 ≤ content A i j v w ∧ content A i j v w ≤ 1 :=
  ⟨div_nonneg (amount_nonneg _) (normalizer_pos E).le,
    (div_le_one (normalizer_pos E)).mpr (amount_mono (subset_univ _))⟩

theorem content_mid (A : ι → E) (i j : ι) (v w v' w' : ℝ) :
    content A i j v w * content A i j v' w' ≤ content A i j ((v+v')/2) ((w+w')/2)^2 := by
  unfold content
  rw [div_mul_div_comm,div_pow,← sq]
  exact div_le_div_of_nonneg_right
    (Gauss.midpoint (cylinder_closed ..) (cylinder_closed ..) (cylinder_closed ..)
      (cylinder_midpoint A i j v w v' w')) (sq_nonneg _)

theorem content_middle {v w v' w' : ℝ}
    (h₁ : 0 < content A i j v w) (h₂ : 0 < content A i j v' w') :
    0 < content A i j ((v+v')/2) ((w+w')/2) := by
  have hp := (mul_pos h₁ h₂).trans_le (content_mid A i j v w v' w')
  exact lt_of_le_of_ne (content_bounds ..).1 (by
    intro h
    rw [← h] at hp
    norm_num at hp)

theorem strict_content [Finite ι] {s : ℝ} (h : StrictSection A i j s) :
    0 < content A i j 0 s := by
  obtain ⟨x,hx,h₀⟩ := h
  let U : Set E := {y | ∀ k : Rival i j, 0 < rowSlack (A i) (A j) (A k.val) 0 s y}
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (row_cont ..)
  have hx' : x ∈ U := by
    intro k
    rw [rowSlack,projected_eq hx,add_zero]
    exact h₀ k
  exact content_pos_iff.mpr ((amount_open ho ⟨x,hx'⟩).trans_le
    (amount_mono (fun _ hm k => (hm k).le)))

theorem content_equality {v w v' w' : ℝ}
    (h₁ : 0 < content A i j v w) (h₂ : 0 < content A i j v' w')
    (he : 2*Real.log (content A i j ((v+v')/2) ((w+w')/2)) =
      Real.log (content A i j v w) + Real.log (content A i j v' w')) :
    cylinder A i j v w = cylinder A i j v' w' ∧
    cylinder A i j ((v+v')/2) ((w+w')/2) = cylinder A i j v w := by
  have hm := content_middle h₁ h₂
  have hp : content A i j v w * content A i j v' w' =
      content A i j ((v+v')/2) ((w+w')/2)^2 := by
    apply Real.log_injOn_pos (mul_pos h₁ h₂) (sq_pos_of_pos hm)
    rw [Real.log_mul h₁.ne' h₂.ne',Real.log_pow,Nat.cast_ofNat,he]
  unfold content at hp
  rw [div_mul_div_comm,div_pow,← sq] at hp
  exact strict_equality (cylinder_closed ..) (cylinder_closed ..) (cylinder_closed ..)
    (cylinder_convex ..) (cylinder_convex ..) (cylinder_convex ..)
    (content_pos_iff.mp h₁) (content_pos_iff.mp h₂)
    (cylinder_midpoint A i j v w v' w') ((div_left_inj' (sq_pos_of_pos (normalizer_pos E)).ne').mp hp)

end Lloyd.Geometry
#print axioms Lloyd.Geometry.content_equality
#print axioms Lloyd.Geometry.strict_content
