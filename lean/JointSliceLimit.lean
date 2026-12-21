import JointHierarchy
import JointKernel

noncomputable section
namespace Lloyd.Joint

variable {ι : Type} [Fintype ι]

def truncOverlap (x y : ℝ) := max (-x) (min x y)

theorem trunc_phase {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    truncOverlap x y = phase y * min x |y| := by
  unfold truncOverlap phase
  split
  next hy =>
    rw [abs_of_neg hy,min_eq_right (hy.le.trans hx),neg_one_mul]
    rcases le_total x (-y) with he|he
    · rw [min_eq_left he,max_eq_left (by linarith)]
    rw [min_eq_right he,neg_neg,max_eq_right (by linarith)]
  next hy =>
    have h := le_of_not_gt hy
    rw [abs_of_nonneg h,one_mul,max_eq_right (le_min (by linarith) (by linarith))]

theorem trunc_lip (x y z : ℝ) :
    |truncOverlap x y - truncOverlap x z| ≤ |y-z| := by
  have he (u v : ℝ) : truncOverlap x u ≤ truncOverlap x v + |u-v| := by
    have hl := abs_nonneg (u-v)
    have hv := le_abs_self (u-v)
    unfold truncOverlap
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hl)) ?_
    apply le_trans _ (add_le_add_left (le_max_right (-x) (min x v)) _)
    rcases le_total x v with hz|hz
    · rw [min_eq_left hz];exact (min_le_left _ _).trans (le_add_of_nonneg_right hl)
    rw [min_eq_right hz]
    linarith only [hv,min_le_right x u]
  have hr := he z y
  rw [abs_sub_comm z y] at hr
  exact abs_le.mpr ⟨by linarith,by linarith [he y z]⟩

/-- A single almost-clipped slice, compared with the desired terminal Gram. -/
structure NearSlice (P : ι → ι → ℝ) (i : ι) (r h : ℝ) (G : ι → ι → ℝ) : Prop where
  sym : Sym G
  psd : PSD G
  bound : ∀ j k, |G j k| ≤ 1
  nn : ∀ j, 0 ≤ G j j
  level : |G i i - r| ≤ h
  clipped : ∀ j k, |G j k - truncOverlap (G j j) (P j k)| ≤ h

end Lloyd.Joint
#print axioms Lloyd.Joint.trunc_lip
