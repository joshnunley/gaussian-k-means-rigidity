import GaussianApproximation
import Patch
import Tangent

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Project an ambient standard normal to the tie plane with scores
shifted by v and w. Retaining the unused Gaussian coordinate makes
every cylinder a subset of the same space, even as the normal varies. -/
def projectTie (a b : E) (v w : ℝ) (y : E) :=
  y + ((w-v-margin a b y) / ‖a-b‖^2) • (a-b)

def rowSlack (a b c : E) (v w : ℝ) (y : E) :=
  margin a c (projectTie a b v w y) + v

def cylinder (A : ι → E) (i j : ι) (v w : ℝ) : Set E :=
  {y | ∀ k : Rival i j, 0 ≤ rowSlack (A i) (A j) (A k.val) v w y}

def transverseNormal (a b c : E) :=
  (a-c) - (⟪a-c,a-b⟫ / ‖a-b‖^2) • (a-b)

theorem row_linear (a b c : E) (v w : ℝ) (y : E) :
    rowSlack a b c v w y = ⟪transverseNormal a b c,y⟫ + rowSlack a b c v w 0 := by
  simp only [transverseNormal,rowSlack,projectTie,margin,inner_zero_right,inner_add_right,real_inner_smul_right,
    inner_sub_left,real_inner_smul_left]
  ring

theorem row_interpolate (a b c : E) {r t : ℝ} (hr : r+t = 1)
    (v w v' w' : ℝ) (x y : E) :
    rowSlack a b c (r*v+t*v') (r*w+t*w') (r • x + t • y) =
      r*rowSlack a b c v w x + t*rowSlack a b c v' w' y := by
  have ha : rowSlack a b c (r*v+t*v') (r*w+t*w') (r • x + t • y) =
      r*rowSlack a b c v w x + t*rowSlack a b c v' w' y +
        (1-(r+t))*rowSlack a b c 0 0 0 := by
    simp only [rowSlack,projectTie,margin,inner_zero_right,inner_add_right,
      real_inner_smul_right]
    ring
  simpa only [hr,sub_self,zero_mul,add_zero] using ha

theorem projected_margin {a b : E} (hab : a ≠ b) (v w : ℝ) (y : E) :
    margin a b (projectTie a b v w y) = w-v := by
  have hn : ‖a-b‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  rw [projectTie,margin_line,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ hn]
  ring

theorem projected_eq {a b y : E} {s : ℝ} (h : margin a b y = s) :
    projectTie a b 0 s y = y := by simp [projectTie,h]

theorem row_cont (a b c : E) (v w : ℝ) :
    Continuous (rowSlack a b c v w) := by
  rw [show rowSlack a b c v w = fun y =>
    ⟪transverseNormal a b c,y⟫ + rowSlack a b c v w 0 from funext (row_linear _ _ _ _ _)]
  fun_prop

variable {A : ι → E} {i j : ι}

theorem cylinder_closed (A : ι → E) (i j : ι) (v w : ℝ) :
    IsClosed (cylinder A i j v w) := by
  unfold cylinder
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (row_cont _ _ _ _ _)

theorem cylinder_convex (A : ι → E) (i j : ι) (v w : ℝ) :
    Convex ℝ (cylinder A i j v w) := by
  intro x hx y hy r t hr ht hs k
  have h := row_interpolate (A i) (A j) (A k.val) hs v w v w x y
  rw [← add_mul,← add_mul,hs,one_mul,one_mul] at h
  rw [h]
  exact add_nonneg (mul_nonneg hr (hx k)) (mul_nonneg ht (hy k))

theorem cylinder_midpoint (A : ι → E) (i j : ι) (v w v' w' : ℝ) :
    Between (cylinder A i j v w) (cylinder A i j v' w')
      (cylinder A i j ((v+v')/2) ((w+w')/2)) := by
  intro x hx y hy k
  have h := row_interpolate (A i) (A j) (A k.val)
    (show (1/2:ℝ)+1/2=1 by norm_num) v w v' w' x y
  rw [half,smul_add,show (v+v')/2 = 1/2*v+1/2*v' by ring,
    show (w+w')/2 = 1/2*w+1/2*w' by ring,h]
  exact add_nonneg (mul_nonneg (by norm_num) (hx k)) (mul_nonneg (by norm_num) (hy k))

theorem opposite_endpoint {a b x : E} (c : E) {s : ℝ} (hx : margin a b x = s) :
    rowSlack a b c s 0 x = nextSlack a b c x s := by
  rw [rowSlack,projectTie,hx,show (0-s-s)/‖a-b‖^2= -(2*s/‖a-b‖^2) by ring,
    neg_smul,← sub_eq_add_neg,nextSlack]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.cylinder_convex
#print axioms Lloyd.Geometry.cylinder_midpoint
