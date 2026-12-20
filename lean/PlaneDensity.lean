import TieContent
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E]

def offset (a b : E) := (‖a‖^2 - ‖b‖^2)/2
def normalMass := ∫ t : ℝ, bell t
theorem normalMass_pos : 0 < normalMass :=
  integral_pos_of_integrable_nonneg_nonzero (f:=bell) (by unfold bell; fun_prop) bell_int
    (fun x => (bell_pos x).le) (bell_pos 0).ne'

def planeDensity (a b : E) (s : ℝ) :=
  bell ((s + offset a b)/‖a-b‖) / (‖a-b‖*normalMass)

theorem plane_pos {a b : E} (hab : a ≠ b) (s : ℝ) :
    0 < planeDensity a b s :=
  div_pos (bell_pos _) (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) normalMass_pos)

theorem plane_cont (a b : E) : Continuous (planeDensity a b) := by
  unfold planeDensity bell
  fun_prop

theorem plane_swap (a b : E) (s : ℝ) : planeDensity b a (-s) = planeDensity a b s := by
  rw [planeDensity,planeDensity,norm_sub_rev b a,show offset b a = -offset a b by unfold offset;ring,
    ← neg_add,neg_div,bell,bell,neg_sq]

theorem plane_int {a b : E} (hab : a ≠ b) (v : ℝ) :
    Integrable (fun s => planeDensity a b (s-v)) := by
  have hb : Integrable (fun s => bell (s/‖a-b‖)) :=
    bell_int.comp_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  have ht := hb.comp_add_right (-v + offset a b)
  simpa only [planeDensity,sub_eq_add_neg,add_assoc] using ht.div_const (‖a-b‖*normalMass)

variable [InnerProductSpace ℝ E]

theorem plane_shift {a b : E} (hab : a ≠ b) (x : E) (v t : ℝ) :
    let n := ‖a-b‖⁻¹ • (a-b)
    x + (t-⟪n,x⟫) • n = projectTie a b v (‖a-b‖*t-offset a b+v) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
  dsimp only [projectTie,margin,offset]
  rw [real_inner_smul_left,smul_smul]
  congr 2
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def expectG (f : E → ℝ) := (∫ x, kernel x * f x) / normalizer E
def probG (S : Set E) := amount S / normalizer E

theorem probG_indicator {S : Set E} (hs : MeasurableSet S) :
    expectG (S.indicator (fun _ => 1)) = probG S := by
  have he : (fun x => kernel x * S.indicator (fun _ => (1:ℝ)) x) = S.indicator kernel := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [expectG,he,integral_indicator hs,probG,amount]

theorem probG_nonneg (S : Set E) : 0 ≤ probG S :=
  div_nonneg (amount_nonneg S) (normalizer_pos E).le

theorem probG_pos_iff {S : Set E} : 0 < probG S ↔ 0 < volume S := by
  rw [probG,lt_div_iff₀ (normalizer_pos _),zero_mul,amount_iff]

theorem event_int {S : Set E} (hs : MeasurableSet S) :
    Integrable (fun x => kernel x * S.indicator (fun _ => (1:ℝ)) x) := by
  refine kernel_int.indicator hs |>.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.plane_int
