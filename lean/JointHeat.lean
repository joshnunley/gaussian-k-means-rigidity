import JointCompactUpper
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}

namespace Heat

abbrev Field (κ : Type) := ℝ → (κ → ℝ) → ℝ

def curve (x u v : κ → ℝ) (t : ℝ) := x + sin t • u + cos t • v
def vel (u v : κ → ℝ) (t : ℝ) := cos t • u - sin t • v
def speed (t : ℝ) := sin t * cos t

omit [Fintype κ] in
theorem curve_deriv (x u v : κ → ℝ) (t : ℝ) (i : κ) :
    HasDerivAt (fun s => curve x u v s i) (vel u v t i) t := by
  convert! (((hasDerivAt_sin t).mul_const (u i)).const_add (x i)).add
    ((hasDerivAt_cos t).mul_const (v i)) using 1
  simp [vel,sub_eq_add_neg]

structure Flow (κ : Type) [Fintype κ] (a : ℝ) where
  f : Field κ
  T : Field κ
  g : κ → Field κ
  H : κ → κ → Field κ
  pos : ∀ t x, 0 < f t x
  nonneg : ∀ i t x, 0 ≤ g i t x
  total : ∀ t x, ∑ i, g i t x = a*f t x
  cf : Continuous (Function.uncurry f)
  cT : Continuous (Function.uncurry T)
  cg : ∀ i, Continuous (Function.uncurry (g i))
  cH : ∀ i j, Continuous (Function.uncurry (H i j))
  time : ∀ x u v t, HasDerivAt (fun s => f s (curve x u v s))
    (T t (curve x u v t) + ∑ i, g i t (curve x u v t)*vel u v t i) t
  shift : ∀ t (x y : κ → ℝ) (r : ℝ), HasDerivAt (fun s : ℝ => f t (x + s • y))
    (∑ i, g i t (x+r • y)*y i) r
  grad : ∀ i t (x y : κ → ℝ) (r : ℝ), HasDerivAt (fun s : ℝ => g i t (x + s • y))
    (∑ j, H i j t (x+r • y)*y j) r
  growth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t x, f t x ≤ A*exp (B*‖x‖)
  tbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |T t x| ≤ C*f t x
  hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i j t x, |H i j t x| ≤ C*f t x

def Flow.Test (F : Flow κ a) (D : κ → κ → ℝ) (c : ℝ) : Prop :=
  ∀ t x, 0 ≤ speed t → F.T t x + speed t * (∑ i, ∑ j, D i j * F.H i j t x) ≤
    speed t * (a*c*F.f t x)

theorem Flow.gb (F : Flow κ a) (i : κ) (t : ℝ) (x : κ → ℝ) :
    |F.g i t x| ≤ a*F.f t x := by
  rw [abs_of_nonneg (F.nonneg _ _ _),←F.total]
  exact single_le_sum (fun j _ => F.nonneg j t x) (mem_univ i)

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.gb
