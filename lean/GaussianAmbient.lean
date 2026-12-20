import GaussianTensor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure
open WithLp Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def kernel {E : Type*} [NormedAddCommGroup E] (x : E) := Real.exp (-(1/2)*‖x‖^2)

def basisMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : Coord (Module.finrank ℝ E)) : E :=
  (stdOrthonormalBasis ℝ E).repr.symm (toLp 2 x)

theorem basis_half (x y : Coord (Module.finrank ℝ E)) :
    basisMap E (half x y) = half (basisMap E x) (basisMap E y) := by
  simp only [basisMap,half,toLp_smul,toLp_add,map_smul,map_add]

theorem basis_kernel (x : Coord (Module.finrank ℝ E)) :
    kernel (basisMap E x) = weight x := by
  unfold kernel basisMap weight bell
  rw [LinearIsometryEquiv.norm_map,EuclideanSpace.norm_sq_eq,Finset.mul_sum,Real.exp_sum]
  simp only [Real.norm_eq_abs,sq_abs]

theorem basis_small {f : E → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (hb : ∀ x, f x ≤ kernel x) : Small (f ∘ basisMap E) := by
  refine ⟨hc.comp ((stdOrthonormalBasis ℝ E).repr.symm.continuous.comp
    (PiLp.continuous_toLp 2 (fun _ => ℝ))),fun _ => hp _,fun x => ?_⟩
  rw [← basis_kernel (E:=E)]
  exact hb _

variable [MeasurableSpace E] [BorelSpace E]

def chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Coord (Module.finrank ℝ E) ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 _).trans (stdOrthonormalBasis ℝ E).repr.symm.toMeasurableEquiv

theorem basis_volume : MeasurePreserving (chart E) :=
  (stdOrthonormalBasis ℝ E).repr.symm.measurePreserving.comp
    (PiLp.volume_preserving_toLp _)

theorem kernel_int : Integrable (kernel : E → ℝ) := by
  rw [← (basis_volume (E:=E)).integrable_comp
    (show Continuous (kernel : E → ℝ) by unfold kernel; fun_prop).aestronglyMeasurable]
  have h : kernel ∘ chart E = weight := funext (basis_kernel (E:=E))
  rw [h]
  exact weight_int

theorem basis_integral (f : E → ℝ) :
    (∫ x, f x) = ∫ x, (f ∘ basisMap E) x :=
  (basis_volume.integral_comp' f).symm

/-- Midpoint comparison for strictly positive, continuous functions
dominated by the Gaussian kernel, in arbitrary finite dimension. -/
theorem comparison {f g h : E → ℝ}
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (bf : ∀ x, f x ≤ kernel x) (bg : ∀ x, g x ≤ kernel x) (bh : ∀ x, h x ≤ kernel x)
    (he : ∀ x y, f x * g y ≤ h (half x y)^2) :
    (∫ x, f x) * (∫ y, g y) ≤ (∫ z, h z)^2 := by
  rw [basis_integral f,basis_integral g,basis_integral h]
  refine product_comparison (basis_small cf pf bf) (basis_small cg pg bg)
    (basis_small ch ph bh) (fun x y => ?_)
  simp only [Function.comp_apply,basis_half]
  exact he _ _

end Lloyd.Gauss
#print axioms Lloyd.Gauss.comparison
#print axioms Lloyd.Gauss.kernel_int
