import GramTransfer
import RegularModel
import LocalCentroids
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem model_value {t : ℝ} (ht : 0 < t) :
    gain (model t (ι:=ι)) = t*normalMax ι - t^2*radialFactor ι/2 := by
  have h₁ : Integrable (fun x : EuclideanSpace ℝ ι => t*(kernel x*largest x)) :=
    largest_int.const_mul _
  have h₂ : Integrable (fun x => t*(kernel x*⟪common ι,x⟫)) := (kernel_inner_int _).const_mul _
  have h₃ : Integrable (fun x : EuclideanSpace ℝ ι => t*(kernel x*largest x) -
      t*(kernel x*⟪common ι,x⟫)) := h₁.sub h₂
  have he (x : EuclideanSpace ℝ ι) : kernel x * topScore (model t) 0 x =
      t*(kernel x*largest x) - t*(kernel x*⟪common ι,x⟫) - kernel x*(t^2*radialFactor ι/2) := by
    rw [model_top ht]
    ring
  simp only [gain,revenue,expectG,normalMax,he]
  rw [integral_sub h₃ (kernel_int.mul_const _),integral_sub h₁ h₂,integral_mul_const,
    integral_const_mul,integral_const_mul,kernel_inner_zero,kernel_total]
  have := normalizer_pos (EuclideanSpace ℝ ι)
  field_simp
  ring

omit [DecidableEq ι] [Nonempty ι] in
theorem radial_pos [Nontrivial ι] : 0 < radialFactor ι := by
  have hk : (1:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α:=ι)
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (Fintype.card ι:ℝ))).mpr hk)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {A : ι → E} {t : ℝ}

theorem gram_value (ht : 0 < t) (hg : simplexGram A t) :
    gain A = t*normalMax ι - t^2*radialFactor ι/2 := by
  have he : gain A = gain (model t (ι:=ι)) :=
    revenue_transfer (fun i j => (hg i j).trans ((model_gram t i j).symm)) 0
  exact he.trans (model_value ht)

omit [DecidableEq ι] [Nonempty ι] [Fintype ι] in
theorem pay_center (hc : Centroidal A) (i : ι) : pay A i (A i) = cellMass A i * (‖A i‖^2/2) := by
  rw [pay,cellLinear,hc i (A i),real_inner_self_eq_norm_sq,cellMass,probG]
  ring

theorem gram_stationary (ha : Function.Injective A) (hc : Centroidal A) (hg : simplexGram A t) :
    gain A = t^2*radialFactor ι/2 := by
  rw [← pay_tight ha]
  have he (i : ι) : pay A i (A i) = cellMass A i * (t^2*radialFactor ι/2) := by
    rw [pay_center hc,← real_inner_self_eq_norm_sq,hg i i,if_pos rfl,radialFactor]
  simp_rw [he]
  rw [← Finset.sum_mul,total_mass ha,one_mul]

def bestScale (ι : Type*) [Fintype ι] [Nonempty ι] := normalMax ι / radialFactor ι
def explained (ι : Type*) [Fintype ι] [Nonempty ι] := normalMax ι ^ 2 / radialFactor ι

theorem gram_scale [Nontrivial ι] (ha : Function.Injective A) (hc : Centroidal A)
    (ht : 0 < t) (hg : simplexGram A t) :
    t = bestScale ι ∧ 2*gain A = explained ι := by
  have h := (gram_value ht hg).symm.trans (gram_stationary ha hc hg)
  have hb : normalMax ι = t*radialFactor ι := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [h]
  have hr := radial_pos (ι:=ι)
  rw [bestScale,explained,hb,gram_stationary ha hc hg]
  constructor
  · rw [mul_div_cancel_right₀ _ hr.ne']
  field_simp

end Lloyd.Geometry
#print axioms Lloyd.Geometry.gram_scale
