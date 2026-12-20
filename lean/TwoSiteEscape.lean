import SpareTests
import GaussianDistortion
import OptimalScale
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [DecidableEq ι]
variable {A : ι → E} {i j : ι}


def pairMove (i j : ι) (x y : ℝ) (k : ι) :=
  (if i=k then x else 0) + if j=k then y else 0

omit [Fintype ι] in
theorem pair_support (i j : ι) (x y : ℝ) (k : ι) (hi : i ≠ k) (hj : j ≠ k) :
    pairMove i j x y k = 0 := by simp [pairMove,hi,hj]

theorem negative_pair (ha : Function.Injective A) (h : ¬ TwoSite (faceMatrix A)) :
    ∃ i j : ι, ∃ x y : ℝ, let v := pairMove i j x y; -2*meanBid A (penalty v) < energy A v := by
  unfold TwoSite at h
  push Not at h
  obtain ⟨i,j,x,y,hh⟩ := h
  refine ⟨i,j,x,y,?_⟩
  let v := pairMove i j x y
  have he (z : ι → ℝ) : ∑ k, z k * v k = z i*x + z j*y := by
    simp [v,pairMove,mul_add,Finset.sum_add_distrib]
  have ht := face_form A v
  rw [he,he,he,face_symm ha i j] at ht
  change -2*meanBid A (penalty v) < energy A v
  linarith only [ht,hh]

variable {u : E}

theorem gain_improvement [Nonempty ι] (ha : Function.Injective A) (hs : Spare A u) {h : ι → ℝ}
    (hh : -2*meanBid A (penalty h) < energy A h) :
    ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),
      gain A + c*t^2 < gain (pushSites A u h (n*t)) := by
  have hx : ¬ ∀ n : ℕ, gridCount n * energy A h ≤ -(n:ℝ)^2*meanBid A (penalty h) :=
    fun H => not_lt.mpr (pass_grid H) hh
  obtain ⟨n,hn⟩ := not_forall.mp hx
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_of_not_ge hn)
  refine ⟨n,b+(n:ℝ)^2*meanBid A (penalty h),by linarith only [hb],?_⟩
  filter_upwards [factor_strict ha hs h n hb',self_mem_nhdsWithin] with t ht hne
  change t ≠ 0 at hne
  rw [change_integral hs] at ht
  have he : normalMass * (b+(n:ℝ)^2*meanBid A (penalty h)) <
      (gain (pushSites A u h (n*t))-gain A)*normalMass/t^2 := by linarith only [ht]
  rw [lt_div_iff₀ (sq_pos_of_ne_zero hne)] at he
  apply (mul_lt_mul_iff_right₀ normalMass_pos).mp
  linarith only [he]

variable [Nontrivial ι]

/-- At every nonoptimal centroidal tuple with a spare direction, moving
at most two labels along that direction cuts distortion quadratically.
The same pair and vector of velocities work on both sides of zero. -/
theorem two_site_escape (ha : Function.Injective A) (hc : Centroidal A) (hs : Spare A u)
    (hb : ¬ simplexGram A (bestScale ι)) :
    ∃ i j : ι, ∃ v : ι → ℝ, ∃ c : ℝ, 0 < c ∧ (∀ k, i ≠ k → j ≠ k → v k = 0) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), distortion (pushSites A u v t) + c*t^2 < distortion A := by
  have ht : ¬ TwoSite (faceMatrix A) := by
    intro h
    obtain ⟨_,_,_,t,hp,hg⟩ := gaussian_rigidity ha hc h
    exact hb ((gram_scale ha hc hp hg).1 ▸ hg)
  obtain ⟨i,j,x,y,h⟩ := negative_pair ha ht
  let v := pairMove i j x y
  obtain ⟨n,c,hc',h₀⟩ := gain_improvement ha hs (h:=v) h
  refine ⟨i,j,(fun k => n * v k),2*c,by positivity,?_,?_⟩
  · intro k hi hj
    simp only [show v k = 0 from pair_support i j x y k hi hj,mul_zero]
  filter_upwards [h₀] with t ht
  have he : pushSites A u (fun k => n * v k) t = pushSites A u v (n*t) := by
    funext k
    simp only [pushSites,mul_assoc,mul_left_comm]
  rw [he,distortion_identity,distortion_identity]
  linarith only [ht]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.two_site_escape
