import SmoothAxis
import StripDerivative
import SectionsEqual
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : ι → E} {i j : ι}

theorem margin_affine (a b x y : E) (t : ℝ) :
    margin a b ((1-t) • x + t • y) =
      (1-t)*margin a b x + t*margin a b y := by
  simp only [margin,inner_add_right,real_inner_smul_right]
  ring

theorem section_initial (fac : Facet A i j) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hs : StrictSection A i j b) :
    StrictSection A i j a := by
  obtain ⟨x,hx,px⟩ := fac
  obtain ⟨y,hy,py⟩ := hs
  have h := ha.trans hab
  have hp := sub_pos.mpr ((div_lt_one h).mpr hab)
  refine ⟨(1-a/b) • x + (a/b) • y,?_,?_⟩
  · rw [margin_affine,hx,hy,mul_zero,zero_add,div_mul_cancel₀ _ h.ne']
  intro k
  rw [margin_affine]
  exact add_pos (mul_pos hp (px k)) (mul_pos (div_pos ha h) (py k))

theorem cylinder_flip (h : A i ≠ A j) (v w : ℝ) :
    cylinder A j i w v = cylinder A i j v w := by
  ext x
  constructor
  · intro hx k
    rw [← flip_row h]
    exact hx (exchangeRival i j k)
  intro hx k
  rw [flip_row h]
  exact hx (exchangeRival j i k)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem true_flip (h : A i ≠ A j) (v w : ℝ) :
    content A j i w v = content A i j v w := by rw [content,content,cylinder_flip h]

theorem tie_flip (h : A i ≠ A j) (v w : ℝ) : tie A j i w v = tie A i j v w := by
  rw [tie,tie,true_flip h,← neg_sub w v,plane_swap]

theorem strict_of_regular (h : A i ≠ A j) {s : ℝ} (hr : RegularRows A i j 0 s)
    (hp : 0 < content A i j 0 s) : StrictSection A i j s := by
  have hne : 0 < volume (cylinder A i j 0 s) := amount_iff.mp (content_pos_iff.mp hp)
  have hex : ∃ y ∈ cylinder A i j 0 s, ∀ k : Rival i j,
      rowSlack (A i) (A j) (A k.val) 0 s y ≠ 0 := by
    by_contra! hn
    exact hne.ne' (measure_mono_null
      (fun y hy => fun hall => by obtain ⟨k,hk⟩ := hn y hy; exact hall k hk) (ae_iff.mp hr))
  obtain ⟨y,hy,hreg⟩ := hex
  refine ⟨projectTie (A i) (A j) 0 s y,(projected_margin h 0 s y).trans (sub_zero _),fun k => ?_⟩
  simpa only [rowSlack,add_zero] using lt_of_le_of_ne (hy k) (hreg k).symm

variable [Finite ι]

theorem tie_cont (h : A i ≠ A j) (hij : i ≠ j) (fac : ∀ r s, r ≠ s → Facet A r s) :
    Continuous (tie A i j 0) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hc : Tendsto (fun s => content A i j 0 s) (𝓝 w) (𝓝 (content A i j 0 w)) :=
    content_limit h (regular_all hij fac 0 w)
      (A':=fun _ => A) (fun _ => tendsto_const_nhds) tendsto_const_nhds tendsto_id
  exact ((plane_cont (A i) (A j)).continuousAt.tendsto.comp
    (tendsto_id.sub_const (0:ℝ))).mul hc

def trueProfile (h : A i ≠ A j) (hij : i ≠ j)
    (fac : ∀ r s, r ≠ s → Facet A r s) : Profile where
  f := tie A i j 0
  pos0 := (tie_pos h).mpr (strict_content (fac i j hij))
  nonneg s _ := tie_nonneg h 0 s
  initial _ _ ha hab hp := (tie_pos h).mpr (strict_content
    (section_initial (fac i j hij) ha hab
      (strict_of_regular h (regular_all hij fac ..) ((tie_pos h).mp hp))))
  cont := tie_cont h hij fac
  integ _ ha := profile_int (tie_integrable h) (tie_cont h hij fac) ha

end Lloyd.Geometry
#print axioms Lloyd.Geometry.trueProfile
