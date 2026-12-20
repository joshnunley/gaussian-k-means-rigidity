import ShiftedZones

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [Nonempty ι] {A : ι → E} {i j : ι}

def topScore (A : ι → E) (z : ι → ℝ) (x : E) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => score (A i) x+z i)

def award (A : ι → E) (z : ι → ℝ) (i : ι) :=
  zone A i (fun k => z i-z k)

theorem top_le {z : ι → ℝ} {x : E} {b : ℝ}
    (h : ∀ i, score (A i) x+z i ≤ b) : topScore A z x ≤ b :=
  Finset.sup'_le _ _ fun i _ => h i

theorem le_top (A : ι → E) (z : ι → ℝ) (x : E) (i : ι) :
    score (A i) x+z i ≤ topScore A z x :=
  Finset.le_sup' (f:=fun i => score (A i) x+z i) (Finset.mem_univ i)

theorem le_top_zero (A : ι → E) (x : E) (i : ι) : score (A i) x ≤ topScore A 0 x := by
  simpa only [Pi.zero_apply,add_zero] using le_top A 0 x i

theorem top_attained (A : ι → E) (z : ι → ℝ) (x : E) :
    ∃ i, topScore A z x = score (A i) x + z i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => score (A i) x+z i) Finset.univ_nonempty
  exact ⟨i,le_antisymm (top_le fun j => hi j (Finset.mem_univ _)) (le_top ..)⟩

theorem award_iff (A : ι → E) (z : ι → ℝ) (i : ι) (x : E) :
    x ∈ award A z i ↔ topScore A z x = score (A i) x + z i := by
  constructor
  · intro hx
    refine le_antisymm (top_le fun k => ?_) (le_top ..)
    by_cases h : i = k
    · rw [h]
    have hh := hx k h
    rw [margin_score] at hh
    linarith only [hh]
  intro hx k _
  rw [margin_score]
  linarith only [le_top A z x k,hx]

theorem top_win {x : E} (hx : x ∈ win A i 0) : topScore A 0 x = score (A i) x := by
  have h : x ∈ award A 0 i := by
    simpa only [award,Pi.zero_apply,sub_zero,zone,win] using hx
  simpa only [Pi.zero_apply,add_zero] using (award_iff A 0 i x).mp h

theorem top_cont {X : Type*} [TopologicalSpace X] {B : X → ι → E} {z : X → ι → ℝ} {f : X → E}
    (hB : ∀ i, Continuous (fun t => B t i)) (hz : ∀ i, Continuous (fun t => z t i))
    (hf : Continuous f) : Continuous (fun t => topScore (B t) (z t) (f t)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    (((hB i).inner hf).sub (((hB i).norm.pow 2).div_const 2)).add (hz i)

theorem top_continuous (A : ι → E) (z : ι → ℝ) : Continuous (topScore A z) :=
  top_cont (B:=fun _ => A) (z:=fun _ => z)
    (fun _ => continuous_const) (fun _ => continuous_const) continuous_id

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def revenue (A : ι → E) (z : ι → ℝ) := expectG (topScore A z)
def gain (A : ι → E) := revenue A 0

theorem score_int (a : E) (c : ℝ) :
    Integrable (fun x => kernel x * (score a x+c)) := by
  simp only [score,mul_add,mul_sub]
  exact ((kernel_inner_int _).sub (kernel_int.mul_const _)).add (kernel_int.mul_const _)

theorem top_int (A : ι → E) (z : ι → ℝ) :
    Integrable (fun x => kernel x * topScore A z x) := by
  have hi : Integrable (fun x => ∑ j, ‖kernel x * (score (A j) x+z j)‖) :=
    integrable_finsetSum _ fun j _ => (score_int ..).norm
  refine hi.mono' (kernel_cont.mul (top_continuous ..)).aestronglyMeasurable ?_
  filter_upwards with x
  obtain ⟨i,he⟩ := top_attained A z x
  rw [he]
  exact Finset.single_le_sum (f:=fun j => ‖kernel x * (score (A j) x+z j)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem award_unique (ha : Function.Injective A) (z : ι → ℝ) :
    ∀ᵐ x ∂volume, ∃! i, x ∈ award A z i := by
  have ht : ∀ᵐ x ∂volume, ∀ i j, i ≠ j → margin (A i) (A j) x + (z i-z j) ≠ 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun h =>
      margin_ae (ha.ne h) _
  filter_upwards [ht] with x hx
  obtain ⟨i,hi⟩ := top_attained A z x
  refine ⟨i,(award_iff ..).mpr hi,fun j hj => ?_⟩
  by_contra hne
  apply hx j i hne
  rw [margin_score]
  linarith only [hi,(award_iff A z j x).mp hj]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.top_int
#print axioms Lloyd.Geometry.award_unique
