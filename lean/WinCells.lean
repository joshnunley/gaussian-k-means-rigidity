import Disintegration
import TieContinuity

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def win (A : ι → E) (i : ι) (t : ℝ) : Set E :=
  {x | ∀ k, i ≠ k → 0 ≤ margin (A i) (A k) x + t}

def rivalTest (A : ι → E) (i j : ι) (t : ℝ) : Set E :=
  {x | 0 ≤ margin (A i) (A j) x + t ∧
    ∀ k : Rival i j, 0 ≤ margin (A i) (A k.val) x}

theorem margin_cont (a b : E) : Continuous (margin a b) := by unfold margin; fun_prop

theorem win_closed (A : ι → E) (i : ι) (t : ℝ) : IsClosed (win A i t) := by
  unfold win
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((margin_cont ..).add continuous_const)

theorem test_closed (A : ι → E) (i j : ι) (t : ℝ) : IsClosed (rivalTest A i j t) := by
  unfold rivalTest
  rw [ofPred_and,ofPred_forall]
  exact (isClosed_le continuous_const ((margin_cont ..).add continuous_const)).inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (margin_cont ..))

variable {A : ι → E} {i j : ι}

theorem test_zero (A : ι → E) (h : i ≠ j) :
    rivalTest A i j 0 = win A i 0 := by
  ext x
  constructor
  · intro hx k hk
    by_cases he : j = k
    · subst k
      exact hx.1
    simpa only [add_zero] using hx.2 ⟨k,hk,he⟩
  intro hx
  exact ⟨hx j h,fun k => by simpa only [add_zero] using hx _ k.property.1⟩

theorem win_pos_open [Finite ι] (hinj : Function.Injective A) (i : ι) :
    (interior (win A i 0)).Nonempty := by
  let S : Set E := {x | ∀ k, i ≠ k → 0 < margin (A i) (A k) x}
  have hs : IsOpen S := by
    unfold S
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (margin_cont ..)
  have sub : S ⊆ win A i 0 := by
    intro x hx k hk
    rw [add_zero]
    exact (hx k hk).le
  refine ⟨A i,interior_maximal sub hs ?_⟩
  intro k hk
  rw [self_margin]
  exact half_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hk))))

theorem test_projected (h : A i ≠ A j) (v s : ℝ) (x : E) :
    projectTie (A i) (A j) 0 s x ∈ rivalTest A i j v ↔ -v ≤ s ∧ x ∈ cylinder A i j 0 s := by
  unfold rivalTest cylinder
  simp only [mem_ofPred_eq,projected_margin h,sub_zero,rowSlack,add_zero]
  exact and_congr_left' (by constructor <;> intro h₀ <;> linarith only [h₀])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem win_pos [Finite ι] (hinj : Function.Injective A) (i : ι) :
    0 < probG (win A i 0) :=
  probG_pos_iff.mpr (Measure.measure_pos_of_nonempty_interior _ (win_pos_open hinj i))

def tie (A : ι → E) (i j : ι) (v w : ℝ) :=
  planeDensity (A i) (A j) (w-v) * content A i j v w

theorem tie_pos {v w : ℝ} (hab : A i ≠ A j) :
    0 < tie A i j v w ↔ 0 < content A i j v w :=
  mul_pos_iff_of_pos_left (plane_pos hab _)

theorem tie_nonneg (hab : A i ≠ A j) (v w : ℝ) : 0 ≤ tie A i j v w :=
  mul_nonneg (plane_pos hab _).le (content_bounds ..).1

theorem tie_le (hab : A i ≠ A j) (v w : ℝ) :
    tie A i j v w ≤ planeDensity (A i) (A j) (w-v) :=
  mul_le_of_le_one_right (plane_pos hab _).le (content_bounds ..).2

theorem test_probability (hab : A i ≠ A j) (v : ℝ) :
    probG (rivalTest A i j v) = ∫ s in Ioi (-v), tie A i j 0 s := by
  have h := (test_closed A i j v).measurableSet
  rw [← probG_indicator h,disintegrate hab 0 (event_int h),← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  by_cases hs : -v ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs),tie,show content A i j 0 s = probG (cylinder A i j 0 s) from rfl,
      ← probG_indicator (cylinder_closed A i j 0 s).measurableSet]
    congr 2
    funext x
    rw [Function.comp_apply]
    by_cases hx : x ∈ cylinder A i j 0 s
    · rw [indicator_of_mem ((test_projected hab v s x).mpr ⟨hs,hx⟩),indicator_of_mem hx]
    rw [indicator_of_notMem (fun h₀ => hx ((test_projected hab v s x).mp h₀).2),indicator_of_notMem hx]
  rw [indicator_of_notMem (show s ∉ Ici (-v) from hs)]
  have he : (rivalTest A i j v).indicator (fun _ => (1:ℝ)) ∘ projectTie (A i) (A j) 0 s =
      fun _ => 0 := by
    funext x
    rw [Function.comp_apply,indicator_of_notMem]
    exact fun hx => hs ((test_projected hab _ _ _).mp hx).1
  rw [he]
  simp [expectG]

theorem win_mass (hinj : Function.Injective A) (hij : i ≠ j) :
    (∫ s in Ioi (0:ℝ), tie A i j 0 s) = probG (win A i 0) := by
  simpa only [neg_zero,test_zero A hij] using (test_probability (hinj.ne hij) 0).symm

end Lloyd.Geometry
#print axioms Lloyd.Geometry.win_mass
