import WinCells

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset
open scoped Classical
variable [Fintype ι] [DecidableEq ι]

def mark {X : Type*} (S : Set X) := S.indicator (fun _ => (1:ℝ))

theorem mark_le {X : Type*} (S : Set X) (x : X) : mark S x ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [mark,hx]

theorem mark_nonneg {X : Type*} (S : Set X) (x : X) : 0 ≤ mark S x := by
  by_cases hx : x ∈ S <;> simp [mark,hx]

/-- A point lost by the original cell fails at least one single-rival
test. A point outside the original cell passes at most one test. -/
theorem strip_point (A : ι → E) (i : ι) (v : ℝ) (x : E) :
    ∑ j ∈ Finset.univ.erase i, (mark (rivalTest A i j v) x - mark (win A i 0) x) ≤
      mark (win A i v) x - mark (win A i 0) x := by
  by_cases h : x ∈ win A i 0
  · have hn (j : ι) : mark (rivalTest A i j v) x - mark (win A i 0) x ≤ 0 := by
      rw [show mark (win A i 0) x = 1 from indicator_of_mem h _,sub_nonpos]
      exact mark_le _ _
    by_cases ht : x ∈ win A i v
    · refine le_trans (sum_nonpos (fun j _ => hn j)) ?_
      simp [mark,h,ht]
    have hex : ∃ j, i ≠ j ∧ ¬0 ≤ margin (A i) (A j) x + v := by
      simpa only [win,mem_ofPred_eq,not_forall,exists_prop] using ht
    obtain ⟨j,hj,hv⟩ := hex
    have he : x ∉ rivalTest A i j v := fun hx => hv hx.1
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm,Finset.mem_univ j⟩)]
    exact le_trans (add_le_of_nonpos_right (sum_nonpos fun k _ => hn k))
      (by simp [mark,he,ht])
  have hex : ∃ j, i ≠ j ∧ ¬0 ≤ margin (A i) (A j) x + 0 := by
    simpa only [win,mem_ofPred_eq,not_forall,exists_prop] using h
  obtain ⟨j,hj,hx⟩ := hex
  have hx' : margin (A i) (A j) x < 0 := by simpa using hx
  have hmem : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hj.symm,Finset.mem_univ j⟩
  rw [sum_eq_single_of_mem j hmem]
  · refine sub_le_sub ?_ le_rfl
    by_cases ht : x ∈ rivalTest A i j v
    · have hw : x ∈ win A i v := by
        intro k hk
        by_cases hjk : j=k
        · subst k
          exact ht.1
        exact add_nonneg (ht.2 ⟨k,hk,hjk⟩) (by linarith only [hx',ht.1])
      simp [mark,ht,hw]
    rw [show mark (rivalTest A i j v) x = 0 from indicator_of_notMem ht _]
    exact mark_nonneg _ _
  intro k hk hkj
  have he : x ∉ rivalTest A i k v := fun ht => (not_le.mpr hx') (ht.2 ⟨j,hj,hkj⟩)
  simp [mark,h,he]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def cellMass (A : ι → E) (i : ι) := probG (win A i 0)
def shiftedMass (A : ι → E) (i : ι) (v : ℝ) := probG (win A i v)
def strip (A : ι → E) (i : ι) (v : ℝ) :=
  cellMass A i + ∑ j ∈ Finset.univ.erase i, (probG (rivalTest A i j v) - cellMass A i)

theorem mark_eq (S : Set E) (hs : MeasurableSet S) :
    (∫ x, kernel x * mark S x) = amount S := by
  have h := probG_indicator hs
  exact (div_left_inj' (normalizer_pos E).ne').mp h

theorem strip_lower (A : ι → E) (i : ι) (v : ℝ) : strip A i v ≤ shiftedMass A i v := by
  let term (j : ι) (x : E) := kernel x * mark (rivalTest A i j v) x -
    kernel x * mark (win A i 0) x
  have hi (j : ι) : Integrable (term j) := (event_int (test_closed A i j v).measurableSet).sub
    (event_int (win_closed A i 0).measurableSet)
  let S := Finset.univ.erase i
  have h₁ : Integrable (fun x => ∑ j ∈ S, term j x) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have h₂ : Integrable (fun x => kernel x * mark (win A i v) x - kernel x * mark (win A i 0) x) :=
    (event_int (win_closed A i v).measurableSet).sub (event_int (win_closed A i 0).measurableSet)
  have hp : (∫ x, ∑ j ∈ S, term j x) ≤ ∫ x, kernel x * mark (win A i v) x -
      kernel x * mark (win A i 0) x := by
    refine integral_mono h₁ h₂ (fun x => ?_)
    have hh := mul_le_mul_of_nonneg_left (strip_point A i v x)
      (show 0 ≤ kernel x from (Real.exp_pos _).le)
    rw [mul_sum] at hh
    simp only [mul_sub] at hh
    exact hh
  have hmove (s : Set E) (hs : MeasurableSet s) :
      (∫ x, kernel x*mark s x-kernel x*mark (win A i 0) x) = amount s - amount (win A i 0) := by
    rw [integral_sub (f := fun x => kernel x * mark s x) (g := fun x => kernel x * mark (win A i 0) x)
      (event_int hs) (event_int (win_closed A i 0).measurableSet),
      mark_eq s hs,mark_eq _ (win_closed A i 0).measurableSet]
  rw [integral_finsetSum _ (fun j _ => hi j),hmove _ (win_closed A i v).measurableSet] at hp
  simp only [term,hmove _ (test_closed A i _ v).measurableSet] at hp
  unfold strip cellMass shiftedMass probG
  rw [← le_sub_iff_add_le',← sub_div]
  simp_rw [← sub_div]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right hp (normalizer_pos _).le

end Lloyd.Geometry
#print axioms Lloyd.Geometry.strip_lower
