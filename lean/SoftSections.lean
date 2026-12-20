import GaussianExpectation
import SoftProduct
import CellPartition
import TieContinuity
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def rows (A : ι → E) (i j : ι) (v w : ℝ) (x : E) (k : Rival i j) :=
  rowSlack (A i) (A j) (A k.val) v w x

theorem rows_cont (A : ι → E) (i j : ι)
    {X : Type*} [TopologicalSpace X] {v w : X → ℝ} {x : X → E}
    (hv : Continuous v) (hw : Continuous w) (hx : Continuous x) :
    Continuous (fun t => rows A i j (v t) (w t) (x t)) := by
  apply continuous_pi
  intro k
  unfold rows rowSlack projectTie margin
  fun_prop

theorem flip_tie (a b : E) (v w : ℝ) (x : E) :
    projectTie b a w v x = projectTie a b v w x := by
  have he : margin b a x = -margin a b x := by rw [margin_score,margin_score]; ring
  rw [projectTie,projectTie,he,norm_sub_rev b a,← neg_sub a b,smul_neg,← neg_smul]
  congr 2
  ring

theorem flip_row {a b : E} (hab : a ≠ b) (c : E) (v w : ℝ) (x : E) :
    rowSlack b a c w v x = rowSlack a b c v w x := by
  rw [rowSlack,rowSlack,flip_tie,chain a b c,projected_margin hab]
  ring

def exchangeRival (i j : ι) : Rival i j ≃ Rival j i where
  toFun k := ⟨k.val,k.property.symm⟩
  invFun k := ⟨k.val,k.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι] [DecidableEq ι]

def screen (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) (x : E) :=
  Soft.mask m (rows A i j v w x)

theorem screen_bound (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) (x : E) :
    |screen A i j m v w x| ≤ 1 :=
  (abs_of_pos (Soft.mask_pos ..)).trans_le (Soft.mask_le ..)

theorem screen_cont (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :
    Continuous (screen A i j m v w) :=
  (Soft.mask_cont m).comp (rows_cont A i j continuous_const continuous_const continuous_id)

variable {A : ι → E} {i j : ι}

theorem screen_flip (hab : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    screen A j i m w v = screen A i j m v w := by
  funext x
  exact Fintype.prod_equiv (exchangeRival j i) _ _
    (fun k => congrArg (Soft.σ m) (flip_row hab (A k.val) v w x))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def softT (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :=
  expectG (screen A i j m v w)

theorem softT_pos (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :
    0 < softT A i j m v w :=
  expect_pos (screen_cont ..) (fun _ => Soft.mask_pos ..) (fun _ => Soft.mask_le ..)

theorem softT_le (A : ι → E) (i j : ι) (m : ℕ) (v w : ℝ) :
    softT A i j m v w ≤ 1 :=
  (le_abs_self _).trans (expect_bound (screen_bound A i j _ _ _))

theorem softT_cont (A : ι → E) (i j : ι) (m : ℕ) {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] {v w : X → ℝ}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t => softT A i j m (v t) (w t)) := by
  refine expect_cont (F:=fun t => screen A i j m (v t) (w t)) ?_
    (fun t => screen_bound A i j _ _ _)
  exact (Soft.mask_cont m).comp
    (rows_cont A i j (hv.comp continuous_fst) (hw.comp continuous_fst) continuous_snd)

theorem softT_flip (hab : A i ≠ A j) (m : ℕ) (v w : ℝ) :
    softT A j i m w v = softT A i j m v w := by rw [softT,softT,screen_flip hab]

theorem softT_limit {α : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {m : α → ℕ} {v w : ℝ} {v' w' : α → ℝ}
    (hab : A i ≠ A j) (hr : RegularRows A i j v w)
    (hm : Tendsto m L atTop) (hv : Tendsto v' L (𝓝 v)) (hw : Tendsto w' L (𝓝 w)) :
    Tendsto (fun t => softT A i j (m t) (v' t) (w' t)) L (𝓝 (content A i j v w)) := by
  change Tendsto _ _ (𝓝 (probG (cylinder A i j v w)))
  rw [← probG_indicator (cylinder_closed ..).measurableSet]
  refine expect_limit (F:=fun t => screen A i j (m t) (v' t) (w' t))
    (fun t => (screen_cont ..).measurable) (fun t => screen_bound A i j _ _ _) ?_
  filter_upwards [hr] with x hx
  have hl := Soft.mask_limit (x:=fun t => rows A i j (v' t) (w' t) x) (r:=rows A i j v w x)
    hm (fun k => row_limit hab tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hv hw x) hx
  by_cases h : ∀ k, 0 ≤ rows A i j v w x k
  · rw [Set.indicator_of_mem (show x ∈ cylinder A i j v w from h)]
    rw [if_pos h] at hl
    exact hl
  rw [Set.indicator_of_notMem (show x ∉ cylinder A i j v w from h)]
  rw [if_neg h] at hl
  exact hl

end Lloyd.Geometry
#print axioms Lloyd.Geometry.softT_limit
#print axioms Lloyd.Geometry.softT_flip
