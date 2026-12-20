import GaussianObjective
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype ι] [DecidableEq ι]

def unitAxis (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
def common (ι : Type*) [Fintype ι] [DecidableEq ι] : EuclideanSpace ℝ ι :=
  (1 / (Fintype.card ι:ℝ)) • ∑ i : ι, unitAxis i

def model (t : ℝ) (i : ι) := t • (unitAxis i - common ι)
def radialFactor (ι : Type*) [Fintype ι] := 1 - 1/(Fintype.card ι:ℝ)

theorem unit_test (i : ι) (x : EuclideanSpace ℝ ι) : ⟪unitAxis i,x⟫ = x i := by
  simp [unitAxis,EuclideanSpace.inner_single_left]

theorem unit_cross (i j : ι) : ⟪unitAxis i,unitAxis j⟫ = if i=j then (1:ℝ) else 0 := by
  rw [unit_test,unitAxis,EuclideanSpace.single,PiLp.single_apply]

theorem unit_common (i : ι) : ⟪unitAxis i,common ι⟫ = 1/(Fintype.card ι:ℝ) := by
  rw [common,real_inner_smul_right,inner_sum]
  simp only [unit_cross]
  simp

variable [Nonempty ι]

theorem common_sq : ⟪common ι,common ι⟫ = 1/(Fintype.card ι:ℝ) := by
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  conv_lhs => lhs; rw [common]
  rw [real_inner_smul_left,sum_inner]
  simp [unit_common,hn]

theorem model_gram (t : ℝ) : simplexGram (model t (ι:=ι)) t := by
  intro i j
  rw [model,model,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,inner_sub_right,unit_cross,unit_common,common_sq,
    real_inner_comm (unitAxis j),unit_common]
  ring

theorem model_square (t : ℝ) (i : ι) : ‖model t i‖^2 = t^2 * radialFactor ι := by
  rw [← real_inner_self_eq_norm_sq,model_gram,if_pos rfl,radialFactor]

def largest (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty (fun i => x i)
def normalMax (ι : Type*) [Fintype ι] [Nonempty ι] := expectG (largest (ι:=ι))

theorem largest_eq (x : EuclideanSpace ℝ ι) :
    largest x = topScore unitAxis (fun _ => 1/2) x := by
  have he (i : ι) : score (unitAxis i) x + 1/2 = x i := by
    rw [score,← real_inner_self_eq_norm_sq,unit_cross,if_pos rfl,unit_test]
    ring
  unfold topScore
  simp_rw [he]
  rfl

omit [DecidableEq ι] in
theorem largest_int : Integrable (fun x : EuclideanSpace ℝ ι => kernel x * largest x) := by
  classical
  simp_rw [largest_eq]
  exact top_int ..

theorem model_score (t : ℝ) (i : ι) (x : EuclideanSpace ℝ ι) :
    score (model t i) x = t*x i - t*⟪common ι,x⟫ - t^2*radialFactor ι/2 := by
  rw [score,model_square,model,real_inner_smul_left,inner_sub_left,unit_test]
  ring

theorem model_top {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    topScore (model t) 0 x = t*largest x - t*⟪common ι,x⟫ - t^2*radialFactor ι/2 := by
  apply le_antisymm
  · refine top_le fun i => ?_
    rw [Pi.zero_apply,add_zero,model_score]
    have h : x i ≤ largest x := Finset.le_sup' (f:=fun j => x j) (Finset.mem_univ i)
    exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left h ht.le) le_rfl) le_rfl
  obtain ⟨i,he⟩ := top_attained unitAxis (fun _ => 1/2) x
  have hx : largest x = x i := by
    rw [largest_eq,he,score,← real_inner_self_eq_norm_sq,unit_cross,if_pos rfl,unit_test]
    ring
  rw [hx,← model_score]
  exact le_top_zero ..

end Lloyd.Geometry
#print axioms Lloyd.Geometry.model_gram
#print axioms Lloyd.Geometry.model_top
