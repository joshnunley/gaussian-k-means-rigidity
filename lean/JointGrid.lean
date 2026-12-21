import JointRegion
import JointCell

open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

def tick (h : ℝ) (n : ℕ) : ℝ := n*h
theorem tick_zero (h : ℝ) : tick h 0 = 0 := by simp [tick]
theorem tick_step (h : ℝ) (n : ℕ) : tick h (n+1) = tick h n + h := by
  simp [tick,add_mul]

variable {ι : Type} [Fintype ι]

/-- Use the class itself as a coordinate. This keeps an unchanged
class in exactly the same direction between successive heights. -/
def groupAt (P : ι → ι → ℝ) (h : ℝ) (n : ℕ) (i : ι) : Finset ι :=
  univ.filter fun j => tick h (n+1) ≤ |P i j|

structure TreeGrid (P : ι → ι → ℝ) (σ : ι → ℝ) (h : ℝ) (N : ℕ) : Prop where
  data : UnitData P
  sign : ∀ i, σ i*σ i = 1
  align : ∀ i j, σ i*σ j*P i j = |P i j|
  metric : ∀ i j k, min |P i k| |P k j| ≤ |P i j|
  pos : 0 < h
  last : tick h N = 1

variable {P : ι → ι → ℝ} {σ : ι → ℝ} {h : ℝ} {N n : ℕ}

open scoped Classical in
def branch (P : ι → ι → ℝ) (σ : ι → ℝ) (h : ℝ) (n : ℕ) (i : ι) (c : ℝ) :=
  EuclideanSpace.single (Fintype.equivFin (Finset ι) (groupAt P h n i)) (σ i*c)

def roots (P : ι → ι → ℝ) (σ : ι → ℝ) (h : ℝ) (N n : ℕ) (i : ι) :=
  if n < N then branch P σ h n i √h else 0

def width (h : ℝ) (n : ℕ) := √(K (tick h (n+1)) - K (tick h n))

def features (P : ι → ι → ℝ) (σ : ι → ℝ) (h : ℝ) (n : ℕ) (i : ι) :=
  branch P σ h n i (width h n)

open scoped Classical in
theorem branch_inner (i j : ι) (n m : ℕ) (c d : ℝ) :
    ⟪branch P σ h n i c,branch P σ h m j d⟫ =
    (if groupAt P h n i = groupAt P h m j then (σ i*σ j)*(c*d) else 0) := by
  classical
  rw [branch,branch,EuclideanSpace.inner_single_left,PiLp.single_apply]
  simp only [starRingEnd_apply,star_trivial,EmbeddingLike.apply_eq_iff_eq]
  split <;> ring

namespace TreeGrid
variable (a : TreeGrid P σ h N)
include a

omit [Fintype ι] in
theorem nn (n : ℕ) : 0 ≤ tick h n := mul_nonneg (Nat.cast_nonneg _) a.pos.le

omit [Fintype ι] in
theorem increasing (n : ℕ) : tick h n < tick h (n+1) := by
  rw [tick_step];exact lt_add_of_pos_right _ a.pos

omit [Fintype ι] in
theorem bound (hn : n ≤ N) : tick h n ≤ 1 :=
  ((strictMono_nat_of_lt_succ a.increasing).monotone hn).trans a.last.le

theorem mem_self (hn : n < N) (i : ι) : i ∈ groupAt P h n i := by
  simp [groupAt,a.data.diag,a.bound (show n+1 ≤ N from hn)]

theorem same (hn : n < N) (i j : ι) :
    groupAt P h n i = groupAt P h n j ↔ tick h (n+1) ≤ |P i j| := by
  constructor
  · intro he
    have hm := a.mem_self hn j
    rw [← he] at hm
    exact (mem_filter.mp hm).2
  intro he
  ext k
  simp only [groupAt,mem_filter,mem_univ,true_and]
  exact ⟨fun hk => (le_min (by rw [a.data.sym j i];exact he) hk).trans (a.metric j k i),
    fun hk => (le_min he hk).trans (a.metric i k j)⟩

theorem shrink (n : ℕ) (i : ι) :
    groupAt P h (n+1) i ⊆ groupAt P h n i := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(a.increasing _).le.trans (mem_filter.mp hj).2⟩

theorem final_empty (i : ι) : groupAt P h N i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have he := (mem_filter.mp hj).2.trans (a.data.bound i j)
  exact (a.increasing N).not_ge (he.trans a.last.ge)

theorem increment (hn : n < N) (i j : ι) :
    gram (roots P σ h N) (n+1) i j - gram (roots P σ h N) n i j =
    if tick h (n+1) ≤ |P i j| then (σ i*σ j)*h else 0 := by
  classical
  rw [gram_step,roots,roots,if_pos hn,if_pos hn,branch_inner,← sq,sq_sqrt a.pos.le]
  simp only [a.same hn]

theorem shared (i j : ι) (hn : n ≤ N) (he : tick h n ≤ |P i j|) :
    gram (roots P σ h N) n i j = (σ i*σ j)*tick h n := by
  induction n with
  | zero => rw [gram_zero,tick_zero,mul_zero]
  | succ k ih =>
    have hstep := a.increment (n := k) hn i j
    rw [if_pos he,ih (Nat.le_of_succ_le hn) ((a.increasing k).le.trans he)] at hstep
    rw [tick_step]
    linarith only [hstep]

omit [Fintype ι] in
theorem signs (i j : ι) : σ i*σ j * (σ i*σ j) = 1 := by
  rw [mul_mul_mul_comm,a.sign,a.sign,one_mul]

theorem blocks : Blocks (roots P σ h N) (features P σ h) N := by
  refine ⟨fun n hn i => by rw [roots,if_neg (not_lt.mpr hn)],?_,?_⟩
  · intro i
    rw [mass,a.shared i i le_rfl (by simp [a.last,a.data.diag]),a.sign,a.last,one_mul]
  intro n hn i j
  rw [features,features,branch_inner]
  by_cases he : tick h (n+1) ≤ |P i j|
  · rw [if_pos ((a.same hn i j).mpr he),a.shared i j hn he,
      a.shared i j hn.le ((a.increasing n).le.trans he),
      K_sign (a.signs i j),K_sign (a.signs i j),←sq,width,sq_sqrt, mul_sub]
    exact sub_nonneg.mpr (K_lt (a.nn _) (a.increasing _) (a.bound hn)).le
  have hz := a.increment hn i j
  rw [if_neg he] at hz
  rw [if_neg (mt (a.same hn i j).mp he),sub_eq_zero.mp hz,sub_self]

end TreeGrid
end Lloyd.Joint
#print axioms Lloyd.Joint.TreeGrid.blocks
