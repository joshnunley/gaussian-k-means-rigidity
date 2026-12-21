import JointGrid

open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint.TreeGrid

variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {σ : ι → ℝ} {h : ℝ} {N n : ℕ}
variable (a : TreeGrid P σ h N)
include a

omit [Fintype ι] in
theorem absolute (i j : ι) : |σ i * σ j| = 1 := by
  have he := a.signs i j
  rw [← sq] at he
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,he,one_pow])

theorem after_split (i j : ι) (hn : n ≤ N) (he : |P i j| ≤ tick h n) :
    |gram (roots P σ h N) n i j - P i j| ≤ h := by
  induction n with
  | zero =>
    rw [tick_zero] at he
    rw [gram_zero,zero_sub,abs_neg]
    exact he.trans a.pos.le
  | succ k ih =>
    have aux (l : ℕ) (hl : l ≤ N) (hs : tick h l ≤ |P i j|) (ht : |P i j| ≤ tick h l + h) :
        |gram (roots P σ h N) l i j - P i j| ≤ h := by
      have hb : P i j = (σ i*σ j)*|P i j| := by
        rw [← a.align i j,←mul_assoc,a.signs,one_mul]
      rw [a.shared i j hl hs,hb,← mul_sub,abs_mul,a.absolute,one_mul,
        abs_of_nonpos (sub_nonpos.mpr hs)]
      linarith
    rcases he.eq_or_lt with hz|hz
    · exact aux (k+1) hn hz.ge (by linarith [a.pos])
    have hi := a.increment (n := k) hn i j
    rw [if_neg hz.not_ge] at hi
    rw [sub_eq_zero.mp hi]
    rcases le_total |P i j| (tick h k) with hu|hu
    · exact ih (Nat.le_of_succ_le hn) hu
    exact aux k (Nat.le_of_succ_le hn) hu (by rwa [←tick_step])

theorem terminal (i j : ι) :
    |gram (roots P σ h N) N i j - P i j| ≤ h :=
  a.after_split i j le_rfl (by rw [a.last];exact a.data.bound i j)

omit [Fintype ι] in
theorem width_le (n : ℕ) : width h n ≤ 1 :=
  sqrt_le_iff.mpr ⟨zero_le_one,by simpa using K_diff_le (a.nn n) (tick h (n+1))⟩

theorem earn (i : ι) (hn : n < N) :
    potential (tick h (n+1)) - potential (tick h n) ≤
      ⟪roots P σ h N (n+1) i,features P σ h n i⟫ +
        √h * (((groupAt P h n i).card : ℝ) - (groupAt P h (n+1) i).card) := by
  classical
  have hd : potential (tick h (n+1)) - potential (tick h n) ≤ √h * width h n := by
    have he := cell_upper (a.nn n) (a.increasing n) (a.bound hn)
    rw [show tick h (n+1) - tick h n = h by rw [tick_step];ring] at he
    exact he
  have hs := a.shrink n i
  by_cases he : groupAt P h (n+1) i = groupAt P h n i
  · have hne : n+1 ≠ N := by
      intro hy
      have hm := a.mem_self hn i
      rw [← he,hy,a.final_empty] at hm
      exact notMem_empty _ hm
    have hl : n+1 < N := lt_of_le_of_ne hn hne
    rw [roots,if_pos hl,features,branch_inner,if_pos he,a.sign,one_mul,he,sub_self,mul_zero,add_zero]
    exact hd
  have hc : ((groupAt P h (n+1) i).card : ℝ) + 1 ≤ (groupAt P h n i).card := by
    exact_mod_cast (show (groupAt P h (n+1) i).card + 1 ≤ (groupAt P h n i).card from
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩))
  have hz : ⟪roots P σ h N (n+1) i,features P σ h n i⟫ = 0 := by
    rw [roots,features]
    split
    · rw [branch_inner,if_neg he]
    exact inner_zero_left _
  rw [hz,zero_add]
  exact hd.trans (mul_le_mul_of_nonneg_left ((a.width_le n).trans (by linarith only [hc]))
    (sqrt_nonneg _))

theorem gain_lower (i : ι) :
    M - gain (roots P σ h N) (features P σ h) N i ≤ √h * Fintype.card ι := by
  have hs := sum_le_sum (s := range N) fun n hn => a.earn i (mem_range.mp hn)
  rw [sum_range_sub (fun n => potential (tick h n)),a.last,tick_zero,potential_zero,
    sum_add_distrib,← mul_sum] at hs
  let count (n : ℕ) := ((groupAt P h n i).card : ℝ)
  have hc : ∑ n ∈ range N, (count n - count (n+1)) = count 0 - count N := by
    have ht := sum_range_sub count N
    rw [sum_sub_distrib] at ht ⊢
    linarith only [ht]
  have ht : count 0 - count N ≤ Fintype.card ι := by
    apply le_trans (sub_le_self _ (Nat.cast_nonneg _))
    unfold count
    exact_mod_cast card_le_univ (groupAt P h 0 i)
  rw [hc] at hs
  unfold M gain
  linarith only [hs,mul_le_mul_of_nonneg_left ht (sqrt_nonneg h)]

end Lloyd.Joint.TreeGrid
#print axioms Lloyd.Joint.TreeGrid.terminal
#print axioms Lloyd.Joint.TreeGrid.gain_lower
