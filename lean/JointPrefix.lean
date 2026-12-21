import JointSliceLimit

open Finset
noncomputable section
namespace Lloyd.Joint

variable {ι : Type} [Fintype ι] {G : ι → ι → ℝ}

theorem PSD.diagonal (h : PSD G) (i : ι) : 0 ≤ G i i := by
  classical
  simpa only [bil_entry] using h (unitVec i)

theorem bil_cs (hs : Sym G) (h : PSD G) (v w : ι → ℝ) :
    bil G v w ^ 2 ≤ bil G v v * bil G w w := by
  rcases (h w).eq_or_lt with he|he
  · rw [bil_swap hs v,null_space hs h he.symm v,←he];norm_num
  have aux (t : ℝ) : 0 ≤ bil G v v + 2*t*bil G v w + t^2 * bil G w w := by
    have ht := h (fun i => v i + t*w i)
    rw [bil_ax,bil_swap hs v,bil_swap hs w,bil_ax,bil_ax,bil_swap hs w v] at ht
    linarith only [ht]
  have ha := aux (-bil G v w / bil G w w)
  field_simp at ha
  linarith only [ha]

theorem PSD.entries (h : PSD G) (hs : Sym G) (i j : ι) :
    G i j ^ 2 ≤ G i i * G j j := by
  classical
  simpa only [bil_entry] using bil_cs hs h (unitVec i) (unitVec j)

def entry (Q : ℕ → ι → ι → ℝ) (i j : ι) (n : ℕ) := Q n i j

/-- Prefix Grams start at the empty prefix. The list of mass
increments has length N and is padded by zero increments. -/
structure GramPath (Q : ℕ → ι → ι → ℝ) (N : ℕ) : Prop where
  zero : ∀ i j, Q 0 i j = 0
  sym : ∀ n, Sym (Q n)
  inc : ∀ n, PSD (fun i j => Q (n+1) i j - Q n i j)
  diag : ∀ i, Q N i i = 1
  stop : ∀ n, N ≤ n → Q n = Q N

variable {Q : ℕ → ι → ι → ℝ} {N : ℕ}
namespace GramPath
variable (a : GramPath Q N)
include a

theorem psd (n : ℕ) : PSD (Q n) := by
  induction n with
  | zero => intro v; simp [bil,a.zero]
  | succ k ih =>
    intro v
    have he := a.inc k v
    simp only [bil,mul_sub,sum_sub_distrib] at he
    exact (ih v).trans (sub_nonneg.mp he)

theorem mono (i : ι) : Monotone (entry Q i i) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp ((a.inc n).diagonal i)

theorem nonneg (n : ℕ) (i : ι) : 0 ≤ Q n i i := (a.psd n).diagonal i

theorem upper (n : ℕ) (i : ι) : Q n i i ≤ 1 := by
  rcases le_total n N with hl|hl
  · exact (a.mono i hl).trans (a.diag i).le
  rw [a.stop n hl,a.diag]

theorem bound (n : ℕ) (i j : ι) : |Q n i j| ≤ 1 := by
  have he := ((a.psd n).entries (a.sym n) i j).trans
    (mul_le_mul (a.upper n i) (a.upper n j) (a.nonneg n j) zero_le_one)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem unit : UnitData (Q N) := ⟨a.sym N,a.diag,a.bound N⟩

theorem radii (n : ℕ) (i j : ι) :
    (radius (entry Q i j) n)^2 ≤ Q (n+1) i i * Q (n+1) j j := by
  unfold radius entry
  rcases le_total |Q n i j| |Q (n+1) i j| with he|he
  · rw [max_eq_right he,sq_abs]
    exact (a.psd _).entries (a.sym _) i j
  rw [max_eq_left he,sq_abs]
  exact ((a.psd _).entries (a.sym _) i j).trans
    (mul_le_mul (a.mono i (Nat.le_succ n)) (a.mono j (Nat.le_succ n))
      (a.nonneg n j) (a.nonneg (n+1) i))

theorem cross_mesh {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (hm : ∀ i, Q (n+1) i i - Q n i i ≤ h) (i j : ι) :
    jump (entry Q i j) n ≤ h := by
  have hs : Sym (fun i j => Q (n+1) i j - Q n i j) := by
    intro k l;dsimp only;rw [a.sym _ k l,a.sym n k l]
  have he := ((a.inc n).entries hs i j).trans
    (mul_le_mul (hm i) (hm j) ((a.inc n).diagonal j) hh)
  unfold jump entry
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem crossing (i : ι) {r h : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hm : ∀ n < N, ∀ j, Q (n+1) j j - Q n j j ≤ h) :
    ∃ n ≤ N, |Q n i i - r| ≤ h := by
  classical
  have he : ∃ n, r ≤ Q n i i := ⟨N,by rw [a.diag]; exact hu⟩
  have hs := Nat.find_spec he
  have hn : Nat.find he ≤ N := Nat.find_min' he (by rw [a.diag];exact hu)
  have hz : Nat.find he ≠ 0 := by
    intro h0
    rw [h0,a.zero] at hs
    exact hr.not_ge hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hl := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by rw [hk];exact Nat.lt_succ_self k))
  rw [hk] at hn hs
  refine ⟨k+1,hn,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith only [hl,hm k hn i]

end GramPath
end Lloyd.Joint
#print axioms Lloyd.Joint.GramPath.cross_mesh
#print axioms Lloyd.Joint.GramPath.crossing
