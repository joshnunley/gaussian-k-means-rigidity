import JointSqrtClose
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} {r : ℕ} {P Q R : ι → ι → ℝ} {g h : ι → ℝ}

/-- Finite block data between two Gram matrices, with prescribed gains. -/
def Walk (r : ℕ) (P Q : ι → ι → ℝ) (g : ι → ℝ) : Prop :=
  ∃ N, ∃ R S : ℕ → ι → Space r, (∀ n, N ≤ n → ∀ i, R n i = 0) ∧
    (∀ i j, P i j+gram R N i j = Q i j) ∧
    (∀ n < N, ∀ i j, ⟪S n i,S n j⟫ = K (P i j+gram R (n+1) i j)-K (P i j+gram R n i j)) ∧
    ∀ i, gain R S N i = g i

theorem Walk.refl (P : ι → ι → ℝ) : Walk r P P 0 :=
  ⟨0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => rfl,fun i j => by simp [gram],fun n hn => by omega,
    fun i => by simp [gain]⟩

/-- Two sequences separated by one zero. -/
def splice {E : Type} [Zero E] (N : ℕ) (f f' : ℕ → ι → E) (n : ℕ) : ι → E :=
  if n < N then f n else if n = N then 0 else f' (n-(N+1))

section
variable {E : Type} [NormedAddCommGroup E] {N n : ℕ} {R R' : ℕ → ι → E}

theorem splice_lt (h : n < N) : splice N R R' n = R n := if_pos h
theorem splice_at (N : ℕ) : splice N R R' N = 0 := by simp [splice]
theorem splice_gt (N n : ℕ) : splice N R R' (N+1+n) = R' n := by
  rw [splice,if_neg (by omega),if_neg (by omega),show N+1+n-(N+1) = n by omega]

variable [InnerProductSpace ℝ E]

theorem gram_left (h : n ≤ N) (i j : ι) : gram (splice N R R') n i j = gram R n i j :=
  sum_congr rfl fun k hk => by rw [splice_lt ((mem_range.mp hk).trans_le h)]

theorem gram_right (N n : ℕ) (i j : ι) :
    gram (splice N R R') (N+1+n) i j = gram R N i j+gram R' n i j := by
  rw [gram,sum_range_add]
  congr 1
  · rw [sum_range_succ,splice_at,Pi.zero_apply,inner_zero_left,add_zero]
    exact gram_left le_rfl i j
  · exact sum_congr rfl fun k _ => by rw [splice_gt]
end

theorem Walk.trans (a : Walk r P Q g) (b : Walk r Q R h) : Walk r P R (g+h) := by
  obtain ⟨N,X,Y,h₀,h₁,h₂,h₃⟩ := a
  obtain ⟨N',X',Y',h₀',h₁',h₂',h₃'⟩ := b
  refine ⟨N+1+N',splice N X X',splice N Y Y',fun n hn i => ?_,fun i j => ?_,fun n hn i j => ?_,fun i => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N+1 ≤ n by omega)
    rw [splice_gt]; exact h₀' k (by omega) i
  · rw [gram_right,←add_assoc,h₁,h₁']
  · rcases lt_trichotomy n N with hl|hl|hl
    · rw [splice_lt hl,gram_left hl,gram_left hl.le]; exact h₂ n hl i j
    · subst hl
      have e := gram_right (R := X) (R' := X') n 0 i j
      rw [add_zero] at e
      rw [splice_at,e,gram_left le_rfl]
      simp [gram]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N+1 ≤ n by omega)
      rw [splice_gt,add_assoc (N+1) k 1,gram_right,gram_right,←add_assoc,←add_assoc,h₁]
      exact h₂' k (by omega) i j
  · rw [Pi.add_apply,←h₃,←h₃',gain,sum_range_add,sum_range_succ,splice_at,Pi.zero_apply,
      inner_zero_right,add_zero]
    congr 1
    · refine sum_congr rfl fun n hn => ?_
      have hn := mem_range.mp hn
      rw [splice_lt hn]
      rcases (show n+1 ≤ N by omega).eq_or_lt with e|e
      · rw [e,splice_at,h₀ N le_rfl]; rfl
      · rw [splice_lt e]
    · refine sum_congr rfl fun n _ => ?_
      rw [splice_gt,add_assoc (N+1) n 1,splice_gt]

variable [Fintype ι]

/-- One step without gain. -/
theorem Walk.jump (hp : Sym P) (hq : Sym Q) (hP : PSD P) (hd : PSD fun i j => Q i j-P i j)
    (hu : ∀ i, Q i i ≤ 1) : Walk (Fintype.card ι) P Q 0 := by
  obtain ⟨u,hu'⟩ := factor (P := fun i j => Q i j-P i j) (fun i j => by simp only [hp i j,hq i j]) hd
  obtain ⟨v,hv⟩ := factor (P := fun i j => K (Q i j)-K (P i j)) (fun i j => by simp only [hp i j,hq i j])
    (kernel_order hp hq hP hd hu)
  have e (i j : ι) : gram (fun n i => if n = 0 then u i else 0) 1 i j = Q i j-P i j := by
    simp [gram,hu']
  refine ⟨1,fun n i => if n = 0 then u i else 0,fun _ => v,fun n hn i => if_neg (by omega),
    fun i j => ?_,fun n hn i j => ?_,fun i => by simp [gain]⟩
  · rw [e]; ring
  · obtain rfl : n = 0 := by omega
    rw [hv,zero_add,e,gram_zero]; ring_nf

omit [Fintype ι] in
/-- A walk from the origin to a correlation matrix is a block. -/
theorem Walk.blocks (a : Walk r 0 P g) (hu : ∀ i, P i i = 1) :
    ∃ N, ∃ R S : ℕ → ι → Space r, Blocks R S N ∧ (∀ i j, gram R N i j = P i j) ∧
      ∀ i, gain R S N i = g i := by
  obtain ⟨N,R,S,h₀,h₁,h₂,h₃⟩ := a
  have e (n : ℕ) (i j : ι) : (0 : ι → ι → ℝ) i j+gram R n i j = gram R n i j := zero_add _
  simp only [e] at h₁ h₂
  exact ⟨N,R,S,⟨h₀,fun i => by rw [mass,h₁,hu],h₂⟩,h₁,h₃⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.Walk.trans
#print axioms Lloyd.Joint.Walk.jump
