import JointSqrtClose
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} {r : ℕ} {P Q R : ι → ι → ℝ} {g h : ι → ℝ}

/-- The conditions on the increments between two Gram matrices. -/
abbrev Leads (P Q : ι → ι → ℝ) (g : ι → ℝ) (N : ℕ) (R S : ℕ → ι → Space r) : Prop :=
  (∀ n, N ≤ n → ∀ i, R n i = 0) ∧ (∀ i j, P i j+gram R N i j = Q i j) ∧
    (∀ n < N, ∀ i j, ⟪S n i,S n j⟫ = K (P i j+gram R (n+1) i j)-K (P i j+gram R n i j)) ∧
    ∀ i, gain R S N i = g i

/-- Finite block data between two Gram matrices, with prescribed gains. -/
def Walk (r : ℕ) (P Q : ι → ι → ℝ) (g : ι → ℝ) : Prop :=
  ∃ N, ∃ R S : ℕ → ι → Space r, Leads P Q g N R S

/-- The same with a bound for all mass increments. -/
def FineWalk (h : ℝ) (r : ℕ) (P Q : ι → ι → ℝ) (g : ι → ℝ) : Prop :=
  ∃ N, ∃ R S : ℕ → ι → Space r, Leads P Q g N R S ∧ ∀ n i, ‖R n i‖^2 ≤ h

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

theorem Leads.trans {N N' : ℕ} {X Y X' Y' : ℕ → ι → Space r} (a : Leads P Q g N X Y)
    (b : Leads Q R h N' X' Y') : Leads P R (g+h) (N+1+N') (splice N X X') (splice N Y Y') := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := a
  obtain ⟨h₀',h₁',h₂',h₃'⟩ := b
  refine ⟨fun n hn i => ?_,fun i j => ?_,fun n hn i j => ?_,fun i => ?_⟩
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

theorem Walk.trans (a : Walk r P Q g) (b : Walk r Q R h) : Walk r P R (g+h) := by
  obtain ⟨N,X,Y,a⟩ := a
  obtain ⟨N',X',Y',b⟩ := b
  exact ⟨_,_,_,a.trans b⟩

theorem FineWalk.trans {ε : ℝ} (a : FineWalk ε r P Q g) (b : FineWalk ε r Q R h) :
    FineWalk ε r P R (g+h) := by
  obtain ⟨N,X,Y,a,hX⟩ := a
  obtain ⟨N',X',Y',b,hX'⟩ := b
  refine ⟨_,_,_,a.trans b,fun n i => ?_⟩
  unfold splice
  split_ifs
  · exact hX n i
  · rw [Pi.zero_apply,norm_zero,zero_pow two_ne_zero]; exact (sq_nonneg _).trans (hX 0 i)
  · exact hX' _ i

theorem FineWalk.refl {ε : ℝ} (hε : 0 ≤ ε) (P : ι → ι → ℝ) : FineWalk ε r P P 0 :=
  ⟨0,fun _ _ => 0,fun _ _ => 0,⟨fun _ _ _ => rfl,fun i j => by simp [gram],fun n hn => by omega,
    fun i => by simp [gain]⟩,fun n i => by simpa using hε⟩

/-- The increments of a walk between close matrices are small. -/
theorem Walk.fine {ε : ℝ} (a : Walk r P Q g) (hd : ∀ i, Q i i-P i i ≤ ε) : FineWalk ε r P Q g := by
  obtain ⟨N,X,Y,a⟩ := a
  refine ⟨N,X,Y,a,fun n i => ?_⟩
  have h₁ : gram X N i i ≤ ε := by have := a.2.1 i i; linarith [hd i]
  rcases le_or_gt N n with hn|hn
  · rw [a.1 n hn,norm_zero,zero_pow two_ne_zero]
    exact (sum_nonneg fun k _ => real_inner_self_nonneg).trans h₁
  · rw [←real_inner_self_eq_norm_sq]
    exact (single_le_sum (f := fun k => ⟪X k i,X k i⟫) (fun k _ => real_inner_self_nonneg)
      (mem_range.mpr hn)).trans h₁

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

/-- A path without gain in arbitrarily small steps. -/
theorem Walk.slide {ε : ℝ} (hε : 0 < ε) (hp : Sym P) (hq : Sym Q) (hP : PSD P)
    (hd : PSD fun i j => Q i j-P i j) (hu : ∀ i, Q i i ≤ 1) : FineWalk ε (Fintype.card ι) P Q 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm₀ : 0 < (m:ℝ) := (by positivity : 0 < 1/ε).trans hm
  let A : ℕ → ι → ι → ℝ := fun k i j => P i j+(k/m:ℝ)*(Q i j-P i j)
  have hdiag (i : ι) : 0 ≤ Q i i-P i i := hd.diagonal i
  have hstep (k : ℕ) (hk : k ≤ m) : FineWalk ε (Fintype.card ι) P (A k) 0 := by
    induction k with
    | zero =>
      have e : A 0 = P := by funext i j; simp [A]
      rw [e]; exact FineWalk.refl hε.le P
    | succ k ih =>
      have hk₁ : (((k+1:ℕ):ℝ)/m) ≤ 1 := (div_le_one hm₀).mpr (Nat.cast_le.mpr hk)
      have hk₂ : ((k:ℝ)/m) ≤ 1 := (div_le_one hm₀).mpr (Nat.cast_le.mpr (by omega))
      have e (i j : ι) : A (k+1) i j-A k i j = 1/m*(Q i j-P i j) := by
        simp only [A]; push_cast; field_simp; ring
      have hs (c : ℕ) : Sym (A c) := fun i j => by simp only [A]; rw [hp i j,hq i j]
      have hbil (c : ℝ) (v : ι → ℝ) : bil (fun i j => c*(Q i j-P i j)) v v =
          c*bil (fun i j => Q i j-P i j) v v := by
        simp only [bil,mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have h₁ : Walk (Fintype.card ι) (A k) (A (k+1)) 0 := by
        refine Walk.jump (hs k) (hs _) (fun v => ?_) (fun v => ?_) fun i => ?_
        · have h₂ : bil (A k) v v = bil P v v+(k/m:ℝ)*bil (fun i j => Q i j-P i j) v v := by
            rw [←hbil]
            simp only [bil,A,←sum_add_distrib]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
          rw [h₂]
          exact add_nonneg (hP v) (mul_nonneg (by positivity) (hd v))
        · simp only [e]
          rw [hbil]; exact mul_nonneg (by positivity) (hd v)
        · simp only [A]
          have := mul_le_mul_of_nonneg_right hk₁ (hdiag i)
          linarith [hu i]
      have h₂ := h₁.fine (ε := ε) fun i => by
        rw [e,one_div,inv_mul_le_iff₀ hm₀]
        have h₃ : Q i i-P i i ≤ 1 := by linarith [hu i,hP.diagonal i]
        rw [div_lt_iff₀ hε] at hm
        linarith
      have h₃ := (ih (by omega)).trans h₂
      rwa [add_zero] at h₃
  have h₁ := hstep m le_rfl
  have e : A m = Q := by
    funext i j; simp only [A]; rw [div_self hm₀.ne']; ring
  rwa [e] at h₁

omit [Fintype ι] in
/-- A walk from the origin to a correlation matrix is a block. -/
theorem Walk.blocks (a : Walk r 0 P g) (hu : ∀ i, P i i = 1) :
    ∃ N, ∃ R S : ℕ → ι → Space r, Blocks R S N ∧ (∀ i j, gram R N i j = P i j) ∧
      ∀ i, gain R S N i = g i := by
  obtain ⟨N,R,S,h₀,h₁,h₂,h₃⟩ := a
  have e (n : ℕ) (i j : ι) : (0 : ι → ι → ℝ) i j+gram R n i j = gram R n i j := zero_add _
  simp only [e] at h₁ h₂
  exact ⟨N,R,S,⟨h₀,fun i => by rw [mass,h₁,hu],h₂⟩,h₁,h₃⟩

omit [Fintype ι] in
theorem FineWalk.blocks {ε : ℝ} (a : FineWalk ε r 0 P g) (hu : ∀ i, P i i = 1) :
    ∃ N, ∃ R S : ℕ → ι → Space r, Blocks R S N ∧ (∀ i j, gram R N i j = P i j) ∧
      (∀ i, gain R S N i = g i) ∧ ∀ n i, ‖R n i‖^2 ≤ ε := by
  obtain ⟨N,R,S,⟨h₀,h₁,h₂,h₃⟩,h₄⟩ := a
  have e (n : ℕ) (i j : ι) : (0 : ι → ι → ℝ) i j+gram R n i j = gram R n i j := zero_add _
  simp only [e] at h₁ h₂
  exact ⟨N,R,S,⟨h₀,fun i => by rw [mass,h₁,hu],h₂⟩,h₁,h₃,h₄⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.Walk.trans
#print axioms Lloyd.Joint.Walk.jump
