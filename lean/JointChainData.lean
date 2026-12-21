import JointScale
open Finset
noncomputable section
namespace Lloyd.Joint

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n : ℕ} {b A h : ℝ}
variable {f : ℕ → ι} {s t : ℕ}

structure Chain (R S : ℕ → ι → E) (N : ℕ) (f : ℕ → ι) (h : ℝ) : Prop where
  blocks : Blocks R S N
  pos : 0 < h
  small : h ≤ 1/2
  jump : ∀ i n, n < N → 1/2 ≤ mass R i (n+1) → ‖R n i‖^2 ≤ h
  edge : ∀ k, sep R (f k) (f (k+1)) N ≤ h^2

def AtBand (R : ℕ → ι → E) (f : ℕ → ι) (s t lo : ℕ) :=
  ∀ k ∈ Icc s t, 1/2 ≤ mass R (f k) lo

def Hit (R : ℕ → ι → E) (f : ℕ → ι) (b h : ℝ) (s t n : ℕ) :=
  (∃ k ∈ Icc s t, b ≤ mass R (f k) n) ∨
    ∃ k ∈ Icc s t, ∃ l ∈ Icc s t, h ≤ sep R (f k) (f l) n

def Budget (R S : ℕ → ι → E) (N : ℕ) (f : ℕ → ι) (b h A : ℝ) (k : ℕ) :=
  ∀ s t lo : ℕ, s ≤ t → t-s ≤ 2^k → lo ≤ N → AtBand R f s t lo →
    Hit R f b h s t lo →
    ∃ p ∈ Icc s t, ∃ q ∈ Icc s t,
      b ≤ mass R (f p) lo + A*k*h + cost R S (f q) lo N / h^2

theorem hit_sub {u v : ℕ} (ha : s ≤ u) (hb : v ≤ t)
    (hh : Hit R f b h u v n) : Hit R f b h s t n := by
  have sub := Icc_subset_Icc ha hb
  rcases hh with ⟨x,hx,he⟩ | ⟨x,hx,y,hy,he⟩
  · exact Or.inl ⟨x,sub hx,he⟩
  exact Or.inr ⟨x,sub hx,y,sub hy,he⟩

theorem cost_split (R S : ℕ → ι → E) (x : ι) (ha : lo ≤ n) (hb : n ≤ hi) :
    cost R S x lo hi = cost R S x lo n + cost R S x n hi := by
  unfold cost
  rw [sum_Ico_eq_sub _ (ha.trans hb),sum_Ico_eq_sub _ ha,sum_Ico_eq_sub _ hb]
  ring

namespace Chain
variable (c : Chain R S N f h)
include c

theorem cost_nn (i : ι) (lo : ℕ) (hh : hi ≤ N) : 0 ≤ cost R S i lo hi :=
  sum_nonneg fun _ hn => c.blocks.charge_nn i ((mem_Ico.mp hn).2.trans_le hh)

theorem cost_mono (i : ι) (ha : lo ≤ n) (hb : n ≤ hi) (hN : hi ≤ N) :
    cost R S i lo n ≤ cost R S i lo hi := by
  rw [cost_split R S i ha hb]
  exact le_add_of_nonneg_right (c.cost_nn i n hN)

theorem first_hit (b : ℝ) (hst : s ≤ t) (hl : lo ≤ N) (hb : b ≤ 1) :
    ∃ n, lo ≤ n ∧ n ≤ N ∧ Hit R f b h s t n ∧
      ∀ m, lo ≤ m → m < n → ¬ Hit R f b h s t m := by
  classical
  have he : ∃ n, lo ≤ n ∧ Hit R f b h s t n :=
    ⟨N,hl,Or.inl ⟨s,mem_Icc.mpr ⟨le_rfl,hst⟩,by rw [c.blocks.unit];exact hb⟩⟩
  have hp := Nat.find_spec he
  refine ⟨Nat.find he,hp.1,Nat.find_min' he ?_,hp.2,?_⟩
  · exact ⟨hl,Or.inl ⟨s,mem_Icc.mpr ⟨le_rfl,hst⟩,by rw [c.blocks.unit];exact hb⟩⟩
  exact fun m hm hmn h => Nat.find_min he hmn ⟨hm,h⟩

theorem jump_bound (x : ι) (hl : lo ≤ n) (hn : n ≤ N) (hx : 1/2 ≤ mass R x lo) :
    mass R x n ≤ mass R x lo + (n-lo : ℕ)*h := by
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ n hl ih =>
    have he := c.jump x n hn (hx.trans (mass_mono R x (by omega)))
    rw [show n+1-lo = n-lo+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [mass_step R x n,he,ih (by omega)]

end Chain
end Lloyd.Joint
#print axioms Lloyd.Joint.Chain.first_hit
