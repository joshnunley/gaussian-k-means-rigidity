import JointChainData
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}

/-- Data available if the induction fails on an interval. M₀ is
the largest initial mass on that interval. -/
structure Obstruction (R S : ℕ → ι → E) (N : ℕ) (f : ℕ → ι)
    (b h A M₀ : ℝ) (k s t lo : ℕ) : Prop where
  chain : Chain R S N f h
  scale : ChainScale b A
  start : lo ≤ N
  band : AtBand R f s t lo
  cap : ∀ p ∈ Icc s t, mass R (f p) lo ≤ M₀
  fail : ∀ q ∈ Icc s t, M₀ + A*((k:ℝ)+1)*h + cost R S (f q) lo N / h^2 < b
  prev : Budget R S N f b h A k

/-- On a short interval a stopping height gives both an increase
in mass and at least one column with low charge up to that height. -/
structure Stop (R S : ℕ → ι → E) (N : ℕ) (f : ℕ → ι)
    (b h A M₀ : ℝ) (lo u v n : ℕ) (L : ℝ) : Prop where
  lower : lo ≤ n
  upper : n ≤ N
  hit : Hit R f b h u v n
  before : ∀ m, lo ≤ m → m < n → ¬ Hit R f b h u v m
  rise : ∃ p ∈ Icc u v, L = mass R (f p) n - M₀
  witness : ∃ q ∈ Icc u v, A*h + cost R S (f q) lo n / h^2 < L

namespace Obstruction
variable (o : Obstruction R S N f b h A M₀ k s t lo)
include o

theorem stop (hs : s ≤ u) (huv : u ≤ v) (ht : v ≤ t) (hlen : v-u ≤ 2^k) :
    ∃ n L, Stop R S N f b h A M₀ lo u v n L := by
  obtain ⟨n,hlo,hn,hit,hbef⟩ := o.chain.first_hit b huv o.start o.scale.top.le
  have sub := Icc_subset_Icc hs ht
  have band : AtBand R f u v n :=
    fun p hp => (o.band p (sub hp)).trans (mass_mono R (f p) hlo)
  obtain ⟨p,hp,q,hq,hw⟩ := o.prev u v n huv hlen hn band hit
  refine ⟨n,mass R (f p) n - M₀,hlo,hn,hit,hbef,⟨p,hp,rfl⟩,q,hq,?_⟩
  have hf := o.fail q (sub hq)
  rw [cost_split R S _ hlo hn,add_div] at hf
  linarith only [hf,hw]

theorem rise_bounds (hs : s ≤ u) (ht : v ≤ t)
    (w : Stop R S N f b h A M₀ lo u v n L) :
    A*h < L ∧ L ≤ 1 ∧ lo+3 ≤ n := by
  obtain ⟨p,hp,hpm⟩ := w.rise
  obtain ⟨q,_,hq⟩ := w.witness
  have ha := o.chain.pos
  have he := o.chain.cost_nn (f q) lo w.upper
  have hl : A*h < L := by
    linarith only [hq,div_nonneg he (sq_nonneg h)]
  have hp' := Icc_subset_Icc hs ht hp
  have hm := o.cap p hp'
  have hb := o.band p hp'
  refine ⟨hl,by linarith only [o.chain.blocks.mass_le (f p) n,hpm,hm,hb],?_⟩
  by_contra! hn
  have hj := o.chain.jump_bound (f p) w.lower w.upper hb
  have hu : ((n-lo : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n-lo ≤ 2 by omega)
  linarith only [hj,hpm,hm,hl,mul_le_mul_of_nonneg_right hu ha.le,
    mul_le_mul_of_nonneg_right o.scale.large ha.le,ha]

theorem growth_all (hs : s ≤ u) (ht : v ≤ t)
    (w : Stop R S N f b h A M₀ lo u v n L)
    (x : ℕ) (hx : x ∈ Icc u v) :
    L/4 ≤ mass R (f x) (n-2) - mass R (f x) lo := by
  obtain ⟨hl,_,hn⟩ := o.rise_bounds hs ht w
  obtain ⟨p,hp,hpm⟩ := w.rise
  have sub := Icc_subset_Icc hs ht
  have hh := o.chain.pos
  have him : lo ≤ n-2 := by omega
  have hb := (o.band p (sub hp)).trans (mass_mono R (f p) him)
  have hj := o.chain.jump_bound (f p) (Nat.sub_le n 2) w.upper hb
  rw [show n-(n-2) = 2 by omega,Nat.cast_ofNat] at hj
  have he : sep R (f p) (f x) (n-2) < h := lt_of_not_ge fun he =>
    w.before _ him (by omega) (Or.inr ⟨p,hp,x,hx,he⟩)
  linarith only [mass_transfer R (f p) (f x) him,he,hj,hpm,o.cap p (sub hp),hl,
    mul_le_mul_of_nonneg_right o.scale.large hh.le,hh]

end Obstruction
end Lloyd.Joint
#print axioms Lloyd.Joint.Obstruction.growth_all
