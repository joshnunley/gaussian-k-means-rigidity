import JointChainBudget
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}
variable {a r : ℝ}

theorem interval_crossing (g : ℕ → ℝ) {p q : ℕ} {z : ℝ}
    (hs : ∀ j ∈ Ico s t, (g j - g (j+1))^2 ≤ 4*h^2)
    (hh : 0 < h) (hp : p ∈ Icc s t) (hq : q ∈ Icc s t)
    (hp' : g p ≤ z) (hq' : z < g q) :
    ∃ x ∈ Icc s t, z < g x ∧ ∀ i ∈ Icc (min p x) (max p x), g i ≤ z+2*h := by
  classical
  have he {x y : ℕ} (he : (g x-g y)^2 ≤ 4*h^2) (hl : g x ≤ z) :
      g y ≤ z + 2*h := by
    by_contra! hf
    have hsq : (2*h)^2 < (g y-g x)^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith only [he,hsq]
  rw [mem_Icc] at hp hq
  rcases le_total p q with hl|hl
  · let C := (Icc p q).filter (fun i => z < g i)
    have hC : C.Nonempty := ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,le_rfl⟩,hq'⟩⟩
    let x := C.min' hC
    obtain ⟨hx,hx'⟩ := mem_filter.mp (show x ∈ C from min'_mem C hC)
    rw [mem_Icc] at hx
    have hpx : p < x := lt_of_le_of_ne hx.1 (by intro h;rw [h] at hp';linarith)
    have hu (i : ℕ) (hi : p ≤ i) (hi' : i < x) : g i ≤ z :=
      le_of_not_gt fun hf => hi'.not_ge (min'_le C i
        (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hf⟩))
    refine ⟨x,mem_Icc.mpr (by omega),hx',?_⟩
    intro i hi
    rw [min_eq_left hx.1,max_eq_right hx.1,mem_Icc] at hi
    rcases hi.2.eq_or_lt with e|e
    · subst i
      have hm := hs (x-1) (mem_Ico.mpr (by omega))
      rw [Nat.sub_add_cancel (by omega)] at hm
      exact he hm (hu _ (by omega) (by omega))
    linarith only [hu i hi.1 e,hh]
  let C := (Icc q p).filter (fun i => z < g i)
  have hC : C.Nonempty := ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,hq'⟩⟩
  let x := C.max' hC
  obtain ⟨hx,hx'⟩ := mem_filter.mp (show x ∈ C from max'_mem C hC)
  rw [mem_Icc] at hx
  have hpx : x < p := lt_of_le_of_ne hx.2 (by intro h;rw [←h] at hp';linarith)
  have hu (i : ℕ) (hi : i ≤ p) (hi' : x < i) : g i ≤ z :=
    le_of_not_gt fun hf => hi'.not_ge (le_max' C i
      (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hf⟩))
  refine ⟨x,mem_Icc.mpr (by omega),hx',?_⟩
  intro i hi
  rw [min_eq_right hx.2,max_eq_left hx.2,mem_Icc] at hi
  rcases hi.1.eq_or_lt with e|e
  · subst i
    have hm := hs x (mem_Ico.mpr (by omega))
    rw [sub_sq_comm] at hm
    exact he hm (hu _ (by omega) (by omega))
  linarith only [hu i hi.2 e,hh]

namespace Chain
variable (c : Chain R S N f h)
include c

theorem enter (ha : 1/2 ≤ a) (ha' : a < 1) (hst : s ≤ t) :
    ∃ n, n ≤ N ∧ (∀ i ∈ Icc s t, a ≤ mass R (f i) n) ∧
      ∃ x ∈ Icc s t, mass R (f x) n ≤ a+h := by
  classical
  have he : ∃ n, ∀ i ∈ Icc s t, a ≤ mass R (f i) n := by
    refine ⟨N,fun i _ => ?_⟩
    rw [c.blocks.unit]; exact ha'.le
  let n := Nat.find he
  have hn : n ≤ N := Nat.find_min' he (by
    intro i _
    rw [c.blocks.unit]; exact ha'.le)
  have hb : ∀ i ∈ Icc s t, a ≤ mass R (f i) n := Nat.find_spec he
  refine ⟨n,hn,hb,?_⟩
  have hp : 0 < n := by
    have hm := hb s (mem_Icc.mpr ⟨le_rfl,hst⟩)
    by_contra! hz
    rw [show n = 0 by omega,mass_zero] at hm
    linarith
  have hf := Nat.find_min he (show n-1 < n by omega)
  push Not at hf
  obtain ⟨x,hx,hg⟩ := hf
  have hu := ha.trans (hb x hx)
  have hj := c.jump (f x) (n-1) (by omega) (by rwa [Nat.sub_add_cancel hp])
  have hi := mass_step R (f x) (n-1)
  rw [Nat.sub_add_cancel hp] at hi
  exact ⟨x,hx,by linarith only [hj,hi,hg]⟩

theorem sep_tail (i j : ι) (hl : lo ≤ N) :
    sep R i j N - sep R i j lo ≤ 2*((1-mass R i lo)+(1-mass R j lo)) := by
  have he := sum_le_sum (s := Ico lo N) fun n _ => sepStep_le R i j n
  simp_rw [←mass_step] at he
  rw [stepSum R _ _ hl,←mul_sum,sum_add_distrib,sum_Ico_sub _ hl,sum_Ico_sub _ hl,
    c.blocks.unit,c.blocks.unit] at he
  exact he

end Chain
end Lloyd.Joint
#print axioms Lloyd.Joint.Chain.enter
