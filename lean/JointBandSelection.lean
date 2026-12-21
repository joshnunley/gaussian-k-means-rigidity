import JointEndpoint
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}
variable {r : ℝ}

namespace Chain
variable (c : Chain R S N f h)
include c

theorem select (hr : 0 < r) (hr' : r ≤ 1/4)
    (hh : h ≤ r^2/256) (hst : s ≤ t) (hend : gram R N (f s) (f t) ≤ 1-16*r) :
    ∃ n u v, n ≤ N ∧ s ≤ u ∧ u ≤ v ∧ v ≤ t ∧ AtBand R f u v n ∧
      (∀ i ∈ Icc u v, mass R (f i) n ≤ 1-r-r/4) ∧ Hit R f (1-r) h u v n := by
  have hp := c.pos
  have hs : h ≤ r/16 := by nlinarith
  obtain ⟨n,hn,hband,x,hx,hx'⟩ := c.enter
    (show 1/2 ≤ 1-2*r by linarith) (by linarith) hst
  have hb : AtBand R f s t n := fun i hi => by linarith only [hband i hi,hr']
  by_cases hu : ∀ i ∈ Icc s t, mass R (f i) n ≤ 1-r-r/2
  · refine ⟨n,s,t,hn,le_rfl,hst,le_rfl,hb,fun i hi => by linarith only [hu i hi,hr],
      Or.inr ⟨s,left_mem_Icc.mpr hst,t,right_mem_Icc.mpr hst,?_⟩⟩
    have he := c.sep_tail (f s) (f t) hn
    have ht : sep R (f s) (f t) N = 2-2*gram R N (f s) (f t) := by
      rw [sep,c.blocks.unit,c.blocks.unit]; ring
    linarith only [he,ht,hend,hband s (left_mem_Icc.mpr hst),hband t (right_mem_Icc.mpr hst),hs,hr]
  push Not at hu
  obtain ⟨y,hy,hy'⟩ := hu
  have hstep (i : ℕ) (_ : i ∈ Ico s t) :
      (mass R (f i) n - mass R (f (i+1)) n)^2 ≤ 4*h^2 :=
    (mass_step_gap R _ _ (c.blocks.mass_le _ _) (c.blocks.mass_le _ _)).trans
      (mul_le_mul_of_nonneg_left ((sep_mono R _ _ hn).trans (c.edge i)) (by norm_num))
  obtain ⟨z,hz,hz',hmid⟩ := interval_crossing (fun i => mass R (f i) n) hstep hp hx hy
    (show mass R (f x) n ≤ 1-r-r/2 by linarith only [hx',hs,hr]) hy'
  have hleft := le_min (mem_Icc.mp hx).1 (mem_Icc.mp hz).1
  have hright := max_le (mem_Icc.mp hx).2 (mem_Icc.mp hz).2
  refine ⟨n,min x z,max x z,hn,hleft,(min_le_left _ _).trans (le_max_left _ _),hright,
    fun i hi => hb i (Icc_subset_Icc hleft hright hi),fun i hi => by linarith only [hmid i hi,hs,hr],
    Or.inr ⟨z,mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩,
      x,mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩,?_⟩⟩
  have hg : r/4 ≤ mass R (f z) n - mass R (f x) n := by
    linarith only [hz',hx',hs,hr]
  have hu := mass_step_gap R (f z) (f x) (c.blocks.mass_le _ n) (c.blocks.mass_le _ _)
  linarith only [pow_le_pow_left₀ (by positivity) hg 2,hu,hh,sq_nonneg r]

variable [Fintype ι]

theorem edge_count (hr : 0 < r) (hr' : r ≤ 1/4) (hh : h ≤ r^2/256)
    (sc : ChainScale (1-r) A)
    (he : ∀ i, 64*(M-gain R S N i) ≤ D 0 * (r/8*h^2))
    (hst : s ≤ t) (hend : gram R N (f s) (f t) ≤ 1-16*r) (hlen : t-s ≤ 2^k) :
    r/8 ≤ A*k*h := by
  obtain ⟨n,u,v,hn,hs,huv,ht,hband,hcap,hit⟩ := c.select hr hr' hh hst hend
  obtain ⟨p,hp,q,_,hbudget⟩ := c.budget sc k u v n huv (by omega) hn hband hit
  have htot := le_of_mul_le_mul_left ((c.blocks.charge_sum (f q)).trans (he (f q))) D_zero_pos
  have hb : cost R S (f q) n N ≤ r/8*h^2 := by
    unfold cost
    rw [sum_Ico_eq_sub _ hn]
    exact (sub_le_self _ (sum_nonneg fun m hm =>
      c.blocks.charge_nn (f q) ((mem_range.mp hm).trans_le hn))).trans htot
  have hh0 := c.pos
  linarith only [hbudget,hcap p hp,(div_le_iff₀ (pow_pos hh0 2)).mpr hb]

end Chain
end Lloyd.Joint
#print axioms Lloyd.Joint.Chain.edge_count
