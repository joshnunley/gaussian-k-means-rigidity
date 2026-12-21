import JointStop
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}

namespace Obstruction
variable [Fintype ι]
variable (o : Obstruction R S N f b h A M₀ k s t lo)
include o

theorem far_costly (hs : s ≤ u) (ht : v ≤ t)
    (w : Stop R S N f b h A M₀ lo u v n L)
    {d : ℝ} (hd : 0 ≤ d) (hmin : A*h^3/16 ≤ d^2*L)
    (x : ℕ) (hx : x ∈ Icc u v) (y : ℕ) (hy : y ∈ Icc u v)
    (hfar : d/64 ≤ sep R (f x) (f y) lo) :
    8192 * L * h^2 ≤ cost R S (f x) lo n + cost R S (f y) lo n := by
  obtain ⟨hl,_,hn⟩ := o.rise_bounds hs ht w
  have sub := Icc_subset_Icc hs ht
  have hm : lo ≤ n-2 := by omega
  have hm' : n-2 ≤ n := by omega
  have hmN := hm'.trans w.upper
  have hh := o.chain.pos
  have hb (z : ℕ) (hz : z ∈ Icc u v) : mass R (f z) (n-2) ≤ b :=
    le_of_not_ge fun he => w.before _ hm (by omega) (Or.inl ⟨z,hz,he⟩)
  have ht' : sep R (f x) (f y) (n-2+1) ≤ h :=
    le_of_not_ge fun he => w.before _ (by omega : lo ≤ n-2+1) (by omega)
      (Or.inr ⟨x,hx,y,hy,he⟩)
  have hp := low_rate_pos o.scale.band o.scale.top
  have hle : lowRate b ≤ 1 := by unfold lowRate;nlinarith [sq_nonneg b]
  have hg : lowRate b * (d/64) ≤ h := by
    have ht0 := (sep_mono R (f x) (f y)
      (show lo ≤ n-2+1 by omega)).trans ht'
    exact (mul_le_of_le_one_left (by positivity) hle).trans (hfar.trans ht0)
  have he := o.scale.pressure hh hd hl hmin (o.growth_all hs ht w x hx)
  have pay := o.chain.blocks.payment (f x) (f y) hm hmN o.scale.top
    (o.band x (sub hx)) (o.band y (sub hy)) (hb x hx) (hb y hy)
    ht' o.chain.small (mul_le_mul_of_nonneg_left hfar hp.le) (by positivity) hg he.1
  exact (le_of_mul_le_mul_left (he.2.trans pay) (by positivity : 0 < 336*h)).trans
    (add_le_add (o.chain.cost_mono _ hm hm' w.upper) (o.chain.cost_mono _ hm hm' w.upper))

theorem cut (hs : s ≤ u) (huv : u ≤ v) (ht : v ≤ t)
    (w : Stop R S N f b h A M₀ lo u v n L)
    (hmin : A*h^3/16 ≤ (sep R (f u) (f v) lo)^2*L) :
    ∃ x y, u ≤ x ∧ x ≤ y ∧ y ≤ v ∧ y-x < v-u ∧
      sep R (f u) (f v) lo / 64 ≤ sep R (f x) (f y) lo ∧
      ∀ z ∈ Icc x y, 4096*L*h^2 ≤ cost R S (f z) lo n := by
  let d := fun x y : ℕ => sep R (f x) (f y) lo
  let cheap := fun z => cost R S (f z) lo n < 4096*L*h^2
  have hh := o.chain.pos
  obtain ⟨hl,hl',_⟩ := o.rise_bounds hs ht w
  have hd := sep_nn R (f u) (f v) lo
  have hh' := o.scale.step_small hh o.chain.small hd hl' hmin
  have hd' : 0 < d u v := by unfold d;linarith only [hh',pow_pos hh 2]
  have hs' : ∀ i, u ≤ i → i < v → d i (i+1) ≤ d u v / 64 :=
    fun i _ _ => ((sep_mono R _ _ o.start).trans (o.chain.edge i)).trans hh'
  have he : ∃ i ∈ Icc u v, cheap i := by
    obtain ⟨q,hq,hcost⟩ := w.witness
    refine ⟨q,hq,?_⟩
    have ha : 0 < A*h := lt_of_lt_of_le (by positivity)
      (mul_le_mul_of_nonneg_right o.scale.large hh.le)
    have he := (div_lt_iff₀ (pow_pos hh 2)).mp
      (show cost R S (f q) lo n/h^2 < L by linarith only [ha,hcost])
    unfold cheap
    linarith only [he,mul_pos (ha.trans hl) (pow_pos hh 2)]
  have hclose : ∀ i ∈ Icc u v, ∀ j ∈ Icc u v, cheap i → cheap j → d i j < d u v/64 := by
    intro i hi j hj hi' hj'
    by_contra! hf
    have hc := o.far_costly hs ht w hd hmin i hi j hj hf
    unfold cheap at hi' hj'
    linarith only [hc,hi',hj']
  obtain ⟨x,y,hx,hxy,hy,hlen,hsep,hpay⟩ := chain_cut (d := d)
    (fun _ _ _ => sep_triangle R _ _ _ lo) (fun _ => sep_self R _ lo) huv hd' hs' cheap he hclose
  exact ⟨x,y,hx,hxy,hy,hlen,hsep,fun z hz => le_of_not_gt (hpay z hz)⟩

end Obstruction
end Lloyd.Joint
#print axioms Lloyd.Joint.Obstruction.cut
