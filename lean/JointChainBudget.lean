import JointDescent
open Finset
noncomputable section
namespace Lloyd.Joint
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi n k : ℕ} {b A h M₀ L : ℝ}
variable {f : ℕ → ι} {s t u v : ℕ}

namespace Chain
variable (c : Chain R S N f h)
include c

theorem edge_close (hs : lo ≤ N) (huv : u ≤ v) (h1 : v-u ≤ 1) :
    sep R (f u) (f v) lo < h := by
  have hh := c.pos
  rcases huv.eq_or_lt with hl|hl
  · rw [hl,sep_self];exact hh
  rw [show v = u+1 by omega]
  exact ((sep_mono R _ _ hs).trans (c.edge u)).trans_lt
    (by nlinarith only [hh,c.small])

theorem no_pair_single (hs : lo ≤ N) (hlen : t-s ≤ 1)
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) : sep R (f u) (f v) lo < h := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with hl|hl
  · exact c.edge_close hs hl (by omega)
  rw [sep_symm]
  exact c.edge_close hs hl (by omega)

variable [Fintype ι]

/-- Dyadic chain estimate. At a first separation at least √h, a
chain of at most 2^k edges must have already reached the top of the
band to within A k h plus the largest remaining cost divided by h². -/
theorem budget (sc : ChainScale b A) (k : ℕ) : Budget R S N f b h A k := by
  induction k with
  | zero =>
    intro s t lo hst hlen hl _ hit
    rw [pow_zero] at hlen
    rcases hit with ⟨p,hp,hb⟩|⟨u,hu,v,hv,hsep⟩
    · refine ⟨p,hp,p,hp,?_⟩
      simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
      exact hb.trans (le_add_of_nonneg_right
        (div_nonneg (c.cost_nn (f p) lo le_rfl) (sq_nonneg h)))
    exact ((c.no_pair_single hl hlen hu hv).not_ge hsep).elim
  | succ k ih =>
    intro s t lo hst hlen hl band hit
    have ha : 0 ≤ A := by linarith only [sc.large]
    have hh := c.pos
    rcases hit with ⟨p,hp,hb⟩|⟨u,hu,v,hv,hsep⟩
    · exact ⟨p,hp,p,hp,hb.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (div_nonneg (c.cost_nn (f p) lo le_rfl) (sq_nonneg h))))⟩
    by_contra! hf
    obtain ⟨z,hz,hm⟩ := exists_max_image (Icc s t) (fun x => mass R (f x) lo)
      ⟨s,mem_Icc.mpr ⟨le_rfl,hst⟩⟩
    have o : Obstruction R S N f b h A (mass R (f z) lo) k s t lo := by
      refine ⟨c,sc,hl,band,hm,?_,ih⟩
      intro q hq
      simpa only [Nat.cast_succ] using hf z hz q hq
    exact (o.no_hit_pair hlen hu hv).not_ge hsep

end Chain
end Lloyd.Joint
#print axioms Lloyd.Joint.Chain.budget
