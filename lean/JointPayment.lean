import JointSpan
open Finset Real
noncomputable section
namespace Lloyd.Joint

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi : ℕ} {b u g : ℝ}

def cost (R S : ℕ → ι → E) (i : ι) (lo hi : ℕ) :=
  ∑ n ∈ Ico lo hi, charge R S i n

omit [Fintype ι] in
theorem stepSum (R : ℕ → ι → E) (i j : ι) (hl : lo ≤ hi) :
    ∑ n ∈ Ico lo hi, sepStep R i j n = sep R i j hi - sep R i j lo := by
  simp_rw [←sep_step]
  exact sum_Ico_sub _ hl

namespace Blocks
variable (a : Blocks R S N)
include a

omit [Fintype ι] in
theorem sum_errors (i j : ι) (hl : lo ≤ hi) (hN : hi ≤ N) (ht : sep R i j (hi+1) ≤ u) (b : ℝ) :
    ∑ n ∈ Ico lo hi, spanError R S i j b u n ≤
      highRate b * u^2 + 3 * (cost R S i lo hi + cost R S j lo hi) +
      4 * √(u*(cost R S i lo hi + cost R S j lo hi)) := by
  have hd : ∑ n ∈ Ico lo hi, sepStep R i j n ≤ u := by
    rw [stepSum R i j hl]
    linarith only [ht,sep_nn R i j lo,sep_mono R i j (Nat.le_succ hi)]
  have hd' : (∑ n ∈ Ico lo hi, ‖R (n+1) i - R (n+1) j‖^2) ≤ u := by
    have h := sum_Ico_sub (fun n => sep R i j (n+1)) hl
    simp_rw [sep_step] at h
    change ∑ n ∈ Ico lo hi, sepStep R i j (n+1) ≤ u
    exact h.le.trans (by linarith only [ht,sep_nn R i j (lo+1)])
  have hc : ∀ n ∈ Ico lo hi, 0 ≤ pairCost R S i j n := by
    intro n hn
    have hn' := (mem_Ico.mp hn).2.trans_le hN
    exact add_nonneg (a.charge_nn i hn') (a.charge_nn j hn')
  have hm := mixed_sum (D := fun n => ‖R (n+1) i - R (n+1) j‖) hc hd'
  have hcost : ∑ n ∈ Ico lo hi, pairCost R S i j n = cost R S i lo hi + cost R S j lo hi :=
    sum_add_distrib
  rw [hcost] at hm
  simp only [spanError,sum_add_distrib,←mul_sum,hcost]
  have hu := (sep_nn R i j _).trans ht
  linarith only [hm,mul_le_mul_of_nonneg_left hd (mul_nonneg (high_nn b) hu)]



/-- A pair which gains mass H while its squared separation remains
at most u must pay at least g²H²/(336u) on this height interval.
Here g may be the initial separation squared times lowRate b. -/
theorem payment (i j : ι) (hl : lo ≤ hi) (hN : hi ≤ N) (hb : b < 1)
    (hi0 : 1/2 ≤ mass R i lo) (hj0 : 1/2 ≤ mass R j lo)
    (hi1 : mass R i hi ≤ b) (hj1 : mass R j hi ≤ b)
    (ht : sep R i j (hi+1) ≤ u) (hu : u ≤ 1/2)
    (hg : g ≤ lowRate b * sep R i j lo) (hg0 : 0 ≤ g) (hgu : g ≤ u)
    (hdom : 4 * highRate b * u^2 ≤ g * (mass R i hi - mass R i lo)) :
    (g * (mass R i hi - mass R i lo))^2 ≤
      336*u*(cost R S i lo hi + cost R S j lo hi) := by
  have hH := sub_nonneg.mpr (mass_mono R i hl)
  have hc (k : ι) : 0 ≤ cost R S k lo hi :=
    sum_nonneg fun n hn => a.charge_nn k ((mem_Ico.mp hn).2.trans_le hN)
  apply force_payment hg0 hgu hH (add_nonneg (hc i) (hc j)) hdom
  · have h := sum_le_sum (s := Ico lo hi) fun n hn =>
      a.span_step i j hN hb hi0 hj0 hi1 hj1
        ((sep_mono R i j (Nat.le_succ hi)).trans ht) hu hg
        (by linarith only [hgu,hu]) hn
    have hcost : ∑ n ∈ Ico lo hi, pairCost R S i j n = cost R S i lo hi + cost R S j lo hi :=
      sum_add_distrib
    rw [sum_energy hl,sum_add_distrib,←mul_sum,←mul_sum,hcost] at h
    have he := mul_le_mul_of_nonneg_left (a.sum_errors i j hl hN ht b) hH
    have hd : 0 ≤ sepStep R i j lo := sq_nonneg _
    simp only [spanEnergy,remaining,sub_self,zero_mul] at h
    linarith only [h,he,mul_nonneg hH hd]
  linarith only [a.mass_le i hi,mass_nn R i lo]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.payment
