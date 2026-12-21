import JointAmortization
open Finset Real
noncomputable section
namespace Lloyd.Joint

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N lo hi : ℕ} {b u g : ℝ}

def pairCost (R S : ℕ → ι → E) (i j : ι) (n : ℕ) := charge R S i n + charge R S j n

def spanEnergy (R : ℕ → ι → E) (i j : ι) (hi : ℕ) (g : ℝ) (n : ℕ) :=
  remaining g (mass R i hi - mass R i n) (sepStep R i j n)

def spanError (R S : ℕ → ι → E) (i j : ι) (b u : ℝ) (n : ℕ) :=
  highRate b * u * sepStep R i j n + 3 * pairCost R S i j n +
    4 * (‖R (n+1) i - R (n+1) j‖ * √(pairCost R S i j n))

theorem high_nn (b : ℝ) : 0 ≤ highRate b := by unfold highRate;positivity

namespace Blocks
variable (a : Blocks R S N)
include a

omit [Fintype ι] in
theorem price_sq (i : ι) {n : ℕ} (hn : n < N) (hi : 1/2 ≤ mass R i n) :
    (‖R n i‖^2)^2 / 2 ≤ charge R S i n := by
  have h := hi.trans (mass_mono R i (Nat.le_succ n))
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (‖R n i‖^2)),(a.charge_parts i hn).1]

theorem span_step (i j : ι) (hN : hi ≤ N) (hb : b < 1)
    (hi0 : 1/2 ≤ mass R i lo) (hj0 : 1/2 ≤ mass R j lo)
    (hi1 : mass R i hi ≤ b) (hj1 : mass R j hi ≤ b)
    (ht : sep R i j hi ≤ u) (hu : u ≤ 1/2)
    (hg : g ≤ lowRate b * sep R i j lo) (hg' : g ≤ 1)
    {n : ℕ} (hn : n ∈ Ico lo hi) :
    spanEnergy R i j hi g n - spanEnergy R i j hi g (n+1) ≤
      (mass R i hi - mass R i lo) * spanError R S i j b u n + 7*pairCost R S i j n := by
  obtain ⟨ha,hn⟩ := mem_Ico.mp hn
  have hn' := hn.trans_le hN
  have hni := hi0.trans (mass_mono R i ha)
  have hnj := hj0.trans (mass_mono R j ha)
  have hbi := (mass_mono R i (Nat.succ_le_of_lt hn)).trans hi1
  have hbj := (mass_mono R j (Nat.succ_le_of_lt hn)).trans hj1
  have hsn := (sep_mono R i j (Nat.succ_le_of_lt hn)).trans ht
  have hb0 := (mass_nn R i hi).trans hi1
  have hpos : 0 ≤ lowRate b := by unfold lowRate;nlinarith
  have h₁ := hg.trans (mul_le_mul_of_nonneg_left
    (sep_mono R i j (ha.trans (Nat.le_succ n))) hpos)
  have h₂ := mul_le_mul_of_nonneg_left hsn (high_nn b)
  have hd : 0 ≤ sepStep R i j n := sq_nonneg _
  have hc : 0 ≤ pairCost R S i j n := add_nonneg (a.charge_nn i hn') (a.charge_nn j hn')
  have hu0 := (sep_nn R i j _).trans ht
  have he : 0 ≤ spanError R S i j b u n := by
    unfold spanError
    have hp := high_nn b
    positivity
  have hstep : sepStep R i j n + g * ‖R n i‖^2 ≤
      sepStep R i j (n+1) + spanError R S i j b u n := by
    unfold spanError pairCost
    linarith only [a.growth i j hn' hb hni hnj hbi hbj (hsn.trans hu),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖R n i‖),
      mul_le_mul_of_nonneg_right h₂ hd]
  have hp := step_price (sq_nonneg _) (sepStep_le R i j n)
    (a.price_sq i hn' hni) (a.price_sq j hn' hnj)
  have hw : ‖R n i‖^2 ≤ mass R i hi - mass R i n := by
    rw [←mass_step]
    linarith only [mass_mono R i (Nat.succ_le_of_lt hn)]
  have hH := sub_le_sub_left (mass_mono R i ha) (mass R i hi)
  have h := amortize hg' hw hH (sq_nonneg _) he hstep hp
  rw [←mass_step R i n,sub_sub_sub_cancel_right] at h
  unfold spanEnergy pairCost
  linarith only [h]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.span_step
