import JointSeparation
import JointBand

open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

def lowRate (b : ℝ) := (1-b^2)/16
def highRate (b : ℝ) := 4/(1-b^2)^2

theorem growth_algebra {t x u y d r l h : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (he : d = x+u-2*y)
    (hl : l*t ≤ 1-r) (hh : 1-r ≤ h*t) (hr : r ≤ 1) :
    d+l*t*x-h*t*d ≤ x+u-2*r*y := by
  linarith only [mul_le_mul_of_nonneg_right hl hx,
    mul_le_mul_of_nonneg_right hh hd,
    mul_nonneg (sub_nonneg.mpr hr) hu,he,congrArg (fun z : ℝ => r*z) he]

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R S : ℕ → ι → E} {N : ℕ} {b : ℝ}

namespace Blocks
variable (a : Blocks R S N)
include a

omit [Fintype ι] a in
theorem cross_band (i j : ι) (n : ℕ)
    (hi : 1/2 ≤ mass R i n) (hj : 1/2 ≤ mass R j n)
    (h : sep R i j n ≤ 1/2) (hi' : mass R i n ≤ b) (hj' : mass R j n ≤ b) :
    0 ≤ gram R n i j ∧ gram R n i j ≤ b := by
  have hp := sep_nn R i j n
  unfold sep at h hp
  constructor <;> linarith

omit [Fintype ι] in
theorem predicted_cross (i j : ι) {n : ℕ} (hn : n < N)
    (hy : 0 ≤ gram R (n+1) i j) (hy' : gram R (n+1) i j < 1)
    (hz : 0 ≤ gram R n i j) (hz' : gram R n i j < 1) :
    ⟪target R S i n,target R S j n⟫ ≤
      ratio (mass R i (n+1)) (mass R j (n+1)) (gram R (n+1) i j) * ⟪R n i,R n j⟫ := by
  rw [target,target,real_inner_smul_left,real_inner_smul_right,a.kernel n hn,
    ratio,if_neg hy'.ne,← gram_step]
  have hh := mul_le_mul_of_nonneg_left (kernel_support hy hy' hz hz')
    (mul_nonneg (weight_nn (mass R i (n+1))) (weight_nn (mass R j (n+1))))
  linarith only [hh]

theorem drift (i j : ι) {n : ℕ} (hn : n < N)
    (hb : b < 1)
    (hi : 1/2 ≤ mass R i n) (hj : 1/2 ≤ mass R j n)
    (hi' : mass R i (n+1) ≤ b) (hj' : mass R j (n+1) ≤ b)
    (ht : sep R i j (n+1) ≤ 1/2) :
    sepStep R i j n + lowRate b * sep R i j (n+1) * ‖R n i‖^2 -
      highRate b * sep R i j (n+1) * sepStep R i j n ≤
    ‖target R S i n-target R S j n‖^2 + charge R S i n + charge R S j n := by
  have hmi := mass_mono R i (Nat.le_succ n)
  have hmj := mass_mono R j (Nat.le_succ n)
  have hy := cross_band (R := R) i j (n+1) (hi.trans hmi) (hj.trans hmj) ht hi' hj'
  have hz := cross_band (R := R) i j n hi hj ((sep_mono R i j (Nat.le_succ n)).trans ht)
    (hmi.trans hi') (hmj.trans hj')
  have hc := a.predicted_cross i j hn hy.1 (hy.2.trans_lt hb) hz.1 (hz.2.trans_lt hb)
  have hs : gram R (n+1) i j ^ 2 ≤ mass R i (n+1)*mass R j (n+1) :=
    (a.path.psd _).entries (a.path.sym _) i j
  have hr := ratio_law (mass_nn R i _) (hi'.trans hb.le) (mass_nn R j _)
    (hj'.trans hb.le) hy.1 (hy.2.trans hb.le) hs
  have hl := (ratio_gap (mass_nn R i _) (hi'.trans hb.le) hy.1 (hy.2.trans hb.le) hs hr).1
  have hh := band_control (hi.trans hmi) hi' (hj.trans hmj) hj' hb hy.1 hs hr
  have he : sepStep R i j n = ‖R n i‖^2+‖R n j‖^2-2*⟪R n i,R n j⟫ := by
    rw [sepStep,norm_sub_sq_real];ring
  have hg := growth_algebra (sq_nonneg _) (sq_nonneg _) (show 0 ≤ sepStep R i j n from
    sq_nonneg _) he hh.1 hh.2 hl
  rw [norm_sub_sq_real]
  unfold lowRate highRate sep
  linarith only [hg,hc,(a.charge_parts i hn).2.1,(a.charge_parts j hn).2.1]

/-- Quantitative growth of the separation of a pair in a mass band.
The last two terms use only the charges of those same columns. -/
theorem growth (i j : ι) {n : ℕ} (hn : n < N)
    (hb : b < 1)
    (hi : 1/2 ≤ mass R i n) (hj : 1/2 ≤ mass R j n)
    (hi' : mass R i (n+1) ≤ b) (hj' : mass R j (n+1) ≤ b)
    (ht : sep R i j (n+1) ≤ 1/2) :
    sepStep R i j n + lowRate b * sep R i j (n+1) * ‖R n i‖^2 ≤
    sepStep R i j (n+1) + highRate b * sep R i j (n+1) * sepStep R i j n +
      3*(charge R S i n + charge R S j n) +
      4*‖R (n+1) i - R (n+1) j‖*√(charge R S i n + charge R S j n) := by
  have h := a.drift i j hn hb hi hj hi' hj' ht
  have he := noisy_sq (R (n+1) i) (R (n+1) j) (target R S i n) (target R S j n)
    (add_le_add (a.charge_parts i hn).2.2 (a.charge_parts j hn).2.2)
  unfold sepStep at *
  linarith only [h,he]

end Blocks
end Lloyd.Joint
#print axioms Lloyd.Joint.Blocks.growth
