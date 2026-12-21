import JointGrowth
open Finset Real
noncomputable section
namespace Lloyd.Joint

/-- Weighting by the unspent mass makes the end effects telescope.
There is no selection of a last small step. -/
def remaining (g w d : ℝ) := w*d + g/2 * w^2

theorem amortize {g w x d e f c H : ℝ} (hg : g ≤ 1)
    (hw : x ≤ w) (hH : w ≤ H) (hx : 0 ≤ x) (hf : 0 ≤ f)
    (hstep : d + g*x ≤ e + f) (hcost : x*d + x^2/2 ≤ 7*c) :
    remaining g w d ≤ remaining g (w-x) e + H*f + 7*c := by
  have h := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hw)
  have h' := mul_le_mul_of_nonneg_right (show w-x ≤ H by linarith) hf
  unfold remaining
  linarith only [h,h',hcost,mul_le_mul_of_nonneg_right hg (sq_nonneg x)]

theorem step_price {x y d c e : ℝ} (hx : 0 ≤ x) (hd : d ≤ 2*(x+y))
    (hc : x^2/2 ≤ c) (he : y^2/2 ≤ e) : x*d+x^2/2 ≤ 7*(c+e) := by
  linarith only [mul_le_mul_of_nonneg_left hd hx,hc,he,sq_nonneg (x-y),sq_nonneg y]

theorem sum_energy {lo hi : ℕ} {s : ℕ → ℝ} (hl : lo ≤ hi) :
    (∑ i ∈ Ico lo hi, (s i - s (i+1))) = s lo - s hi := by
  simpa only [sum_sub_distrib,neg_sub] using
    congrArg Neg.neg (sum_Ico_sub s hl) |>.trans (neg_sub _ _)

theorem mixed_sum {I : Finset ℕ} {D C : ℕ → ℝ} {u : ℝ}
    (hc : ∀ n ∈ I, 0 ≤ C n) (hd : ∑ n ∈ I, D n ^ 2 ≤ u) :
    ∑ n ∈ I, D n * √(C n) ≤ √(u*(∑ n ∈ I, C n)) := by
  apply le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq I D (fun n => √(C n))
  rw [sum_congr rfl (fun n hn => sq_sqrt (hc n hn))] at h
  exact h.trans (mul_le_mul_of_nonneg_right hd (sum_nonneg hc))

theorem force_payment {g H C u p : ℝ}
    (hg : 0 ≤ g) (hgu : g ≤ u) (hH : 0 ≤ H) (hc : 0 ≤ C)
    (hdom : 4*p*u^2 ≤ g*H)
    (h : g/2 * H^2 ≤ H*(p*u^2+3*C+4*√(u*C)) + 7*C)
    (h1 : H ≤ 1) :
    (g*H)^2 ≤ 336*u*C := by
  have hu := hg.trans hgu
  have h' : g*H^2 ≤ 40*C+16*H*√(u*C) := by
    linarith only [h,mul_le_mul_of_nonneg_right hdom hH,
      mul_le_mul_of_nonneg_right h1 hc]
  have h'' := mul_le_mul_of_nonneg_left h' hg
  have hs := sq_nonneg (g*H-16*√(u*C))
  linarith only [h'',hs,sq_sqrt (mul_nonneg hu hc),mul_le_mul_of_nonneg_right hgu hc]

end Lloyd.Joint
#print axioms Lloyd.Joint.force_payment
