import JointNetUnion
import JointArcTarget
open MeasureTheory Real Filter Topology
noncomputable section
namespace Lloyd.Joint
variable {n d : ℕ} {r L τ : ℝ}

/-- A uniform estimate valid for every sample size and dimension.
The exceptional event allows directions chosen from the full sample. -/
theorem uniform_score (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : r ≤ 1)
    (hL : 1 ≤ L) (hl : 3/r ≤ exp (L^2)) :
    (dataLaw n d).real {X | ¬Arc.Modulus (score X) r (108*r*L)} ≤ 6*exp (-L^2*d) := by
  choose S hs using fun i => sphere_net (d := d) (Cover.rad_pos hr i) ((Cover.rad_le hr i).trans hu)
  have he := Cover.failure hd (Cover.sample_tails hn hd) hr hL hl hs
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans he
  intro X hX hc
  apply hX
  intro x y hx hy hxy
  exact (le_abs_self _).trans (Cover.modulus hr hL hc (score_cont X) hs x hx y hy hxy)

theorem score_log_modulus (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : r ≤ 1) :
    (dataLaw n d).real {X | ¬Arc.Modulus (score X) r (216*r*√(log (exp 1/r)))} ≤
      6*exp (-(d:ℝ)) := by
  let l := log (exp 1/r)
  have he : l = 1 + log (1/r) := by
    unfold l;rw [log_div (exp_pos _).ne' hr.ne',log_exp,log_div one_ne_zero hr.ne',log_one];ring
  have h₁ := log_nonneg (show 1 ≤ 1/r from (le_div_iff₀ hr).mpr (by simpa using hu))
  have h₂ : 1 ≤ l := by linarith only [he,h₁]
  have hp : 0 < l := by linarith
  have hL : 1 ≤ 2*√l := by linarith only [one_le_sqrt.mpr h₂]
  have hsq : (2*√l)^2 = 4*l := by rw [mul_pow,sq_sqrt hp.le];ring
  have hl : 3/r ≤ exp ((2*√l)^2) := by
    rw [←log_le_iff_le_exp (by positivity),log_div (by norm_num) hr.ne',hsq]
    rw [log_div one_ne_zero hr.ne',log_one] at he h₁
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),he,h₁]
  have h := uniform_score hn hd hr hu hL hl
  rw [show 108*r*(2*√l) = 216*r*√l by ring,hsq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg d),Nat.cast_nonneg (α := ℝ) d]))
    (by norm_num))

theorem score_modulus (ht : 0 < τ) :
    ∃ r > (0:ℝ), ∀ n d : ℕ, 0 < n → 0 < d →
      (dataLaw n d).real {X | ¬Arc.Modulus (score X) r τ} ≤ 6*exp (-(d:ℝ)) := by
  let r := min 1 (τ^2/(3*108^2))
  have hr : 0 < r := by unfold r;positivity
  have hu : r ≤ 1 := min_le_left _ _
  have h₁ : 1 ≤ 3/r := (le_div_iff₀ hr).mpr (by linarith)
  have h₂ : 3/r ≤ exp (√(3/r)^2) := by
    rw [sq_sqrt (by positivity)]
    linarith only [add_one_le_exp (3/r)]
  have hb : 108*r*√(3/r) ≤ τ := by
    apply le_of_sq_le_sq _ ht.le
    rw [mul_pow,sq_sqrt (by positivity),show (108*r)^2*(3/r) = 3*108^2*r by field_simp]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 3*108^2)).mp (min_le_right _ _)
  refine ⟨r,hr,?_⟩
  intro n d hn hd
  have h := uniform_score hn hd hr hu (one_le_sqrt.mpr h₁) h₂
  rw [sq_sqrt (by positivity)] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.trans ?_)
  · intro X hX hbad
    exact hX (fun x y hx hy he => (hbad x y hx hy he).trans hb)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg d)])) (by norm_num)

end Lloyd.Joint
#print axioms Lloyd.Joint.uniform_score
#print axioms Lloyd.Joint.score_log_modulus
#print axioms Lloyd.Joint.score_modulus
