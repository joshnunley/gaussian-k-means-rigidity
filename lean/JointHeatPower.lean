import JointHeatLeaf
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat

def coeff (p z : ℝ) := p*z^(p-1)

theorem coeff_pos (hp : 0 < p) {z : ℝ} (hz : 0 < z) : 0 < coeff p z :=
  mul_pos hp (rpow_pos_of_pos hz _)

theorem coeff_mul {z : ℝ} (hz : 0 < z) (p : ℝ) : coeff p z * z = p*z^p := by
  rw [coeff,rpow_sub_one hz.ne',mul_assoc,div_mul_cancel₀ _ hz.ne']

theorem coeff_deriv {f : ℝ → ℝ} {r z : ℝ} (h : HasDerivAt f z r)
    (hf : 0 < f r) (p : ℝ) :
    HasDerivAt (fun s => coeff p (f s)) (coeff p (f r)*(p-1)*z/f r) r := by
  convert! (h.rpow_const (p := p-1) (.inl hf.ne')).const_mul p using 1
  rw [rpow_sub_one hf.ne' (p-1),coeff]
  ring

def adjust (p f h g k : ℝ) := h+(p-1)*g*k/f

theorem adjust_bound {f h g k C a : ℝ} (hf : 0 < f) (ha : 0 ≤ a)
    (hg : |g| ≤ a*f) (hk : |k| ≤ a*f) (hh : |h| ≤ C*f) (p : ℝ) :
    |adjust p f h g k| ≤ (C+|p-1| *a^2)*f := by
  rw [adjust,add_mul]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_div,abs_mul,abs_mul,abs_of_pos hf,div_le_iff₀ hf]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (abs_nonneg _)) hk (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

variable (F : Flow κ a)

theorem Flow.power_grad (p : ℝ) (i : κ) (t : ℝ) (x y : κ → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => coeff p (F.f t (x+s • y))*F.g i t (x+s • y))
      (∑ j, coeff p (F.f t (x+r • y))*adjust p (F.f t (x+r • y)) (F.H i j t (x+r • y))
        (F.g i t (x+r • y)) (F.g j t (x+r • y))*y j) r := by
  convert! (coeff_deriv (F.shift t x y r) (F.pos t _) p).mul (F.grad i t x y r) using 1
  simp only [mul_sum,Finset.sum_div,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold adjust
  ring

end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.power_grad
