import JointHeatPower
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Lloyd.Joint.Absolute
noncomputable section
namespace Lloyd.Joint.Trial
variable {κ : Type} [Fintype κ] {a b p t : ℝ} {x y : κ → ℝ}
namespace Heat

namespace Flow
variable (F : Flow κ a)

theorem pow_growth (hp : 0 < p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t x, (F.f t x)^p ≤ A*exp (B*‖x‖) := by
  obtain ⟨A,B,hA,hB,h⟩ := F.growth
  refine ⟨A^p,B*p,by positivity,by positivity,fun t x => ?_⟩
  refine (rpow_le_rpow (F.pos t x).le (h t x) hp.le).trans_eq ?_
  rw [mul_rpow hA (exp_pos _).le,←exp_mul]
  congr 2
  ring

theorem coeff_bound (hp : 0 < p) {z h C : ℝ}
    (hz : 0 < z) (hh : |h| ≤ C*z) : |coeff p z*h| ≤ C*p*z^p := by
  rw [abs_mul,abs_of_pos (coeff_pos hp hz)]
  refine (mul_le_mul_of_nonneg_left hh (coeff_pos hp hz).le).trans_eq ?_
  rw [mul_left_comm,coeff_mul hz,mul_assoc]

def raise (ha : 0 < a) (hp : 0 < p) : Flow κ (p*a) where
  f t x := (F.f t x)^p
  T t x := coeff p (F.f t x)*F.T t x
  g i t x := coeff p (F.f t x)*F.g i t x
  H i j t x := coeff p (F.f t x)*adjust p (F.f t x) (F.H i j t x) (F.g i t x) (F.g j t x)
  pos t x := rpow_pos_of_pos (F.pos t x) _
  nonneg i t x := mul_nonneg (coeff_pos hp (F.pos t x)).le (F.nonneg _ _ _)
  total t x := by rw [←mul_sum,F.total,mul_left_comm,coeff_mul (F.pos t x)];ring
  cf := F.cf.rpow_const (fun _ => .inl (F.pos _ _).ne')
  cT := (continuous_const.mul
    (F.cf.rpow_const (fun _ => .inl (F.pos _ _).ne'))).mul F.cT
  cg i := (continuous_const.mul
    (F.cf.rpow_const (fun _ => .inl (F.pos _ _).ne'))).mul (F.cg i)
  cH i j := (continuous_const.mul
    (F.cf.rpow_const (fun _ => .inl (F.pos _ _).ne'))).mul ((F.cH i j).add
    ((((continuous_const.mul (F.cg i)).mul (F.cg j))).div F.cf (fun _ => (F.pos _ _).ne')))
  time x u v t := by
    convert! (F.time x u v t).rpow_const (p := p) (.inl (F.pos _ _).ne') using 1
    simp only [coeff,mul_assoc,←mul_sum]
    ring
  shift t x y r := by
    convert! (F.shift t x y r).rpow_const (p := p) (.inl (F.pos _ _).ne') using 1
    simp only [coeff,mul_assoc,←mul_sum]
    ring
  grad i t x y r := F.power_grad p i t x y r
  growth := F.pow_growth hp
  tbound := by
    obtain ⟨C,hC,h⟩ := F.tbound
    exact ⟨C*p,by positivity,fun t x => coeff_bound hp (F.pos _ _) (h t x)⟩
  hbound := by
    obtain ⟨C,hC,h⟩ := F.hbound
    exact ⟨(C+|p-1| *a^2)*p,by positivity,fun i j t x => coeff_bound hp (F.pos _ _)
      (adjust_bound (F.pos _ _) ha.le (F.gb i t x) (F.gb j t x) (h i j t x) p)⟩

end Flow
end Heat
end Lloyd.Joint.Trial
#print axioms Lloyd.Joint.Trial.Heat.Flow.raise
