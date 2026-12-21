import JointAbsIdentity
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {v w : E}

def chi (q : ℝ) := scaleK * (√(1-q^2) - 1) + q*K q

theorem center_sq : center^2 = scaleK := sq_sqrt scaleK_pos.le

def centered (v z : E) := |⟪v,z⟫| - center

theorem centered_int (v : E) : Integrable (centered v) (stdGaussian E) :=
  (proj_mgf v).integrable.abs.sub (integrable_const _)

theorem centered_prod_int (v w : E) :
    Integrable (fun z => centered v z * centered w z) (stdGaussian E) := by
  have h (u : E) : MemLp (centered u) 2 (stdGaussian E) := by
    have hm : MemLp (fun z => ⟪u,z⟫) 2 (stdGaussian E) := by
      simpa only [ENNReal.coe_ofNat] using (proj_mgf u).memLp 2
    exact hm.norm.sub (memLp_const _)
  exact (h v).integrable_mul (h w)

theorem centered_zero (hv : ‖v‖ = 1) :
    (∫ z, centered v z ∂stdGaussian E) = 0 := by
  unfold centered
  rw [integral_sub (proj_mgf v).integrable.abs (integrable_const _),abs_mean hv]
  simp

theorem abs_pair (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ z, |⟪v,z⟫| * |⟪w,z⟫| ∂stdGaussian E) = chi ⟪v,w⟫ + center^2 := by
  have hq := abs_real_inner_le_norm v w
  rw [hv,hw,mul_one] at hq
  let q := ⟪v,w⟫
  let s := √(1-q^2)
  have h : q^2+s^2 = 1 := by
    have h₁ : q^2 ≤ 1 := by simpa [q] using pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [show s^2 = 1-q^2 from sq_sqrt (sub_nonneg.mpr h₁),add_sub_cancel]
  have a := signal_proj v w
  rw [hv,hw,one_pow] at a
  have b := Absolute.paired q s
  rw [h] at b
  refine (a.transfer b (fun z => |z.1| * |z.2|) (by fun_prop)).trans ?_
  rw [Absolute.pair_abs q s (sqrt_nonneg _) h hq,center_sq]
  unfold s q chi;ring

theorem chi_cov (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ z, centered v z * centered w z ∂stdGaussian E) = chi ⟪v,w⟫ := by
  have hi : Integrable (fun z => |⟪v,z⟫| * |⟪w,z⟫|) (stdGaussian E) := by
    simpa only [abs_mul] using (projection_integrable v w).abs
  have hj := (proj_mgf v).integrable.abs.mul_const center
  have hk := (proj_mgf w).integrable.abs.const_mul center
  have he (z : E) : centered v z * centered w z =
      (|⟪v,z⟫| * |⟪w,z⟫| - |⟪v,z⟫| * center) - (center * |⟪w,z⟫| - center^2) := by
    unfold centered;ring
  have ht := integral_sub (hi.sub hj) (hk.sub (integrable_const (center^2)))
  simp only [Pi.sub_apply] at ht
  simp_rw [he]
  rw [ht,integral_sub hi hj,integral_sub hk (integrable_const _),abs_pair hv hw,
    integral_mul_const,integral_const_mul,abs_mean hv,abs_mean hw,integral_const,
    probReal_univ,one_smul]
  ring

end Lloyd.Joint
#print axioms Lloyd.Joint.chi_cov
