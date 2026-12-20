import ScoreSupport
import DistinctSites
import FaceAction
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {A : ι → E}

def pay (A : ι → E) (i : ι) (b : E) := cellLinear A i b - cellMass A i * (‖b‖^2/2)

theorem pay_integral (A : ι → E) (i : ι) (b : E) :
    pay A i b = (∫ x in win A i 0, kernel x * score b x) / normalizer E := by
  simp only [pay,cellLinear,cellMass,probG,score,mul_sub]
  rw [integral_sub (kernel_inner_int _).integrableOn (kernel_int.mul_const _).integrableOn,
    integral_mul_const,div_mul_eq_mul_div,← sub_div,amount]

theorem linear_along (A : ι → E) (i : ι) (a b : E) (t : ℝ) :
    cellLinear A i (a+t • b) = cellLinear A i a + t * cellLinear A i b := by
  have hi := (kernel_inner_int a).integrableOn (s:=win A i 0)
  have hj := ((kernel_inner_int b).const_mul t).integrableOn (s:=win A i 0)
  simp only [cellLinear,inner_add_left,real_inner_smul_left,mul_add,
    mul_left_comm (kernel _) t]
  rw [integral_add hi hj,integral_const_mul]
  ring

theorem pay_deriv (A : ι → E) (i : ι) (u : E) :
    HasDerivAt (fun t : ℝ => pay A i (A i + t • u))
      (cellLinear A i u - cellMass A i * ⟪u,A i⟫) 0 := by
  have he (t : ℝ) : pay A i (A i+t • u) =
      pay A i (A i) + t*(cellLinear A i u - cellMass A i * ⟪u,A i⟫) -
        t^2*(cellMass A i*‖u‖^2/2) := by
    rw [pay,pay,linear_along,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,real_inner_comm u]
    ring
  simp_rw [he]
  have ht := hasDerivAt_id' (0:ℝ)
  simpa [Pi.sub_def] using
    (((ht.mul_const (cellLinear A i u - cellMass A i * ⟪u,A i⟫)).const_add (pay A i (A i))).sub
      ((ht.pow 2).mul_const (cellMass A i*‖u‖^2/2)))

variable [Fintype ι] [Nonempty ι]

theorem pay_lower (ha : Function.Injective A) (C : ι → E) :
    ∑ i, pay A i (C i) ≤ gain C := by
  simp_rw [pay_integral]
  exact fixed_cells ha C

theorem pay_tight (ha : Function.Injective A) :
    ∑ i, pay A i (A i) = gain A := by
  simp_rw [pay_integral]
  exact fixed_tight ha

theorem pay_local (ha : Function.Injective A) (hm : IsLocalMax gain A) (i : ι) :
    IsLocalMax (pay A i) (A i) := by
  classical
  have ht : Tendsto (Function.update A i) (𝓝 (A i)) (𝓝 A) := by
    simpa only [Function.update_eq_self] using (update_cont A i).continuousAt (x:=A i) |>.tendsto
  filter_upwards [ht.eventually hm] with b hb
  have he := (pay_lower ha (Function.update A i b)).trans hb
  rw [← pay_tight ha,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => pay A j (A j)) (Finset.mem_univ i),
    Function.update_self] at he
  have h : ∑ k ∈ Finset.univ.erase i, pay A k (Function.update A i b k) =
      ∑ k ∈ Finset.univ.erase i, pay A k (A k) := Finset.sum_congr rfl fun k hk =>
    by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [h] at he
  exact (add_le_add_iff_right _).mp he

theorem local_centroid (ha : Function.Injective A) (hm : IsLocalMax gain A) :
    Centroidal A := by
  intro i u
  have ht : Tendsto (fun t : ℝ => A i+t • u) (𝓝 0) (𝓝 (A i)) := by
    have h : Continuous (fun t : ℝ => A i + t • u) := by fun_prop
    simpa only [zero_smul,add_zero] using h.continuousAt (x:=0) |>.tendsto
  have hx : IsLocalMax (fun t : ℝ => pay A i (A i + t • u)) 0 := by
    simp only [IsLocalMax,IsMaxFilter,zero_smul,add_zero]
    exact ht.eventually (pay_local ha hm i)
  have he := sub_eq_zero.mp (hx.hasDerivAt_eq_zero (pay_deriv A i u))
  rw [cellLinear,cellMass,probG,div_mul_eq_mul_div] at he
  exact (div_left_inj' (normalizer_pos _).ne').mp he

end Lloyd.Geometry
#print axioms Lloyd.Geometry.local_centroid
