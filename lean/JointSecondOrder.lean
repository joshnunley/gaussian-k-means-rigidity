import JointTrackUniform
import JointPolarLaw
/-! A lower bound for the sum of absolute projections of the returned fit. The Gaussian part is
kept, and the displacement enters through its correlation with the signs. -/
open MeasureTheory ProbabilityTheory Real Matrix
noncomputable section
namespace Lloyd.Joint
open Access Access.Exposure
open Access (Plan data ip)

theorem ip_abs {n : ℕ} (a b : Fin n → ℝ) {e : ℝ} (he : 0 ≤ e) (ha : ip a a ≤ e^2)
    (hb : ip b b ≤ 1) : |ip a b| ≤ e := by
  refine abs_le_of_sq_le_sq ?_ he
  calc ip a b^2 ≤ ip a a*ip b b := Access.ip_sq_le a b
    _ ≤ e^2*1 := mul_le_mul ha hb (Access.ip_nonneg b) (sq_nonneg e)
    _ = e^2 := mul_one _

theorem phase_support (x y : ℝ) : |x|+phase x*(y-x) ≤ |y| := by
  have h : phase x*y ≤ |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_phase,one_mul]
  have h' : phase x*x = |x| := by
    unfold phase
    split_ifs with hx
    · rw [abs_of_neg hx];ring
    · rw [abs_of_nonneg (not_lt.mp hx),one_mul]
  rw [mul_sub,h']
  linarith

variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ} (ω : Fin n → unitInterval)
  (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (q : Fin r → ℝ)

/-- Gaussian part of the projections of the rows. -/
def lead (a : Fin n) : ℝ := ∑ k ∈ Finset.range ((m+1)*w), (p.c k ⬝ᵥ q)*(ξ k).2 a

/-- Projections of the rows on the returned fit. -/
def seen (a : Fin n) : ℝ :=
  ∑ k ∈ Finset.range ((m+1)*w), (p.c k ⬝ᵥ q)*img (p.machine ω) ξ k a

theorem seen_split
    (h1 : ∀ k < (m+1)*w, p.Active k → rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1) :
    seen p ω ξ q = lead p ξ q +
      (∑ k ∈ Finset.range ((m+1)*w), ((p.c k ⬝ᵥ q)*len (p.machine ω) ξ k) •
        lft (p.machine ω) ξ k -
      stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) ((m+1)*w) (fun k => p.c k ⬝ᵥ q)) := by
  funext a
  simp only [seen,lead,stair,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hA : p.Active k
  · rw [img_eq,h1 k (Finset.mem_range.1 hk) hA,one_smul]
    simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · unfold Plan.Active at hA
    push Not at hA
    rw [p.idle k hA.1 hA.2,zero_dotProduct]
    ring

theorem second_order (hn : 0 < n) (hd : 0 < d) {τ e : ℝ} (hτ : 0 ≤ τ) (he : 0 ≤ e)
    (h1 : ∀ k < (m+1)*w, p.Active k → rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1)
    (h2 : ∀ k < (m+1)*w, ip (√(n:ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a))
      (√(n:ℝ) • lft (p.machine ω) ξ k - fun a => p.φ k (data ω ξ a)) ≤ e^2)
    (h3 : ∀ k < (m+1)*w, lft (p.machine ω) ξ k ≠ 0 → |len (p.machine ω) ξ k - √d| ≤ τ*√d)
    (h4 : stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) ((m+1)*w) (fun k => p.c k ⬝ᵥ q) ⬝ᵥ
      stair (lft (p.machine ω) ξ) (fun k => (ξ k).2) ((m+1)*w) (fun k => p.c k ⬝ᵥ q) ≤ e^2*d)
    (h5 : ∀ k < (m+1)*w, |p.c k ⬝ᵥ q| ≤ 1) :
    (√((n:ℝ)*d))⁻¹*∑ a, |lead p ξ q a| +
      (n:ℝ)⁻¹*∑ a, (∑ k ∈ Finset.range ((m+1)*w), (p.c k ⬝ᵥ q)*p.φ k (data ω ξ a))*
        phase (lead p ξ q a) - (((m+1)*w:ℕ)*(τ+e)+e) ≤
      (√((n:ℝ)*d))⁻¹*∑ a, |seen p ω ξ q a| := by
  set N := (m+1)*w with hN
  set b := lft (p.machine ω) ξ with hb
  set c := len (p.machine ω) ξ with hc
  set t : ℕ → ℝ := fun k => p.c k ⬝ᵥ q with ht
  set G := stair b (fun k => (ξ k).2) N t with hG
  set L := lead p ξ q with hL
  set s : Fin n → ℝ := fun a => phase (L a) with hs
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hrn := Real.sqrt_pos.mpr hn'
  have hrd := Real.sqrt_pos.mpr hd'
  have hnd : √((n:ℝ)*d) = √n*√d := Real.sqrt_mul hn'.le _
  have hss : s ⬝ᵥ s = n := by
    rw [dotProduct,Finset.sum_congr rfl fun a _ => phase_sq (L a)]
    simp
  have hsi : ip s s ≤ 1 := by rw [ip,hss,inv_mul_cancel₀ hn'.ne']
  -- convexity of the absolute value
  have hA : ∑ a, |L a| + s ⬝ᵥ (∑ k ∈ Finset.range N, (t k*c k) • b k - G) ≤
      ∑ a, |seen p ω ξ q a| := by
    rw [dotProduct,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := phase_support (L a) (seen p ω ξ q a)
    rw [seen_split p ω ξ q h1] at h ⊢
    rw [Pi.add_apply,add_sub_cancel_left] at h
    exact h
  -- the removed projections
  have hB : (√((n:ℝ)*d))⁻¹*(s ⬝ᵥ G) ≤ e := by
    have hq : (s ⬝ᵥ G)^2 ≤ (e*√((n:ℝ)*d))^2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s G
      have h' : (s ⬝ᵥ G)^2 ≤ (s ⬝ᵥ s)*(G ⬝ᵥ G) := by
        simpa only [dotProduct,sq] using h
      rw [hss] at h'
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hn'.le]
    have h := abs_le_of_sq_le_sq hq (by positivity)
    rw [inv_mul_le_iff₀ (by positivity),mul_comm]
    exact (abs_le.mp h).2
  -- one direction
  have hD (k : ℕ) (hk : k ∈ Finset.range N) :
      t k*ip (fun a => p.φ k (data ω ξ a)) s - (τ+e) ≤
        (√((n:ℝ)*d))⁻¹*(s ⬝ᵥ ((t k*c k) • b k)) := by
    have hk' := Finset.mem_range.1 hk
    have he₁ : (√((n:ℝ)*d))⁻¹*(s ⬝ᵥ ((t k*c k) • b k)) =
        t k*(c k/√d*ip (√(n:ℝ) • b k) s) := by
      rw [dotProduct_smul,ip,smul_dotProduct,smul_eq_mul,smul_eq_mul,hnd,dotProduct_comm s]
      have : (n:ℝ)⁻¹ = (√n)⁻¹*(√n)⁻¹ := by
        rw [←mul_inv,Real.mul_self_sqrt hn'.le]
      rw [this]
      field_simp
    have hu : |ip (√(n:ℝ) • b k) s| ≤ 1 := by
      refine ip_abs _ _ zero_le_one ?_ hsi
      rw [ip_smul_self,Real.sq_sqrt hn'.le,ip,mul_inv_cancel_left₀ hn'.ne',one_pow]
      exact (lft_unit (p.machine ω) ξ k).le_one
    have hv : |ip (√(n:ℝ) • b k) s - ip (fun a => p.φ k (data ω ξ a)) s| ≤ e := by
      rw [←ip_sub_left]
      exact ip_abs _ _ he (h2 k hk') hsi
    have hw : |c k/√d*ip (√(n:ℝ) • b k) s - ip (√(n:ℝ) • b k) s| ≤ τ := by
      by_cases h0 : b k = 0
      · rw [h0,smul_zero]
        simp only [ip,zero_dotProduct,mul_zero,sub_zero,abs_zero]
        exact hτ
      · have h := h3 k hk' h0
        have hz : c k/√d*ip (√(n:ℝ) • b k) s - ip (√(n:ℝ) • b k) s =
            (c k-√d)/√d*ip (√(n:ℝ) • b k) s := by field_simp
        rw [hz,abs_mul,abs_div,abs_of_pos hrd]
        calc |c k-√d|/√d*|ip (√(n:ℝ) • b k) s| ≤ τ*1 := by
              refine mul_le_mul ?_ hu (abs_nonneg _) hτ
              rwa [div_le_iff₀ hrd]
          _ = τ := mul_one _
    rw [he₁]
    have hx : |c k/√d*ip (√(n:ℝ) • b k) s - ip (fun a => p.φ k (data ω ξ a)) s| ≤ τ+e := by
      have := abs_add_le (c k/√d*ip (√(n:ℝ) • b k) s - ip (√(n:ℝ) • b k) s)
        (ip (√(n:ℝ) • b k) s - ip (fun a => p.φ k (data ω ξ a)) s)
      rw [sub_add_sub_cancel] at this
      linarith
    have hy : |t k*(c k/√d*ip (√(n:ℝ) • b k) s) - t k*ip (fun a => p.φ k (data ω ξ a)) s| ≤
        τ+e := by
      rw [←mul_sub,abs_mul]
      calc |t k| * |c k/√d*ip (√(n:ℝ) • b k) s - ip (fun a => p.φ k (data ω ξ a)) s| ≤
            1*(τ+e) := mul_le_mul (h5 k hk') hx (abs_nonneg _) zero_le_one
        _ = τ+e := one_mul _
    linarith [(abs_le.mp hy).1]
  have hE := Finset.sum_le_sum hD
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum,
    ←dotProduct_sum] at hE
  have hF : (n:ℝ)⁻¹*∑ a, (∑ k ∈ Finset.range N, t k*p.φ k (data ω ξ a))*phase (L a) =
      ∑ k ∈ Finset.range N, t k*ip (fun a => p.φ k (data ω ξ a)) s := by
    simp_rw [ip,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [hs];ring
  have hH := mul_le_mul_of_nonneg_left hA (show 0 ≤ (√((n:ℝ)*d))⁻¹ by positivity)
  rw [mul_add,dotProduct_sub,mul_sub] at hH
  rw [hF]
  linarith

end Lloyd.Joint
#print axioms Lloyd.Joint.second_order
