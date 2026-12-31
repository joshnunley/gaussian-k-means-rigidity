import JointChord
import JointDualLast
open Real Finset Matrix Filter Topology
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint

theorem slopeK_uniform {c θ : ℝ} (hc : c < 1) (hθ : 0 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ c → |y| ≤ c → |x-y| < ρ → |slopeK x-slopeK y| < θ := by
  have hcont : ContinuousOn slopeK (Set.Icc (-c) c) := by
    intro x hx
    have h := inner_pos ((abs_le.mpr hx).trans_lt hc)
    exact ContinuousAt.continuousWithinAt (continuousAt_const.div
      (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) (sqrt_pos_of_pos h).ne')
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) θ hθ
  exact ⟨ρ,hρ,fun x y hx hy hd => h x (abs_le.mp hx) y (abs_le.mp hy) hd⟩

/-- Equal pieces of a short chord have nearly equal increments. -/
theorem even_steps {c θ q x : ℝ} (hc : c < 1) (hq : |q| ≤ c) (hx : |q+x| ≤ c)
    (hθ : ∀ y, |y| ≤ c → |y-q| ≤ |x| → |slopeK y-slopeK q| ≤ θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : |K (q+t*x)-K (q+s*x)-(t-s)*(K (q+x)-K q)| ≤ 2*θ*|x| * (t-s) := by
  let g := fun u : ℝ => K (q+u*x)-u*(x*slopeK q)
  have hin (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : |q+u*x| ≤ c := by
    have h₁ := abs_le.mp hq
    have h₂ := abs_le.mp hx
    refine abs_le.mpr ⟨?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith [h₁.1] : 0 ≤ q+c),
        mul_nonneg hu.1 (by linarith [h₂.1] : 0 ≤ q+x+c)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith [h₁.2] : 0 ≤ c-q),
        mul_nonneg hu.1 (by linarith [h₂.2] : 0 ≤ c-(q+x))]
  have hd (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt g (slopeK (q+u*x)*x-1*(x*slopeK q)) (Set.Icc 0 1) u := by
    have h₁ : HasDerivAt (fun u : ℝ => q+u*x) x u := by
      simpa using ((hasDerivAt_id' u).mul_const x).const_add q
    exact (((K_deriv ((hin u hu).trans_lt hc)).comp u h₁).sub
      ((hasDerivAt_id' u).mul_const (x*slopeK q))).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ‖slopeK (q+u*x)*x-1*(x*slopeK q)‖ ≤ θ*|x| := by
    rw [show slopeK (q+u*x)*x-1*(x*slopeK q) = (slopeK (q+u*x)-slopeK q)*x by ring,Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_right (hθ _ (hin u hu) ?_) (abs_nonneg _)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  have hm {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      ‖g v-g u‖ ≤ θ*|x| * ‖v-u‖ :=
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hu hv
  have h₁ := hm ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩
  have h₂ := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [g,Real.norm_eq_abs] at h₁ h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h₁
  rw [sub_zero,abs_one,mul_one,one_mul,zero_mul,add_zero,zero_mul,sub_zero,one_mul] at h₂
  have e : K (q+t*x)-K (q+s*x)-(t-s)*(K (q+x)-K q) =
      (K (q+t*x)-t*(x*slopeK q)-(K (q+s*x)-s*(x*slopeK q)))-(t-s)*(K (q+x)-x*slopeK q-K q) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hst)
  linarith only [h₁,h₃]

namespace Trial.Quad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D M N P Q X : Matrix ι ι ℝ} {w : ι → ℝ}

omit [DecidableEq ι] in
theorem mul_entry {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A*B) i j| ≤ Fintype.card ι*(a*b) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))

/-- A short step of the minimizer as a walk with the expected gains. -/
theorem edge_walk {a c β T e : ℝ} (ha : 0 < a) (hc : c < 1) (hβ : 0 ≤ β) (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (w : ι → ℝ) (Q X D : Matrix ι ι ℝ) (r : ℝ), w ∈ simplex ι a →
      r ∈ Set.Icc 0 β → 0 ≤ Q → 0 ≤ X → (∀ i j, |Q i j| ≤ c) → (∀ i j, |(Q+X) i j| ≤ c) →
      D.PosDef → D ∈ capsule ι T e → D*X*D-(G w (Q+X)-G w Q) = r • ((G w (Q+X)-G w Q)*X*D) →
      Matrix.trace X ≤ ε → ∃ g : ι → ℝ, Walk (Fintype.card ι) Q (Q+X) g ∧
        ∀ i, (X*D) i i/w i-κ*Matrix.trace X ≤ g i := by
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let C := 2+β*(m*(m*(1*1)*T))
  have hC : 0 < C := by positivity
  let θ := min (κ*a/2) ((κ*a/2)^2/(m*C+1))
  have hθ : 0 < θ := by positivity
  obtain ⟨ρ,hρ,hs⟩ := slopeK_uniform hc hθ
  obtain ⟨ρ',hρ',hk⟩ := K_uniform hθ
  refine ⟨min (ρ/2) (ρ'/2),by positivity,fun w Q X D r hw hr hQ hX hbQ hbR hD hDc he ht => ?_⟩
  have hw' : ∀ i, 0 < w i := fun i => ha.trans_le (hw.1 i)
  have hx := trace_nn hX
  have hxe (i j : ι) : |X i j| ≤ Matrix.trace X := entry_trace (nonneg_psd.mp hX) i j
  have hDe (i j : ι) : |D i j| ≤ T := (entry_trace hDc.1 i j).trans hDc.2.1
  have hww (i j : ι) : 0 ≤ w i*w j ∧ w i*w j ≤ 1 := ⟨mul_nonneg (hw' i).le (hw' j).le,
    mul_le_one₀ (simplex_le ha.le hw i) (hw' j).le (simplex_le ha.le hw j)⟩
  have hUe (i j : ι) : |(G w (Q+X)-G w Q) i j| ≤ θ := by
    have h₁ : |K ((Q+X) i j)-K (Q i j)| < θ := by
      refine hk _ _ ((hbR i j).trans hc.le) ((hbQ i j).trans hc.le) ?_
      rw [Matrix.add_apply,add_sub_cancel_left]
      have := (hxe i j).trans (ht.trans (min_le_right _ _))
      linarith
    have h₂ : (G w (Q+X)-G w Q) i j = w i*w j*(K ((Q+X) i j)-K (Q i j)) := by
      simp only [Matrix.sub_apply,G,grad,Matrix.of_apply]; ring
    rw [h₂,abs_mul,abs_of_nonneg (hww i j).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hww i j).2).trans h₁.le
  have hres (i j : ι) : |(D*X*D-(G w (Q+X)-G w Q)) i j| ≤ θ*Matrix.trace X*(β*(m*(m*(1*1)*T))) := by
    rw [he,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr.1]
    have h₁ := mul_entry (mul_entry hUe hxe) hDe i j
    refine (mul_le_mul hr.2 h₁ (abs_nonneg _) hβ).trans_eq ?_
    ring
  obtain ⟨l,hl⟩ := exists_nat_gt (m*T/θ)
  have hl0 : 0 < ((l+1:ℕ):ℝ) := by positivity
  have hinc (n : ℕ) (hn : n ≤ l) (i j : ι) :
      |(G w (Q+(((n+1:ℕ):ℝ)/(l+1:ℕ)) • X)-G w (Q+((n:ℝ)/(l+1:ℕ)) • X)-
        (1/((l+1:ℕ):ℝ)) • (D*X*D)) i j| ≤ θ*C*Matrix.trace X/((l+1:ℕ):ℝ) := by
    have h₁ : (((n+1:ℕ):ℝ)/(l+1:ℕ))-((n:ℝ)/(l+1:ℕ)) = 1/((l+1:ℕ):ℝ) := by
      rw [←sub_div]; push_cast; ring
    have h₂ := even_steps (θ := θ) (q := Q i j) (x := X i j) hc (hbQ i j) (hbR i j) (fun y hy hyx => by
      refine (hs _ _ hy (hbQ i j) ?_).le
      have := (hyx.trans (hxe i j)).trans (ht.trans (min_le_left _ _))
      linarith) (s := (n:ℝ)/(l+1:ℕ)) (t := ((n+1:ℕ):ℝ)/(l+1:ℕ)) (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hl0.le)
      ((div_le_one hl0).mpr (Nat.cast_le.mpr (by omega)))
    rw [h₁] at h₂
    have e₁ : (G w (Q+(((n+1:ℕ):ℝ)/(l+1:ℕ)) • X)-G w (Q+((n:ℝ)/(l+1:ℕ)) • X)-
        (1/((l+1:ℕ):ℝ)) • (D*X*D)) i j =
        w i*w j*(K (Q i j+((n+1:ℕ):ℝ)/(l+1:ℕ)*X i j)-K (Q i j+(n:ℝ)/(l+1:ℕ)*X i j)-
          1/((l+1:ℕ):ℝ)*(K (Q i j+X i j)-K (Q i j)))-
        1/((l+1:ℕ):ℝ)*(D*X*D-(G w (Q+X)-G w Q)) i j := by
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,G,grad,Matrix.of_apply,smul_eq_mul]
      ring
    rw [e₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (w i*w j),abs_mul (1/((l+1:ℕ):ℝ)) ((D*X*D-(G w (Q+X)-G w Q)) i j),
      abs_of_nonneg (hww i j).1,abs_of_nonneg (by positivity : 0 ≤ 1/((l+1:ℕ):ℝ))]
    have h₃ : w i*w j*|K (Q i j+((n+1:ℕ):ℝ)/(l+1:ℕ)*X i j)-K (Q i j+(n:ℝ)/(l+1:ℕ)*X i j)-
          1/((l+1:ℕ):ℝ)*(K (Q i j+X i j)-K (Q i j))| ≤ 2*θ*Matrix.trace X*(1/((l+1:ℕ):ℝ)) :=
      (mul_le_of_le_one_left (abs_nonneg _) (hww i j).2).trans (h₂.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hxe i j) (by positivity)) (by positivity)))
    have h₄ := mul_le_mul_of_nonneg_left (hres i j) (by positivity : 0 ≤ 1/((l+1:ℕ):ℝ))
    refine (add_le_add h₃ h₄).trans_eq ?_
    unfold C; ring
  obtain ⟨g,hg,hg'⟩ := chord_walk hQ hX (fun i => (le_abs_self _).trans ((hbR i i).trans hc.le)) hD hw' l hinc
  refine ⟨g,hg,fun i => le_trans ?_ (hg' i)⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (hw' i),add_mul,div_mul_cancel₀ _ (hw' i).ne']
  have hXD : |(X*D) i i| ≤ m*(Matrix.trace X*T) := mul_entry hxe hDe i i
  have h₁ : (X*D) i i-(l:ℝ)/(l+1:ℕ)*(X*D) i i ≤ θ*Matrix.trace X := by
    have e₁ : (X*D) i i-(l:ℝ)/(l+1:ℕ)*(X*D) i i = 1/((l+1:ℕ):ℝ)*(X*D) i i := by
      push_cast; field_simp; ring
    rw [e₁]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hXD) (by positivity)).trans ?_
    have h₂ : m*T ≤ θ*((l+1:ℕ):ℝ) := by
      rw [div_lt_iff₀ hθ] at hl
      push_cast; nlinarith
    rw [one_div,inv_mul_le_iff₀ hl0]
    nlinarith [mul_le_mul_of_nonneg_right h₂ hx]
  have h₂ : √((l+1:ℕ):ℝ)*√(X i i)*√(Fintype.card ι*(θ*C*Matrix.trace X/((l+1:ℕ):ℝ))) ≤
      κ*a/2*Matrix.trace X := by
    rw [←sqrt_mul (Nat.cast_nonneg _),←sqrt_mul (mul_nonneg (Nat.cast_nonneg _)
      ((matPSD (nonneg_psd.mp hX)).diagonal i))]
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h₃ : X i i ≤ Matrix.trace X := (le_abs_self _).trans (hxe i i)
    have h₄ : θ*(m*C+1) ≤ (κ*a/2)^2 := by
      rw [←le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have e₁ : ((l+1:ℕ):ℝ)*X i i*(Fintype.card ι*(θ*C*Matrix.trace X/((l+1:ℕ):ℝ))) =
        X i i*(θ*(m*C)*Matrix.trace X) := by
      field_simp; ring
    rw [e₁]
    calc _ ≤ Matrix.trace X*(θ*(m*C)*Matrix.trace X) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = θ*(m*C)*Matrix.trace X^2 := by ring
      _ ≤ (κ*a/2)^2*Matrix.trace X^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  have h₃ : θ*Matrix.trace X ≤ κ*a/2*Matrix.trace X := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  have h₄ : κ*a*Matrix.trace X ≤ κ*Matrix.trace X*w i := by
    have := mul_le_mul_of_nonneg_left (hw.1 i) (mul_nonneg hκ.le hx)
    linarith
  linarith only [h₁,h₂,h₃,h₄]

end Trial.Quad
end Lloyd.Joint
#print axioms Lloyd.Joint.Trial.Quad.edge_walk
