import JointSqrtClose
import GramSymmetry
import JointRegion
/-! A list with a nearby Gram matrix can be moved a little to have it exactly. -/
open Real Finset Matrix
open scoped MatrixOrder RealInnerProductSpace
noncomputable section
namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {z : ι → ℝ} {l : ℕ}

/-- Columns of a matrix placed in distinct coordinates. -/
theorem place [DecidableEq ι] (hl : Fintype.card ι ≤ l) : ∃ f : (ι → ℝ) → Space l,
    (∀ x y, ⟪f x,f y⟫ = ∑ i, x i*y i) ∧ ∀ x y, f x-f y = f (fun i => x i-y i) := by
  let g : ι → Fin l := fun i => Fin.castLE hl (Fintype.equivFin ι i)
  have hg : Function.Injective g := (Fin.castLE_injective hl).comp (Fintype.equivFin ι).injective
  have ho := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin l)).comp g hg
  refine ⟨fun x => ∑ i, x i • EuclideanSpace.single (g i) (1:ℝ),fun x y => ?_,fun x y => ?_⟩
  · have h := ho.inner_sum x y univ
    simpa using h
  · simp only [sub_smul,sum_sub_distrib]

theorem near_factor (hl : Fintype.card ι ≤ l) (hs : Sym P) (hp : PSD P) (q : ι → Space l) {e : ℝ}
    (h : ∀ i j, |⟪q i,q j⟫-P i j| ≤ e) : ∃ c : ι → Space l, (∀ i j, ⟪c i,c j⟫ = P i j) ∧
      ∀ i, ‖c i-q i‖^2 ≤ Fintype.card ι*e := by
  classical
  obtain ⟨f,hf,hd⟩ := place (ι := ι) hl
  let Q : Matrix ι ι ℝ := fun i j => ⟪q i,q j⟫
  have hP : (Matrix.of P).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.ext fun i j => hs j i) fun x => ?_
    rw [star_trivial,←Trial.Quad.bil_dot]
    exact hp x
  have hQ : Q.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.ext fun i j => real_inner_comm (q i) (q j)) fun x => ?_
    rw [star_trivial,←Trial.Quad.bil_dot]
    exact gram_psd q x
  have hA := CFC.sqrt_mul_sqrt_self (Matrix.of P) hP.nonneg
  have hB := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hA' := (CFC.sqrt_nonneg (Matrix.of P)).posSemidef
  have hB' := (CFC.sqrt_nonneg Q).posSemidef
  set A := CFC.sqrt (Matrix.of P) with hAd
  set B := CFC.sqrt Q with hBd
  have gr {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : C*C = D) (i j : ι) :
      ⟪f (fun k => C k i),f (fun k => C k j)⟫ = D i j := by
    rw [hf,←hD,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [show C k i = C i k by simpa using hC.isHermitian.apply i k]
  obtain ⟨T,hT⟩ := Lloyd.Geometry.align (A := fun i => f (fun k => B k i)) (B := q)
    fun i j => gr hB' hB i j
  refine ⟨fun i => T (f (fun k => A k i)),fun i j => ?_,fun i => ?_⟩
  · rw [T.inner_map_map]
    exact gr hA' hA i j
  · rw [←hT i,←map_sub,T.norm_map,hd,←real_inner_self_eq_norm_sq,hf]
    have hc := Trial.Quad.root_close hA' hB' (e := e) (fun i j => by
      rw [hA,hB,Matrix.sub_apply,abs_sub_comm]
      exact h i j) i
    simpa only [sq] using hc

theorem Region.psd (a : Region P z) : PSD P := by
  intro v
  by_contra! hv
  set C := ∑ i, ∑ j, |v i*v j| with hC
  have hC₀ : 0 ≤ C := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨r,N,R,S,hb,hg,_⟩ := a (-(bil P v v)/(2*(C+1))) (by
    have : 0 < -(bil P v v) := neg_pos.mpr hv
    positivity)
  have h₀ := hb.path.psd N v
  set h := -(bil P v v)/(2*(C+1)) with hh
  have h₁ : bil (gram R N) v v - bil P v v ≤ C*h := by
    simp only [bil,←sum_sub_distrib,hC,sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [←mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg i j) (abs_nonneg _)
  have h₂ : h*(2*(C+1)) = -(bil P v v) := by rw [hh];field_simp
  nlinarith

/-- Inclusion of coordinates. -/
def widen (r l : ℕ) (x : Space r) : Space (r+l) := WithLp.toLp 2 (Fin.append x.ofLp 0)

theorem widen_inner (r l : ℕ) (x y : Space r) : ⟪widen r l x,widen r l y⟫ = ⟪x,y⟫ := by
  simp [widen,PiLp.inner_apply,Fin.sum_univ_add]

omit [Fintype ι] in
/-- The inner dimension of the blocks may be taken large. -/
theorem Region.wide (a : Region P z) (l : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ r N, ∃ R S : ℕ → ι → Space r, l ≤ r ∧ Blocks R S N ∧
      (∀ i j, |gram R N i j - P i j| ≤ h) ∧ (∀ i, z i - gain R S N i ≤ h) := by
  obtain ⟨r,N,R,S,hb,hg,he⟩ := a h hh
  have hG : gram (fun n i => widen r l (R n i)) = gram R := by
    funext n i j
    simp only [gram,widen_inner]
  refine ⟨r+l,N,fun n i => widen r l (R n i),fun n i => widen r l (S n i),Nat.le_add_left _ _,
    ⟨fun n hn i => ?_,fun i => ?_,fun n hn i j => ?_⟩,?_,fun i => ?_⟩
  · rw [hb.pad n hn i]
    ext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [widen]
  · rw [mass,hG]
    exact hb.unit i
  · rw [widen_inner,hG]
    exact hb.kernel n hn i j
  · rw [hG]
    exact hg
  · have hz : gain (fun n i => widen r l (R n i)) (fun n i => widen r l (S n i)) N i =
        gain R S N i := by simp only [gain,widen_inner]
    rw [hz]
    exact he i

end Lloyd.Joint
#print axioms Lloyd.Joint.near_factor
#print axioms Lloyd.Joint.Region.wide
