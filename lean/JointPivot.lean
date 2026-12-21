import JointAlignment
noncomputable section
namespace Lloyd.Joint

variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {e r : ℝ} {i j k : ι}

def ApproxAngles (P : ι → ι → ℝ) (η : ℝ) : Prop :=
  ∀ i j k, min |P i k| |P k j| ≤ |P i j| + η ∧
    (η < min |P i k| |P k j| → phase (P i j) = phase (P i k) * phase (P k j))

/-- Test the prefix Gram on the vector e_k - (s e_i + t e_j)/2. -/
theorem pivot_test (h : Sym G) (hp : PSD G) (i j k : ι) {s t : ℝ}
    (hs : s*s = 1) (ht : t*t = 1) :
    4*s*G i k + 4*t*G k j ≤
      4*G k k + G i i + G j j + 2*(s*t)*G i j := by
  classical
  let a := unitVec k + (-s/2) • unitVec i
  have he := hp (fun l => a l + (-t/2)*unitVec j l)
  rw [bil_ax,bil_swap h a,bil_swap h (unitVec j),bil_ax,bil_ax] at he
  change bil G (fun l => unitVec k l + -s/2*unitVec i l) a +
    -t/2 * bil G (unitVec j) a + -t/2 * (bil G a (unitVec j) +
      -t/2 * bil G (unitVec j) (unitVec j)) ≥ 0 at he
  have ha (v : ι → ℝ) : bil G a v = bil G (unitVec k) v + -s/2 * bil G (unitVec i) v :=
    bil_ax _ _ _ _ _
  have hb (v : ι → ℝ) : bil G v a = bil G v (unitVec k) + -s/2 * bil G v (unitVec i) := by
    rw [bil_swap h v,ha,bil_swap h (unitVec k),bil_swap h (unitVec i)]
  change 0 ≤ bil G a a + _ + _ at he
  rw [ha,hb,hb,hb,ha] at he
  simp only [bil_entry] at he
  rw [h k i,h j k,h j i] at he
  linarith only [he,congrArg (fun z : ℝ => z*G i i) hs,congrArg (fun z : ℝ => z*G j j) ht]

namespace NearSlice
variable (a : NearSlice P k r e G)
include a

theorem oriented (i j : ι) :
    |phase (P i j)*G i j - min (G i i) (|P i j|)| ≤ e := by
  have he := a.clipped i j
  rw [trunc_phase (a.nn i)] at he
  have hh : phase (P i j)*G i j - min (G i i) |P i j| =
      phase (P i j)*(G i j - phase (P i j)*min (G i i) |P i j|) := by
    rw [mul_sub,←mul_assoc,phase_sq,one_mul]
  rw [hh,abs_mul,abs_phase,one_mul]
  exact he

theorem neighbor (hp : UnitData P) (ep : 0 < e) (hi : r+4*e ≤ |P i k|) :
    G k k-e ≤ phase (P i k)*G i k ∧ G i i ≤ G k k+2*e := by
  have he := a.oriented k i
  rw [hp.sym k i,a.sym k i] at he
  have he' := a.oriented i k
  have hr := abs_le.mp a.level
  rw [min_eq_left (show G k k ≤ |P i k| by linarith)] at he
  have h := abs_le.mp he
  constructor
  · linarith
  have hl := (abs_le.mp he').1
  rcases le_total (G i i) |P i k| with h₁|h₁
  · rw [min_eq_left h₁] at hl
    linarith
  rw [min_eq_right h₁] at hl
  exfalso;linarith

end NearSlice
end Lloyd.Joint

namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {G P : ι → ι → ℝ} {e r : ℝ} {i j k : ι}

omit [Fintype ι] in
theorem phase_match {s t x y : ℝ} (hs : s*s = 1) (ht : t*t = 1)
    (hy : 0 ≤ y) (he : 0 < (s*t)*(phase x*y)) :
    phase x = s*t ∧ (s*t)*(phase x*y) = y := by
  have hh : (s*t)*(s*t) = 1 := by rw [mul_mul_mul_comm,hs,ht,one_mul]
  have ha : 0 < (s*t)*phase x := pos_of_mul_pos_left (by rwa [mul_assoc]) hy
  have hx := phase_sq x
  have hb : phase x = s*t := by
    have hz : (phase x - s*t)*(phase x + s*t) = 0 := by linarith only [hx,hh]
    rcases mul_eq_zero.mp hz with h|h
    · exact sub_eq_zero.mp h
    linarith only [ha,hx,congrArg (fun z : ℝ => z * phase x) h]
  rw [hb,←mul_assoc,hh,one_mul]
  exact ⟨rfl,rfl⟩

theorem NearSlice.pivot (a : NearSlice P k r e G) (hp : UnitData P)
    (ep : 0 < e) (hr : 8*e < r) (hi : r+4*e ≤ |P i k|) (hj : r+4*e ≤ |P k j|) :
    r-8*e ≤ |P i j| ∧ phase (P i j) = phase (P i k)*phase (P k j) := by
  have h₁ := a.neighbor hp ep hi
  have h₂ := a.neighbor hp ep (i := j) (by rwa [hp.sym j k])
  rw [hp.sym j k,a.sym j k] at h₂
  have hm := pivot_test a.sym a.psd i j k (phase_sq (P i k)) (phase_sq (P k j))
  have h₃ : r-7*e ≤ phase (P i k)*phase (P k j)*G i j := by
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hm,(abs_le.mp a.level).1]
  have h₄ := a.clipped i j
  rw [trunc_phase (a.nn i)] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (abs_nonneg (phase (P i k)*phase (P k j)))
  rw [←abs_mul] at h₅
  have h₆ := (le_abs_self _).trans h₅
  rw [abs_mul,abs_phase,abs_phase,one_mul,one_mul,mul_sub] at h₆
  have h₇ : r-8*e ≤ phase (P i k)*phase (P k j)*
      (phase (P i j)*min (G i i) |P i j|) := by linarith only [h₃,h₆]
  obtain ⟨hs,he⟩ := phase_match (phase_sq _) (phase_sq _)
    (le_min (a.nn i) (abs_nonneg _)) ((sub_pos.mpr hr).trans_le h₇)
  rw [he] at h₇
  exact ⟨h₇.trans (min_le_right _ _),hs⟩

theorem pivot_angles (hp : UnitData P) (he : 0 < e)
    (hs : ∀ i r, 0 < r → r ≤ 1 → ∃ G, NearSlice P i r e G) : ApproxAngles P (12*e) := by
  intro i j k
  let z := min |P i k| |P k j|
  have h₁ : z ≤ |P i k| := min_le_left _ _
  have h₂ : z ≤ |P k j| := min_le_right _ _
  rcases le_or_gt z (12*e) with h|h
  · exact ⟨h.trans (le_add_of_nonneg_left (abs_nonneg _)),fun hg => (hg.not_ge h).elim⟩
  obtain ⟨G,hG⟩ := hs k (z-4*e) (by linarith) (by linarith only [h₁,hp.bound i k,he])
  have hm := hG.pivot hp he (by linarith) (i := i) (j := j) (by linarith) (by linarith)
  exact ⟨show z ≤ _ by linarith only [hm.1],fun _ => hm.2⟩

end Lloyd.Joint
#print axioms Lloyd.Joint.pivot_angles

namespace Lloyd.Joint
variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {h : ℝ}

/-- All finite prefix assumptions follow from the actual score
deficit. P need only be unit data within the entrywise tolerance. -/
theorem angles_of_blocks {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R S : ℕ → ι → E} {N : ℕ} (a : Blocks R S N)
    (hp : UnitData P) (hh : 0 < h) (hu : h ≤ 1)
    (hg : ∀ i j, |gram R N i j - P i j| ≤ h)
    (he : ∀ i, M - gain R S N i ≤ D 0*h^6/64) : ApproxAngles P (12*(41*h)) := by
  have h₁ : h^3 ≤ 1 := pow_le_one₀ hh.le hu
  have h₂ : h^6 ≤ h^3 := by linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hh.le 3)]
  have hm := a.small_mesh hh.le (fun i => (he i).trans (by
    linarith only [mul_le_mul_of_nonneg_left h₂ D_zero_pos.le]))
  have hl := a.small_loss (show 0 ≤ h^3/4 by positivity) (by linarith only [h₁])
    (fun i => by linarith only [he i,mul_nonneg D_zero_pos.le (pow_nonneg hh.le 6)])
  exact pivot_angles hp (by positivity)
    (fun i r hr hr' => a.path.near hh hm (fun j k => by linarith only [hl j k]) hg i r hr hr')

end Lloyd.Joint
#print axioms Lloyd.Joint.angles_of_blocks
