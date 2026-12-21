import JointLevels

noncomputable section
namespace Lloyd.Joint

/-- A clock X, a signed overlap Y, and cumulative variation W
charged on steps away from the diagonal. Index zero is the
empty prefix. No monotonicity of Y or sign restriction is assumed. -/
structure Charged (X Y W : ℕ → ℝ) (h : ℝ) (N : ℕ) : Prop where
  xzero : X 0 = 0
  yzero : Y 0 = 0
  wzero : W 0 = 0
  tol : 0 ≤ h
  xmono : Monotone X
  wmono : Monotone W
  step : ∀ i < N, |Y (i+1) - Y i| ≤ h
  charge : ∀ i < N, |Y (i+1) - Y i| ≤ W (i+1) - W i ∨
    abs (|Y (i+1)| - X (i+1)) ≤ h

variable {X Y W : ℕ → ℝ} {i j N : ℕ} {h : ℝ}
namespace Charged
variable (a : Charged X Y W h N)
include a

theorem wpos (i : ℕ) : 0 ≤ W i := by simpa only [a.wzero] using a.wmono (Nat.zero_le i)
theorem xpos (i : ℕ) : 0 ≤ X i := by simpa only [a.xzero] using a.xmono (Nat.zero_le i)

theorem above (hi : i ≤ N) : |Y i| ≤ X i + h + W i := by
  induction i with
  | zero => simpa [a.yzero,a.xzero,a.wzero] using a.tol
  | succ k ih =>
    have hk : k < N := hi
    rcases a.charge k hk with hd|hd
    · linarith only [abs_sub_abs_le_abs_sub (Y (k+1)) (Y k),hd,ih hk.le,
        a.xmono (Nat.le_succ k)]
    linarith only [(abs_le.mp hd).2,a.wpos (k+1)]

/-- If there has been any uncharged step since i, the magnitudes
at both ends are large. Until then the signed value barely moves. -/
theorem tail (hij : i ≤ j) (hj : j ≤ N) :
    |Y j - Y i| ≤ W j - W i ∨
    (X i ≤ |Y i| + 2*h + W j ∧ X i ≤ |Y j| + h + W j) := by
  induction j, hij using Nat.le_induction with
  | base => left;simp
  | succ k hik ih =>
    have hk : k < N := hj
    have hw := a.wmono (Nat.le_succ k)
    have hx := a.xmono (hik.trans (Nat.le_succ k))
    rcases a.charge k hk with hd|hd
    · rcases ih hk.le with he|⟨hi,hk'⟩
      · left
        linarith only [abs_sub_le (Y (k+1)) (Y k) (Y i),hd,he]
      right
      rw [abs_sub_comm] at hd
      constructor
      · linarith only [hi,hw]
      linarith only [hk',hd,abs_sub_abs_le_abs_sub (Y k) (Y (k+1))]
    right
    have hb := (abs_le.mp hd).1
    refine ⟨?_,by linarith only [hx,hb,a.wpos (k+1)]⟩
    rcases ih hk.le with he|⟨hi,_⟩
    · linarith only [hb,hx,a.step k hk,he,a.wpos i,hw,
        abs_sub_abs_le_abs_sub (Y (k+1)) (Y k),abs_sub_abs_le_abs_sub (Y k) (Y i)]
    linarith only [hi,hw]

theorem magnitude (hij : i ≤ j) (hj : j ≤ N) :
    |Y i| ≤ |Y j| + 2*h + 2*W j := by
  rcases a.tail hij hj with he|⟨_,he⟩
  · rw [abs_sub_comm] at he
    linarith only [abs_sub_abs_le_abs_sub (Y i) (Y j),he,a.wpos i,a.tol,a.wpos j]
  linarith only [he,a.above (hij.trans hj),a.wmono hij]

theorem consistent (hi : i ≤ N) (hl : 3*h + 2*W N < |Y i|) :
    phase (Y N) = phase (Y i) := by
  suffices ∀ j, i ≤ j → j ≤ N → phase (Y j) = phase (Y i) from this N hi le_rfl
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    have hk : k < N := hj
    have hs : h < |Y k| := by
      linarith only [hl,a.magnitude hik hk.le,a.wmono hk.le]
    rw [← ih hk.le]
    have hd := abs_le.mp (a.step k hk)
    unfold phase
    rcases lt_or_ge (Y k) 0 with hv|hv
    · rw [abs_of_neg hv] at hs
      rw [if_pos hv,if_pos (show Y (k+1) < 0 by linarith)]
    rw [abs_of_nonneg hv] at hs
    rw [if_neg (not_lt.mpr hv),if_neg (show ¬ Y (k+1) < 0 by linarith)]

theorem unsigned (hi : i ≤ N) :
    abs (|Y i| - min (X i) |Y N|) ≤ 2*h + 2*W N := by
  have hn := a.wpos N
  have hh := a.tol
  apply abs_le.mpr
  constructor
  · rcases a.tail hi le_rfl with he|⟨he,_⟩
    · linarith only [he,a.wpos i,hh,hn,min_le_right (X i) |Y N|,
        abs_sub_abs_le_abs_sub (Y N) (Y i)]
    linarith only [he,hn,min_le_left (X i) |Y N|]
  rcases le_total (X i) |Y N| with he|he
  · rw [min_eq_left he]
    linarith only [a.above hi,a.wmono hi,hn,hh]
  rw [min_eq_right he]
  linarith only [a.magnitude hi le_rfl]

theorem signed (hi : i ≤ N) :
    abs (Y i - phase (Y N) * min (X i) |Y N|) ≤ 8*h + 6*W N := by
  have hu := a.unsigned hi
  have hh := a.tol
  have hw := a.wpos N
  rcases lt_or_ge (3*h + 2*W N) |Y i| with he|he
  · rw [a.consistent hi he]
    calc
      _ = |phase (Y i) * (|Y i| - min (X i) |Y N|)| := by rw [mul_sub,phase_abs]
      _ ≤ _ := by rw [abs_mul,abs_phase,one_mul];linarith only [hu,hh,hw]
  have hm := le_min (a.xpos i) (abs_nonneg (Y N))
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_phase,one_mul,abs_of_nonneg hm]
  linarith only [(abs_le.mp hu).1,he]

end Charged
end Lloyd.Joint
#print axioms Lloyd.Joint.Charged.signed
