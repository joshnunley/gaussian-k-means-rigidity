import JointPrefix

open Finset
noncomputable section
namespace Lloyd.Joint

variable {ι : Type} [Fintype ι] {P : ι → ι → ℝ} {N : ℕ}
    {Q : ℕ → ι → ι → ℝ} {h : ℝ}

def prediction (Q : ℕ → ι → ι → ℝ) (i j : ι) (n : ℕ) :=
  weight (Q (n+1) i i) * weight (Q (n+1) j j) *
    (K (Q (n+1) i j) - K (Q n i j))

def residual (Q : ℕ → ι → ι → ℝ) (i j : ι) (n : ℕ) :=
  |Q (n+2) i j - Q (n+1) i j - prediction Q i j n|

def loss (Q : ℕ → ι → ι → ℝ) (N : ℕ) (i j : ι) :=
  jump (entry Q i j) 0 + ∑ n ∈ range N, residual Q i j n

def damping (Q : ℕ → ι → ι → ℝ) (i j : ι) (n : ℕ) :=
  ratio (Q (n+1) i i) (Q (n+1) j j) (radius (entry Q i j) n)

namespace GramPath
variable (a : GramPath Q N)
include a

theorem law (i j : ι) (n : ℕ) :
    SlopeRatio (Q (n+1) i i) (Q (n+1) j j) (radius (entry Q i j) n) (damping Q i j n) :=
  ratio_law (a.nonneg _ _) (a.upper _ _) (a.nonneg _ _) (a.upper _ _)
    ((abs_nonneg _).trans (le_max_left _ _)) (max_le (a.bound _ _ _) (a.bound _ _ _))
    (a.radii n i j)

theorem recurrence (i j : ι) (n : ℕ) :
    jump (entry Q i j) (n+1) ≤ damping Q i j n * jump (entry Q i j) n + residual Q i j n := by
  have he : |prediction Q i j n| ≤ damping Q i j n * jump (entry Q i j) n :=
    scaled_secant (a.nonneg _ _) (a.upper _ _) (a.upper _ _) (le_max_left _ _) (le_max_right _ _)
      (max_le (a.bound n i j) (a.bound _ i j)) (a.radii n i j)
  have hi := abs_sub_abs_le_abs_sub (Q (n+2) i j - Q (n+1) i j) (prediction Q i j n)
  exact sub_le_iff_le_add'.mp (show jump (entry Q i j) (n+1) - damping Q i j n *
    jump (entry Q i j) n ≤ residual Q i j n from
      (sub_le_sub_left he _).trans hi)

theorem clipped (i j : ι) (hh : 0 < h)
    (hm : ∀ n < N, ∀ l, Q (n+1) l l - Q n l l ≤ h)
    (n : ℕ) (hn : n ≤ N) :
    |Q n i j - truncOverlap (Q n i i) (Q N i j)| ≤ 16*h + 24*loss Q N i j/h^2 := by
  rw [trunc_phase (a.nonneg n i)]
  exact finite_clipping (X := entry Q i i) (Y := entry Q i j) (U := entry Q j j)
    (r := damping Q i j) (e := residual Q i j) (a.zero _ _) (a.zero _ _) (a.mono _)
    (fun _ _ => a.upper _ _) (fun _ _ => max_le (a.bound _ _ _) (a.bound _ _ _))
    (fun k _ => a.radii k i j) (fun k _ => a.law i j k) hh
    (fun k hk => a.cross_mesh hh.le k (hm k hk) i j) (fun k _ => a.recurrence i j k) hn

theorem near (hh : 0 < h)
    (hm : ∀ n < N, ∀ l, Q (n+1) l l - Q n l l ≤ h)
    (hl : ∀ i j, loss Q N i j ≤ h^3)
    (hp : ∀ i j, |Q N i j - P i j| ≤ h)
    (i : ι) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ G, NearSlice P i r (41*h) G := by
  obtain ⟨n,hn,he⟩ := a.crossing i hr hu hm
  refine ⟨Q n,a.sym n,a.psd n,a.bound n,a.nonneg n,by linarith only [he,hh],?_⟩
  intro j k
  have hq : 24*loss Q N j k/h^2 ≤ 24*h := by
    apply (div_le_iff₀ (by positivity : 0 < h^2)).mpr
    linarith only [hl j k]
  apply (abs_sub_le _ (truncOverlap (Q n j j) (Q N j k)) _).trans
  linarith only [a.clipped j k hh hm n hn,hq,
    (trunc_lip (Q n j j) (Q N j k) (P j k)).trans (hp j k)]

end GramPath

end Lloyd.Joint
#print axioms Lloyd.Joint.GramPath.clipped
#print axioms Lloyd.Joint.GramPath.near
