import ScoreSupport
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lloyd.Geometry
open Lloyd.Gauss Lloyd.Face
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype ι] [Nonempty ι] {A : ι → E} {i j : ι}


def linearBid (A : ι → E) (z : ι → ℝ) (t : ℝ) (v : ι → ℝ) :=
  ∑ i, offsetMass A (t • z) i * v i

def meanBid (A : ι → E) (v : ι → ℝ) := ∑ i, cellMass A i * v i

def bids (A : ι → E) (z : ι → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range n, linearBid A z (k*t) z

def tiltedBids (z q : ι → ℝ) (n : ℕ) (t : ℝ) (i : ι) :=
  (n*t)*z i + (n*t)^2*q i

def excess (A : ι → E) (z q : ι → ℝ) (n : ℕ) (t : ℝ) :=
  (revenue A (tiltedBids z q n t) - gain A - (n*t)*meanBid A z) / t^2 - (n:ℝ)^2 * meanBid A q

omit [Nonempty ι] in
theorem linear_zero (A : ι → E) (z v : ι → ℝ) : linearBid A z 0 v = meanBid A v := by
  simp only [linearBid,zero_smul,offset_zero,meanBid]

omit [Nonempty ι] in
theorem bids_zero (A : ι → E) (z : ι → ℝ) (n : ℕ) :
    bids A z n 0 = (n:ℝ)*meanBid A z := by
  simp [bids,linear_zero]

theorem bid_support (ha : Function.Injective A) (z : ι → ℝ) (k : ℕ) (t : ℝ) :
    t * linearBid A z (k*t) z ≤
      revenue A (((k+1:ℕ)*t) • z) - revenue A ((k*t) • z) := by
  refine le_trans (le_of_eq ?_) (revenue_support ha _ _)
  rw [linearBid,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem grid_bound (ha : Function.Injective A) (z : ι → ℝ) (n : ℕ) (t : ℝ) :
    t * bids A z n t ≤ revenue A ((n*t) • z) - gain A := by
  have h := Finset.sum_le_sum (s:=Finset.range n) fun k _ => bid_support ha z k t
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun k : ℕ => revenue A ((k*t) • z)),
    Nat.cast_zero,zero_mul,zero_smul] at h
  exact h

theorem last_bid (ha : Function.Injective A) (z q : ι → ℝ) (n : ℕ) (t : ℝ) :
    (n*t)^2 * linearBid A z (n*t) q ≤
      revenue A (tiltedBids z q n t) - revenue A ((n*t) • z) := by
  refine le_trans (le_of_eq ?_) (revenue_support ha _ _)
  rw [linearBid,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tiltedBids,Pi.smul_apply,smul_eq_mul]
  ring

theorem excess_nonneg (ha : Function.Injective A) (z q : ι → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ≠ 0) : 0 ≤ excess A z q n t := by
  have he : ∑ i, cellMass A i * tiltedBids z q n t i =
      (n*t)*meanBid A z + (n*t)^2*meanBid A q := by
    rw [meanBid,meanBid,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold tiltedBids; ring
  have hh := base_support ha (tiltedBids z q n t)
  rw [he] at hh
  rw [excess,sub_nonneg,le_div_iff₀ (sq_pos_of_ne_zero ht)]
  linarith only [hh]

theorem excess_lower (ha : Function.Injective A) (z q : ι → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ≠ 0) :
    slope (bids A z n) 0 t + (n:ℝ)^2*(linearBid A z (n*t) q - meanBid A q) ≤
      excess A z q n t := by
  rw [excess,slope_def_field,sub_zero,bids_zero,le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_ne_zero ht)]
  have he : ((bids A z n t - n*meanBid A z)/t + (n:ℝ)^2 *
      (linearBid A z (n*t) q - meanBid A q) + (n:ℝ)^2 * meanBid A q)*t^2 =
      t*bids A z n t - n*t*meanBid A z + (n*t)^2*linearBid A z (n*t) q := by
    field_simp
    ring
  rw [he]
  linarith only [grid_bound ha z n t,last_bid ha z q n t]

end Lloyd.Geometry
#print axioms Lloyd.Geometry.excess_lower
