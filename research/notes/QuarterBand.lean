import QuarterFifth
import QuarterBuchstab

namespace QuarterFifth
open Finset

/-- Lower the threshold to the sixth root, keeping both endpoints. -/
def sixthHits (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧
    1 < N-p ∧ N < (N-p).minFac^6

def band (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ q^5 ≤ N ∧ N < q^6

def layer (N q : ℕ) : Finset ℕ :=
  (sixthHits N).filter fun p => (N-p).minFac = q

theorem fifth_subset (N : ℕ) : hits N ⊆ sixthHits N := by
  intro p hp
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp hp
  have hq := (Nat.minFac_prime (by omega : N-p ≠ 1)).one_lt
  exact mem_filter.mpr ⟨h0,h1,h2,h3,h4,h5.trans_le
    (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6))⟩

theorem band_filter (N : ℕ) :
    (sixthHits N).filter (fun p => (N-p).minFac ∈ band N) = sixthHits N \ hits N := by
  ext p
  rw [mem_filter, mem_sdiff]
  by_cases hp : p ∈ sixthHits N
  · obtain ⟨h0,h1,h2,h3,h4,h6⟩ := mem_filter.mp hp
    have hq := Nat.minFac_prime (by omega : N-p ≠ 1)
    have hr : (N-p).minFac ∈ range (N+1) := by
      have := Nat.minFac_le (by omega : 0 < N-p)
      exact mem_range.mpr (by omega)
    simp [hp, band, hits, hq, mem_range.mp hr, h6, mem_range.mp h0, h1, h2, h3, h4]
  · simp [hp]

theorem exact_split (N : ℕ) :
    (hits N).card + ∑ q ∈ band N, (layer N q).card = (sixthHits N).card := by
  have hs := sum_fiberwise_eq_sum_filter (sixthHits N) (band N)
    (fun p => (N-p).minFac) (fun _ => (1 : ℕ))
  rw [band_filter] at hs
  simp only [sum_const, smul_eq_mul, mul_one] at hs
  unfold layer
  rw [hs, card_sdiff_of_subset (fifth_subset N)]
  have := card_le_card (fifth_subset N)
  omega

/-- This is conditional on both analytic estimates. -/
theorem lower_from_band (N : ℕ) (A E : ℝ)
    (hA : A * theta N ≤ ((sixthHits N).card : ℝ))
    (hE : (∑ q ∈ band N, ((layer N q).card : ℝ)) ≤ E * theta N) :
    (A - E) * theta N ≤ ((hits N).card : ℝ) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (exact_split N)
  push_cast at h
  linarith

theorem target_from_band (N : ℕ)
    (hA : 3.30 * theta N ≤ ((sixthHits N).card : ℝ))
    (hE : (∑ q ∈ band N, ((layer N q).card : ℝ)) ≤ 0.60 * theta N)
    (hB : bias N ≤ 0.90 * theta N) :
    0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  apply transfer_variable N (3.30 - 0.60) (lower_from_band N _ _ hA hE)
  linarith
end QuarterFifth
#print axioms QuarterFifth.exact_split
#print axioms QuarterFifth.target_from_band

