import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LabelCount
import Mathlib.NumberTheory.Primorial

/-! Bounds for the actual prime product in one dyadic extension.
All primes up to the cutoff are charged, and each high label is
charged once. The factor of 4 changes the once-counted factor 2 into
8 at all cutoffs at least 2. -/

namespace GN06.Segments

variable {b k z p m : ℕ} {S : Segment}

def baseModulus (S : Segment) (b k : ℕ) : ℕ :=
  4 * Centers.modulus (S.used (cut b k))

theorem cut_mul (b k : ℕ) : b * cut b k ≤ cost k := Nat.mul_div_le _ _

theorem copies_pos (k : ℕ) : 0 < copies k := Nat.pow_pos (by decide : 0 < 2)

theorem scale_dominates (k b : ℕ) : cut b k ≤ scale k := by
  calc
    _ ≤ cost k := Nat.div_le_self _ _
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k+k) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega : k+k ≤ 4*k)

theorem big_advance (hk : 6 ≤ k) : 5*k ≤ advance k := by
  have h : 2^6 ≤ copies k := Nat.pow_le_pow_right (by decide) hk
  have hb : 50 * k ≤ cost k := by
    rw [Nat.mul_comm 50]
    exact Nat.mul_le_mul_left _ (by omega : 50 ≤ copies k)
  unfold advance
  omega

theorem cut_covers_previous (hb : 0 < b) (hk : 6 ≤ k) (hz : 239 ≤ cut b k) :
    2 * scale k ≤ cut b (advance k) := by
  have hk' := big_advance hk
  have ht : 2 * scale k ≤ copies (advance k) := by
    rw [scale, Nat.mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 239 * b ≤ cost k := (Nat.le_div_iff_mul_le hb).mp hz
  have hle : b ≤ advance k := by unfold advance; omega
  rw [cut, Nat.le_div_iff_mul_le hb, Nat.mul_comm _ b]
  exact Nat.mul_le_mul hle ht

theorem Segment.label_gt {S : Segment} (hp : p ∈ S.labels z) : z < p := by
  obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp h).2

theorem Segment.Fits.label_le (hs : S.Fits b k) (hp : p ∈ S.labels (cut b k)) :
    p ≤ 2 * scale k := by
  have ht := Segment.label_gt hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hsrc,_⟩ := hs
  have hx := hsrc e (Finset.mem_filter.mp he).1
  exact (hx.2.2.2.1.resolve_left (Nat.not_le.mpr ht)).2

theorem Segment.Fits.label_count (hs : S.Fits b k) :
    b * (S.labels (cut b k)).card ≤ 100 * copies k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hs
  exact h

theorem modulus_split (S : Segment) (b k : ℕ) :
    baseModulus S b k =
    4 * (primorial (cut b k) * Centers.modulus (S.labels (cut b k))) := by
  have hd : Disjoint ((Finset.range (cut b k + 1)).filter Nat.Prime) (S.labels (cut b k)) := by
    apply Finset.disjoint_left.mpr
    intro p hm hp
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have ht := Segment.label_gt hp
    omega
  rw [baseModulus, Centers.modulus, Segment.used, Finset.prod_union hd]
  rfl

theorem modulus_raw (hs : S.Fits b k) :
    baseModulus S b k ≤
      2 ^ (2 + (2 * cut b k + (4*k+1) * (S.labels (cut b k)).card)) := by
  have hlo : primorial (cut b k) ≤ 2 ^ (2 * cut b k) := by
    rw [pow_mul]
    exact primorial_le_four_pow _
  have hhi : Centers.modulus (S.labels (cut b k)) ≤
      2 ^ ((4*k+1) * (S.labels (cut b k)).card) := by
    rw [pow_mul, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    rw [pow_succ, Nat.mul_comm]
    exact hs.label_le hp
  rw [modulus_split, pow_add, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hlo hhi)

theorem modulus_bits (hs : S.Fits b k) (hk : 1 ≤ k) (hz : 1 ≤ cut b k) :
    (baseModulus S b k) ^ b ≤ 2 ^ (504 * cost k) := by
  have hc := cut_mul b k
  have hb : b ≤ cost k := le_trans (by simpa using Nat.mul_le_mul_left b hz) hc
  have hhigh : b * ((4*k+1) * (S.labels (cut b k)).card) ≤ 500 * cost k := by
    rw [Nat.mul_left_comm b (4*k+1)]
    calc
      _ ≤ (5*k) * (100 * copies k) :=
        Nat.mul_le_mul (by omega) hs.label_count
      _ = 500 * cost k := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 100, ← Nat.mul_assoc 5 100]
        rfl
  apply le_trans (Nat.pow_le_pow_left (modulus_raw hs) b)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm _ b, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 2]
  omega

private theorem raise_step {j a A : ℕ} (hm : m ≤ a^7) (ha : a^b ≤ 2^A) :
    (m ^ j)^b ≤ 2 ^ (A * (7*j)) := by
  calc
    _ ≤ ((a^7)^j)^b := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm _) _
    _ = (a^b)^(7*j) := by
      rw [←pow_mul, ←pow_mul, ←pow_mul, Nat.mul_comm j b,
        Nat.mul_left_comm 7 b]
    _ ≤ _ := by rw [pow_mul 2]; exact Nat.pow_le_pow_left ha _

private theorem scalar_bound (x : ℕ) (hb : 2^32 ≤ b) :
    504 * (20 * x) * (7 * 100000) ≤ 4 * x * b := by
  rw [←Nat.mul_assoc 504, Nat.mul_right_comm, Nat.mul_right_comm 4]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.mul_le_mul_left 4 hb))

/-- Even after adjoining a factor up to M₀^6, M^100000 ≤ X. The
threshold on b here concerns only this arithmetic comparison. -/
theorem enlarged_modulus (hs : S.Fits b k) (hk : 6 ≤ k) (hz : 239 ≤ cut b k)
    (hb : 2^32 ≤ b) (hm : m ≤ (baseModulus S b k)^7) :
    m ^ 100000 ≤ scale (advance k) := by
  have hc : cost k ≤ 20 * advance k := by
    have := big_advance hk
    unfold advance at *
    omega
  apply (Nat.pow_le_pow_iff_left (by omega : b ≠ 0)).mp
  apply le_trans (raise_step hm (modulus_bits hs (by omega) (by omega)))
  rw [scale, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 504 hc))
    (scalar_bound _ hb)

end GN06.Segments
