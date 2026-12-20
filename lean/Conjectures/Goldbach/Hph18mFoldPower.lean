import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hph18mFoldPower : (by
  classical
  exact
    ∀ (A B : Finset ℤ) (n q : ℤ), 0 < q →
    let W := (A ×ˢ B).filter (fun z => q ∣ z.1+z.2-n)

    ∀ k : ℕ,
    (∑ z ∈ W, (z.1+z.2-n)^k) =
      ∑ i ∈ Finset.range q.toNat, ∑ j ∈ Finset.range (k+1),
        (Nat.choose k j : ℤ) * (∑ a ∈ A.filter (fun x => x % q = (i : ℤ)), a^j) *
          (∑ b ∈ B.filter (fun y => q ∣ (i : ℤ)+y-n), (b-n)^(k-j))) := by
  classical
  intro A B n q hq
  dsimp only
  intro k
  set Q : ℕ := q.toNat with hQ
  have hqQ : (Q : ℤ) = q := by
    rw [hQ]
    exact Int.toNat_of_nonneg (le_of_lt hq)
  let m : ℤ × ℤ → ℕ := fun z => (z.1 % q).toNat
  set W : Finset (ℤ × ℤ) := (A ×ˢ B).filter (fun z => q ∣ z.1 + z.2 - n) with hW
  have hm : ∀ z ∈ W, m z ∈ Finset.range Q := by
    intro z hz
    rw [Finset.mem_range, hQ]
    simp only [m]
    rw [Int.toNat_lt_toNat hq]
    exact Int.emod_lt_of_pos _ hq
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range Q) (g := m) hm
    (fun z => (z.1 + z.2 - n) ^ k)]
  apply Finset.sum_congr rfl
  intro i hi
  have hiQ : i < Q := Finset.mem_range.1 hi
  have hiq : (i : ℤ) < q := by
    rw [← hqQ]
    exact_mod_cast hiQ
  have hmi : ∀ z : ℤ × ℤ, m z = i ↔ z.1 % q = (i : ℤ) := by
    intro z
    constructor
    · intro h
      have h' := congrArg (fun x : ℕ => (x : ℤ)) h
      have hnonneg : 0 ≤ z.1 % q := Int.emod_nonneg z.1 (ne_of_gt hq)
      simpa [m, Int.toNat_of_nonneg hnonneg] using h'
    · intro h
      have h' : ((i : ℤ)).toNat = i := by simp
      simpa [m, h] using h'
  let Ai : Finset ℤ := A.filter (fun a => a % q = (i : ℤ))
  let Bi : Finset ℤ := B.filter (fun b => q ∣ (i : ℤ) + b - n)
  have hz1_eq : ∀ a : ℤ, a % q = (i : ℤ) → a = (i : ℤ) + q * (a / q) := by
    intro a ha
    have h := Int.emod_add_mul_ediv a q
    rw [ha] at h
    linarith
  have hdiv_iff : ∀ a b : ℤ, a % q = (i : ℤ) → (q ∣ a + b - n ↔ q ∣ (i : ℤ) + b - n) := by
    intro a b ha
    have ha' := hz1_eq a ha
    have hEq : a + b - n = ((i : ℤ) + b - n) + q * (a / q) := by linarith
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u - a / q, ?_⟩
      have h1 : q * (u - a / q) = q * u - q * (a / q) := by ring
      linarith
    · rintro ⟨u, hu⟩
      refine ⟨u + a / q, ?_⟩
      have h1 : q * (u + a / q) = q * u + q * (a / q) := by ring
      linarith
  have hset : (W.filter (fun z => m z = i)) = Ai ×ˢ Bi := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzW, hmz⟩ := hz
      rw [hW, Finset.mem_filter] at hzW
      obtain ⟨hzAB, hzdiv⟩ := hzW
      rw [Finset.mem_product] at hzAB
      obtain ⟨haA, hbB⟩ := hzAB
      have hmod : z.1 % q = (i : ℤ) := (hmi z).1 hmz
      have hdiv2 : q ∣ (i : ℤ) + z.2 - n := (hdiv_iff z.1 z.2 hmod).1 hzdiv
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.2 ⟨haA, hmod⟩, Finset.mem_filter.2 ⟨hbB, hdiv2⟩⟩
    · intro hz
      rw [Finset.mem_product] at hz
      obtain ⟨hzA, hzB⟩ := hz
      rw [Finset.mem_filter] at hzA hzB
      obtain ⟨haA, hmod⟩ := hzA
      obtain ⟨hbB, hdiv2⟩ := hzB
      have hzdiv : q ∣ z.1 + z.2 - n := (hdiv_iff z.1 z.2 hmod).2 hdiv2
      rw [Finset.mem_filter]
      refine ⟨?_, (hmi z).2 hmod⟩
      rw [hW, Finset.mem_filter]
      exact ⟨Finset.mem_product.2 ⟨haA, hbB⟩, hzdiv⟩
  rw [hset]
  have hpow : ∀ a b : ℤ, (a + b - n) ^ k =
      ∑ j ∈ Finset.range (k+1), a ^ j * (b - n) ^ (k - j) * (Nat.choose k j : ℤ) := by
    intro a b
    have h := add_pow a (b - n) k
    rw [show a + b - n = a + (b - n) by ring]
    exact h
  calc
    ∑ z ∈ Ai ×ˢ Bi, (z.1 + z.2 - n) ^ k
        = ∑ a ∈ Ai, ∑ b ∈ Bi, ∑ j ∈ Finset.range (k+1),
            a ^ j * (b - n) ^ (k - j) * (Nat.choose k j : ℤ) := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hpow a b
    _ = ∑ a ∈ Ai, ∑ j ∈ Finset.range (k+1), ∑ b ∈ Bi,
            a ^ j * (b - n) ^ (k - j) * (Nat.choose k j : ℤ) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k+1), ∑ a ∈ Ai, ∑ b ∈ Bi,
            a ^ j * (b - n) ^ (k - j) * (Nat.choose k j : ℤ) := by
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k+1),
          (Nat.choose k j : ℤ) * (∑ a ∈ Ai, a ^ j) *
            (∑ b ∈ Bi, (b - n) ^ (k - j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          calc
            ∑ a ∈ Ai, ∑ b ∈ Bi, a ^ j * (b - n) ^ (k - j) * (Nat.choose k j : ℤ)
                = ∑ a ∈ Ai, (a ^ j * (Nat.choose k j : ℤ)) *
                    (∑ b ∈ Bi, (b - n) ^ (k - j)) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro b hb
                  ring
            _ = (∑ a ∈ Ai, a ^ j * (Nat.choose k j : ℤ)) *
                    (∑ b ∈ Bi, (b - n) ^ (k - j)) := by
                  rw [Finset.sum_mul]
            _ = ((Nat.choose k j : ℤ) * (∑ a ∈ Ai, a ^ j)) *
                    (∑ b ∈ Bi, (b - n) ^ (k - j)) := by
                  congr 1
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
            _ = (Nat.choose k j : ℤ) * (∑ a ∈ Ai, a ^ j) *
                    (∑ b ∈ Bi, (b - n) ^ (k - j)) := by ring
