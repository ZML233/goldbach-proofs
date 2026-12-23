import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max

private theorem packing_parity_div {N p r q : ℕ} (_hp : p ≤ N) (hr : r ≤ N)
    (hop : p % 2 = 1) (hor : r % 2 = 1) (hoq : q % 2 = 1)
    (h1 : q ∣ N - p) (h2 : q ∣ N - r) : 2 * q ∣ r - p := by
  have hd : q ∣ r - p := by
    rw [show r - p = (N-p)-(N-r) by omega]
    exact Nat.dvd_sub h1 h2
  obtain ⟨k,hk⟩ := hd
  have hm : (r-p) % 2 = 0 := by omega
  rw [hk, Nat.mul_mod, hoq, Nat.one_mul, Nat.mod_mod] at hm
  obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero hm
  exact ⟨i, by simp only [hk, hi, Nat.mul_left_comm, Nat.mul_assoc]⟩

theorem Conjectures.Goldbach.ExplorepGFiberPacking : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ q ∈ V, ∀ B : ℕ, (∀ x ∈ V, x ≤ B) →
    let A := V.filter (fun p => f p = q)
    A.Nonempty → 3 + 2 * q * (A.card - 1) ≤ B) := by
  classical
  intro N _ hN V f q hq B hB A hA
  have Vfacts {p : ℕ} (hp : p ∈ V) : p ≤ N ∧ 3 ≤ p ∧ p % 2 = 1 := by
    have h := Finset.mem_filter.mp hp
    have hne : p ≠ 2 := by
      intro he
      exact h.2.2.2 (he.symm ▸ hN.two_dvd)
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1),
      (h.2.1.odd_iff).mp (h.2.1.odd_of_ne_two hne),
      Nat.odd_iff.mp (h.2.1.odd_of_ne_two hne)⟩
  let m := A.min' hA
  let d := 2 * q
  have hmA : m ∈ A := Finset.min'_mem _ _
  have hmV : m ∈ V := (Finset.mem_filter.mp hmA).1
  have hmB : m ≤ B := hB m hmV
  have h3 : 3 ≤ m := (Vfacts hmV).2.1
  have hmodq : q % 2 = 1 := (Vfacts hq).2.2
  have hf {p : ℕ} (hp : p ∈ A) : q ∣ N-p := by
    have hd : f p ∣ N-p := Nat.minFac_dvd _
    exact (Finset.mem_filter.mp hp).2 ▸ hd
  have hdiv {p : ℕ} (hp : p ∈ A) : d ∣ p-m := by
    have hpV := (Finset.mem_filter.mp hp).1
    exact packing_parity_div (Vfacts hmV).1 (Vfacts hpV).1
      (Vfacts hmV).2.2 (Vfacts hpV).2.2 hmodq (hf hmA) (hf hp)
  have hcard : A.card ≤ (Finset.range ((B-m)/d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p-m)/d)
    · intro p hp
      have hpB := hB p (Finset.mem_filter.mp hp).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.sub_le_sub_right hpB m)))
    · intro p hp r hr he
      have hpm : m ≤ p := Finset.min'_le A p hp
      have hrm : m ≤ r := Finset.min'_le A r hr
      have hpd := Nat.div_mul_cancel (hdiv hp)
      have hrd := Nat.div_mul_cancel (hdiv hr)
      change (p-m)/d = (r-m)/d at he
      rw [he] at hpd
      omega
  rw [Finset.card_range] at hcard
  have hpred : A.card - 1 ≤ (B-m)/d := (Nat.sub_le_iff_le_add).2 hcard
  have hh := Nat.mul_le_mul_left d hpred
  have hh' : d*((B-m)/d) ≤ B-m := by
    simpa only [Nat.mul_comm d] using Nat.div_mul_le_self (B-m) d
  change 3 + d * (A.card-1) ≤ B
  omega
