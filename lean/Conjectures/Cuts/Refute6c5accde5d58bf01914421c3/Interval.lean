import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.ProductProof

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Intervals with a certified simple prime among the first nineteen terms.
Each record is an integer w followed by a prime p dividing w, in two
twenty-bit fields. The bound w < p^2 also gives the required separation.
-/
namespace Neighbours.Sieve
open Check

def primeTest (p : ℕ) : Bool :=
  Nat.ble 2 p && cond (Nat.ble p 65536)
    (Nat.beq (Nat.gcd p p256) 1)
    (Nat.ble p 16777216 && Nat.beq (Nat.gcd p first) 1)

lemma prime_found {c m p : ℕ} (h : Through c m) (hl : 2 ≤ p) (hu : p ≤ m^2)
    (hg : Nat.beq (Nat.gcd p c) 1 = true) : p.Prime := by
  by_contra hp
  have hd := Nat.minFac_dvd p
  have hs := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs' := (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    ((Nat.minFac_sq_le_self (by omega) hp).trans hu)
  have hh := Nat.dvd_gcd hd ((h.iff _ hs).mpr hs')
  rw [Nat.beq_eq.mp hg] at hh
  exact hs.ne_one (Nat.eq_one_of_dvd_one hh)

lemma primeTest_ok {p : ℕ} (h : primeTest p = true) : p.Prime := by
  obtain ⟨hl,hg⟩ := (Bool.and_eq_true _ _).mp h
  have hv := Nat.le_of_ble_eq_true hl
  cases ho : Nat.ble p 65536 with
  | false =>
    rw [ho,Bool.cond_false,Bool.and_eq_true] at hg
    exact prime_found first_ok hv (Nat.le_of_ble_eq_true hg.1) hg.2
  | true =>
    rw [ho,Bool.cond_true] at hg
    exact prime_found through_256 hv (Nat.le_of_ble_eq_true ho) hg

def strip (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => Nat.ble b a
  | n+1, a, x =>
    let w := Nat.land x 1048575
    let p := Nat.land (Nat.shiftRight x 20) 1048575
    Nat.ble a w && Nat.ble w (Nat.add a 18) && primeTest p &&
      Nat.beq (Nat.mod w p) 0 && Nat.ble (Nat.add w 1) (Nat.mul p p) &&
      strip b n (Nat.add w 1) (Nat.shiftRight x 40)

def Initial (a b : ℕ) : Prop :=
  ∀ z, a ≤ z → z < b → ∃ w p : ℕ, z ≤ w ∧ w < z+19 ∧ p.Prime ∧ p ∣ w ∧ w < p*p

lemma strip_ok {a b : ℕ} (n w : ℕ) (h : strip b n a w = true) : Initial a b := by
  induction n generalizing a w with
  | zero =>
    have := Nat.le_of_ble_eq_true h
    intro z _ _
    omega
  | succ n ih =>
    simp only [strip,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨_,hh⟩,hp⟩,hd⟩,hw⟩,hs⟩ := h
    intro z hz hz'
    let j := Nat.land w 1048575
    rcases le_or_gt z j with hl|hl
    · have hu : j ≤ a+18 := Nat.le_of_ble_eq_true hh
      exact ⟨j,_,hl,by omega,primeTest_ok hp,Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hd),
        Nat.le_of_ble_eq_true hw⟩
    exact ih _ hs z hl hz'

lemma Initial.join {a b c : ℕ} (h : Initial a b) (g : Initial b c) : Initial a c := by
  intro z ha hc
  rcases lt_or_ge z b with hh|hh
  · exact h z ha hh
  exact g z hh hc

end Neighbours.Sieve
