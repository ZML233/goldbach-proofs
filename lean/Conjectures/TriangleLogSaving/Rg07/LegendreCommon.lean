import Mathlib
import Conjectures.TriangleLogSaving.Rg07.PrimesAndQ

namespace Conjectures.TriangleLogSaving.Rg07Aux

def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, mod => 1 % mod
  | f + 1, base, exp, mod =>
    if exp == 0 then 1 % mod
    else
      let half := powModFuel f base (exp / 2) mod
      let sq := (half * half) % mod
      if exp % 2 == 1 then (sq * (base % mod)) % mod else sq

def powMod (base exp mod : ℕ) : ℕ := powModFuel 15 base exp mod

lemma powModFuel_eq : ∀ (fuel base exp mod : ℕ), exp < 2 ^ fuel →
    powModFuel fuel base exp mod = (base ^ exp) % mod
  | 0, base, exp, mod, hlt => by
    have he : exp = 0 := by omega
    subst he; simp [powModFuel]
  | f + 1, base, exp, mod, hlt => by
    simp only [powModFuel]
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hne : (exp == 0) = false := beq_eq_false_iff_ne.mpr h0
      have hdiv : exp / 2 < 2 ^ f := by rw [pow_succ] at hlt; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, powModFuel_eq f base (exp / 2) mod hdiv]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have heq : exp = 2 * (exp / 2) + 1 := by omega
        calc (((base ^ (exp / 2) % mod) * (base ^ (exp / 2) % mod)) % mod * (base % mod)) % mod
            = ((base ^ (exp / 2) * base ^ (exp / 2)) * base) % mod := by simp [Nat.mul_mod]
          _ = (base ^ (2 * (exp / 2) + 1)) % mod := by rw [pow_add, pow_one, two_mul, pow_add]
          _ = (base ^ exp) % mod := by rw [← heq]
      · have hne2 : (exp % 2 == 1) = false := beq_eq_false_iff_ne.mpr hodd
        simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        have heq : exp = 2 * (exp / 2) := by omega
        calc ((base ^ (exp / 2) % mod) * (base ^ (exp / 2) % mod)) % mod
            = (base ^ (exp / 2) * base ^ (exp / 2)) % mod := by simp [Nat.mul_mod]
          _ = (base ^ (2 * (exp / 2))) % mod := by rw [two_mul, pow_add]
          _ = (base ^ exp) % mod := by rw [← heq]

lemma powMod_eq {base exp mod : ℕ} (hlt : exp < 32768) :
    powMod base exp mod = (base ^ exp) % mod :=
  powModFuel_eq 15 base exp mod (by omega)

lemma nonres_of_powMod {q p : ℕ} (hq : Nat.Prime q) (hodd : Odd q) (hqlt : q < 16814)
    (hpm : powMod p ((q - 1) / 2) q = q - 1) :
    ¬ ∃ x : ℕ, x < q ∧ (x * x) % q = p % q := by
  rintro ⟨x, _, hsq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hodd; omega
  have hpow : (p ^ ((q - 1) / 2)) % q = q - 1 := by rwa [← powMod_eq (by omega)]
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hxeq : ((x : ZMod q) * (x : ZMod q)) = (p : ZMod q) := by
    have := congrArg (Nat.cast : ℕ → ZMod q) hsq
    simpa [ZMod.natCast_mod] using this
  have hxne : (x : ZMod q) ≠ 0 := by
    intro hx0
    have hp0 : (p : ZMod q) = 0 := by rw [← hxeq, hx0, mul_zero]
    have hpow0 : (p : ZMod q) ^ ((q - 1) / 2) = 0 := by rw [hp0, zero_pow (by omega)]
    have hpow1 : (p : ZMod q) ^ ((q - 1) / 2) = ((q - 1 : ℕ) : ZMod q) := by
      have := congrArg (Nat.cast : ℕ → ZMod q) hpow
      simpa [ZMod.natCast_mod] using this
    rw [hpow0] at hpow1
    have hdv : q ∣ q - 1 := (ZMod.natCast_eq_zero_iff (q - 1) q).mp hpow1.symm
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hfermat : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
  have heq_p : (p : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [← hxeq, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by have := Nat.odd_iff.mp hodd; omega]
    exact hfermat
  have hpow1 : ((p ^ ((q - 1) / 2) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    have := congrArg (Nat.cast : ℕ → ZMod q) hpow
    simpa [ZMod.natCast_mod] using this
  push_cast at hpow1
  rw [heq_p] at hpow1
  have hcast : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hsub : ((q - 1 : ℕ) : ZMod q) + 1 = (q : ZMod q) := by
      have := congrArg (Nat.cast : ℕ → ZMod q) (Nat.sub_add_cancel (by omega : 1 ≤ q))
      simpa using this
    rw [ZMod.natCast_self] at hsub
    exact eq_neg_of_add_eq_zero_left hsub
  rw [hcast] at hpow1
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [← hpow1]
      _ = 0 := by ring
  have hdv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  have := Nat.le_of_dvd (by decide) hdv
  omega

def pS0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
def pS1 : List ℕ := [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
def pS2 : List ℕ := [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463]
def pS3 : List ℕ := [467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]
def pS4 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
def pS5 : List ℕ := [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

def checkLegRow (q mask : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | j, p :: ps, ws =>
    if mask.testBit j then
      (powMod p ((q - 1) / 2) q == q - 1) && checkLegRow q mask (j + 1) ps ws
    else
      match ws with
      | [] => false
      | w :: ws' => (w < q) && ((w * w) % q == p % q) && checkLegRow q mask (j + 1) ps ws'

lemma legRow_sound (q mask : ℕ) (hq : Nat.Prime q) (hodd : Odd q) (hqlt : q < 16814)
    (j0 : ℕ) (ps ws : List ℕ) (hck : checkLegRow q mask j0 ps ws = true) :
    ∀ k < ps.length,
      (if ¬ ∃ x : ℕ, x < q ∧ (x * x) % q = (ps.getD k 0) % q then (1 : ℕ) else 0) =
      (if mask.testBit (j0 + k) then 1 else 0) := by
  induction ps generalizing j0 ws with
  | nil => intro k hk; simp at hk
  | cons p ps ih =>
    intro k hk
    simp only [checkLegRow] at hck
    cases hbit : mask.testBit j0
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hck
      cases ws with
      | nil => simp at hck
      | cons w ws' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
        cases k with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero, hbit, Bool.false_eq_true, ↓reduceIte]
          exact ite_eq_right (not_not.mpr ⟨w, hck.1.1, hck.1.2⟩)
        | succ m =>
          have hm := ih (j0 + 1) ws' hck.2 m (by simpa [List.length_cons] using hk)
          simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 m] using hm
    · simp only [hbit, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hck
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, hbit, ↓reduceIte]
        exact ite_eq_left (nonres_of_powMod hq hodd hqlt hck.1)
      | succ m =>
        have hm := ih (j0 + 1) ws hck.2 m (by simpa [List.length_cons] using hk)
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 m] using hm

lemma primesList_eq_slices : primesList = pS0 ++ (pS1 ++ (pS2 ++ (pS3 ++ (pS4 ++ pS5)))) := by rfl

lemma legRow6_sound {q mask : ℕ} {w0 w1 w2 w3 w4 w5 : List ℕ}
    (hq : Nat.Prime q) (hodd : Odd q) (hqlt : q < 16814)
    (h0 : checkLegRow q mask 0 pS0 w0 = true)
    (h1 : checkLegRow q mask 30 pS1 w1 = true)
    (h2 : checkLegRow q mask 60 pS2 w2 = true)
    (h3 : checkLegRow q mask 90 pS3 w3 = true)
    (h4 : checkLegRow q mask 120 pS4 w4 = true)
    (h5 : checkLegRow q mask 150 pS5 w5 = true) :
    ∀ j < 169,
      (if ¬ ∃ x : ℕ, x < q ∧ (x * x) % q = (primesList.getD j 0) % q then (1 : ℕ) else 0) =
      (if mask.testBit j then 1 else 0) := by
  have hs0 := legRow_sound q mask hq hodd hqlt 0 pS0 w0 h0
  have hs1 := legRow_sound q mask hq hodd hqlt 30 pS1 w1 h1
  have hs2 := legRow_sound q mask hq hodd hqlt 60 pS2 w2 h2
  have hs3 := legRow_sound q mask hq hodd hqlt 90 pS3 w3 h3
  have hs4 := legRow_sound q mask hq hodd hqlt 120 pS4 w4 h4
  have hs5 := legRow_sound q mask hq hodd hqlt 150 pS5 w5 h5
  have hL0 : pS0.length = 30 := by rfl
  have hL1 : pS1.length = 30 := by rfl
  have hL2 : pS2.length = 30 := by rfl
  have hL3 : pS3.length = 30 := by rfl
  have hL4 : pS4.length = 30 := by rfl
  have hL5 : pS5.length = 19 := by rfl
  have getD_app : ∀ (A B : List ℕ) (k : ℕ),
      (A ++ B).getD k 0 = if k < A.length then A.getD k 0 else B.getD (k - A.length) 0 := by
    intro A B k
    simp only [List.getD_eq_getElem?_getD]
    split_ifs with h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
  intro j hj
  rw [primesList_eq_slices]
  simp only [getD_app, hL0, hL1, hL2, hL3, hL4]
  by_cases c0 : j < 30
  · simp only [c0, ↓reduceIte]; simpa using hs0 j (by omega)
  · by_cases c1 : j < 60
    · simp only [c0, show j - 30 < 30 by omega, ↓reduceIte]
      simpa [show 30 + (j - 30) = j by omega] using hs1 (j - 30) (by omega)
    · by_cases c2 : j < 90
      · simp only [c0, show ¬ j - 30 < 30 by omega, show j - 30 - 30 < 30 by omega, ↓reduceIte]
        have := hs2 (j - 60) (by omega)
        simpa [show j - 30 - 30 = j - 60 by omega, show 60 + (j - 60) = j by omega] using this
      · by_cases c3 : j < 120
        · simp only [c0, show ¬ j - 30 < 30 by omega, show ¬ j - 30 - 30 < 30 by omega,
            show j - 30 - 30 - 30 < 30 by omega, ↓reduceIte]
          have := hs3 (j - 90) (by omega)
          simpa [show j - 30 - 30 - 30 = j - 90 by omega, show 90 + (j - 90) = j by omega] using this
        · by_cases c4 : j < 150
          · simp only [c0, show ¬ j - 30 < 30 by omega, show ¬ j - 30 - 30 < 30 by omega,
              show ¬ j - 30 - 30 - 30 < 30 by omega, show j - 30 - 30 - 30 - 30 < 30 by omega, ↓reduceIte]
            have := hs4 (j - 120) (by omega)
            simpa [show j - 30 - 30 - 30 - 30 = j - 120 by omega, show 120 + (j - 120) = j by omega] using this
          · simp only [c0, show ¬ j - 30 < 30 by omega, show ¬ j - 30 - 30 < 30 by omega,
              show ¬ j - 30 - 30 - 30 < 30 by omega, show ¬ j - 30 - 30 - 30 - 30 < 30 by omega, ↓reduceIte]
            have := hs5 (j - 150) (by omega)
            simpa [show j - 30 - 30 - 30 - 30 - 30 = j - 150 by omega, show 150 + (j - 150) = j by omega] using this

end Conjectures.TriangleLogSaving.Rg07Aux
