import Mathlib.Data.Nat.Bitwise

/- The positions of colour 0 are listed below. All other positions have colour 1.
   Bit x-1 encodes position x. Intersecting shifted copies tests all starts
   of a progression with a fixed difference simultaneously.
   6, 17, 35, 42, 47, 57, 58, 80, 84, 91, 106, 107, 109, 116, 120, 129, 144, 145, 153, 158, 169, 191, 202, 214, 219, 220, 239, 240, 245, 257, 268, 290, 301, 306, 314, 315, 330, 339, 342, 343, 350, 352, 353, 368, 375, 395, 401, 402, 404, 412, 417, 419, 425, 442, 453 -/
namespace MixedGrid22

def hits (mask d : ℕ) : ℕ → ℕ
  | 0 => mask
  | n + 1 => mask &&& (hits mask d n >>> d)

def clear (mask n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (hits mask (k + 1) n == 0) && clear mask n k

def valid (N z : ℕ) : Bool :=
  clear z 2 231 && clear ((2^N-1) ^^^ z) 21 22

lemma detected (mask d : ℕ) (n a : ℕ)
    (ha : ∀ i : ℕ, i ≤ n → mask.testBit (a+i*d) = true) :
    (hits mask d n).testBit a = true := by
  induction n generalizing a with
  | zero => simpa only [hits, Nat.zero_mul, Nat.add_zero] using ha 0 (by omega)
  | succ n ih =>
    have hzero : mask.testBit a = true := by
      simpa only [Nat.zero_mul, Nat.add_zero] using ha 0 (by omega)
    rw [hits, Nat.testBit_and, Nat.testBit_shiftRight, hzero, Bool.true_and]
    apply ih
    intro i hi
    have h := ha (i+1) (by omega)
    rw [Nat.succ_mul] at h
    rw [show d+a+i*d = a+(i*d+d) by omega]
    exact h

lemma cleared {mask n k d : ℕ} (h : clear mask n k = true)
    (hd : 0 < d) (hb : d ≤ k) : hits mask d n = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clear, Bool.and_eq_true, beq_iff_eq] at h
    by_cases eq : d = k+1
    · exact eq.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma impossible {mask n k d : ℕ} (a : ℕ) (h : clear mask n k = true)
    (hd : 0 < d) (hb : d ≤ k)
    (ha : ∀ i : ℕ, i ≤ n → mask.testBit (a+i*d) = true) : False := by
  have hx := detected mask d n a ha
  rw [cleared h hd hb, Nat.zero_testBit] at hx
  contradiction

def good (N : ℕ) := ∀ f : ℕ → Fin 2, ∃ b : Fin 2, ∃ x d : ℕ,
  1 ≤ x ∧ 0 < d ∧ ∀ i : ℕ, i < (if b = 0 then 3 else 22) → x+i*d ≤ N ∧ f (x+i*d) = b

theorem sound (N z : ℕ) (hn : N ≤ 464) (hc : valid N z = true) : ¬ good N := by
  intro h
  rw [valid, Bool.and_eq_true] at hc
  let f := fun y : ℕ => if z.testBit (y-1) then (0 : Fin 2) else 1
  obtain ⟨b,x,d,hx,hd,hprog⟩ := h f
  by_cases hb : b = 0
  · subst b
    simp only [ite_true] at hprog
    have hbnd := (hprog 2 (by decide)).1
    refine impossible (x-1) hc.1 hd (by omega) ?_
    intro i hi
    have hi' := (hprog i (by omega)).2
    rw [show x-1+i*d = x+i*d-1 by omega]
    by_cases ht : z.testBit (x+i*d-1) = true
    · exact ht
    · simp [f,ht] at hi'
  · rw [ite_eq_right hb] at hprog
    have hbnd := (hprog 21 (by decide)).1
    refine impossible (x-1) hc.2 hd (by omega) ?_
    intro i hi
    obtain ⟨hlim,hcol⟩ := hprog i (by omega)
    have hz : z.testBit (x+i*d-1) = false := by
      cases he : z.testBit (x+i*d-1) with
      | false => rfl
      | true =>
        have eq : f (x+i*d) = 0 := by simp [f,he]
        exact (hb (hcol.symm.trans eq)).elim
    rw [show x-1+i*d = x+i*d-1 by omega, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : x+i*d-1 < N), hz]
    rfl

theorem refutes (z : ℕ) (hc : valid 464 z = true) : ¬ (good 464 ∧ ¬ good 463) :=
  fun h => sound 464 z (by decide) hc h.1

end MixedGrid22

theorem Conjectures.Cuts.Refute1fd137209561f51e165d4199 : ¬ (by
  classical
  exact
    let good := fun N : ℕ => ∀ f : ℕ → Fin 2, ∃ b : Fin 2, ∃ x d : ℕ, 1 ≤ x ∧ 0 < d ∧ ∀ i : ℕ, i < (if b = 0 then 3 else 22) → x+i*d ≤ N ∧ f (x+i*d) = b
    good 464 ∧ ¬ good 463) := by
  exact MixedGrid22.refutes 11635098060437702181157521975072467559585929134314694064051433493591138491728906411929939112417536829114145481243217083043169133070975008 (by decide +kernel)
