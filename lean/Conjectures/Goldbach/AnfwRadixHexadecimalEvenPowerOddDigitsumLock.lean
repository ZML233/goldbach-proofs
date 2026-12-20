import Mathlib

theorem Conjectures.Goldbach.AnfwRadixHexadecimalEvenPowerOddDigitsumLock : (by
  classical
  exact
    (∀ m a b : ℕ, 1 ≤ m → a % 16 ≠ 0 → 1 ≤ b → a + b = 16 ^ m →
      (Nat.digits 16 a).sum + (Nat.digits 16 b).sum = 15 * m + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      3 ≤ (Nat.digits 16 p).sum ∧ ((Nat.digits 16 p).sum).Prime ∧
      3 ≤ (Nat.digits 16 q).sum ∧ ((Nat.digits 16 q).sum).Prime ∧
      p + q = 16 ^ (2 * k))) := by
  have decompose (x : ℕ) :
      (Nat.digits 16 x).sum = x % 16 + (Nat.digits 16 (x/16)).sum := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Nat.digits_def' (by decide : 1 < 16) (show 0 < x by omega), List.sum_cons]
  have complement (j x y : ℕ) (he : x+y+1=16^j) :
      (Nat.digits 16 x).sum + (Nat.digits 16 y).sum = 15*j := by
    induction j generalizing x y with
    | zero =>
      rw [pow_zero] at he
      simp [show x=0 by omega,show y=0 by omega]
    | succ j ih =>
      rw [pow_succ] at he
      have ht := ih (x/16) (y/16) (by omega)
      rw [decompose x,decompose y]
      omega
  have first (m a b : ℕ) (hm : 1 ≤ m) (ha : a % 16 ≠ 0)
      (_hb : 1 ≤ b) (he : a+b=16^m) :
      (Nat.digits 16 a).sum + (Nat.digits 16 b).sum = 15*m+1 := by
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ] at he
      have ht := complement m (a/16) (b/16) (by omega)
      rw [decompose a,decompose b]
      omega
  refine ⟨first,?_⟩
  rintro k hk ⟨p,q,hp,_,hp',hq',ha,ha',hb,hb',he⟩
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := ha'.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := hb'.odd_of_ne_two (by omega)
  have := first (2*k) p q (by omega) (by omega) (by omega) he
  omega
