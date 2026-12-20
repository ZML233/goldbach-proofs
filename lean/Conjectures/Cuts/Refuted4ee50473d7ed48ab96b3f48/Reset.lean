import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Core
import Mathlib.Data.Finset.Max

/-!
Layer zero is the set to which a retreat returns. From a later layer,
one direction advances and one returns. Each direction accounts for
four commands, whether their destinations are distinct or not.
-/

namespace Drift

open Finset

structure Reset (n L : ℕ) (S : ℕ → Finset ℕ) : Prop where
  start : (S 0).Nonempty
  valid : ∀ i < L, ∀ x ∈ S i, Valid n x
  bad : ∀ i < L, ∀ x ∈ S i, ¬ Good n x
  first : ∀ x ∈ S 0, ∀ j < 8,
    Stable n (S 1) (jump n x j) ∨ Stable n (S 0) (jump n x j)
  turn : ∀ i, 0 < i → i < L → ∀ x ∈ S i, ∃ s : Bool, ∀ j < 8,
    if decide (j % 4 < 2) = s then Stable n (S (i+1)) (jump n x j)
    else Stable n (S 0) (jump n x j)

variable {n L i x B m d : ℕ} {S : ℕ → Finset ℕ} {h : ℕ → ℕ}

theorem sum_split_commands (s : Bool) (a b : ℕ) :
    (∑ j ∈ range 8, if decide (j % 4 < 2) = s then a else b) = 4*a + 4*b := by
  cases s <;> simp [sum_range_succ] <;> omega

namespace Reset

theorem enter (R : Reset n L S) (hL : 0 < L) (hh : Potential n B h)
    (hx : x ∈ S 0) (hm : ∀ y ∈ S 0, h x ≤ h y) :
    ∃ y ∈ S 1, h y + 1 ≤ h x := by
  by_contra fail
  have h' : ∀ y ∈ S 1, h x ≤ h y := by
    intro y hy
    exact le_of_not_gt (fun lt => fail ⟨y, hy, lt⟩)
  have hb (j : ℕ) (hj : j ∈ range 8) : h x ≤ h (jump n x j) := by
    rcases R.first x hx j (mem_range.mp hj) with hs | hs
    · exact hs.lower hh h'
    · exact hs.lower hh hm
  have hsum := sum_le_sum hb
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at hsum
  have hcost := hh.2 x (R.valid 0 hL x hx) (R.bad 0 hL x hx)
  omega

/-- If the deficit below the initial minimum plus two is at least d,
an advancing destination has deficit at least twice that. -/
theorem double (R : Reset n L S) (hh : Potential n B h)
    (hm : ∀ y ∈ S 0, m ≤ h y) (hi : 0 < i) (hil : i < L)
    (hx : x ∈ S i) (hd : h x + d ≤ m + 2) :
    ∃ y ∈ S (i+1), h y + 2*d ≤ m + 2 := by
  by_contra fail
  have h' : ∀ y ∈ S (i+1), m+3-2*d ≤ h y := by
    intro y hy
    have hn : ¬ h y + 2*d ≤ m + 2 := fun ht => fail ⟨y, hy, ht⟩
    omega
  obtain ⟨s, hs⟩ := R.turn i hi hil x hx
  have hb (j : ℕ) (hj : j ∈ range 8) :
      (if decide (j % 4 < 2) = s then m+3-2*d else m) ≤ h (jump n x j) := by
    have hr := hs j (mem_range.mp hj)
    split <;> rename_i hc
    · rw [ite_eq_left hc] at hr
      exact hr.lower hh h'
    · rw [ite_eq_right hc] at hr
      exact hr.lower hh hm
  have hsum := sum_le_sum hb
  rw [sum_split_commands] at hsum
  have hcost := hh.2 x (R.valid i hil x hx) (R.bad i hil x hx)
  omega

theorem descend (R : Reset n L S) (hh : Potential n B h)
    (hx : x ∈ S 0) (hm : ∀ y ∈ S 0, h x ≤ h y) (hi : i < L) :
    ∃ y ∈ S (i+1), h y + 3 * 2^i ≤ h x + 2 := by
  induction i with
  | zero =>
    obtain ⟨y, hy, hlt⟩ := R.enter hi hh hx hm
    exact ⟨y, hy, by rw [pow_zero]; omega⟩
  | succ i ih =>
    obtain ⟨y, hy, ht⟩ := ih (by omega)
    obtain ⟨z, hz, hl⟩ := R.double hh hm (Nat.succ_pos i) hi hy ht
    refine ⟨z, hz, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem bound (R : Reset n L S) (hL : 0 < L) (hh : Potential n B h) :
    3 * 2^(L-1) ≤ B+2 := by
  obtain ⟨x, hx, hm⟩ := (S 0).exists_min_image h R.start
  obtain ⟨y, _, hy⟩ := R.descend hh hx hm (show L-1 < L by omega)
  have hb := hh.1 x (R.valid 0 hL x hx)
  omega

theorem refute (R : Reset n L S) (hL : 0 < L) (hn : 16384 ≤ n) (he : Even n)
    (hlt : (Nat.log 2 n)^3 + 2 < 3 * 2^(L-1)) : ¬ Frozen := by
  intro H
  obtain ⟨_, hh⟩ := frozen_iff.mp H n hn he
  exact Nat.not_lt_of_le (R.bound hL hh) hlt

end Reset
end Drift

namespace Drift

open Finset

/-- Both sides carry the same movable least prime factor. -/
structure High (n x p : ℕ) : Prop where
  factor : x.minFac = p
  complement : (n-x).minFac = p
  odd : x % 2 = 1
  oddp : p % 2 = 1
  lo : p+20 ≤ x
  hi : x+p+20 ≤ n

/-- The two different sets reached, in left to right order. -/
def Arms (n : ℕ) (A D : Finset ℕ) (x : ℕ) : Prop :=
  ∀ j < 8, if decide (j % 4 < 2) = true then Stable n A (jump n x j)
    else Stable n D (jump n x j)

variable {n x p L j : ℕ} {A D : Finset ℕ} {S : ℕ → Finset ℕ}

theorem High.valid (hh : High n x p) : Valid n x := by
  obtain ⟨_, _, ho, _, hl, hr⟩ := hh
  exact ⟨by omega, by omega, ho⟩

theorem High.not_prime (hh : High n x p) : ¬ x.Prime ∧ ¬ (n-x).Prime := by
  obtain ⟨hx, hy, _, _, hl, hr⟩ := hh
  constructor <;> intro hp <;> have := hp.minFac_eq <;> omega

theorem High.bad (hh : High n x p) : ¬ Good n x :=
  fun hg => hh.not_prime.1 hg.1

theorem High.jump_as (hh : High n x p) (j : ℕ) :
    jump n x j =
      if j % 4 < 2 then x-(if j % 2 = 0 then p-1 else p+1)
      else x+(if j % 2 = 0 then p-1 else p+1) := by
  have hf : (if j < 4 then x else n-x).minFac = p := by
    split
    · exact hh.factor
    · exact hh.complement
  have hn : ¬ (if j < 4 then x else n-x).Prime := by
    split
    · exact hh.not_prime.1
    · exact hh.not_prime.2
  have hv : Valid n (if j % 4 < 2 then x-(if j % 2 = 0 then p-1 else p+1)
        else x+(if j % 2 = 0 then p-1 else p+1)) := by
    obtain ⟨_, _, ho, hp, hl, hr⟩ := hh
    unfold Valid
    split_ifs <;> omega
  simp only [jump, hf, hn, hv, not_true_eq_false, or_self, ite_false]

theorem High.arms (hh : High n x p)
    (left : ∀ d : ℕ, d = 10 ∨ d = 12 → Stable n A (x-p-11+d))
    (right : ∀ d : ℕ, d = 10 ∨ d = 12 → Stable n D (x+p-11+d)) :
    Arms n A D x := by
  have lo := hh.lo
  have hp := hh.oddp
  intro j _
  simp only [hh.jump_as, decide_eq_true_eq]
  by_cases hdir : j % 4 < 2
  · rw [ite_eq_left hdir, ite_eq_left hdir]
    by_cases he : j % 2 = 0
    · rw [ite_eq_left he, show x-(p-1) = x-p-11+12 by omega]
      exact left 12 (.inr rfl)
    · rw [ite_eq_right he, show x-(p+1) = x-p-11+10 by omega]
      exact left 10 (.inl rfl)
  · rw [ite_eq_right hdir, ite_eq_right hdir]
    by_cases he : j % 2 = 0
    · rw [ite_eq_left he, show x+(p-1) = x+p-11+10 by omega]
      exact right 10 (.inl rfl)
    · rw [ite_eq_right he, show x+(p+1) = x+p-11+12 by omega]
      exact right 12 (.inr rfl)

theorem Reset.of_arms (start : (S 0).Nonempty)
    (valid : ∀ i < L, ∀ x ∈ S i, Valid n x)
    (bad : ∀ i < L, ∀ x ∈ S i, ¬ Good n x)
    (first : ∀ x ∈ S 0, Arms n (S 1) (S 1) x)
    (turn : ∀ i, 0 < i → i < L → ∀ x ∈ S i,
      Arms n (S 0) (S (i+1)) x ∨ Arms n (S (i+1)) (S 0) x) :
    Reset n L S := by
  refine ⟨start, valid, bad, ?_, ?_⟩
  · intro x hx j hj
    exact Or.inl (by simpa only [ite_self] using first x hx j hj)
  · intro i hi hL x hx
    rcases turn i hi hL x hx with hr | hl
    · refine ⟨false, fun j hj => ?_⟩
      have h := hr j hj
      cases hs : decide (j % 4 < 2) <;> simpa [hs] using h
    · exact ⟨true, hl⟩

end Drift
