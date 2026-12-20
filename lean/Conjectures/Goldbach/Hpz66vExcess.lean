import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/- Based on the phase profile in Le Cao, PARITY-PHASE-PROFILE.md.
   First expand over subsets of the prime set. Each resulting modulus
   contributes the sum of squared residue counts. Subtract the counts
   of the initial interval by centring at the quotient of n by d. -/

open Finset

private theorem phase66Crt (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (u v : ℕ) :
    (∀ p ∈ S, u % p = v % p) ↔ u % (∏ p ∈ S, p) = v % (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes (hs p (mem_insert_self _ _)) (hS q hq)).mpr
      exact fun he => hp (he.symm ▸ hq)
    rw [Finset.forall_mem_insert, ih hS, Finset.prod_insert hp]
    exact Nat.modEq_and_modEq_iff_modEq_mul hc

private theorem phase66Bal (n d r : ℕ) (hd : 0 < d) (hr : r < d) :
    (univ.filter (fun i : Fin n => i.val % d = r)).card = n / d ∨
    (univ.filter (fun i : Fin n => i.val % d = r)).card = n / d + 1 := by
  let s := univ.filter (fun i : Fin n => i.val % d = r)
  let q := fun i : Fin n => i.val / d
  have he (i : Fin n) (hi : i ∈ s) : d * q i + r = i.val := by
    rw [← (mem_filter.mp hi).2]
    exact Nat.div_add_mod _ _
  have hinj : Set.InjOn q (↑s : Set (Fin n)) := by
    intro i hi j hj hq
    apply Fin.ext
    exact (he i hi).symm.trans ((congrArg (fun k => d * k + r) hq).trans (he j hj))
  have hl : range (n / d) ⊆ s.image q := by
    intro k hk
    have hu := Nat.mul_le_mul_left d (show k + 1 ≤ n / d from mem_range.mp hk)
    rw [Nat.mul_succ] at hu
    have hlt : d * k + r < n :=
      lt_of_lt_of_le (Nat.add_lt_add_left hr (d * k)) (hu.trans (Nat.mul_div_le n d))
    refine mem_image.mpr ⟨⟨d * k + r,hlt⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact (Nat.mul_add_mod d k r).trans (Nat.mod_eq_of_lt hr)
    · change (d * k + r) / d = k
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hu : s.image q ⊆ range (n / d + 1) := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  have h₁ := card_le_card hl
  have h₂ := card_le_card hu
  rw [card_range, card_image_of_injOn hinj] at h₁ h₂
  change s.card = n / d ∨ s.card = n / d + 1
  omega

private def phase66Population {n : ℕ} (y : Fin n → ℕ) (d r : ℕ) : ℚ :=
  (univ.filter (fun i => y i % d = r)).card

private def phase66Collisions {n : ℕ} (y : Fin n → ℕ) (d : ℕ) : ℚ :=
  ∑ i, ∑ j, if y i % d = y j % d then (1 : ℚ) else 0

private theorem phase66Regroup {n : ℕ} (y : Fin n → ℕ) (d : ℕ) (hd : 0 < d) (f : ℕ → ℚ) :
    (∑ i, f (y i % d)) = ∑ r ∈ range d, phase66Population y d r * f r := by
  calc
    _ = ∑ i, ∑ r ∈ range d, if y i % d = r then f r else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd))]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

private theorem phase66Total {n : ℕ} (y : Fin n → ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ r ∈ range d, phase66Population y d r = (n : ℚ) := by
  simpa using (phase66Regroup y d hd (fun _ => 1)).symm

private theorem phase66Squares {n : ℕ} (y : Fin n → ℕ) (d : ℕ) (hd : 0 < d) :
    phase66Collisions y d = ∑ r ∈ range d, phase66Population y d r * phase66Population y d r := by
  rw [← phase66Regroup y d hd (phase66Population y d)]
  unfold phase66Collisions
  apply sum_congr rfl
  intro i _
  have hf (j : Fin n) : (y i % d = y j % d) ↔ (y j % d = y i % d) := eq_comm
  simp only [hf, sum_boole, phase66Population]

private theorem phase66ExcessSum {n : ℕ} (y : Fin n → ℕ) (d : ℕ) (hd : 0 < d) (q : ℚ) :
    (∑ r ∈ range d, (phase66Population y d r - q) * (phase66Population y d r - q - 1)) =
      phase66Collisions y d - (2 * q + 1) * n + d * (q * (q + 1)) := by
  calc
    _ = ∑ r ∈ range d, (phase66Population y d r * phase66Population y d r -
        (2 * q + 1) * phase66Population y d r + q * (q + 1)) := by
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, phase66Total y d hd, ← phase66Squares y d hd,
          sum_const, card_range, nsmul_eq_mul]

private theorem phase66Diff {n : ℕ} (x : Fin n → ℕ) (d : ℕ) (hd : 0 < d) :
    phase66Collisions x d - phase66Collisions (fun i : Fin n => i.val) d =
    ∑ r ∈ range d, (phase66Population x d r - ↑(n / d : ℕ)) *
      (phase66Population x d r - ↑(n / d : ℕ) - 1) := by
  let z := fun i : Fin n => i.val
  have hz : (∑ r ∈ range d, (phase66Population z d r - ↑(n / d : ℕ)) *
      (phase66Population z d r - ↑(n / d : ℕ) - 1)) = 0 := by
    apply sum_eq_zero
    intro r hr
    dsimp only [phase66Population, z]
    rcases phase66Bal n d r hd (mem_range.mp hr) with h|h <;> simp [h]
  rw [phase66ExcessSum z d hd] at hz
  rw [phase66ExcessSum x d hd]
  change phase66Collisions x d - phase66Collisions z d = _
  linarith only [hz]

private theorem phase66Expand {n : ℕ} (P : Finset ℕ) (a b : ℕ → ℚ)
    (hp : ∀ p ∈ P, Nat.Prime p) (y : Fin n → ℕ) :
    (∑ i, ∑ j, ∏ p ∈ P, (a p + if y i % p = y j % p then b p else 0)) =
    ∑ S ∈ P.powerset, (∏ p ∈ S, b p) * (∏ p ∈ P \ S, a p) * phase66Collisions y (∏ p ∈ S, p) := by
  let W := fun S : Finset ℕ => (∏ p ∈ S, b p) * (∏ p ∈ P \ S, a p)
  let D := fun S : Finset ℕ => ∏ p ∈ S, p
  let K := fun (i j : Fin n) (S : Finset ℕ) =>
    W S * (if y i % D S = y j % D S then (1 : ℚ) else 0)
  have he (i j : Fin n) :
      (∏ p ∈ P, (a p + if y i % p = y j % p then b p else 0)) = ∑ S ∈ P.powerset, K i j S := by
    let B := fun p => if y i % p = y j % p then b p else (0 : ℚ)
    calc
      _ = ∏ p ∈ P, (B p + a p) := prod_congr rfl fun _ _ => add_comm _ _
      _ = _ := by
        rw [prod_add]
        apply sum_congr rfl
        intro S hS
        have hprime := fun p (h : p ∈ S) => hp p (mem_powerset.mp hS h)
        dsimp only [B, K, W, D]
        simp only [prod_ite_zero, phase66Crt S hprime]
        split <;> simp
  simp_rw [he]
  calc
    _ = ∑ i, ∑ S ∈ P.powerset, ∑ j, K i j S := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      unfold phase66Collisions
      simp only [mul_sum]
      rfl

theorem Conjectures.Goldbach.Hpz66vExcess : (by
  classical
  exact
    ∀ (P : Finset ℕ) (n : ℕ) (x : Fin n → ℕ) (a b : ℕ → ℚ),
      (∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ 0 < a p ∧ 0 < b p) →
      let E := fun y : Fin n → ℕ => ∑ i, ∑ j, ∏ p ∈ P, (a p + if y i % p = y j % p then b p else 0)
      let C := fun (d r : ℕ) => ((Finset.univ.filter (fun i => x i % d = r)).card : ℚ) - ((n/d : ℕ) : ℚ)
      let H := fun d : ℕ => ∑ r ∈ Finset.range d, C d r * (C d r - 1)
      E x - E (fun i => i.val) =
        ∑ S ∈ P.powerset, (∏ p ∈ S, b p) * (∏ p ∈ P \ S, a p) * H (∏ p ∈ S, p)) := by
  classical
  intro P n x a b h E C H
  have hp (p : ℕ) (hmem : p ∈ P) : Nat.Prime p := (h p hmem).1
  dsimp only [E]
  rw [phase66Expand P a b hp x, phase66Expand P a b hp (fun i : Fin n => i.val), ← sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have hd : 0 < ∏ p ∈ S, p :=
    prod_pos fun p hmem => (hp p (mem_powerset.mp hS hmem)).pos
  rw [← mul_sub, phase66Diff x _ hd]
  rfl
