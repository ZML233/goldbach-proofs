import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Hpl18sPhasePairsAux

open Finset

private lemma int_sum_comm {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → β → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
      rw [Finset.sum_insert hau, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_insert hau]

private lemma mod_lt_two_mul {x q : ℕ} (hx : x < 2 * q) :
    x % q = if x < q then x else x - q := by
  by_cases h : x < q
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [h]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cyclic_shift_sum {q x : ℕ} (hq : 0 < q) (hx : x < q) (f : ℕ → ℤ) :
    (∑ t ∈ Finset.range q, f ((t + x) % q)) = ∑ t ∈ Finset.range q, f t := by
  refine Finset.sum_bij (fun t _ => (t + x) % q) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  · intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_range] at ht1 ht2
    have h1 := mod_lt_two_mul (x := t1 + x) (q := q) (by omega)
    have h2 := mod_lt_two_mul (x := t2 + x) (q := q) (by omega)
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · intro u hu
    rw [Finset.mem_range] at hu
    let t := (u + q - x) % q
    refine ⟨t, Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    dsimp [t]
    rw [Nat.mod_add_mod]
    have hsum : u + q - x + x = u + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · intro _ _
    rfl

end Hpl18sPhasePairsAux

theorem Conjectures.Goldbach.Hpl18sPhasePairs : (by
  classical
  exact
    ∀ (q : ℕ) (I : Finset ℕ) (a b : ℕ → ℕ) (w : ℕ → ℤ), 0 < q →
    (∀ i ∈ I, a i < q ∧ b i < q) →
    let R := Finset.range q
    let d := fun x : ℕ => (∑ i ∈ I, if b i = x then w i else 0) -
      (∑ i ∈ I, if a i = x then w i else 0)

    ∀ F : ℕ → ℤ,
    let E := fun h : ℕ => ∑ t ∈ R, (F ((t + h) % q) - F t) ^ 2
    let W := fun t : ℕ => ∑ i ∈ I, w i * (F ((t + b i) % q) - F ((t + a i) % q))
    2 * (∑ t ∈ R, (W t) ^ 2) + (∑ x ∈ R, ∑ y ∈ R, d x * d y * E ((y + q - x) % q)) = 0) := by
  classical
  intro q I a b w hq hab R d F E W
  have hd_sum : ∑ x ∈ R, d x = 0 := by
    dsimp [d, R]
    rw [Finset.sum_sub_distrib]
    have hb_eq : (∑ x ∈ Finset.range q, ∑ i ∈ I, if b i = x then w i else 0) = ∑ i ∈ I, w i := by
      rw [Hpl18sPhasePairsAux.int_sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hb_mem : b i ∈ Finset.range q := Finset.mem_range.mpr (hab i hi).2
      simp [hb_mem]
    have ha_eq : (∑ x ∈ Finset.range q, ∑ i ∈ I, if a i = x then w i else 0) = ∑ i ∈ I, w i := by
      rw [Hpl18sPhasePairsAux.int_sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ha_mem : a i ∈ Finset.range q := Finset.mem_range.mpr (hab i hi).1
      simp [ha_mem]
    rw [hb_eq, ha_eq, sub_self]
  have hW_eq : ∀ t : ℕ, W t = ∑ x ∈ R, d x * F ((t + x) % q) := by
    intro t
    dsimp [W, d, R]
    have h1 : (∑ x ∈ Finset.range q,
        ((∑ i ∈ I, if b i = x then w i else 0) - (∑ i ∈ I, if a i = x then w i else 0)) *
          F ((t + x) % q)) =
        (∑ x ∈ Finset.range q, ∑ i ∈ I, (if b i = x then w i else 0) * F ((t + x) % q)) -
        (∑ x ∈ Finset.range q, ∑ i ∈ I, (if a i = x then w i else 0) * F ((t + x) % q)) := by
      have hsub : ∀ x ∈ Finset.range q,
          ((∑ i ∈ I, if b i = x then w i else 0) - (∑ i ∈ I, if a i = x then w i else 0)) *
            F ((t + x) % q) =
          (∑ i ∈ I, (if b i = x then w i else 0) * F ((t + x) % q)) -
          (∑ i ∈ I, (if a i = x then w i else 0) * F ((t + x) % q)) := by
        intro x _
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
    rw [h1]
    have hb_part :
        (∑ x ∈ Finset.range q, ∑ i ∈ I, (if b i = x then w i else 0) * F ((t + x) % q)) =
          ∑ i ∈ I, w i * F ((t + b i) % q) := by
      rw [Hpl18sPhasePairsAux.int_sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hb_mem : b i ∈ Finset.range q := Finset.mem_range.mpr (hab i hi).2
      have hite : ∀ x ∈ Finset.range q,
          (if b i = x then w i else 0) * F ((t + x) % q) =
          if b i = x then w i * F ((t + x) % q) else 0 := fun x _ => by
        by_cases hx : b i = x <;> simp [hx]
      rw [Finset.sum_congr rfl hite]
      simp [hb_mem]
    have ha_part :
        (∑ x ∈ Finset.range q, ∑ i ∈ I, (if a i = x then w i else 0) * F ((t + x) % q)) =
          ∑ i ∈ I, w i * F ((t + a i) % q) := by
      rw [Hpl18sPhasePairsAux.int_sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ha_mem : a i ∈ Finset.range q := Finset.mem_range.mpr (hab i hi).1
      have hite : ∀ x ∈ Finset.range q,
          (if a i = x then w i else 0) * F ((t + x) % q) =
          if a i = x then w i * F ((t + x) % q) else 0 := fun x _ => by
        by_cases hx : a i = x <;> simp [hx]
      rw [Finset.sum_congr rfl hite]
      simp [ha_mem]
    rw [hb_part, ha_part, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  let S2 : ℤ := ∑ t ∈ R, (F t) ^ 2
  have hE_eq : ∀ x ∈ R, ∀ y ∈ R,
      E ((y + q - x) % q) =
        2 * S2 - 2 * ∑ t ∈ R, F ((t + x) % q) * F ((t + y) % q) := by
    intro x hx y hy
    have hx_lt : x < q := Finset.mem_range.mp hx
    have hy_lt : y < q := Finset.mem_range.mp hy
    dsimp [E, R]
    rw [← Hpl18sPhasePairsAux.cyclic_shift_sum hq hx_lt
      (fun u => (F ((u + (y + q - x) % q) % q) - F u) ^ 2)]
    have hshift : ∀ t ∈ Finset.range q,
        (F (((t + x) % q + (y + q - x) % q) % q) - F ((t + x) % q)) ^ 2 =
        (F ((t + y) % q) ^ 2 + F ((t + x) % q) ^ 2) -
          2 * (F ((t + x) % q) * F ((t + y) % q)) := by
      intro t _
      have hmod : ((t + x) % q + (y + q - x) % q) % q = (t + y) % q := by
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have hsum : t + x + (y + q - x) = t + y + q := by omega
        rw [hsum, Nat.add_mod_right]
      rw [hmod]
      ring
    rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Hpl18sPhasePairsAux.cyclic_shift_sum hq hy_lt (fun u => (F u) ^ 2),
      Hpl18sPhasePairsAux.cyclic_shift_sum hq hx_lt (fun u => (F u) ^ 2),
      ← Finset.mul_sum]
    dsimp [S2, R]
    ring
  have hdouble :
      (∑ x ∈ R, ∑ y ∈ R, d x * d y * E ((y + q - x) % q)) =
        -(2 * ∑ t ∈ R, (W t) ^ 2) := by
    have hterm : ∀ x ∈ R, ∀ y ∈ R,
        d x * d y * E ((y + q - x) % q) =
        d x * d y * (2 * S2) -
          2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) := by
      intro x hx y hy
      rw [hE_eq x hx y hy, mul_sub]
      congr 1
      rw [← mul_assoc, mul_comm (d x * d y) 2, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    calc ∑ x ∈ R, ∑ y ∈ R, d x * d y * E ((y + q - x) % q)
        = ∑ x ∈ R, ∑ y ∈ R,
            (d x * d y * (2 * S2) -
              2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q))) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
      _ = (∑ x ∈ R, ∑ y ∈ R, d x * d y * (2 * S2)) -
            ∑ x ∈ R, ∑ y ∈ R, 2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) := by
          have h1 : ∀ x ∈ R,
              (∑ y ∈ R, (d x * d y * (2 * S2) -
                2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)))) =
              (∑ y ∈ R, d x * d y * (2 * S2)) -
                ∑ y ∈ R, 2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) :=
            fun x _ => Finset.sum_sub_distrib _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      _ = 0 - 2 * ∑ t ∈ R, (W t) ^ 2 := by
          congr 1
          · have hz : (∑ x ∈ R, ∑ y ∈ R, d x * d y * (2 * S2)) =
                (∑ x ∈ R, d x) * ((∑ y ∈ R, d y) * (2 * S2)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum (s := R) (a := d x), Finset.sum_mul]
            rw [hz, hd_sum, zero_mul]
          · calc ∑ x ∈ R, ∑ y ∈ R, 2 * ∑ t ∈ R, (d x * F ((t + x) % q)) * (d y * F ((t + y) % q))
                = 2 * ∑ x ∈ R, ∑ y ∈ R, ∑ t ∈ R,
                    (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
              _ = 2 * ∑ x ∈ R, ∑ t ∈ R, ∑ y ∈ R,
                    (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) := by
                  congr 1
                  exact Finset.sum_congr rfl fun x _ => Hpl18sPhasePairsAux.int_sum_comm R R _
              _ = 2 * ∑ t ∈ R, ∑ x ∈ R, ∑ y ∈ R,
                    (d x * F ((t + x) % q)) * (d y * F ((t + y) % q)) := by
                  congr 1
                  exact Hpl18sPhasePairsAux.int_sum_comm R R _
              _ = 2 * ∑ t ∈ R, (W t) ^ 2 := by
                  congr 1
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [hW_eq t, sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ = -(2 * ∑ t ∈ R, (W t) ^ 2) := zero_sub _
  rw [hdouble]
  ring
