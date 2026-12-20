import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz56vPack : (by
  classical
  exact
    ∀ (X : Finset ℕ) (e : ℕ → ℕ) (M d : ℕ),
      0 < d → (∀ x ∈ X, e x ≤ d) → (∑ x ∈ X, e x) ≤ M →
      (∑ x ∈ X, e x * (e x + 1)) ≤
        M / d * d * (d + 1) + M % d * (M % d + 1)) := by
  classical
  intro X e M d hd hbound hsum
  set f : ℕ → ℕ := fun s => s / d * d * (d + 1) + s % d * (s % d + 1) with hf
  have hstep : ∀ s a : ℕ, a ≤ d → f s + a * (a + 1) ≤ f (s + a) := by
    intro s a ha
    have hmod : s % d < d := Nat.mod_lt _ hd
    have hds : s = d * (s / d) + s % d := (Nat.div_add_mod s d).symm
    rcases lt_or_ge (s % d + a) d with hlt | hge
    · have hrw : s + a = d * (s / d) + (s % d + a) := by omega
      have h1 : (s + a) / d = s / d := by
        rw [hrw, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have h2 : (s + a) % d = s % d + a := by
        rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp only [hf, h1, h2]
      nlinarith [Nat.zero_le (s % d), Nat.zero_le a]
    · have hlt2 : s % d + a - d < d := by omega
      have hexp : d * (s / d + 1) = d * (s / d) + d := by ring
      have hrw : s + a = d * (s / d + 1) + (s % d + a - d) := by omega
      have h1 : (s + a) / d = s / d + 1 := by
        rw [hrw, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt2, Nat.add_zero]
      have h2 : (s + a) % d = s % d + a - d := by
        rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      simp only [hf, h1, h2]
      set u := s % d + a - d with hu
      have hru : s % d + a = d + u := by omega
      have hau : u ≤ a := by omega
      have had : a ≤ d := ha
      have key : s % d * (s % d + 1) + a * (a + 1) ≤ d * (d + 1) + u * (u + 1) := by
        nlinarith [Nat.sub_add_cancel hau, Nat.sub_add_cancel had]
      nlinarith [key]
  have hmono : ∀ s t : ℕ, s ≤ t → f s ≤ f t := by
    intro s t hst
    have hstep1 : ∀ n : ℕ, f n ≤ f (n + 1) := by
      intro n
      have := hstep n 1 hd
      omega
    exact monotone_nat_of_le_succ hstep1 hst
  have hmain : ∀ Y : Finset ℕ, (∀ x ∈ Y, e x ≤ d) →
      (∑ x ∈ Y, e x * (e x + 1)) ≤ f (∑ x ∈ Y, e x) := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => simp [hf]
    | insert x Y hx ih =>
      intro hb
      rw [sum_insert hx, sum_insert hx]
      have h1 : (∑ y ∈ Y, e y * (e y + 1)) ≤ f (∑ y ∈ Y, e y) :=
        ih (fun y hy => hb y (mem_insert_of_mem hy))
      have h2 := hstep (∑ y ∈ Y, e y) (e x) (hb x (mem_insert_self x Y))
      have h3 : f ((∑ y ∈ Y, e y) + e x) = f (e x + ∑ y ∈ Y, e y) := by
        rw [Nat.add_comm]
      omega
  exact le_trans (hmain X hbound) (hmono _ _ hsum)
