import Mathlib

open Finset

private theorem vote_core (A B : Finset ℕ) (q u : ℕ) (hq : 0 < q) :
    (∑ a ∈ A, ∑ b ∈ B.filter (fun b => (a + b) % q = u), (a + b)) =
      ∑ s ∈ Finset.range q,
        ((∑ a ∈ (A.filter (fun a => a % q = s)), a) *
          ((B.filter (fun b => (s + b) % q = u)).card) +
         ((A.filter (fun a => a % q = s)).card) *
          (∑ b ∈ (B.filter (fun b => (s + b) % q = u)), b)) := by
  classical
  let L := fun s => A.filter (fun a => a % q = s)
  let R := fun s => B.filter (fun b => (s + b) % q = u)
  have hmod : ∀ a b : ℕ, (a + b) % q = (a % q + b) % q := by
    intro a b
    rw [Nat.add_mod, Nat.add_mod (a % q) b]
    simp
  have hinner : ∀ a : ℕ,
      (∑ b ∈ B.filter (fun b => (a + b) % q = u), (a + b)) =
        ∑ b ∈ R (a % q), (a + b) := by
    intro a
    congr 1
    ext b
    simp only [R, Finset.mem_filter]
    rw [hmod a b]
  have hfib : (∑ a ∈ A, ∑ b ∈ R (a % q), (a + b)) =
      ∑ s ∈ Finset.range q, ∑ a ∈ L s, ∑ b ∈ R s, (a + b) := by
    have h := (Finset.sum_fiberwise_eq_sum_filter (s := A)
      (t := Finset.range q) (g := fun a : ℕ => a % q)
      (f := fun a => ∑ b ∈ R (a % q), (a + b))).symm
    have hfilter : A.filter (fun a => a % q ∈ Finset.range q) = A := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      exact Finset.mem_range.mpr (Nat.mod_lt a hq)
    rw [hfilter] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro s hs
    dsimp [L]
    apply Finset.sum_congr rfl
    intro a ha
    have hame : a % q = s := (Finset.mem_filter.mp ha).2
    rw [hame]
  have hterm : ∀ s ∈ Finset.range q,
      (∑ a ∈ L s, ∑ b ∈ R s, (a + b)) =
        (∑ a ∈ L s, a) * (R s).card + (L s).card * (∑ b ∈ R s, b) := by
    intro s hs
    calc
      ∑ a ∈ L s, ∑ b ∈ R s, (a + b)
        = ∑ a ∈ L s, (a * (R s).card + ∑ b ∈ R s, b) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            simp [Nat.mul_comm]
      _ = (∑ a ∈ L s, a * (R s).card) + ∑ a ∈ L s, ∑ b ∈ R s, b := by
            rw [Finset.sum_add_distrib]
      _ = ((∑ a ∈ L s, a) * (R s).card) +
            (L s).card * (∑ b ∈ R s, b) := by
            congr 2
            · rw [← Finset.sum_mul]
            · rw [Finset.sum_const, nsmul_eq_mul]
              simp
  calc
    (∑ a ∈ A, ∑ b ∈ B.filter (fun b => (a + b) % q = u), (a + b))
      = ∑ a ∈ A, ∑ b ∈ R (a % q), (a + b) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hinner a
    _ = ∑ s ∈ Finset.range q, ∑ a ∈ L s, ∑ b ∈ R s, (a + b) := hfib
    _ = ∑ s ∈ Finset.range q,
        ((∑ a ∈ L s, a) * (R s).card + (L s).card * (∑ b ∈ R s, b)) := by
          apply Finset.sum_congr rfl
          intro s hs
          exact hterm s hs


theorem Conjectures.Goldbach.Hpy25aVoteSum : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (q u : ℕ), 0 < q →
      let L := fun s => A.filter (fun a => a % q = s)
      let R := fun s => B.filter (fun b => (s + b) % q = u)
      (∑ a ∈ A, ∑ b ∈ B.filter (fun b => (a + b) % q = u), (a+b)) =
        ∑ s ∈ Finset.range q, ((∑ a ∈ L s, a) * (R s).card + (L s).card * (∑ b ∈ R s, b))) := by
  intro A B q u hq
  exact vote_core A B q u hq
