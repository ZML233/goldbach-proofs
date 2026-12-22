import Mathlib

theorem Conjectures.Bsd.ClosureQpNormalizationArithmetic : (by
  classical
  exact
    let qp : ℕ → ℕ → ℝ := fun a b =>
          match a, b with
          | 0, 0 => 1
          | _, _ => (a.succ : ℝ) / b.succ
        let cPowStep : ℕ → ℕ → ℕ → ℕ := fun a n h => h ^ 256 * a ^ (n % 256)
        let cPow : ℕ → ℕ → ℕ := fun a n =>
          cPowStep a n (cPowStep a (n / 256) (a ^ ((n / 256) / 256)))
        (∀ a b : ℕ, qp a b = (a.succ : ℝ) / b.succ) ∧
        (∀ a b : ℕ, 0 < qp a b) ∧
        (∀ a : ℕ, (a.succ : ℝ) = qp a 0) ∧
        (∀ a b c d p q : ℕ,
          (((a.succ * d.succ) + (c.succ * b.succ)) * q.succ).beq
            ((b.succ * d.succ) * p.succ) = true →
          qp a b + qp c d = qp p q) ∧
        (∀ a b c d p q : ℕ,
          (((a.succ * c.succ) * q.succ).beq ((b.succ * d.succ) * p.succ) = true) →
          qp a b * qp c d = qp p q) ∧
        (∀ a b : ℕ, (qp a b)⁻¹ = qp b a) ∧
        (∀ a n : ℕ, cPowStep a n (a ^ (n / 256)) = a ^ n) ∧
        (∀ a n : ℕ, cPow a n = a ^ n) ∧
        (∀ a b n p q : ℕ,
          ((cPow a.succ n).beq p.succ && (cPow b.succ n).beq q.succ) = true →
          qp a b ^ n = qp p q)) := by
  classical
  dsimp only
  have hq : ∀ x y : ℕ,
      (match x, y with
        | 0, 0 => (1 : ℝ)
        | _, _ => (x.succ : ℝ) / (y.succ : ℝ)) = (x.succ : ℝ) / (y.succ : ℝ) := by
    intro x y
    rcases x with _ | x <;> rcases y with _ | y <;> simp
  have hstep : ∀ a m : ℕ, (a ^ (m / 256)) ^ 256 * a ^ (m % 256) = a ^ m := by
    intro a m
    rw [← pow_mul, ← pow_add, Nat.mul_comm (m / 256) 256, Nat.div_add_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rcases a with _ | a <;> rcases b with _ | b <;> simp
  · intro a b
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [Nat.cast_succ] <;> positivity
  · intro a
    cases a <;> simp
  · intro a b c d p q h
    simp only [Nat.beq_eq] at h
    have h1 : ((a.succ * d.succ) + (c.succ * b.succ)) * q.succ =
        (b.succ * d.succ) * p.succ := h
    simp only [hq]
    have hR : (((a.succ : ℕ) : ℝ) * ((d.succ : ℕ) : ℝ) + ((c.succ : ℕ) : ℝ) * ((b.succ : ℕ) : ℝ)) *
          ((q.succ : ℕ) : ℝ) = ((b.succ : ℕ) : ℝ) * ((d.succ : ℕ) : ℝ) * ((p.succ : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hb : (b.succ : ℝ) ≠ 0 := by positivity
    have hd : (d.succ : ℝ) ≠ 0 := by positivity
    have hq' : (q.succ : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hR
  · intro a b c d p q h
    simp only [Nat.beq_eq] at h
    simp only [hq]
    have hR : (((a.succ : ℕ) : ℝ) * ((c.succ : ℕ) : ℝ)) * ((q.succ : ℕ) : ℝ) =
        (((b.succ : ℕ) : ℝ) * ((d.succ : ℕ) : ℝ)) * ((p.succ : ℕ) : ℝ) := by
      exact_mod_cast h
    have hb : (b.succ : ℝ) ≠ 0 := by positivity
    have hd : (d.succ : ℝ) ≠ 0 := by positivity
    have hq' : (q.succ : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hR
  · intro a b
    simp only [hq]
    exact inv_div _ _
  · intro a n
    exact hstep a n
  · intro a n
    rw [hstep a (n / 256), hstep a n]
  · intro a b n p q h
    obtain ⟨h1b, h2b⟩ := Bool.and_eq_true_iff.mp h
    have h1 := Nat.eq_of_beq_eq_true h1b
    have h2 := Nat.eq_of_beq_eq_true h2b
    have e1 : a.succ ^ n = p.succ := by
      have hh := h1
      rw [hstep a.succ (n / 256), hstep a.succ n] at hh
      exact hh
    have e2 : b.succ ^ n = q.succ := by
      have hh := h2
      rw [hstep b.succ (n / 256), hstep b.succ n] at hh
      exact hh
    simp only [hq]
    have e1R : ((a.succ : ℕ) : ℝ) ^ n = ((p.succ : ℕ) : ℝ) := by exact_mod_cast e1
    have e2R : ((b.succ : ℕ) : ℝ) ^ n = ((q.succ : ℕ) : ℝ) := by exact_mod_cast e2
    rw [div_pow, e1R, e2R]
