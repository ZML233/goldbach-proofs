import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz55sCycle : (by
  classical
  exact
    ∀ (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (a b c d : ℕ → ℕ)
        (w : ℕ → ℝ) (f : ℕ → ℕ → ℤ) (x y : ℕ → ℤ),
      let A := fun t => ({(a t,c t),(a t,d t),(b t,c t),(b t,d t)} : Finset (ℕ × ℕ))
      (∀ i, x i ^ 2 = 1 ∧ y i ^ 2 = 1) →
      (∀ t ∈ T, 0 ≤ w t ∧ A t ⊆ P ∧
        f (a t) (c t) * f (a t) (d t) * f (b t) (c t) * f (b t) (d t) = -1) →
      (∑ t ∈ T, w t) ≤ ∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
        ∑ t ∈ T.filter (fun t => p ∈ A t), w t) := by
  classical
  intro T P a b c d w f x y A hxy hT
  have hrhs :
      (∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
        ∑ t ∈ T.filter (fun t => p ∈ A t), w t) =
      ∑ t ∈ T, ∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
        if p ∈ A t then w t else 0 := by
    calc
      (∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
        ∑ t ∈ T.filter (fun t => p ∈ A t), w t)
          = ∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
              ∑ t ∈ T, if p ∈ A t then w t else 0 :=
            Finset.sum_congr rfl fun p _ => by rw [Finset.sum_filter]
      _ = ∑ t ∈ T, ∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
            if p ∈ A t then w t else 0 := Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨hw, hsub, hprod⟩ := hT t ht
  have hex : ∃ p ∈ A t, f p.1 p.2 ≠ x p.1 * y p.2 := by
    by_contra hall
    have hall' : ∀ p ∈ A t, f p.1 p.2 = x p.1 * y p.2 :=
      fun p hp => Classical.byContradiction fun hneq => hall ⟨p, hp, hneq⟩
    have h1 : f (a t) (c t) = x (a t) * y (c t) := hall' (a t, c t) (by simp [A])
    have h2 : f (a t) (d t) = x (a t) * y (d t) := hall' (a t, d t) (by simp [A])
    have h3 : f (b t) (c t) = x (b t) * y (c t) := hall' (b t, c t) (by simp [A])
    have h4 : f (b t) (d t) = x (b t) * y (d t) := hall' (b t, d t) (by simp [A])
    have hxa : x (a t) ^ 2 = 1 := (hxy (a t)).1
    have hxb : x (b t) ^ 2 = 1 := (hxy (b t)).1
    have hyc : y (c t) ^ 2 = 1 := (hxy (c t)).2
    have hyd : y (d t) ^ 2 = 1 := (hxy (d t)).2
    have hmul : f (a t) (c t) * f (a t) (d t) * f (b t) (c t) * f (b t) (d t) = 1 := by
      rw [h1, h2, h3, h4]
      calc
        x (a t) * y (c t) * (x (a t) * y (d t)) * (x (b t) * y (c t)) * (x (b t) * y (d t))
            = (x (a t) ^ 2) * (x (b t) ^ 2) * (y (c t) ^ 2) * (y (d t) ^ 2) := by ring
        _ = 1 * 1 * 1 * 1 := by rw [hxa, hxb, hyc, hyd]
        _ = 1 := by ring
    omega
  obtain ⟨p₀, hp₀A, hp₀neq⟩ := hex
  have hp₀E : p₀ ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2) :=
    Finset.mem_filter.mpr ⟨hsub hp₀A, hp₀neq⟩
  calc
    w t = (if p₀ ∈ A t then w t else (0 : ℝ)) := by simp [hp₀A]
    _ ≤ ∑ p ∈ P.filter (fun p => f p.1 p.2 ≠ x p.1 * y p.2),
          (if p ∈ A t then w t else (0 : ℝ)) := by
      refine Finset.single_le_sum (f := fun p => if p ∈ A t then w t else (0 : ℝ)) (fun p _ => ?_) hp₀E
      by_cases hp : p ∈ A t
      · simp [hp, hw]
      · simp [hp]
