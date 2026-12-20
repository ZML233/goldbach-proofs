import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz66aExpose : (by
  classical
  exact
    ∀ (n : ℕ) (a b : Fin n → Fin 3 → ℚ),
      (∀ i, a i 0 = 0 ∧ b i 0 = 0) →
      (∀ i j, 0 ≤ a i j ∧ (j ≠ 0 → 0 < b i j)) →
      let A := fun p : Fin n → Fin 3 => ∑ i, a i (p i)
      let B := fun p : Fin n → Fin 3 => ∑ i, b i (p i)
      ∀ u v : ℚ, 0 < u → 0 < v →
        ∀ p : Fin n → Fin 3,
          (∀ q, (u+A q)^2 / (v+B q) ≤ (u+A p)^2 / (v+B p)) →
          let t := (u+A p)/(v+B p)
          ∀ i j, a i j ≠ a i (p i) ∨ b i j ≠ b i (p i) →
            2*a i j - t*b i j < 2*a i (p i) - t*b i (p i)) := by
  intro n a b hz h A B u v hu hv p hp t i j hij
  have pos (q) : 0 < v + B q := by
    apply add_pos_of_pos_of_nonneg hv
    apply sum_nonneg
    intro l _
    by_cases e : q l = 0
    · rw [e, (hz l).2]
    exact ((h l _).2 e).le
  have up : 0 < u + A p := add_pos_of_pos_of_nonneg hu (sum_nonneg fun l _ => (h l _).1)
  let q := Function.update p i j
  have swap (f : Fin n → Fin 3 → ℚ) :
      ∑ l, f l (q l) = (∑ l, f l (p l)) + (f i j - f i (p i)) := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun l => f l (p l)) (mem_univ i)]
    have e : ∑ l ∈ univ.erase i, f l (q l) = ∑ l ∈ univ.erase i, f l (p l) := by
      exact sum_congr rfl fun l hl => by rw [show q l = p l from Function.update_of_ne (mem_erase.mp hl).1 _ _]
    rw [e, show q i = j by simp [q]]
    ring
  have eq : t * (v + B p) = u + A p := div_mul_cancel₀ _ (pos p).ne'
  have cmp := (div_le_iff₀ (pos q)).mp (hp q)
  rw [show (u + A p)^2 / (v + B p) = (u + A p)*t by rw [sq, mul_div_assoc],
    show A q = A p + (a i j - a i (p i)) from swap a,
    show B q = B p + (b i j - b i (p i)) from swap b] at cmp
  by_contra! hn
  have bound : (a i j - a i (p i))^2 + (u+A p) *
      ((2*a i j - t*b i j) - (2*a i (p i) - t*b i (p i))) ≤ 0 := by
    linarith only [cmp, congrArg (fun z => (u + A p)*z) eq]
  have ea : a i j = a i (p i) := by
    by_contra ne
    linarith only [bound, sq_pos_of_ne_zero (sub_ne_zero.mpr ne), mul_nonneg up.le (sub_nonneg.mpr hn)]
  have eb := hij.resolve_left (not_not.mpr ea)
  have et : 0 < t := div_pos up (pos p)
  have strict := hn.lt_of_ne (by
    rw [ea]
    exact fun e => eb (mul_left_cancel₀ et.ne' (sub_right_inj.mp e).symm))
  linarith only [bound, sq_nonneg (a i j - a i (p i)), mul_pos up (sub_pos.mpr strict)]


