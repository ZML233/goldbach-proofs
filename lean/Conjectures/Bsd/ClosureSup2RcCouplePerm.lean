import Mathlib

theorem Conjectures.Bsd.ClosureSup2RcCouplePerm : (by classical exact ∀ {P A : Type*} [Fintype P] [Nonempty P] [Fintype A] [DecidableEq A] (x y : P → A), ∃ e : Equiv.Perm P, (∑ p : P, if x p ≠ y (e p) then (1 : ℝ) else 0) / (Fintype.card P : ℝ) ≤ ∑ a : A, |((∑ p : P, if x p = a then (1 : ℝ) else 0) / (Fintype.card P : ℝ)) - ((∑ p : P, if y p = a then (1 : ℝ) else 0) / (Fintype.card P : ℝ))|) := by
  classical
  intro P A _ _ _ _ x y
  let cost : Equiv.Perm P → ℕ := fun e => ∑ p : P, if x p ≠ y (e p) then 1 else 0
  obtain ⟨e, _, he_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm P)) cost
    ⟨1, Finset.mem_univ 1⟩
  -- Exchange lemma: if p and q are both mismatched, then x p ≠ y (e q)
  have hexch : ∀ p q : P, x p ≠ y (e p) → x q ≠ y (e q) → x p ≠ y (e q) := by
    intro p q hp hq hpq
    have hne_pq : p ≠ q := fun h => hp (h ▸ hpq)
    let e' : Equiv.Perm P := (Equiv.swap p q).trans e
    have hlt : cost e' < cost e := by
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩
      · by_cases hrp : r = p
        · subst hrp
          have h1 : e' r = e q := by simp [e']
          rw [h1, hpq]; simp [hp]
        · by_cases hrq : r = q
          · subst hrq
            simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          · have h1 : e' r = e r := by
              simp [e', Equiv.swap_apply_of_ne_of_ne hrp hrq]
            rw [h1]
      · have h1 : e' p = e q := by simp [e']
        have hne_y : y (e q) ≠ y (e p) := hpq ▸ hp
        rw [h1, hpq]
        simp [hne_y]
    exact not_lt.mpr (he_min e' (Finset.mem_univ e')) hlt
  let bad : A → Prop := fun a => ∃ p : P, x p = a ∧ x p ≠ y (e p)
  let f : A → ℝ := fun a => if bad a then 1 else 0
  -- Pointwise identity: 1_{x p ≠ y (e p)} = f (x p) - f (y (e p))
  have hpt : ∀ p : P, (if x p ≠ y (e p) then (1 : ℝ) else 0) = f (x p) - f (y (e p)) := by
    intro p
    by_cases hp : x p = y (e p)
    · simp [hp, f]
    · have hbx : bad (x p) := ⟨p, rfl, hp⟩
      have hnby : ¬ bad (y (e p)) := by
        rintro ⟨q, hqx, hqne⟩
        exact hexch q p hqne hp hqx
      simp [hp, f, hbx, hnby]
  -- Helper: ∑ p, f (z p) = ∑ a, f a * ∑ p, 1_{z p = a}
  have hrew_sum : ∀ z : P → A, (∑ p : P, f (z p)) =
      ∑ a : A, f a * (∑ p : P, if z p = a then (1 : ℝ) else 0) := by
    intro z
    have h1 : ∀ p : P, f (z p) = ∑ a : A, f a * (if z p = a then (1 : ℝ) else 0) := fun p => by
      simp [mul_ite]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  refine ⟨e, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast Fintype.card_pos (α := P)
  have hsum_eq : (∑ p : P, if x p ≠ y (e p) then (1 : ℝ) else 0) / (Fintype.card P : ℝ) =
      ∑ a : A, f a * (((∑ p : P, if x p = a then (1 : ℝ) else 0) / (Fintype.card P : ℝ)) -
        ((∑ p : P, if y p = a then (1 : ℝ) else 0) / (Fintype.card P : ℝ))) := by
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp e (fun p => f (y p)), hrew_sum x, hrew_sum y,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  dsimp only [f]
  split_ifs
  · rw [one_mul]; exact le_abs_self _
  · rw [zero_mul]; exact abs_nonneg _
