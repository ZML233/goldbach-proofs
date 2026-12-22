import Mathlib

namespace ClosureDecisionTreeAffineGrowthProof

private def table {X : Type} [AddCommGroup X] (r : ℕ) (root : ℕ → X) : ℕ → ℕ → ℕ → X
  | 0, _, i => root i
  | d + 1, c, i =>
      let x := table r root d (c / r) (2 * i)
      let y := table r root d (c / r) (2 * i + 1)
      x + (c % r) • (y - x)

private lemma table_ok {X : Type} [AddCommGroup X] {ok : X → Prop}
    (minus : ∀ x y, ok x → ok y → ok (x - y))
    (plus : ∀ x y, ok x → ok y → ∀ n : ℕ, ok (x + n • y))
    (r : ℕ) {root : ℕ → X} (hroot : ∀ i, ok (root i)) :
    ∀ d c i, ok (table r root d c i)
  | 0, _, i => hroot i
  | d + 1, c, i => by
      dsimp only [table]
      have hx := table_ok minus plus r hroot d (c / r) (2 * i)
      have hy := table_ok minus plus r hroot d (c / r) (2 * i + 1)
      exact plus _ _ hx (minus _ _ hy hx) (c % r)

end ClosureDecisionTreeAffineGrowthProof

open ClosureDecisionTreeAffineGrowthProof in
theorem Conjectures.Bsd.ClosureDecisionTreeAffineGrowth : (by classical exact ∀ {X : Type} [AddCommGroup X] {W : Type} [Finite W] [Nonempty W] (ok : X → Prop) (minus : ∀ x y, ok x → ok y → ok (x - y)) (plus : ∀ x y, ok x → ok y → ∀ n : ℕ, ok (x + n • y)) (l r : ℕ) (h : Nat.card W ≤ 2 ^ l) (g : W → X) (a : ∀ w, ok (g w)), ∃ f : (Σ d : Fin (l + 1), Fin (r ^ d.val)) → W → X, (∃ i, f i = g) ∧ ∀ i, (∃ x, ok x ∧ ∀ w, f i w = x) ∨ ∃ b m : W → X, (∀ w, ok (b w)) ∧ (∀ w, ok (m w)) ∧ (∀ w, f i w = b w ∨ f i w = b w + m w) ∧ ∃ j : Fin r → (Σ d : Fin (l + 1), Fin (r ^ d.val)), ∀ t, (j t).1.val = i.1.val + 1 ∧ ∀ w, f (j t) w = b w + t.val • m w) := by
  intro X _ W _ hW_ne ok minus plus l r h g a
  cases nonempty_fintype W
  have hcard : Fintype.card W ≤ 2 ^ l := by
    rwa [← Nat.card_eq_fintype_card]
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let w₀ : W := Classical.choice hW_ne
  let ix : W → ℕ := fun w => (e w).val
  let root : ℕ → X := fun k => if hk : k < Fintype.card W then g (e.symm ⟨k, hk⟩) else g w₀
  have hroot_ok : ∀ k, ok (root k) := by
    intro k
    dsimp only [root]
    split_ifs with hk
    · exact a _
    · exact a _
  have hroot_ix : ∀ w, root (ix w) = g w := by
    intro w
    simp only [root, ix, (e w).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  let f : (Σ d : Fin (l + 1), Fin (r ^ d.val)) → W → X :=
    fun i w => table r root i.1.val i.2.val (ix w / 2 ^ i.1.val)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨⟨⟨0, Nat.zero_lt_succ l⟩, ⟨0, by simp⟩⟩, ?_⟩
    funext w
    dsimp only [f, table]
    rw [pow_zero, Nat.div_one]
    exact hroot_ix w
  · rintro ⟨d, c⟩
    by_cases hd : d.val = l
    · left
      refine ⟨table r root d.val c.val 0, table_ok minus plus r hroot_ok d.val c.val 0, fun w => ?_⟩
      dsimp only [f]
      have hix_lt : ix w < 2 ^ d.val := by
        rw [hd]
        exact lt_of_lt_of_le (e w).isLt hcard
      rw [Nat.div_eq_of_lt hix_lt]
    · right
      have hd_lt : d.val < l := by omega
      let k : W → ℕ := fun w => ix w / 2 ^ (d.val + 1)
      let b : W → X := fun w => table r root d.val c.val (2 * k w)
      let m : W → X := fun w =>
        table r root d.val c.val (2 * k w + 1) - table r root d.val c.val (2 * k w)
      refine ⟨b, m, fun w => table_ok minus plus r hroot_ok d.val c.val (2 * k w),
        fun w => minus _ _ (table_ok minus plus r hroot_ok d.val c.val (2 * k w + 1))
          (table_ok minus plus r hroot_ok d.val c.val (2 * k w)), ?_, ?_⟩
      · intro w
        have hk_eq : k w = (ix w / 2 ^ d.val) / 2 := by
          dsimp only [k]
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
        have hbin : ix w / 2 ^ d.val = 2 * k w ∨ ix w / 2 ^ d.val = 2 * k w + 1 := by
          omega
        rcases hbin with h0 | h1
        · left
          dsimp only [f, b]
          rw [h0]
        · right
          dsimp only [f, b, m]
          rw [h1, add_sub_cancel]
      · refine ⟨fun t => ⟨⟨d.val + 1, Nat.succ_lt_succ hd_lt⟩, ⟨t.val + r * c.val, ?_⟩⟩, ?_⟩
        · change t.val + r * c.val < r ^ (d.val + 1)
          have h1 : t.val + r * c.val < r + r * c.val := Nat.add_lt_add_right t.isLt (r * c.val)
          have h2 : r + r * c.val = r * (c.val + 1) := by ring
          have h3 : r * (c.val + 1) ≤ r * r ^ d.val :=
            Nat.mul_le_mul_left r (Nat.succ_le_of_lt c.isLt)
          have h4 : r * r ^ d.val = r ^ (d.val + 1) := (pow_succ' r d.val).symm
          omega
        · intro t
          refine ⟨rfl, fun w => ?_⟩
          have hr_pos : 0 < r := Nat.zero_lt_of_lt t.isLt
          have hc_div : (t.val + r * c.val) / r = c.val := by
            rw [Nat.add_mul_div_left t.val c.val hr_pos, Nat.div_eq_of_lt t.isLt, zero_add]
          have hc_mod : (t.val + r * c.val) % r = t.val := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
          dsimp only [f, table, b, m, k]
          rw [hc_div, hc_mod]
