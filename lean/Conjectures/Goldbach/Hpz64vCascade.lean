import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_range_mul (A B : ℕ) (hA : 0 < A) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range (A * B), f k =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f (i + A * j) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 + A * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hp1 : p.1 < A := Finset.mem_range.mp h1
    have hp2 : p.2 < B := Finset.mem_range.mp h2
    refine Finset.mem_range.mpr ?_
    have hmul : A * (p.2 + 1) ≤ A * B := Nat.mul_le_mul_left A hp2
    have hlt : p.1 + A * p.2 < A * (p.2 + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact lt_of_lt_of_le hlt hmul
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h11, _⟩
    rcases Finset.mem_product.mp hp2 with ⟨h21, _⟩
    have hp11 : p1.1 < A := Finset.mem_range.mp h11
    have hp21 : p2.1 < A := Finset.mem_range.mp h21
    have hmod : p1.1 = p2.1 := by
      have hm1 : (p1.1 + A * p1.2) % A = p1.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp11]
      have hm2 : (p2.1 + A * p2.2) % A = p2.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp21]
      rw [← hm1, heq, hm2]
    have hdiv : p1.2 = p2.2 := by
      have hd1 : (p1.1 + A * p1.2) / A = p1.2 := by
        rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hp11, zero_add]
      have hd2 : (p2.1 + A * p2.2) / A = p2.2 := by
        rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hp21, zero_add]
      rw [← hd1, heq, hd2]
    exact Prod.ext hmod hdiv
  · intro k hk
    have hklt : k < A * B := Finset.mem_range.mp hk
    refine ⟨(k % A, k / A), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hA),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hA).mpr (by rw [mul_comm]; exact hklt))⟩, ?_⟩
    rw [add_comm]
    exact Nat.div_add_mod k A
  · intro _ _
    rfl

theorem Conjectures.Goldbach.Hpz64vCascade : (by
  classical
  exact
    ∀ (h : ℕ) (M p : ℕ → ℕ) (X Y D : ℕ → ℕ → ℚ), M 0 = 1 →
      X 0 0 = 0 → Y 0 0 = 0 →
      (∀ l < h, 0 < p l ∧ M (l+1) = M l * p l) →
      (∀ l < h, ∀ i < M l,
        (∀ j < p l, Y (l+1) (i+M l*j) = Y l i + D l j) ∧
        (∀ t : ℚ, (∑ j ∈ Finset.range (p l), max 0 (X (l+1) (i+M l*j) - X l i - t)) ≤
          ∑ j ∈ Finset.range (p l), max 0 (D l j - t))) →
      let I := Finset.range (M h)
      ∀ t : ℚ,
        let B := ∑ i ∈ I, max 0 (Y h i - t)
        (∑ i ∈ I, max 0 (X h i - t)) ≤ B ∧
        ∀ u : ℚ, t < u → (u-t) * ((I.filter (fun i => u ≤ X h i)).card : ℚ) ≤ B) := by
  classical
  intro h M p X Y D hM0 hX0 hY0 hMp hstep
  dsimp only
  have hMpos : ∀ l ≤ h, 0 < M l := by
    intro l
    induction l with
    | zero =>
      intro _
      omega
    | succ l ih =>
      intro hl
      have hl' : l < h := by omega
      have hpos_l := ih (by omega)
      rcases hMp l hl' with ⟨hpl, hMeq⟩
      rw [hMeq]
      exact Nat.mul_pos hpos_l hpl
  have hdom : ∀ l ≤ h, ∀ t : ℚ,
      (∑ i ∈ Finset.range (M l), max 0 (X l i - t)) ≤
        ∑ i ∈ Finset.range (M l), max 0 (Y l i - t) := by
    intro l
    induction l with
    | zero =>
      intro _ t
      rw [hM0]
      simp [hX0, hY0]
    | succ l ih =>
      intro hl t
      have hl' : l < h := by omega
      have hMl_pos : 0 < M l := hMpos l (by omega)
      rcases hMp l hl' with ⟨_, hMeq⟩
      rw [hMeq, sum_range_mul (M l) (p l) hMl_pos, sum_range_mul (M l) (p l) hMl_pos]
      have h1 :
          (∑ i ∈ Finset.range (M l), ∑ j ∈ Finset.range (p l), max 0 (X (l + 1) (i + M l * j) - t)) ≤
            ∑ i ∈ Finset.range (M l), ∑ j ∈ Finset.range (p l), max 0 (D l j - (t - X l i)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hiM : i < M l := Finset.mem_range.mp hi
        have hrew :
            (∑ j ∈ Finset.range (p l), max 0 (X (l + 1) (i + M l * j) - t)) =
              ∑ j ∈ Finset.range (p l), max 0 (X (l + 1) (i + M l * j) - X l i - (t - X l i)) := by
          refine Finset.sum_congr rfl (fun j _ => by congr 1; ring)
        rw [hrew]
        exact (hstep l hl' i hiM).2 (t - X l i)
      have h2 :
          (∑ i ∈ Finset.range (M l), ∑ j ∈ Finset.range (p l), max 0 (D l j - (t - X l i))) ≤
            ∑ i ∈ Finset.range (M l), ∑ j ∈ Finset.range (p l), max 0 (Y (l + 1) (i + M l * j) - t) := by
        rw [Finset.sum_comm]
        have h2a :
            (∑ j ∈ Finset.range (p l), ∑ i ∈ Finset.range (M l), max 0 (D l j - (t - X l i))) ≤
              ∑ j ∈ Finset.range (p l), ∑ i ∈ Finset.range (M l), max 0 (Y l i - (t - D l j)) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hrew :
              (∑ i ∈ Finset.range (M l), max 0 (D l j - (t - X l i))) =
                ∑ i ∈ Finset.range (M l), max 0 (X l i - (t - D l j)) :=
            Finset.sum_congr rfl (fun i _ => by congr 1; ring)
          rw [hrew]
          exact ih (by omega) (t - D l j)
        have h2b :
            (∑ j ∈ Finset.range (p l), ∑ i ∈ Finset.range (M l), max 0 (Y l i - (t - D l j))) =
              ∑ i ∈ Finset.range (M l), ∑ j ∈ Finset.range (p l), max 0 (Y (l + 1) (i + M l * j) - t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
          have hiM : i < M l := Finset.mem_range.mp hi
          have hjp : j < p l := Finset.mem_range.mp hj
          rw [(hstep l hl' i hiM).1 j hjp]
          congr 1
          ring
        exact h2a.trans_eq h2b
      exact h1.trans h2
  intro t
  have hmain := hdom h le_rfl t
  refine ⟨hmain, ?_⟩
  intro u htu
  let F : Finset ℕ := (Finset.range (M h)).filter (fun i => u ≤ X h i)
  have h1 : (u - t) * (F.card : ℚ) ≤ ∑ i ∈ F, max 0 (X h i - t) := by
    have hc : (u - t) * (F.card : ℚ) = ∑ _i ∈ F, (u - t) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hc]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hux : u ≤ X h i := (Finset.mem_filter.mp hi).2
    exact le_trans (by linarith) (le_max_right 0 (X h i - t))
  have h2 : (∑ i ∈ F, max 0 (X h i - t)) ≤ ∑ i ∈ Finset.range (M h), max 0 (X h i - t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left _ _)
  exact le_trans (le_trans h1 h2) hmain
