import Mathlib

private lemma round_counts {X : Type} [Fintype X] (w : X → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = (n : ℝ)) :
    ∃ a : X → ℕ, ∑ x, a x = n ∧ ∀ x, |(a x : ℝ) - w x| ≤ 1 := by
  classical
  let N : ℕ := ∑ x : X, ⌊w x⌋₊
  have hN_le : N ≤ n := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := by
      rw [← hsum]
      push_cast [N]
      exact Finset.sum_le_sum fun x _ => Nat.floor_le (hw x)
    exact_mod_cast h1
  have hn_le : n ≤ N + Fintype.card X := by
    by_cases hX : Fintype.card X = 0
    · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
      have : (n : ℝ) = 0 := by simpa using hsum.symm
      have hn0 : n = 0 := by exact_mod_cast this
      omega
    · have hlt : (n : ℝ) < (N : ℝ) + (Fintype.card X : ℝ) := by
        rw [← hsum]
        push_cast [N]
        have h1 : ∑ x : X, w x < ∑ x : X, ((⌊w x⌋₊ : ℝ) + 1) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hX)))
            fun x _ => Nat.lt_floor_add_one (w x)
        simpa [Finset.sum_add_distrib] using h1
      have hlt' : n < N + Fintype.card X := by exact_mod_cast hlt
      omega
  obtain ⟨s, _, hs_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (n := n - N) (by
      simpa using (Nat.sub_le_iff_le_add'.mpr hn_le))
  refine ⟨fun x => ⌊w x⌋₊ + if x ∈ s then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have h2 : ∑ x : X, (if x ∈ s then (1 : ℕ) else 0) = s.card := by
      simp
    rw [h2, hs_card]
    omega
  · intro x
    have hfl : (⌊w x⌋₊ : ℝ) ≤ w x := Nat.floor_le (hw x)
    have hlt : w x < (⌊w x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (w x)
    by_cases hx : x ∈ s
    · simp only [hx, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [abs_le]
      constructor <;> linarith
    · simp only [hx, ↓reduceIte, add_zero]
      rw [abs_le]
      constructor <;> linarith

private lemma phase_bound {x y R : ℝ} (hy : |y| ≤ R) :
    (max (y + x) 0) ^ 2 ≤ (max x 0) ^ 2 + 2 * max x 0 * y + R ^ 2 := by
  have hy2 : y ^ 2 ≤ R ^ 2 := by
    have h1 := sq_le_sq.mpr (show |y| ≤ |R| from hy.trans (le_abs_self R))
    exact h1
  by_cases h1 : 0 ≤ y + x
  · rw [max_eq_left h1]
    by_cases h2 : 0 ≤ x
    · rw [max_eq_left h2]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h2)]
      nlinarith
  · rw [max_eq_right (le_of_not_ge h1)]
    by_cases h2 : 0 ≤ x
    · rw [max_eq_left h2]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h2)]
      nlinarith

theorem Conjectures.Bsd.ClosureGameUniversalDeckStrategy : (by classical exact ∀ {X : Type} [Finite X] [Nonempty X] (M : ℕ), 0 < M → ∃ deck : (X → Fin (M + 1)) → Fin M → X, ∀ (u : (X → Fin (M + 1)) → X → ℝ) (R : ℝ) (K : ℕ), (∀ c x, |u c x| ≤ R) → (∀ c, ∑ i : Fin M, u c (deck c i) ≤ -(Nat.card X * R)) → ∃ c : Fin K → (X → Fin (M + 1)), ∀ x, (max (∑ i : Fin K, u (c i) x) 0) ^ 2 ≤ K * (Nat.card X * R ^ 2)) := by
  classical
  intro X _ _ M hM
  let _ : Fintype X := Fintype.ofFinite X
  let deck : (X → Fin (M + 1)) → Fin M → X := fun c i =>
    if h : ∑ x : X, (c x).val = M then
      ((Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_sigma]
        simpa [Fintype.card_fin] using h.symm) : Fin M ≃ Σ x : X, Fin (c x).val) i).1
    else
      Classical.arbitrary X
  have hdeck : ∀ (c : X → Fin (M + 1)), ∑ x : X, (c x).val = M →
      ∀ f : X → ℝ, ∑ i : Fin M, f (deck c i) = ∑ x : X, ((c x).val : ℝ) * f x := by
    intro c hc f
    have heq : deck c = fun i =>
        ((Fintype.equivOfCardEq (by
          rw [Fintype.card_fin, Fintype.card_sigma]
          simpa [Fintype.card_fin] using hc.symm) : Fin M ≃ Σ x : X, Fin (c x).val) i).1 := by
      funext i
      simp [deck, hc]
    rw [heq]
    let e : Fin M ≃ Σ x : X, Fin (c x).val := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simpa [Fintype.card_fin] using hc.symm)
    rw [Equiv.sum_comp e (fun p => f p.1)]
    rw [Fintype.sum_sigma]
    simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨deck, ?_⟩
  intro u R K hu hdrop
  have hpick : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∃ c : X → Fin (M + 1), ∑ x, w x * u c x ≤ 0 := by
    intro w hw
    by_cases hW : ∑ x, w x = 0
    · have hw0 : ∀ x, w x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).mp hW x (Finset.mem_univ x)
      refine ⟨fun _ => ⟨0, Nat.succ_pos M⟩, ?_⟩
      simp [hw0]
    · have hWpos : 0 < ∑ x, w x := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hw x) (Ne.symm hW)
      let m : ℝ := (M : ℝ) / ∑ x, w x
      have hmpos : 0 < m := div_pos (Nat.cast_pos.mpr hM) hWpos
      have hmsum : ∑ x, (m * w x) = (M : ℝ) := by
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ (M : ℝ) hW
      obtain ⟨a, ha_sum, ha_diff⟩ :=
        round_counts (fun x => m * w x) M (fun x => mul_nonneg hmpos.le (hw x)) hmsum
      let c : X → Fin (M + 1) := fun x => ⟨a x, by
        have hle : a x ≤ ∑ y : X, a y :=
          Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        omega⟩
      have hc_sum : ∑ x : X, (c x).val = M := ha_sum
      refine ⟨c, ?_⟩
      have h1 : m * ∑ x, w x * u c x ≤ ∑ x, (((c x).val : ℝ) * u c x + R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hdiff : |(m * w x) - ((c x).val : ℝ)| ≤ 1 := by
          rw [abs_sub_comm]
          exact ha_diff x
        have hmul : ((m * w x) - ((c x).val : ℝ)) * u c x ≤ R := by
          calc ((m * w x) - ((c x).val : ℝ)) * u c x
              ≤ |((m * w x) - ((c x).val : ℝ)) * u c x| := le_abs_self _
            _ = |(m * w x) - ((c x).val : ℝ)| * |u c x| := abs_mul _ _
            _ ≤ 1 * R := mul_le_mul hdiff (hu c x) (abs_nonneg _) zero_le_one
            _ = R := one_mul R
        linarith
      have h2 : ∑ x, (((c x).val : ℝ) * u c x + R) ≤ 0 := by
        rw [Finset.sum_add_distrib, ← hdeck c hc_sum (u c)]
        have hcard : ∑ _x : X, R = (Nat.card X : ℝ) * R := by
          simp [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul]
        rw [hcard]
        linarith [hdrop c]
      have h3 : m * ∑ x, w x * u c x ≤ 0 := h1.trans h2
      nlinarith
  have hplay : ∀ k : ℕ, ∃ c : Fin k → (X → Fin (M + 1)),
      ∑ x : X, (max (∑ i : Fin k, u (c i) x) 0) ^ 2 ≤ (k : ℝ) * ((Nat.card X : ℝ) * R ^ 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      let w : X → ℝ := fun x => max (∑ i : Fin k, u (c i) x) 0
      obtain ⟨c0, hc0⟩ := hpick w (fun x => le_max_right _ _)
      let c' : Fin (k + 1) → (X → Fin (M + 1)) := Fin.cons c0 c
      refine ⟨c', ?_⟩
      have hstep : ∀ x : X, (max (∑ i : Fin (k + 1), u (c' i) x) 0) ^ 2 ≤
          (w x) ^ 2 + 2 * w x * u c0 x + R ^ 2 := by
        intro x
        rw [Fin.sum_univ_succ]
        exact phase_bound (hu c0 x)
      calc ∑ x : X, (max (∑ i : Fin (k + 1), u (c' i) x) 0) ^ 2
          ≤ ∑ x : X, ((w x) ^ 2 + 2 * w x * u c0 x + R ^ 2) :=
            Finset.sum_le_sum fun x _ => hstep x
        _ = (∑ x : X, (w x) ^ 2) + 2 * (∑ x : X, w x * u c0 x) + ∑ _x : X, R ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ ≤ (k : ℝ) * ((Nat.card X : ℝ) * R ^ 2) + 2 * 0 + (Nat.card X : ℝ) * R ^ 2 := by
            have hcard : ∑ _x : X, R ^ 2 = (Nat.card X : ℝ) * R ^ 2 := by
              simp [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul]
            rw [hcard]
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * ((Nat.card X : ℝ) * R ^ 2) := by
            push_cast
            ring
  obtain ⟨c, hc⟩ := hplay K
  refine ⟨c, fun x => ?_⟩
  exact (Finset.single_le_sum (f := fun y : X => (max (∑ i : Fin K, u (c i) y) 0) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans hc
