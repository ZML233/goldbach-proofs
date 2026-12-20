import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma my_sum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℚ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm

private lemma abel_nonneg {n : ℕ} (x d : Fin n → ℚ)
    (hx : Monotone x) (hsum : (∑ i : Fin n, d i) = 0)
    (htail : ∀ r : Fin n, 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => r ≤ i), d i) :
    0 ≤ ∑ i : Fin n, x i * d i := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let x0 : ℚ := x ⟨0, Nat.zero_lt_succ m⟩
    let step : ℕ → ℚ := fun t =>
      if h : t + 1 < m + 1 then x ⟨t + 1, h⟩ - x ⟨t, by omega⟩ else 0
    have htele : ∀ q : ℕ, (hq : q < m + 1) →
        x ⟨q, hq⟩ = x0 + ∑ t ∈ Finset.range q, step t := by
      intro q
      induction q with
      | zero =>
        intro _
        simp [x0]
      | succ q ih =>
        intro hq
        rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
        simp only [step, hq, ↓reduceDIte]
        ring
    have hrewrite : (∑ i : Fin (m + 1), x i * d i) =
        x0 * (∑ i : Fin (m + 1), d i) +
          ∑ t ∈ Finset.range (m + 1), step t * (∑ i : Fin (m + 1), if t < i.val then d i else 0) := by
      have h1 : (∑ i : Fin (m + 1), x i * d i) =
          ∑ i : Fin (m + 1), (x0 * d i + ∑ t ∈ Finset.range (m + 1), if t < i.val then step t * d i else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have hxi := htele i.val i.isLt
        have hxi' : x i = x0 + ∑ t ∈ Finset.range i.val, step t := hxi
        have hrange : (∑ t ∈ Finset.range i.val, step t) =
            ∑ t ∈ Finset.range (m + 1), if t < i.val then step t else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext t
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
        rw [hxi', hrange, add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        by_cases hti : t < i.val <;> simp [hti]
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, my_sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hti : t < i.val <;> simp [hti]
    rw [hrewrite, hsum, mul_zero, zero_add]
    apply Finset.sum_nonneg
    intro t _
    by_cases ht : t + 1 < m + 1
    · have hstep_nn : 0 ≤ step t := by
        simp only [step, ht, ↓reduceDIte]
        have hle : (⟨t, by omega⟩ : Fin (m + 1)) ≤ ⟨t + 1, ht⟩ := by
          change t ≤ t + 1; omega
        linarith [hx hle]
      have hfilt : (∑ i : Fin (m + 1), if t < i.val then d i else 0) =
          ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun i => (⟨t + 1, ht⟩ : Fin (m + 1)) ≤ i), d i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        have hiff : t < i.val ↔ (⟨t + 1, ht⟩ : Fin (m + 1)) ≤ i := by
          change t < i.val ↔ t + 1 ≤ i.val
          omega
        simp only [hiff]
      rw [hfilt]
      exact mul_nonneg hstep_nn (htail ⟨t + 1, ht⟩)
    · simp only [step, ht, ↓reduceDIte, zero_mul, le_refl]

theorem Conjectures.Goldbach.Hpz65mReorder : (by
  classical
  exact
    ∀ (n k : ℕ) (x : Fin n → ℚ) (A B : Fin n → Fin k → ℚ),
      Monotone x → (∀ i j, 0 ≤ A i j ∧ 0 ≤ B i j) →
      (∀ i, (∑ j, A i j) = ∑ j, B i j) →
      (∀ j, (∑ i, A i j) = 1 ∧ (∑ i, B i j) = 1) →
      (∀ i u : Fin n, ∀ j l : Fin k, i < u → j < l → B i l * B u j = 0) →
      let a := fun j => ∑ i, A i j * x i
      let b := fun j => ∑ i, B i j * x i
      ∃ e : Equiv.Perm (Fin k), Monotone (fun j => a (e j)) ∧
        (∑ j, (a j)^2) + (∑ j, (a (e j)-b j)^2) ≤ ∑ j, (b j)^2) := by
  classical
  intro n k x A B hx hABnn hrow hcol hB0
  dsimp only
  set a : Fin k → ℚ := fun j => ∑ i, A i j * x i
  set b : Fin k → ℚ := fun j => ∑ i, B i j * x i
  let e : Equiv.Perm (Fin k) := Tuple.sort a
  refine ⟨e, Tuple.monotone_sort a, ?_⟩
  set A' : Fin n → Fin k → ℚ := fun i j => A i (e j)
  set a' : Fin k → ℚ := fun j => a (e j)
  have ha'_mono : Monotone a' := Tuple.monotone_sort a
  have ha'_eq : ∀ j, a' j = ∑ i, A' i j * x i := fun _ => rfl
  have hA'nn : ∀ i j, 0 ≤ A' i j := fun i j => (hABnn i (e j)).1
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => (hABnn i j).2
  have hrow' : ∀ i, (∑ j, A' i j) = ∑ j, B i j := fun i => by
    have h1 : (∑ j, A i (e j)) = ∑ j, A i j := Equiv.sum_comp e (fun j => A i j)
    exact h1.trans (hrow i)
  have hcolA' : ∀ j, (∑ i, A' i j) = 1 := fun j => (hcol (e j)).1
  have hcolB : ∀ j, (∑ i, B i j) = 1 := fun j => (hcol j).2
  have hsq_eq : (∑ j, (a j) ^ 2) = ∑ j, (a' j) ^ 2 :=
    (Equiv.sum_comp e (fun j => (a j) ^ 2)).symm
  have hdiff_id : (∑ j, (b j) ^ 2) - ((∑ j, (a j) ^ 2) + ∑ j, (a' j - b j) ^ 2) =
      2 * ((∑ j, a' j * b j) - ∑ j, (a' j) ^ 2) := by
    rw [hsq_eq]
    have h1 : (∑ j, (a' j - b j) ^ 2) =
        (∑ j, (a' j) ^ 2) - 2 * (∑ j, a' j * b j) + ∑ j, (b j) ^ 2 := by
      have hterm : (∑ j, (a' j - b j) ^ 2) =
          ∑ j, ((a' j) ^ 2 + (-(2 * (a' j * b j))) + (b j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      ring
    linarith
  set d : Fin n → ℚ := fun i => ∑ j, (B i j - A' i j) * a' j
  have hsum_id : (∑ j, a' j * b j) - (∑ j, (a' j) ^ 2) = ∑ i, x i * d i := by
    have hR : (∑ j, a' j * b j) = ∑ i, x i * (∑ j, B i j * a' j) := by
      have h1 : (∑ j, a' j * b j) = ∑ j, ∑ i, x i * (B i j * a' j) := by
        apply Finset.sum_congr rfl; intro j _
        simp only [b, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, my_sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum]
    have hL : (∑ j, (a' j) ^ 2) = ∑ i, x i * (∑ j, A' i j * a' j) := by
      have h1 : (∑ j, (a' j) ^ 2) = ∑ j, ∑ i, x i * (A' i j * a' j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [sq]
        conv_lhs => arg 2; rw [ha'_eq j]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, my_sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum]
    rw [hR, hL, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [d, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro j _; ring
  have hd_sum : (∑ i : Fin n, d i) = 0 := by
    simp only [d]
    rw [my_sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcolB j, hcolA' j, sub_self, zero_mul]
  have hd_tail : ∀ r : Fin n,
      0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => r ≤ i), d i := by
    intro r
    set R := (Finset.univ : Finset (Fin n)).filter (fun i => r ≤ i)
    set u : Fin k → ℚ := fun j => ∑ i ∈ R, B i j
    set v : Fin k → ℚ := fun j => ∑ i ∈ R, A' i j
    have htail_eq : (∑ i ∈ R, d i) = ∑ j, a' j * (u j - v j) := by
      simp only [d]
      rw [my_sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, mul_comm]
    rw [htail_eq]
    have hunn : ∀ j, 0 ≤ u j := fun j => Finset.sum_nonneg fun i _ => hBnn i j
    have hvnn : ∀ j, 0 ≤ v j := fun j => Finset.sum_nonneg fun i _ => hA'nn i j
    have hvle1 : ∀ j, v j ≤ 1 := fun j => by
      calc
        v j ≤ ∑ i : Fin n, A' i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i => hA'nn i j
        _ = 1 := hcolA' j
    have huv_sum : (∑ j, u j) = ∑ j, v j := by
      simp only [u, v]
      rw [my_sum_comm]
      conv_rhs => rw [my_sum_comm]
      exact Finset.sum_congr rfl fun i _ => (hrow' i).symm
    set S := (Finset.univ : Finset (Fin k)).filter (fun j => 0 < u j)
    by_cases hSne : S.Nonempty
    · set j0 := S.min' hSne
      have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
      have hj0_pos : 0 < u j0 := (Finset.mem_filter.mp hj0_mem).2
      have hterm_nn : ∀ j : Fin k, 0 ≤ (a' j - a' j0) * (u j - v j) := by
        intro j
        rcases lt_trichotomy j j0 with hlt | rfl | hgt
        · have hj_nS : j ∉ S := fun hjS => not_le_of_gt hlt (Finset.min'_le S j hjS)
          have huj0 : u j = 0 := by
            have hle : u j ≤ 0 := by
              by_contra h
              exact hj_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge h⟩)
            linarith [hunn j]
          have h1 : a' j - a' j0 ≤ 0 := sub_nonpos.mpr (ha'_mono (le_of_lt hlt))
          have h2 : u j - v j ≤ 0 := by linarith [hvnn j]
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        · simp
        · have hu_eq1 : u j = 1 := by
            have hzero_lt : ∀ i : Fin n, ¬(r ≤ i) → B i j = 0 := by
              intro i hir
              by_contra hne
              have hBij_pos : 0 < B i j := lt_of_le_of_ne (hBnn i j) (Ne.symm hne)
              have hex : ∃ u0 ∈ R, 0 < B u0 j0 := by
                by_contra hall
                push Not at hall
                have hu0 : u j0 ≤ 0 := Finset.sum_nonpos fun u0 hu0 => hall u0 hu0
                linarith
              obtain ⟨u0, hu0R, hBu0_pos⟩ := hex
              have hru0 : r ≤ u0 := (Finset.mem_filter.mp hu0R).2
              have hiu0 : i < u0 := lt_of_lt_of_le (lt_of_not_ge hir) hru0
              have hprod0 : B i j * B u0 j0 = 0 := hB0 i u0 j0 j hiu0 hgt
              have hprod_pos : 0 < B i j * B u0 j0 := mul_pos hBij_pos hBu0_pos
              linarith
            have h1 : (∑ i : Fin n, B i j) = u j := by
              simp only [u, R]
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro i _
              by_cases hr : r ≤ i
              · simp [hr]
              · simp [hr, hzero_lt i hr]
            linarith [hcolB j]
          have h1 : 0 ≤ a' j - a' j0 := sub_nonneg.mpr (ha'_mono (le_of_lt hgt))
          have h2 : 0 ≤ u j - v j := by linarith [hvle1 j]
          exact mul_nonneg h1 h2
      have hge0 : 0 ≤ ∑ j : Fin k, (a' j - a' j0) * (u j - v j) :=
        Finset.sum_nonneg fun j _ => hterm_nn j
      have hexp : (∑ j : Fin k, (a' j - a' j0) * (u j - v j)) = ∑ j : Fin k, a' j * (u j - v j) := by
        have h1 : (∑ j : Fin k, (a' j - a' j0) * (u j - v j)) =
            (∑ j : Fin k, a' j * (u j - v j)) - a' j0 * (∑ j : Fin k, (u j - v j)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [h1, Finset.sum_sub_distrib, huv_sum, sub_self, mul_zero, sub_zero]
      linarith
    · have hu0 : ∀ j, u j = 0 := by
        intro j
        have hj_nS : j ∉ S := fun h => hSne ⟨j, h⟩
        have hle : u j ≤ 0 := by
          by_contra h
          exact hj_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge h⟩)
        linarith [hunn j]
      have hv_sum0 : (∑ j : Fin k, v j) = 0 := by
        rw [← huv_sum]
        exact Finset.sum_eq_zero fun j _ => hu0 j
      have hv0 : ∀ j, v j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hvnn j')).mp hv_sum0 j (Finset.mem_univ j)
      have h0 : (∑ j : Fin k, a' j * (u j - v j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hu0 j, hv0 j]; ring
      linarith
  have hmain : 0 ≤ ∑ i : Fin n, x i * d i := abel_nonneg x d hx hd_sum hd_tail
  linarith [hdiff_id, hsum_id, hmain]
