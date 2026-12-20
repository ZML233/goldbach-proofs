import Mathlib

open scoped Polynomial

theorem Conjectures.Goldbach.Hpz67mKernel : (by
  classical
  exact
    ∀ (n : ℕ) (T : Finset ℚ) (w : ℚ → ℚ), T.card = n+2 →
      ((∀ j : ℕ, j ≤ n → (∑ x ∈ T, w x * x^j) = 0) ↔
        ∃! c : ℚ, ∀ x ∈ T, w x = c / (∏ y ∈ T.erase x, (x-y)))) := by
  classical
  intro n T w hT
  set P : ℚ → ℚ := fun x => ∏ y ∈ T.erase x, (x - y) with hPdef
  change (∀ j : ℕ, j ≤ n → (∑ x ∈ T, w x * x^j) = 0) ↔
    ∃! c : ℚ, ∀ x ∈ T, w x = c / P x
  have hP_ne : ∀ x ∈ T, P x ≠ 0 := by
    intro x hx
    simp only [hPdef]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    exact sub_ne_zero.mpr (Ne.symm hyx)
  have hres : ∀ j : ℕ, j ≤ n → (∑ x ∈ T, x^j / P x) = 0 := by
    intro j hj
    have hvs : Set.InjOn (fun x : ℚ => x) T := by
      intro a _ b _ hab
      exact hab
    have hdeg : ((Polynomial.X : ℚ[X]) ^ j).degree < (T.card : WithBot ℕ) := by
      have hlt : ((Polynomial.X : ℚ[X]) ^ j).natDegree < T.card := by
        rw [Polynomial.natDegree_X_pow, hT]
        omega
      exact (Polynomial.natDegree_lt_iff_degree_lt (pow_ne_zero j Polynomial.X_ne_zero)).mp hlt
    have h := Lagrange.coeff_eq_sum (s := T) (v := fun x : ℚ => x)
      (P := (Polynomial.X : ℚ[X]) ^ j) hvs hdeg
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    simp only [hPdef]
    rw [← h, hT]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, Polynomial.coeff_X_pow, if_neg (by omega)]
  constructor
  · intro hm
    have hm_eval : ∀ (Q : ℚ[X]), Q.natDegree ≤ n → (∑ t ∈ T, w t * Q.eval t) = 0 := by
      intro Q hQn
      have hQsum : Q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
        exact Q.as_sum_range_C_mul_X_pow' (n := n + 1) (by omega)
      have heval : ∀ t : ℚ, Q.eval t = ∑ k ∈ Finset.range (n + 1), Q.coeff k * t^k := by
        intro t
        conv_lhs => rw [hQsum]
        rw [Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      calc ∑ t ∈ T, w t * Q.eval t
          = ∑ t ∈ T, w t * (∑ k ∈ Finset.range (n + 1), Q.coeff k * t^k) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [heval t]
        _ = ∑ t ∈ T, ∑ k ∈ Finset.range (n + 1), w t * (Q.coeff k * t^k) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range (n + 1), ∑ t ∈ T, w t * (Q.coeff k * t^k) := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1), Q.coeff k * ∑ t ∈ T, w t * t^k := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              ring
        _ = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              have hk' : k ≤ n := by
                have := Finset.mem_range.mp hk
                omega
              rw [hm k hk', mul_zero]
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := hTne
    have hprod_eq : ∀ x ∈ T, w x * P x = w x0 * P x0 := by
      intro x hx
      by_cases hne : x = x0
      · rw [hne]
      · set S : Finset ℚ := (T.erase x).erase x0 with hSdef
        have hx0mem : x0 ∈ T.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hx0⟩
        have hxmem : x ∈ T.erase x0 := Finset.mem_erase.mpr ⟨hne, hx⟩
        have hcardS : S.card = n := by
          rw [hSdef, Finset.card_erase_of_mem hx0mem, Finset.card_erase_of_mem hx, hT]
          omega
        set Q : ℚ[X] := ∏ y ∈ S, (Polynomial.X - Polynomial.C y) with hQdef
        have hQeval : ∀ t : ℚ, Q.eval t = ∏ y ∈ S, (t - y) := by
          intro t
          simp only [hQdef, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hQdeg : Q.natDegree = n := by
          have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card S (fun y : ℚ => y)
          rw [hQdef]
          simpa using h.trans hcardS
        have hQmom : (∑ t ∈ T, w t * Q.eval t) = 0 := hm_eval Q (by omega)
        have hScomm : (T.erase x0).erase x = S := by
          ext t
          simp only [hSdef, Finset.mem_erase]
          tauto
        have hPx : P x = (x - x0) * Q.eval x := by
          rw [hQeval x]
          simp only [hPdef]
          rw [← Finset.mul_prod_erase (T.erase x) (fun y => x - y) hx0mem]
        have hPx0 : P x0 = (x0 - x) * Q.eval x0 := by
          rw [hQeval x0]
          simp only [hPdef]
          rw [← Finset.mul_prod_erase (T.erase x0) (fun y => x0 - y) hxmem]
          congr 1
          rw [hScomm]
        have hTdecomp : T = insert x (insert x0 S) := by
          ext t
          simp only [hSdef, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro ht
            by_cases h1 : t = x
            · exact Or.inl h1
            · by_cases h2 : t = x0
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨h2, h1, ht⟩)
          · rintro (rfl | rfl | ⟨-, -, ht⟩)
            · exact hx
            · exact hx0
            · exact ht
        have hsumQ : (∑ t ∈ T, w t * Q.eval t) = w x * Q.eval x + w x0 * Q.eval x0 := by
          have hxnot : x ∉ insert x0 S := by
            simp [hSdef, hne]
          have hx0not : x0 ∉ S := by
            simp [hSdef]
          have hSzero : ∑ t ∈ S, w t * Q.eval t = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            have hQt : Q.eval t = 0 := by
              rw [hQeval t]
              exact Finset.prod_eq_zero ht (sub_self t)
            rw [hQt, mul_zero]
          rw [hTdecomp, Finset.sum_insert hxnot, Finset.sum_insert hx0not, hSzero, add_zero]
        have hQ0 : w x * Q.eval x + w x0 * Q.eval x0 = 0 := by
          rw [← hsumQ]
          exact hQmom
        have hmul := congrArg (fun z => z * (x - x0)) hQ0
        rw [add_mul, zero_mul] at hmul
        rw [hPx, hPx0]
        ring_nf at hmul ⊢
        linarith
    refine ⟨w x0 * P x0, ?_, ?_⟩
    · intro x hx
      rw [eq_div_iff (hP_ne x hx)]
      exact hprod_eq x hx
    · intro c hc
      have h0 := hc x0 hx0
      rw [eq_div_iff (hP_ne x0 hx0)] at h0
      exact h0.symm
  · rintro ⟨c, hc, -⟩ j hj
    calc ∑ x ∈ T, w x * x^j
        = ∑ x ∈ T, (c / P x) * x^j := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hc x hx]
      _ = ∑ x ∈ T, c * (x^j / P x) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
      _ = c * ∑ x ∈ T, x^j / P x := by
            rw [Finset.mul_sum]
      _ = 0 := by rw [hres j hj, mul_zero]
