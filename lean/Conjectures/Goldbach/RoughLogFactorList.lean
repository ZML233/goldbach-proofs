import Mathlib

private lemma RLFL_sum (c : ℝ) : ∀ l : List ℕ, (∀ p ∈ l, p ≠ 0) →
    (l.map (fun p : ℕ => Real.log (p:ℝ) / c)).sum = Real.log ((l.prod : ℕ) : ℝ) / c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ha : (a:ℝ) ≠ 0 := by exact_mod_cast h a (List.mem_cons_self ..)
    have ht : ∀ p ∈ t, p ≠ 0 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hp : ((t.prod : ℕ) : ℝ) ≠ 0 := by
      have : t.prod ≠ 0 := by
        intro h0
        exact ht 0 (List.prod_eq_zero_iff.mp h0) rfl
      exact_mod_cast this
    rw [List.map_cons, List.sum_cons, ih ht, List.prod_cons, Nat.cast_mul, Real.log_mul ha hp]
    ring

theorem Conjectures.Goldbach.RoughLogFactorList : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    let L := n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    L.sum = 1 ∧ L.Pairwise (fun x y => x ≤ y) ∧
      ∀ k : ℕ, 1 ≤ k → n ≤ n.minFac ^ k → ∀ x ∈ L, 1 ≤ (k:ℝ)*x) := by
  classical
  intro n hn L
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos hn1
  have hL : L = n.primeFactorsList.map (fun p : ℕ => Real.log (p:ℝ) / Real.log (n:ℝ)) := by
    show List.map (fun p : ℝ => Real.log p / Real.log (n:ℝ))
      (n.primeFactorsList >>= fun a => pure (a:ℝ)) = _
    induction n.primeFactorsList with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, ← ih]
      rfl
  rw [hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [RLFL_sum _ _ (fun p hp => (Nat.pos_of_mem_primeFactorsList hp).ne'),
      Nat.prod_primeFactorsList (by omega)]
    exact div_self hlog.ne'
  · have hs : n.primeFactorsList.Pairwise (fun a b => a ≤ b) := by
      exact (Nat.primeFactorsList_sorted n).pairwise
    refine List.Pairwise.map _ ?_ hs
    intro a b hab
    have hl : Real.log (a:ℝ) ≤ Real.log (b:ℝ) := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simpa using Real.log_natCast_nonneg b
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hab)
    exact div_le_div_of_nonneg_right hl hlog.le
  · intro k hk hle x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    have hmin : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hdvd
    have h1 : n ≤ p ^ k := hle.trans (Nat.pow_le_pow_left hmin k)
    have h2 : Real.log (n:ℝ) ≤ k * Real.log (p:ℝ) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by linarith)
      exact_mod_cast h1
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    linarith
