import Mathlib

theorem Conjectures.Goldbach.Hpz82aRaise : (by
  classical
  exact
    ∀ (n k m : ℕ), 2*m < k*(n-1) →
      let L := fun j : ℕ => ((Finset.range n).powersetCard k).filter fun S => (∑ i ∈ S, i) = j
      ∃ f : Finset ℕ → Finset ℕ, Set.InjOn f (↑(L m) : Set (Finset ℕ)) ∧
        ∀ S ∈ L m, f S ∈ L (m+1) ∧
          ∃ i ∈ S, i+1 < n ∧ i+1 ∉ S ∧ f S = insert (i+1) (S.erase i)) := by
  classical
  intro n k m hlt L
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at hlt
  let c : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) * (((n - 1 - i : ℕ) : ℝ))
  let w : ℕ → ℝ := fun i => Real.sqrt (c i)
  have hc_nn : ∀ i : ℕ, 0 ≤ c i := fun i => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw_sq : ∀ i : ℕ, w i * w i = c i := fun i => Real.mul_self_sqrt (hc_nn i)
  let canR : Finset ℕ → ℕ → Prop := fun S i => i ∈ S ∧ i + 1 < n ∧ i + 1 ∉ S
  let canL : Finset ℕ → ℕ → Prop := fun S t => t ∈ S ∧ 0 < t ∧ t - 1 ∉ S
  let mvR : Finset ℕ → ℕ → Finset ℕ := fun S i => insert (i + 1) (S.erase i)
  let mvL : Finset ℕ → ℕ → Finset ℕ := fun S t => insert (t - 1) (S.erase t)
  have hmvR_mem : ∀ j S i, S ∈ L j → canR S i → mvR S i ∈ L (j + 1) := by
    intro j S i hS hi
    simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range] at hS ⊢
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hS
    obtain ⟨hiS, hi1n, hi1nS⟩ := hi
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [mvR, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hxS⟩
      · exact hi1n
      · exact hsub hxS
    · simp only [mvR]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_erase]; intro h; exact hi1nS h.2),
        Finset.card_erase_of_mem hiS, hcard]
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
      omega
    · simp only [mvR]
      rw [Finset.sum_insert (by simp only [Finset.mem_erase]; intro h; exact hi1nS h.2)]
      have h1 := Finset.add_sum_erase S (fun x => x) hiS
      omega
  have hmvL_mem : ∀ j S t, S ∈ L (j + 1) → canL S t → mvL S t ∈ L j := by
    intro j S t hS ht
    simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range] at hS ⊢
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hS
    obtain ⟨htS, htpos, ht1nS⟩ := ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [mvL, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hxS⟩
      · have := hsub htS; omega
      · exact hsub hxS
    · simp only [mvL]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_erase]; intro h; exact ht1nS h.2),
        Finset.card_erase_of_mem htS, hcard]
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨t, htS⟩
      omega
    · simp only [mvL]
      rw [Finset.sum_insert (by simp only [Finset.mem_erase]; intro h; exact ht1nS h.2)]
      have h1 := Finset.add_sum_erase S (fun x => x) htS
      omega
  have hmvL_mvR : ∀ S i, canR S i → mvL (mvR S i) (i + 1) = S := by
    intro S i ⟨hiS, _, hi1nS⟩
    ext x
    simp only [mvL, mvR, Finset.mem_insert, Finset.mem_erase, Nat.add_sub_cancel]
    by_cases hxi : x = i
    · subst hxi; simp [hiS]
    · by_cases hxi1 : x = i + 1
      · subst hxi1; simp [hi1nS]
      · simp [hxi, hxi1]
  have hmvR_mvL : ∀ S t, canL S t → mvR (mvL S t) (t - 1) = S := by
    intro S t ⟨htS, htpos, ht1nS⟩
    ext x
    simp only [mvL, mvR, Finset.mem_insert, Finset.mem_erase]
    have hsub : t - 1 + 1 = t := by omega
    rw [hsub]
    by_cases hxt : x = t
    · subst hxt; simp [htS]
    · by_cases hxt1 : x = t - 1
      · subst hxt1; simp [ht1nS, show t - 1 ≠ t by omega]
      · simp [hxt, hxt1]
  have hcanL_mvR : ∀ S i, canR S i → canL (mvR S i) (i + 1) := by
    intro S i ⟨_, _, _⟩
    refine ⟨?_, by omega, ?_⟩
    · simp only [mvR, Finset.mem_insert, true_or]
    · simp only [mvR, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨hne, _⟩)
      · omega
      · exact hne rfl
  have hcanR_mvL : ∀ S t, t < n → canL S t → canR (mvL S t) (t - 1) := by
    intro S t htn ⟨_, htpos, _⟩
    have hsub : t - 1 + 1 = t := by omega
    refine ⟨?_, by omega, ?_⟩
    · simp only [mvL, Finset.mem_insert, true_or]
    · simp only [mvL, hsub, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨hne, _⟩)
      · omega
      · exact hne rfl
  let Eop : (Finset ℕ → ℝ) → Finset ℕ → ℝ := fun v T =>
    ∑ t ∈ Finset.range n, if canL T t then w (t - 1) * v (mvL T t) else 0
  let Fop : (Finset ℕ → ℝ) → Finset ℕ → ℝ := fun u S =>
    ∑ i ∈ Finset.range n, if canR S i then w i * u (mvR S i) else 0
  have hadj : ∀ (j : ℕ) (v u : Finset ℕ → ℝ),
      ∑ T ∈ L (j + 1), Eop v T * u T = ∑ S ∈ L j, v S * Fop u S := by
    intro j v u
    have hL : ∑ T ∈ L (j + 1), Eop v T * u T =
        ∑ p ∈ (L (j + 1) ×ˢ Finset.range n).filter (fun p => canL p.1 p.2),
          w (p.2 - 1) * v (mvL p.1 p.2) * u p.1 := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [Eop]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    have hR : ∑ S ∈ L j, v S * Fop u S =
        ∑ q ∈ (L j ×ˢ Finset.range n).filter (fun q => canR q.1 q.2),
          w q.2 * v q.1 * u (mvR q.1 q.2) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [Fop]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hL, hR]
    refine Finset.sum_bij'
      (fun p _ => (mvL p.1 p.2, p.2 - 1))
      (fun q _ => (mvR q.1 q.2, q.2 + 1))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨T, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hmvL_mem j T t hp.1.1 hp.2, by have := hp.2.2.1; omega⟩, hcanR_mvL T t hp.1.2 hp.2⟩
    · rintro ⟨S, i⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨⟨hmvR_mem j S i hq.1.1 hq.2, hq.2.2.1⟩, hcanL_mvR S i hq.2⟩
    · rintro ⟨T, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      ext1
      · exact hmvR_mvL T t hp.2
      · have := hp.2.2.1; dsimp only; omega
    · rintro ⟨S, i⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      ext1
      · exact hmvL_mvR S i hq.2
      · simp
    · rintro ⟨T, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      dsimp only
      rw [hmvR_mvL T t hp.2]
  have hcomm_op : ∀ (v : Finset ℕ → ℝ) (S : Finset ℕ),
      Fop (Eop v) S - Eop (Fop v) S =
        ((∑ i ∈ Finset.range n, if canR S i then c i else 0) -
         (∑ t ∈ Finset.range n, if canL S t then c (t - 1) else 0)) * v S := by
    intro v S
    let off : Finset ℕ → ℕ → ℕ → Prop := fun S i t =>
      canR S i ∧ canL S t ∧ t ≠ i ∧ t ≠ i + 1 ∧ t ≠ i + 2
    have hFE : Fop (Eop v) S =
        (∑ i ∈ Finset.range n, if canR S i then c i else 0) * v S +
        ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range n,
          if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0 := by
      dsimp only [Fop, Eop]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      by_cases hR : canR S i
      · simp only [hR, ite_true, Finset.mul_sum]
        have hdiag_mem : i + 1 ∈ Finset.range n := Finset.mem_range.mpr hR.2.1
        have hterm : ∀ t ∈ Finset.range n,
            w i * (if canL (mvR S i) t then w (t - 1) * v (mvL (mvR S i) t) else 0) =
            (if t = i + 1 then c i * v S else 0) +
            (if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0) := by
          intro t _
          by_cases ht1 : t = i + 1
          · subst ht1
            have hL' : canL (mvR S i) (i + 1) := hcanL_mvR S i hR
            have hoffF : ¬ off S i (i + 1) := fun h => h.2.2.2.1 rfl
            simp only [hL', hoffF, ite_true, ite_false, add_zero, Nat.add_sub_cancel,
              hmvL_mvR S i hR]
            rw [← mul_assoc, hw_sq i]
          · simp only [ht1, ite_false, zero_add]
            have hiff : canL (mvR S i) t ↔ off S i t := by
              constructor
              · intro ⟨htM, htpos, ht1M⟩
                simp only [mvR, Finset.mem_insert, Finset.mem_erase] at htM ht1M
                have htS : t ∈ S := by
                  rcases htM with h | ⟨_, h⟩
                  · exact absurd h ht1
                  · exact h
                have hti : t ≠ i := by
                  rcases htM with h | ⟨h, _⟩
                  · exact absurd h ht1
                  · exact h
                have hti2 : t ≠ i + 2 := by
                  intro h
                  apply ht1M
                  left; omega
                have ht1S : t - 1 ∉ S := by
                  intro h
                  apply ht1M
                  right
                  refine ⟨?_, h⟩
                  omega
                exact ⟨hR, ⟨htS, htpos, ht1S⟩, hti, ht1, hti2⟩
              · intro ⟨_, ⟨htS, htpos, ht1S⟩, hti, _, hti2⟩
                refine ⟨?_, htpos, ?_⟩
                · simp only [mvR, Finset.mem_insert, Finset.mem_erase]
                  right; exact ⟨hti, htS⟩
                · simp only [mvR, Finset.mem_insert, Finset.mem_erase]
                  rintro (h | ⟨_, h⟩)
                  · omega
                  · exact ht1S h
            by_cases hL' : canL (mvR S i) t
            · have hoffT : off S i t := hiff.mp hL'
              simp only [hL', hoffT, ite_true]; ring
            · have hoffF : ¬ off S i t := fun h => hL' (hiff.mpr h)
              simp only [hL', hoffF, ite_false, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hdiag_mem, ite_true]
      · have hzero : ∀ t : ℕ, ¬ off S i t := fun t h => hR h.1
        simp only [hR, hzero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    have hEF : Eop (Fop v) S =
        (∑ t ∈ Finset.range n, if canL S t then c (t - 1) else 0) * v S +
        ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range n,
          if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0 := by
      have hswap :
          ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range n,
            (if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0) =
          ∑ t ∈ Finset.range n, ∑ i ∈ Finset.range n,
            (if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0) := Finset.sum_comm
      rw [hswap]
      dsimp only [Eop, Fop]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_range] at ht
      by_cases hL : canL S t
      · simp only [hL, ite_true, Finset.mul_sum]
        have hdiag_mem : t - 1 ∈ Finset.range n := Finset.mem_range.mpr (by have := hL.2.1; omega)
        have hterm : ∀ i ∈ Finset.range n,
            w (t - 1) * (if canR (mvL S t) i then w i * v (mvR (mvL S t) i) else 0) =
            (if i = t - 1 then c (t - 1) * v S else 0) +
            (if off S i t then w i * w (t - 1) * v (mvL (mvR S i) t) else 0) := by
          intro i hi
          simp only [Finset.mem_range] at hi
          by_cases hi1 : i = t - 1
          · subst hi1
            have hR' : canR (mvL S t) (t - 1) := hcanR_mvL S t ht hL
            have hoffF : ¬ off S (t - 1) t := by
              intro h; apply h.2.2.2.1; have := hL.2.1; omega
            simp only [hR', hoffF, ite_true, ite_false, add_zero, hmvR_mvL S t hL]
            rw [← mul_assoc, hw_sq (t - 1)]
          · simp only [hi1, ite_false, zero_add]
            have hiff : canR (mvL S t) i ↔ off S i t := by
              constructor
              · intro ⟨hiM, hi1n, hi1M⟩
                simp only [mvL, Finset.mem_insert, Finset.mem_erase] at hiM hi1M
                have hiS : i ∈ S := by
                  rcases hiM with h | ⟨_, h⟩
                  · exact absurd h hi1
                  · exact h
                have hit : t ≠ i := by
                  rcases hiM with h | ⟨h, _⟩
                  · exact absurd h hi1
                  · exact h.symm
                have hit1 : t ≠ i + 1 := by
                  intro h
                  have : t - 1 = i := by omega
                  exact hi1 this.symm
                have hit2 : t ≠ i + 2 := by
                  intro h
                  apply hi1M; left; omega
                have hi1S : i + 1 ∉ S := by
                  intro h
                  apply hi1M; right; exact ⟨by omega, h⟩
                exact ⟨⟨hiS, hi1n, hi1S⟩, hL, hit, hit1, hit2⟩
              · intro ⟨⟨hiS, hi1n, hi1S⟩, _, hit, hit1, hit2⟩
                refine ⟨?_, hi1n, ?_⟩
                · simp only [mvL, Finset.mem_insert, Finset.mem_erase]
                  right; exact ⟨hit.symm, hiS⟩
                · simp only [mvL, Finset.mem_insert, Finset.mem_erase]
                  rintro (h | ⟨_, h⟩)
                  · omega
                  · exact hi1S h
            by_cases hR' : canR (mvL S t) i
            · have hoffT : off S i t := hiff.mp hR'
              have hmv_comm : mvR (mvL S t) i = mvL (mvR S i) t := by
                ext x
                simp only [mvR, mvL, Finset.mem_insert, Finset.mem_erase]
                have htpos := hL.2.1
                have hneq1 : t ≠ i := hoffT.2.2.1
                have hneq2 : t ≠ i + 1 := hoffT.2.2.2.1
                have hneq3 : t ≠ i + 2 := hoffT.2.2.2.2
                constructor <;> intro hx <;> rcases hx with rfl | ⟨hx1, rfl | ⟨hx2, hx3⟩⟩
                · right; refine ⟨by omega, ?_⟩; left; rfl
                · left; rfl
                · right; refine ⟨by omega, ?_⟩; right; exact ⟨hx1, hx3⟩
                · right; refine ⟨by omega, ?_⟩; left; rfl
                · left; rfl
                · right; refine ⟨by omega, ?_⟩; right; exact ⟨hx1, hx3⟩
              simp only [hR', hoffT, ite_true, hmv_comm]; ring
            · have hoffF : ¬ off S i t := fun h => hR' (hiff.mpr h)
              simp only [hR', hoffF, ite_false, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hdiag_mem, ite_true]
      · have hzero : ∀ i : ℕ, ¬ off S i t := fun i h => hL h.2.1
        simp only [hL, hzero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hFE, hEF]
    ring
  have hdiag_val : ∀ S ∈ L m,
      (∑ i ∈ Finset.range n, if canR S i then c i else 0) -
      (∑ t ∈ Finset.range n, if canL S t then c (t - 1) else 0) =
      ((k * (n - 1) - 2 * m : ℕ) : ℝ) := by
    intro S hS
    simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range] at hS
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hS
    let ind : ℕ → ℝ := fun i => if i ∈ S then 1 else 0
    have hsbp : ∀ r : ℕ, r ≤ n - 1 →
        ∑ i ∈ Finset.range r, c i * (ind i - ind (i + 1)) =
        (∑ i ∈ Finset.range r, ((n - 1 : ℝ) - 2 * (i : ℝ)) * ind i) -
        (if r = 0 then 0 else c (r - 1) * ind r) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [ite_true, Nat.add_sub_cancel, one_ne_zero, ite_false, Finset.range_zero,
            Finset.sum_empty, zero_sub, zero_add, Nat.cast_zero, mul_zero, sub_zero]
          have hc0 : c 0 = (n - 1 : ℝ) := by
            dsimp only [c]
            simp only [zero_add, Nat.cast_one, one_mul, Nat.sub_zero]
            rw [Nat.cast_sub hn_pos, Nat.cast_one]
          rw [hc0]; ring
        · simp only [hr0, ite_false, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          have hcdiff : c r - c (r - 1) = (n - 1 : ℝ) - 2 * (r : ℝ) := by
            dsimp only [c]
            have h1 : r - 1 + 1 = r := by omega
            have h2 : n - 1 - (r - 1) = n - r := by omega
            rw [h1, h2]
            rw [Nat.cast_sub (by omega : r ≤ n - 1),
              Nat.cast_sub (by omega : r ≤ n),
              Nat.cast_sub hn_pos, Nat.cast_one]
            push_cast
            ring
          linear_combination ind r * hcdiff
    have hL_eq :
        (∑ i ∈ Finset.range n, if canR S i then c i else 0) -
        (∑ t ∈ Finset.range n, if canL S t then c (t - 1) else 0) =
        ∑ i ∈ Finset.range (n - 1), c i * (ind i - ind (i + 1)) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      have h1 : ∑ i ∈ Finset.range n, (if canR S i then c i else 0) =
          ∑ i ∈ Finset.range (n - 1), (if canR S i then c i else 0) := by
        rw [congrArg Finset.range hn_eq, Finset.sum_range_succ]
        have hfalse : ¬ canR S (n - 1) := fun h => by have := h.2.1; omega
        simp only [hfalse, ite_false, add_zero]
      have h2 : ∑ t ∈ Finset.range n, (if canL S t then c (t - 1) else 0) =
          ∑ i ∈ Finset.range (n - 1), (if canL S (i + 1) then c i else 0) := by
        rw [congrArg Finset.range hn_eq, Finset.sum_range_succ']
        have hfalse : ¬ canL S 0 := fun h => by have := h.2.1; omega
        simp only [hfalse, ite_false, add_zero, Nat.add_sub_cancel]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      dsimp only [canR, canL, ind]
      have hlt_n : i + 1 < n := by omega
      by_cases hiS : i ∈ S <;> by_cases hi1S : i + 1 ∈ S <;>
        simp [hiS, hi1S, hlt_n]
    rw [hL_eq, hsbp (n - 1) (le_refl _)]
    have hfull :
        (∑ i ∈ Finset.range (n - 1), ((n - 1 : ℝ) - 2 * (i : ℝ)) * ind i) -
        (if n - 1 = 0 then 0 else c (n - 1 - 1) * ind (n - 1)) =
        ∑ i ∈ Finset.range n, ((n - 1 : ℝ) - 2 * (i : ℝ)) * ind i := by
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [congrArg Finset.range hn_eq, Finset.sum_range_succ]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [Nat.sub_self, ite_true, sub_zero, Finset.range_zero, Finset.sum_empty,
          Nat.cast_one, Nat.cast_zero, mul_zero]
        ring
      · have hne : n - 1 ≠ 0 := by omega
        simp only [hne, ite_false]
        have hcn : c (n - 1 - 1) = (n - 1 : ℝ) := by
          dsimp only [c]
          have h1 : n - 1 - 1 + 1 = n - 1 := by omega
          have h2 : n - 1 - (n - 1 - 1) = 1 := by omega
          rw [h1, h2, Nat.cast_one, mul_one, Nat.cast_sub hn_pos, Nat.cast_one]
        rw [hcn, Nat.cast_sub hn_pos, Nat.cast_one]
        ring
    rw [hfull]
    have hsum_eq : ∑ i ∈ Finset.range n, ((n - 1 : ℝ) - 2 * (i : ℝ)) * ind i =
        ∑ i ∈ S, ((n - 1 : ℝ) - 2 * (i : ℝ)) := by
      have : ∑ i ∈ Finset.range n, ((n - 1 : ℝ) - 2 * (i : ℝ)) * ind i =
          ∑ i ∈ (Finset.range n).filter (fun i => i ∈ S), ((n - 1 : ℝ) - 2 * (i : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [ind]; split_ifs <;> ring
      rw [this]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    have hcast_sum : ∑ i ∈ S, (i : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_sum, hsum]
    rw [hcast_sum, Nat.cast_sub (le_of_lt hlt), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hn_pos, Nat.cast_one]
  have hE_inj : ∀ v : Finset ℕ → ℝ,
      (∀ T ∈ L (m + 1), Eop v T = 0) → ∀ S ∈ L m, v S = 0 := by
    intro v hzero S hS
    have hFE_zero : ∑ S' ∈ L m, v S' * Fop (Eop v) S' = 0 := by
      rw [← hadj m v (Eop v)]
      refine Finset.sum_eq_zero fun T hT => by rw [hzero T hT, zero_mul]
    have hEF_nn : 0 ≤ ∑ S' ∈ L m, v S' * Eop (Fop v) S' := by
      by_cases hm0 : m = 0
      · subst hm0
        have : ∑ S' ∈ L 0, v S' * Eop (Fop v) S' = 0 := by
          refine Finset.sum_eq_zero fun S' hS' => ?_
          have hE0 : Eop (Fop v) S' = 0 := by
            dsimp only [Eop]
            refine Finset.sum_eq_zero fun t _ => ?_
            have hfalse : ¬ canL S' t := by
              intro hL
              have hsum0 : ∑ x ∈ S', x = 0 := (Finset.mem_filter.mp hS').2
              have hpos : 0 < ∑ x ∈ S', x :=
                lt_of_lt_of_le hL.2.1 (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hL.1)
              omega
            simp only [hfalse, ite_false]
          rw [hE0, mul_zero]
        rw [this]
      · have hm_eq : m = (m - 1) + 1 := by omega
        have := hadj (m - 1) (Fop v) v
        rw [← hm_eq] at this
        have hcomm_sum : ∑ S' ∈ L m, v S' * Eop (Fop v) S' =
            ∑ S' ∈ L m, Eop (Fop v) S' * v S' :=
          Finset.sum_congr rfl fun S' _ => mul_comm _ _
        rw [hcomm_sum, this]
        exact Finset.sum_nonneg fun R _ => mul_self_nonneg (Fop v R)
    have hdiff : ∑ S' ∈ L m, v S' * (Fop (Eop v) S' - Eop (Fop v) S') =
        ((k * (n - 1) - 2 * m : ℕ) : ℝ) * ∑ S' ∈ L m, (v S') ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [hcomm_op v S', hdiag_val S' hS']
      ring
    have hsub_le : ∑ S' ∈ L m, v S' * (Fop (Eop v) S' - Eop (Fop v) S') ≤ 0 := by
      have : ∑ S' ∈ L m, v S' * (Fop (Eop v) S' - Eop (Fop v) S') =
          (∑ S' ∈ L m, v S' * Fop (Eop v) S') - (∑ S' ∈ L m, v S' * Eop (Fop v) S') := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S' _ => by ring
      rw [this, hFE_zero]
      linarith
    rw [hdiff] at hsub_le
    have hpos : (0 : ℝ) < ((k * (n - 1) - 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k * (n - 1) - 2 * m by omega)
    have hsum_nn : 0 ≤ ∑ S' ∈ L m, (v S') ^ 2 := Finset.sum_nonneg fun S' _ => sq_nonneg _
    have hsum_zero : ∑ S' ∈ L m, (v S') ^ 2 = 0 := by
      have : ((k * (n - 1) - 2 * m : ℕ) : ℝ) * ∑ S' ∈ L m, (v S') ^ 2 = 0 :=
        le_antisymm hsub_le (mul_nonneg (le_of_lt hpos) hsum_nn)
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hpos)
    have hsq_zero : (v S) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun S' _ => sq_nonneg (v S'))).mp hsum_zero S hS
    exact sq_eq_zero_iff.mp hsq_zero
  let nbr : Finset ℕ → Finset (Finset ℕ) := fun S =>
    (S.filter (fun i => i + 1 < n ∧ i + 1 ∉ S)).image (fun i => mvR S i)
  have hhall : ∀ A : Finset {S // S ∈ L m}, A.card ≤ (A.biUnion (fun S => nbr S.1)).card := by
    intro A
    let B : Finset (Finset ℕ) := A.biUnion (fun S => nbr S.1)
    let φ : ({S // S ∈ A} → ℝ) →ₗ[ℝ] ({T // T ∈ B} → ℝ) :=
      { toFun := fun g T =>
          Eop (fun S => if hS : S ∈ L m then
            if hA : (⟨S, hS⟩ : {S // S ∈ L m}) ∈ A then g ⟨⟨S, hS⟩, hA⟩ else 0 else 0) T.1
        map_add' := fun g1 g2 => by
          ext T
          simp only [Pi.add_apply, Eop, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        map_smul' := fun r g => by
          ext T
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Eop, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      let v : Finset ℕ → ℝ := fun S =>
        if hS : S ∈ L m then
          if hA : (⟨S, hS⟩ : {S // S ∈ L m}) ∈ A then g ⟨⟨S, hS⟩, hA⟩ else 0 else 0
      have hv_zero : ∀ T ∈ L (m + 1), Eop v T = 0 := by
        intro T hT
        by_cases hTB : T ∈ B
        · have := congr_fun hg ⟨T, hTB⟩
          exact this
        · dsimp only [Eop]
          refine Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_range] at ht
          by_cases hL : canL T t
          · simp only [hL, ite_true]
            have hv0 : v (mvL T t) = 0 := by
              dsimp only [v]
              by_cases hS : mvL T t ∈ L m
              · simp only [hS, dif_pos]
                by_cases hA : (⟨mvL T t, hS⟩ : {S // S ∈ L m}) ∈ A
                · exfalso
                  apply hTB
                  refine Finset.mem_biUnion.mpr ⟨⟨mvL T t, hS⟩, hA, ?_⟩
                  simp only [nbr, Finset.mem_image, Finset.mem_filter]
                  have hR' := hcanR_mvL T t ht hL
                  exact ⟨t - 1, ⟨hR'.1, hR'.2.1, hR'.2.2⟩, hmvR_mvL T t hL⟩
                · simp only [dif_neg hA]
              · simp only [dif_neg hS]
            rw [hv0, mul_zero]
          · simp only [hL, ite_false]
      ext ⟨⟨S, hS⟩, hA⟩
      have := hE_inj v hv_zero S hS
      dsimp only [v] at this
      simp only [hS, hA, dif_pos] at this
      exact this
    have hfr := LinearMap.finrank_le_finrank_of_injective hφ_inj
    simp only [Module.finrank_pi, Fintype.card_coe] at hfr
    exact hfr
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun S : {S // S ∈ L m} => nbr S.1)).mp hhall
  refine ⟨fun S => if hS : S ∈ L m then g ⟨S, hS⟩ else S, ?_, ?_⟩
  · intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    rw [Finset.mem_coe] at hS1 hS2
    simp only [hS1, hS2, dif_pos] at heq
    exact congr_arg Subtype.val (hg_inj heq)
  · intro S hS
    simp only [hS, dif_pos]
    have hmem := hg_mem ⟨S, hS⟩
    simp only [nbr, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨i, ⟨hiS, hi1n, hi1nS⟩, hgi⟩ := hmem
    refine ⟨?_, i, hiS, hi1n, hi1nS, hgi.symm⟩
    rw [← hgi]
    exact hmvR_mem m S i hS ⟨hiS, hi1n, hi1nS⟩
