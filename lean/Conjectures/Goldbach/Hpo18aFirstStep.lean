import Mathlib

open scoped BigOperators

namespace FirstStepAux

private lemma exists_bounded_sum (s : Finset ℕ) (cap : ℕ → ℕ) {m : ℕ}
    (hm : m ≤ ∑ x ∈ s, cap x) :
    ∃ y : ℕ → ℕ, (∀ x ∈ s, y x ≤ cap x) ∧ (∑ x ∈ s, y x) = m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
      have hm0 : m = 0 := by simpa using hm
      subst m
      exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
      have hsum : (∑ x ∈ insert a s, cap x) = cap a + ∑ x ∈ s, cap x := by
        rw [Finset.sum_insert ha]
      rw [hsum] at hm
      by_cases hma : m ≤ cap a
      · refine ⟨fun x => if x = a then m else 0, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp [hma]
          · have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
        · rw [Finset.sum_insert ha]
          have hzero : (∑ x ∈ s, if x = a then m else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
          simp [hzero]
      · have hrem : m - cap a ≤ ∑ x ∈ s, cap x := by omega
        obtain ⟨y, hycap, hysum⟩ := ih hrem
        refine ⟨fun x => if x = a then cap a else y x, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa, hycap x hx]
        · rw [Finset.sum_insert ha]
          have hsame : (∑ x ∈ s, if x = a then cap a else y x) = ∑ x ∈ s, y x := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [hxa]
          rw [hsame, hysum]
          simp
          omega

private lemma sum_sub_one_of_pos (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) :
    (∑ x ∈ s, f x) = (∑ x ∈ s, (f x - 1)) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
      have h2 : ∀ x ∈ s, 1 ≤ f x := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have hrec := ih h2
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      rw [hrec]
      omega

end FirstStepAux

theorem Conjectures.Goldbach.Hpo18aFirstStep : (by
  classical
  exact
    ∀ (B : Finset ℕ) (m : ℕ → ℕ) (a : ℕ → ℚ) (s : ℕ),
      (∀ i ∈ B, 0 < a i ∧ a i ≤ 1) → s ≤ (∑ i ∈ B, m i) →
      let C := fun (i n : ℕ) => if n = 0 then (0 : ℚ) else a i + (n : ℚ) - 1
      let ok := fun v : ℕ → ℕ => (∀ i ∈ B, v i ≤ m i) ∧ (∑ i ∈ B, v i) = s
      let W := fun v : ℕ → ℕ => ∑ i ∈ B, C i (v i)
      ∃ (p : ℚ) (v : ℕ → ℕ), 0 ≤ p ∧ p ≤ 1 ∧ ok v ∧
        (∀ u, ok u → W v ≤ W u) ∧
        ∀ u, ok u → ((W u = W v) ↔
          (∀ i ∈ B, ∀ n ≤ m i, C i (u i) - p * (u i : ℚ) ≤ C i n - p * (n : ℚ)))) := by
  classical
  intro B m a s ha hs
  dsimp only
  let C : ℕ → ℕ → ℚ := fun i n => if n = 0 then (0 : ℚ) else a i + (n : ℚ) - 1
  let ok : (ℕ → ℕ) → Prop := fun v => (∀ i ∈ B, v i ≤ m i) ∧ (∑ i ∈ B, v i) = s
  let W : (ℕ → ℕ) → ℚ := fun v => ∑ i ∈ B, C i (v i)
  change ∃ (p : ℚ) (v : ℕ → ℕ), 0 ≤ p ∧ p ≤ 1 ∧ ok v ∧
    (∀ u, ok u → W v ≤ W u) ∧
    ∀ u, ok u → ((W u = W v) ↔
      (∀ i ∈ B, ∀ n ≤ m i, C i (u i) - p * (u i : ℚ) ≤ C i n - p * (n : ℚ)))
  have hduality : ∀ (v : ℕ → ℕ) (p : ℚ), ok v →
      (∀ i ∈ B, ∀ n ≤ m i, C i (v i) - p * (v i : ℚ) ≤ C i n - p * (n : ℚ)) →
      (∀ u, ok u → W v ≤ W u) ∧
        ∀ u, ok u → (W u = W v ↔
          ∀ i ∈ B, ∀ n ≤ m i, C i (u i) - p * (u i : ℚ) ≤ C i n - p * (n : ℚ)) := by
    intro v p hvok hvmin
    have hvle := hvok.1
    have hvsum := hvok.2
    have hsum_val : ∀ u : ℕ → ℕ, ok u →
        (∑ i ∈ B, (C i (u i) - p * (u i : ℚ))) = W u - p * (s : ℚ) := by
      intro u huok
      have hule := huok.1
      have husum := huok.2
      dsimp only [W]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, husum]
    constructor
    · intro u huok
      have hule := huok.1
      have hlesum : (∑ i ∈ B, (C i (v i) - p * (v i : ℚ))) ≤
          ∑ i ∈ B, (C i (u i) - p * (u i : ℚ)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hvmin i hi (u i) (hule i hi)
      rw [hsum_val v hvok, hsum_val u huok] at hlesum
      linarith
    · intro u huok
      have hule := huok.1
      constructor
      · intro heq i hi n hn
        let d : ℕ → ℚ := fun j =>
          (C j (u j) - p * (u j : ℚ)) - (C j (v j) - p * (v j : ℚ))
        have hdnonneg : ∀ j ∈ B, 0 ≤ d j := by
          intro j hj
          have h1 := hvmin j hj (u j) (hule j hj)
          dsimp only [d]
          linarith
        have hsumd : (∑ j ∈ B, d j) = 0 := by
          have hcalc : (∑ j ∈ B, d j) =
              (W u - p * (s : ℚ)) - (W v - p * (s : ℚ)) := by
            dsimp only [d, W]
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Nat.cast_sum, huok.2, hvsum]
          rw [hcalc, heq]
          ring
        have hdi : d i = 0 := by
          by_contra hne
          have hpos : 0 < d i := lt_of_le_of_ne (hdnonneg i hi) (Ne.symm hne)
          have hrest : 0 ≤ ∑ j ∈ B.erase i, d j :=
            Finset.sum_nonneg (fun j hj => hdnonneg j (Finset.mem_of_mem_erase hj))
          have hsplit := Finset.sum_erase_add B d hi
          linarith
        have hcu : C i (u i) - p * (u i : ℚ) = C i (v i) - p * (v i : ℚ) := by
          dsimp only [d] at hdi
          linarith
        rw [hcu]
        exact hvmin i hi n hn
      · intro hminu
        have heq_term : ∀ j ∈ B,
            C j (u j) - p * (u j : ℚ) = C j (v j) - p * (v j : ℚ) := by
          intro j hj
          have h1 := hminu j hj (v j) (hvle j hj)
          have h2 := hvmin j hj (u j) (hule j hj)
          linarith
        have hsum_eq : (∑ j ∈ B, (C j (u j) - p * (u j : ℚ))) =
            ∑ j ∈ B, (C j (v j) - p * (v j : ℚ)) :=
          Finset.sum_congr rfl heq_term
        rw [hsum_val u huok, hsum_val v hvok] at hsum_eq
        linarith
  by_cases hs0 : s = 0
  · let v : ℕ → ℕ := fun _ => 0
    have hvok : ok v := by
      constructor
      · intro i hi
        simp [v]
      · dsimp only [v]
        simp [hs0]
    have hvmin : ∀ i ∈ B, ∀ n ≤ m i, C i (v i) - (0 : ℚ) * (v i : ℚ) ≤ C i n - 0 * (n : ℚ) := by
      intro i hi n hn
      dsimp only [v, C]
      by_cases hn0 : n = 0
      · subst n
        simp
      · have hn1 : 1 ≤ n := by omega
        have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
        have hpos := (ha i hi).1
        have hnne : n ≠ 0 := hn0
        simp [hnne]
        linarith
    have hdual := hduality v 0 hvok hvmin
    exact ⟨0, v, by norm_num, by norm_num, hvok, hdual.1, hdual.2⟩
  have hs_pos : 0 < s := by omega
  let B1 : Finset ℕ := B.filter (fun i => 0 < m i)
  have hB1sub : B1 ⊆ B := Finset.filter_subset _ _
  have hB1pos : ∀ i ∈ B1, 1 ≤ m i := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    omega
  by_cases hsle : s ≤ B1.card
  · have hPne : (B1.powersetCard s).Nonempty := by
      obtain ⟨T, hTB1, hTcard⟩ := Finset.exists_subset_card_eq (s := B1) (n := s) hsle
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTB1, hTcard⟩⟩
    obtain ⟨T, hTmem, hmin⟩ :=
      Finset.exists_min_image (B1.powersetCard s) (fun T => ∑ i ∈ T, a i) hPne
    have hTB1 : T ⊆ B1 := (Finset.mem_powersetCard.mp hTmem).1
    have hTcard : T.card = s := (Finset.mem_powersetCard.mp hTmem).2
    have hTB : T ⊆ B := hTB1.trans hB1sub
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨xmax, hxmaxT, hmax⟩ := Finset.exists_max_image T a hTne
    let p : ℚ := a xmax
    have hppos : 0 ≤ p := le_of_lt (ha xmax (hTB hxmaxT)).1
    have hple1 : p ≤ 1 := (ha xmax (hTB hxmaxT)).2
    have horder : ∀ x ∈ T, ∀ y ∈ B1, y ∉ T → a x ≤ a y := by
      intro x hx y hyB1 hyT
      let T' : Finset ℕ := insert y (T.erase x)
      have hy_not : y ∉ T.erase x := fun h => hyT (Finset.mem_of_mem_erase h)
      have hT'mem : T' ∈ B1.powersetCard s := by
        rw [Finset.mem_powersetCard]
        constructor
        · intro z hz
          simp only [T', Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hyB1
          · exact hTB1 (Finset.mem_of_mem_erase hz)
        · dsimp only [T']
          rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx, hTcard]
          have : 0 < s := hs_pos
          omega
      have hle := hmin T' hT'mem
      have hswap : (∑ z ∈ T', a z) + a x = (∑ z ∈ T, a z) + a y := by
        dsimp only [T']
        rw [Finset.sum_insert hy_not]
        have herase := Finset.sum_erase_add T a hx
        linarith
      linarith
    let v : ℕ → ℕ := fun i => if i ∈ T then 1 else 0
    have hvle : ∀ i ∈ B, v i ≤ m i := by
      intro i hi
      by_cases hiT : i ∈ T
      · have hiB1 : i ∈ B1 := hTB1 hiT
        have := hB1pos i hiB1
        simp [v, hiT, this]
      · simp [v, hiT]
    have hvsum : (∑ i ∈ B, v i) = s := by
      have hfilt : B.filter (fun i => i ∈ T) = T := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hiT⟩; exact hiT
        · intro hiT; exact ⟨hTB hiT, hiT⟩
      have : (∑ i ∈ B, v i) = (B.filter (fun i => i ∈ T)).card := by
        dsimp only [v]
        rw [Finset.card_filter]
      rw [this, hfilt, hTcard]
    have hvok : ok v := ⟨hvle, hvsum⟩
    have hvmin : ∀ i ∈ B, ∀ n ≤ m i,
        C i (v i) - p * (v i : ℚ) ≤ C i n - p * (n : ℚ) := by
      intro i hi n hn
      by_cases hiT : i ∈ T
      · have hax : a i ≤ p := hmax i hiT
        have hv1 : v i = 1 := if_pos hiT
        by_cases hn0 : n = 0
        · subst n
          dsimp only [C]
          rw [hv1]
          simp [hax]
        · have hn1 : 1 ≤ n := by omega
          have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
          have hprod : 0 ≤ ((n : ℚ) - 1) * (1 - p) :=
            mul_nonneg (by linarith) (by linarith)
          dsimp only [C]
          rw [hv1]
          simp [hn0]
          nlinarith
      · have hv0 : v i = 0 := if_neg hiT
        by_cases hn0 : n = 0
        · subst n
          dsimp only [C]
          rw [hv0]
        · have hn1 : 1 ≤ n := by omega
          have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
          have hiB1 : i ∈ B1 := by
            rw [Finset.mem_filter]
            refine ⟨hi, ?_⟩
            have := hn
            omega
          have hpai : p ≤ a i := horder xmax hxmaxT i hiB1 hiT
          have hprod : 0 ≤ ((n : ℚ) - 1) * (1 - p) :=
            mul_nonneg (by linarith) (by linarith)
          dsimp only [C]
          rw [hv0]
          simp [hn0]
          nlinarith
    have hdual := hduality v p hvok hvmin
    exact ⟨p, v, hppos, hple1, hvok, hdual.1, hdual.2⟩
  · have hsgt : B1.card < s := by omega
    let e : ℕ := s - B1.card
    have hepos : 0 < e := by omega
    have hsum_eqB : (∑ i ∈ B1, m i) = ∑ i ∈ B, m i := by
      apply Finset.sum_subset hB1sub
      intro i hiB hiNotB1
      have hnot : ¬ (0 < m i) := fun hpos => hiNotB1 (Finset.mem_filter.mpr ⟨hiB, hpos⟩)
      omega
    have hcap_sum : (∑ i ∈ B1, m i) = (∑ i ∈ B1, (m i - 1)) + B1.card :=
      FirstStepAux.sum_sub_one_of_pos B1 m hB1pos
    have he_le : e ≤ ∑ i ∈ B1, (m i - 1) := by
      have hs' := hs
      have heq := hsum_eqB
      have hcap := hcap_sum
      dsimp only [e]
      omega
    obtain ⟨d, hdle, hdsum⟩ := FirstStepAux.exists_bounded_sum B1 (fun i => m i - 1) he_le
    let v : ℕ → ℕ := fun i => if i ∈ B1 then 1 + d i else 0
    have hvle : ∀ i ∈ B, v i ≤ m i := by
      intro i hi
      by_cases hiB1 : i ∈ B1
      · have hd := hdle i hiB1
        have hm := hB1pos i hiB1
        simp [v, hiB1]
        omega
      · have hm0 : m i = 0 := by
          by_contra hne
          have hpos : 0 < m i := by omega
          exact hiB1 (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        simp [v, hiB1, hm0]
    have hvsum : (∑ i ∈ B, v i) = s := by
      have hsplit : (∑ i ∈ B, v i) = ∑ i ∈ B1, v i := by
        symm
        apply Finset.sum_subset hB1sub
        intro i hiB hiNotB1
        have hnot : ¬ (i ∈ B1) := hiNotB1
        simp [v, hnot]
      have hvB1 : (∑ i ∈ B1, v i) = B1.card + e := by
        have h1 : (∑ i ∈ B1, v i) = ∑ i ∈ B1, ((1 : ℕ) + d i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [v, hi]
        rw [h1, Finset.sum_add_distrib]
        have hconst : (∑ i ∈ B1, (1 : ℕ)) = B1.card := by simp
        rw [hconst, hdsum]
      rw [hsplit, hvB1]
      omega
    let p : ℚ := 1
    have hvok : ok v := ⟨hvle, hvsum⟩
    have hvmin : ∀ i ∈ B, ∀ n ≤ m i,
        C i (v i) - p * (v i : ℚ) ≤ C i n - p * (n : ℚ) := by
      intro i hi n hn
      by_cases hiB1 : i ∈ B1
      · have hvge : 1 ≤ v i := by
          have hd0 : 0 ≤ d i := Nat.zero_le _
          simp [v, hiB1]
        have hvi0 : v i ≠ 0 := by omega
        dsimp only [C, p]
        rw [if_neg hvi0]
        by_cases hn0 : n = 0
        · subst n
          simp
          have := (ha i hi).2
          ring_nf
          linarith
        · rw [if_neg hn0]
          ring_nf
          have := (ha i hi).2
          linarith
      · have hm0 : m i = 0 := by
          by_contra hne
          have hpos : 0 < m i := by omega
          exact hiB1 (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        have hn0 : n = 0 := by omega
        subst n
        have hvi0 : v i = 0 := by simp [v, hiB1]
        dsimp only [C, p]
        rw [hvi0, if_pos rfl]
    have hdual := hduality v p hvok hvmin
    exact ⟨p, v, by norm_num [p], by norm_num [p], hvok, hdual.1, hdual.2⟩

