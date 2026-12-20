import Mathlib

private lemma hpo18a_mc_recip_ineq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (1 : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) * (2 * (k : ℚ) + 1 - (n : ℚ)) ≤ 1 / (n : ℚ) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hk1Q : (0 : ℚ) < (k : ℚ) + 1 := by linarith
  have hprod : ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - ((k : ℚ) + 1)) ≥ 0 := by
    by_cases h : n ≤ k
    · have h1 : (n : ℚ) - (k : ℚ) ≤ 0 := by
        have : (n : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr h
        linarith
      have h2 : (n : ℚ) - ((k : ℚ) + 1) ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hge : k + 1 ≤ n := by omega
      have h1 : 0 ≤ (n : ℚ) - ((k : ℚ) + 1) := by
        have : ((k + 1 : ℕ) : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hge
        push_cast at this
        linarith
      have h2 : 0 ≤ (n : ℚ) - (k : ℚ) := by linarith
      exact mul_nonneg h2 h1
  have hden : (0 : ℚ) < (n : ℚ) * (k : ℚ) * ((k : ℚ) + 1) := mul_pos (mul_pos hnQ hkQ) hk1Q
  have hdiff :
      1 / (n : ℚ) - 1 / ((k : ℚ) * ((k : ℚ) + 1)) * (2 * (k : ℚ) + 1 - (n : ℚ)) =
        ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - ((k : ℚ) + 1)) /
          ((n : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by
    field_simp
    ring
  have hnn : 0 ≤ 1 / (n : ℚ) - 1 / ((k : ℚ) * ((k : ℚ) + 1)) * (2 * (k : ℚ) + 1 - (n : ℚ)) := by
    rw [hdiff]
    exact div_nonneg hprod hden.le
  linarith

theorem Conjectures.Goldbach.Hpo18aMissingChord : (by
  classical
  exact
    ∀ (A X B : Finset ℕ) (F : ℕ → Finset ℕ) (b k : ℕ → ℕ) (E : Finset (ℕ × ℕ)),
      (∀ i ∈ A, 0 < k i) → (∀ x ∈ X, b x ∈ B) →
      let W := fun j => X.filter (fun x => b x = j)
      let p := fun i => (1 : ℚ) / ((k i : ℚ) * ((k i : ℚ) + 1))
      let H := fun j => (((W j).filter (fun x => ∀ i ∈ A, x ∉ F i)).card : ℚ)
      let R := fun j => ((W j).card : ℚ) - ∑ i ∈ A, p i *
        ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
         ∑ t ∈ A.filter (fun t => (i, t) ∈ E), ((W j ∩ (F i ∩ F t)).card : ℚ))
      (∑ j ∈ B, max 0 (H j - R j)) ≤
        ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E), ((X ∩ (F i ∩ F t)).card : ℚ)) := by
  classical
  dsimp only
  intro A X B F b k E hk hb
  set W := fun j => X.filter (fun x => b x = j)
  set p := fun i => (1 : ℚ) / ((k i : ℚ) * ((k i : ℚ) + 1))
  set H := fun j => (((W j).filter (fun x => ∀ i ∈ A, x ∉ F i)).card : ℚ)
  set R := fun j => ((W j).card : ℚ) - ∑ i ∈ A, p i *
    ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
     ∑ t ∈ A.filter (fun t => (i, t) ∈ E), ((W j ∩ (F i ∩ F t)).card : ℚ))
  set n := fun x => (A.filter (fun i => x ∈ F i)).card
  have hp_nonneg : ∀ i ∈ A, 0 ≤ p i := by
    intro i hi
    have hkQ : (0 : ℚ) < k i := Nat.cast_pos.mpr (hk i hi)
    exact div_nonneg zero_le_one (mul_pos hkQ (by linarith)).le
  have hpoint : ∀ j ∈ B,
      max 0 (H j - R j) ≤
        ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E), ((W j ∩ (F i ∩ F t)).card : ℚ) := by
    intro j _
    set Rfull : ℚ := ((W j).card : ℚ) - ∑ i ∈ A, p i *
      ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
       ∑ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ))
    have hdiff_R : Rfull - R j =
        ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E), ((W j ∩ (F i ∩ F t)).card : ℚ) := by
      simp only [Rfull, R]
      have hsplit : ∀ i ∈ A,
          (∑ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ)) =
          (∑ t ∈ A.filter (fun t => (i, t) ∈ E), ((W j ∩ (F i ∩ F t)).card : ℚ)) +
          (∑ t ∈ A.filter (fun t => (i, t) ∉ E), ((W j ∩ (F i ∩ F t)).card : ℚ)) := by
        intro i _
        exact (Finset.sum_filter_add_sum_filter_not A (fun t => (i, t) ∈ E) _).symm
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hsplit i hi]
      ring
    have hH_le_Rfull : H j ≤ Rfull := by
      have hWH : ((W j).card : ℚ) - H j =
          ∑ x ∈ (W j).filter (fun x => 0 < n x), (1 : ℚ) := by
        have hpart : (W j).card =
            ((W j).filter (fun x => ∀ i ∈ A, x ∉ F i)).card +
            ((W j).filter (fun x => 0 < n x)).card := by
          have heq : (W j).filter (fun x => 0 < n x) =
              (W j).filter (fun x => ¬ ∀ i ∈ A, x ∉ F i) := by
            ext x
            simp only [Finset.mem_filter, n, Finset.card_pos, Finset.Nonempty]
            constructor
            · rintro ⟨hx, i, hiA, hiF⟩
              exact ⟨hx, fun hall => hall i hiA hiF⟩
            · rintro ⟨hx, hnot⟩
              push Not at hnot
              obtain ⟨i, hiA, hiF⟩ := hnot
              exact ⟨hx, i, hiA, hiF⟩
          rw [heq]
          have hs := Finset.sum_filter_add_sum_filter_not (W j)
            (fun x => ∀ i ∈ A, x ∉ F i) (fun _ => (1 : ℕ))
          simpa using hs.symm
        have hpartQ : ((W j).card : ℚ) = H j + (((W j).filter (fun x => 0 < n x)).card : ℚ) := by
          simp only [H]
          exact_mod_cast hpart
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      have hrecip_sum :
          (∑ x ∈ (W j).filter (fun x => 0 < n x), (1 : ℚ)) =
          ∑ i ∈ A, ∑ x ∈ W j ∩ F i, (1 : ℚ) / (n x : ℚ) := by
        have h1 : ∀ x ∈ (W j).filter (fun x => 0 < n x),
            (1 : ℚ) = ∑ i ∈ A, if x ∈ F i then (1 : ℚ) / (n x : ℚ) else 0 := by
          intro x hx
          have hpos : 0 < n x := (Finset.mem_filter.mp hx).2
          have hne : (n x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          change (1 : ℚ) = (n x : ℚ) * (1 / (n x : ℚ))
          field_simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, n, Finset.card_pos, Finset.Nonempty]
        constructor
        · rintro ⟨⟨hxW, _⟩, hxF⟩; exact ⟨hxW, hxF⟩
        · rintro ⟨hxW, hxF⟩; exact ⟨⟨hxW, i, hi, hxF⟩, hxF⟩
      have hD_sum : ∀ i ∈ A,
          (∑ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ)) = ∑ x ∈ W j ∩ F i, (n x : ℚ) := by
        intro i _
        have h1 : ∀ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ) =
            ∑ x ∈ W j ∩ F i, if x ∈ F t then (1 : ℚ) else 0 := by
          intro t _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hterm_le : ∀ i ∈ A,
          p i * ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
            ∑ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ)) ≤
          ∑ x ∈ W j ∩ F i, (1 : ℚ) / (n x : ℚ) := by
        intro i hi
        rw [hD_sum i hi]
        have hrew : p i * ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
            ∑ x ∈ W j ∩ F i, (n x : ℚ)) =
            ∑ x ∈ W j ∩ F i, p i * (2 * (k i : ℚ) + 1 - (n x : ℚ)) := by
          have hcard : (2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) =
              ∑ _x ∈ W j ∩ F i, (2 * (k i : ℚ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hcard, ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hrew]
        refine Finset.sum_le_sum fun x hx => ?_
        have hnx : 0 < n x :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hx).2⟩⟩
        exact hpo18a_mc_recip_ineq hnx (hk i hi)
      have hsum_le :
          (∑ i ∈ A, p i * ((2 * (k i : ℚ) + 1) * ((W j ∩ F i).card : ℚ) -
            ∑ t ∈ A, ((W j ∩ (F i ∩ F t)).card : ℚ))) ≤
          ((W j).card : ℚ) - H j := by
        rw [hWH, hrecip_sum]
        exact Finset.sum_le_sum hterm_le
      simp only [Rfull]
      linarith
    have hnn : 0 ≤ ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E),
        ((W j ∩ (F i ∩ F t)).card : ℚ) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hp_nonneg i hi)
        (Finset.sum_nonneg fun t _ => Nat.cast_nonneg _)
    exact max_le hnn (by linarith)
  calc (∑ j ∈ B, max 0 (H j - R j))
    _ ≤ ∑ j ∈ B, ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E),
          ((W j ∩ (F i ∩ F t)).card : ℚ) := Finset.sum_le_sum hpoint
    _ = ∑ i ∈ A, ∑ j ∈ B, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E),
          ((W j ∩ (F i ∩ F t)).card : ℚ) := Finset.sum_comm
    _ = ∑ i ∈ A, p i * ∑ t ∈ A.filter (fun t => (i, t) ∉ E), ((X ∩ (F i ∩ F t)).card : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hfib : (X ∩ (F i ∩ F t)).card = ∑ j ∈ B, (W j ∩ (F i ∩ F t)).card := by
          rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to (g := b)
              (s := X ∩ (F i ∩ F t)) (t := B)
              (fun x hx => hb x (Finset.mem_inter.mp hx).1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.card_eq_sum_ones]
          congr 1
          ext x
          simp only [W, Finset.mem_filter, Finset.mem_inter]
          tauto
        exact_mod_cast hfib.symm
