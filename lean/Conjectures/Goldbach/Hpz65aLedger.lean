import Mathlib

theorem Conjectures.Goldbach.Hpz65aLedger : (by
  classical
  exact
    ∀ (D : Finset ℕ) (F J : Finset (Finset ℕ)), D.card = 2 →
      (∀ A ∈ F, A.card = 4) → (∀ E ∈ J, E.card = 2 ∧ Disjoint E D) →
      let H := fun E : Finset ℕ => (F.filter fun A => (A ∩ (D ∪ E)).card = 2).card
      let G := fun j : ℕ => F.filter fun A => (A ∩ D).card = j
      let d := fun x : ℕ => (J.filter (fun E => x ∈ E)).card
      let u := fun A : Finset ℕ => ∑ x ∈ A, d x
      let e := fun A : Finset ℕ => (J.filter (fun E => E ⊆ A)).card
      (∑ E ∈ J, H E) + 2 * (∑ A ∈ G 1, e A) + (∑ A ∈ G 2, u A) =
        (∑ A ∈ G 0, e A) + (∑ A ∈ G 1, u A) + (G 2).card * J.card + (∑ A ∈ G 2, e A)) := by
  classical
  intro D F J hD hF hJ
  dsimp only
  set k : Finset ℕ → ℕ := fun A => (A ∩ D).card with hkdef
  set G : ℕ → Finset (Finset ℕ) := fun j => F.filter (fun A => k A = j) with hGdef
  set d : ℕ → ℕ := fun x => (J.filter (fun E => x ∈ E)).card with hddef
  set u : Finset ℕ → ℕ := fun A => ∑ x ∈ A, d x with hudef
  set e : Finset ℕ → ℕ := fun A => (J.filter (fun E => E ⊆ A)).card with hedef
  set S : Finset ℕ → ℕ := fun A => ∑ E ∈ J, (if (A ∩ (D ∪ E)).card = 2 then (1:ℕ) else 0) with hSdef
  have hu_eq : ∀ A : Finset ℕ, u A = ∑ E ∈ J, (A ∩ E).card := by
    intro A
    simp only [hudef]
    have hdx : ∀ x ∈ A, d x = ∑ E ∈ J, (if x ∈ E then (1:ℕ) else 0) := by
      intro x _
      simp only [hddef]
      exact Finset.card_filter _ _
    calc ∑ x ∈ A, d x = ∑ x ∈ A, ∑ E ∈ J, (if x ∈ E then (1:ℕ) else 0) := Finset.sum_congr rfl hdx
      _ = ∑ E ∈ J, ∑ x ∈ A, (if x ∈ E then (1:ℕ) else 0) := Finset.sum_comm
      _ = ∑ E ∈ J, (A ∩ E).card := by
            apply Finset.sum_congr rfl
            intro E _
            rw [← Finset.filter_mem_eq_inter]
            exact (Finset.card_filter (fun x => x ∈ E) A).symm
  have he_eq : ∀ A : Finset ℕ, e A = ∑ E ∈ J, (if E ⊆ A then (1:ℕ) else 0) := by
    intro A
    simp only [hedef]
    exact Finset.card_filter _ _
  have hk_leF : ∀ A ∈ F, k A ≤ 2 := by
    intro A _
    simp only [hkdef]
    calc (A ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      _ = 2 := hD
  have key : ∀ A ∈ F,
      (k A = 0 → S A = e A) ∧
      (k A = 1 → S A + 2 * e A = u A) ∧
      (k A = 2 → S A + u A = J.card + e A) := by
    intro A hA
    have hcardU : ∀ E ∈ J, (A ∩ (D ∪ E)).card = k A + (A ∩ E).card := by
      intro E hE
      have hEd : Disjoint E D := (hJ E hE).2
      have hdisj : Disjoint (A ∩ D) (A ∩ E) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact Finset.disjoint_left.mp hEd (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hunion : A ∩ (D ∪ E) = (A ∩ D) ∪ (A ∩ E) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hm_le : ∀ E ∈ J, (A ∩ E).card ≤ 2 := by
      intro E hE
      calc (A ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 := (hJ E hE).1
    have hSA : S A = ∑ E ∈ J, (if k A + (A ∩ E).card = 2 then (1:ℕ) else 0) := by
      simp only [hSdef]
      apply Finset.sum_congr rfl
      intro E hE
      rw [hcardU E hE]
    have hsub_iff : ∀ E ∈ J, (E ⊆ A ↔ (A ∩ E).card = 2) := by
      intro E hE
      have hEcard : E.card = 2 := (hJ E hE).1
      constructor
      · intro hsub
        have hAE : A ∩ E = E := by
          ext x
          simp only [Finset.mem_inter]
          exact ⟨fun hx => hx.2, fun hx => ⟨hsub hx, hx⟩⟩
        rw [hAE, hEcard]
      · intro hm
        have hle : (A ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        rw [hEcard] at hle
        have heq : A ∩ E = E := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]
        exact Finset.inter_subset_left
    refine ⟨?_, ?_, ?_⟩
    · intro hk0
      have hS0 : S A = ∑ E ∈ J, (if (A ∩ E).card = 2 then (1:ℕ) else 0) := by
        rw [hSA]
        apply Finset.sum_congr rfl
        intro E _
        rw [hk0, zero_add]
      rw [hS0, he_eq A]
      apply Finset.sum_congr rfl
      intro E hE
      have hiff := hsub_iff E hE
      by_cases h : E ⊆ A
      · rw [if_pos h, if_pos (hiff.mp h)]
      · have hne : (A ∩ E).card ≠ 2 := fun hc => h (hiff.mpr hc)
        rw [if_neg h, if_neg hne]
    · intro hk1
      have hS1 : S A = ∑ E ∈ J, (if (A ∩ E).card = 1 then (1:ℕ) else 0) := by
        rw [hSA]
        apply Finset.sum_congr rfl
        intro E hE
        have hm := hm_le E hE
        rw [hk1]
        by_cases h : (A ∩ E).card = 1
        · simp [h]
        · have h2 : ¬ (1 + (A ∩ E).card = 2) := by omega
          simp [h, h2]
      have hterm : ∀ E ∈ J, (if (A ∩ E).card = 1 then (1:ℕ) else 0) + 2 * (if E ⊆ A then (1:ℕ) else 0) = (A ∩ E).card := by
        intro E hE
        have hm := hm_le E hE
        have hiff := hsub_iff E hE
        have hEcard : E.card = 2 := (hJ E hE).1
        by_cases h : E ⊆ A
        · have hAE : A ∩ E = E := by
            ext x
            simp only [Finset.mem_inter]
            exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
          rw [hAE, if_pos h, hEcard]
          simp
        · have hm2 : (A ∩ E).card ≠ 2 := fun hc => h (hiff.mpr hc)
          have h01 : (A ∩ E).card = 0 ∨ (A ∩ E).card = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h, h0]
          · simp [h, h1]
      calc S A + 2 * e A
          = (∑ E ∈ J, (if (A ∩ E).card = 1 then (1:ℕ) else 0)) + 2 * (∑ E ∈ J, (if E ⊆ A then (1:ℕ) else 0)) := by rw [hS1, he_eq A]
        _ = (∑ E ∈ J, (if (A ∩ E).card = 1 then (1:ℕ) else 0)) + ∑ E ∈ J, 2 * (if E ⊆ A then (1:ℕ) else 0) := by rw [Finset.mul_sum]
        _ = ∑ E ∈ J, ((if (A ∩ E).card = 1 then (1:ℕ) else 0) + 2 * (if E ⊆ A then (1:ℕ) else 0)) := by rw [Finset.sum_add_distrib]
        _ = ∑ E ∈ J, (A ∩ E).card := Finset.sum_congr rfl hterm
        _ = u A := (hu_eq A).symm
    · intro hk2
      have hS2 : S A = ∑ E ∈ J, (if (A ∩ E).card = 0 then (1:ℕ) else 0) := by
        rw [hSA]
        apply Finset.sum_congr rfl
        intro E hE
        have hm := hm_le E hE
        rw [hk2]
        by_cases h : (A ∩ E).card = 0
        · simp [h]
        · have h2 : ¬ (2 + (A ∩ E).card = 2) := by omega
          simp [h, h2]
      have hterm : ∀ E ∈ J, (if (A ∩ E).card = 0 then (1:ℕ) else 0) + (A ∩ E).card = 1 + (if E ⊆ A then (1:ℕ) else 0) := by
        intro E hE
        have hm := hm_le E hE
        have hiff := hsub_iff E hE
        have h012 : (A ∩ E).card = 0 ∨ (A ∩ E).card = 1 ∨ (A ∩ E).card = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · have hns : ¬ E ⊆ A := fun h => by have := hiff.mp h; omega
          simp [h0, hns]
        · have hns : ¬ E ⊆ A := fun h => by have := hiff.mp h; omega
          simp [h1, hns]
        · have hs : E ⊆ A := hiff.mpr h2
          have hAE : A ∩ E = E := by
            ext x
            simp only [Finset.mem_inter]
            exact ⟨fun hx => hx.2, fun hx => ⟨hs hx, hx⟩⟩
          rw [hAE, if_pos hs, (hJ E hE).1]
          simp
      calc S A + u A
          = (∑ E ∈ J, (if (A ∩ E).card = 0 then (1:ℕ) else 0)) + ∑ E ∈ J, (A ∩ E).card := by rw [hS2, hu_eq A]
        _ = ∑ E ∈ J, ((if (A ∩ E).card = 0 then (1:ℕ) else 0) + (A ∩ E).card) := by rw [Finset.sum_add_distrib]
        _ = ∑ E ∈ J, (1 + (if E ⊆ A then (1:ℕ) else 0)) := Finset.sum_congr rfl hterm
        _ = (∑ E ∈ J, (1:ℕ)) + ∑ E ∈ J, (if E ⊆ A then (1:ℕ) else 0) := Finset.sum_add_distrib
        _ = J.card + e A := by
              rw [← he_eq A]
              congr 1
              exact (Finset.card_eq_sum_ones J).symm
  have hHsum : ∑ E ∈ J, (F.filter (fun A => (A ∩ (D ∪ E)).card = 2)).card
      = ∑ A ∈ F, S A := by
    calc ∑ E ∈ J, (F.filter (fun A => (A ∩ (D ∪ E)).card = 2)).card
        = ∑ E ∈ J, ∑ A ∈ F, (if (A ∩ (D ∪ E)).card = 2 then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro E _
            exact Finset.card_filter (fun A => (A ∩ (D ∪ E)).card = 2) F
      _ = ∑ A ∈ F, ∑ E ∈ J, (if (A ∩ (D ∪ E)).card = 2 then (1:ℕ) else 0) := Finset.sum_comm
      _ = ∑ A ∈ F, S A := by
            apply Finset.sum_congr rfl
            intro A _
            simp only [hSdef]
  have hG0 : ∑ A ∈ G 0, S A = ∑ A ∈ G 0, e A := by
    apply Finset.sum_congr rfl
    intro A hA
    have hA' := hA
    simp only [hGdef] at hA'
    obtain ⟨hAF, hk0⟩ := Finset.mem_filter.mp hA'
    exact (key A hAF).1 hk0
  have hG1 : (∑ A ∈ G 1, S A) + 2 * (∑ A ∈ G 1, e A) = ∑ A ∈ G 1, u A := by
    calc (∑ A ∈ G 1, S A) + 2 * (∑ A ∈ G 1, e A)
        = (∑ A ∈ G 1, S A) + ∑ A ∈ G 1, 2 * e A := by rw [Finset.mul_sum]
      _ = ∑ A ∈ G 1, (S A + 2 * e A) := by rw [Finset.sum_add_distrib]
      _ = ∑ A ∈ G 1, u A := by
            apply Finset.sum_congr rfl
            intro A hA
            have hA' := hA
            simp only [hGdef] at hA'
            obtain ⟨hAF, hk1⟩ := Finset.mem_filter.mp hA'
            exact (key A hAF).2.1 hk1
  have hG2 : (∑ A ∈ G 2, S A) + (∑ A ∈ G 2, u A) = (G 2).card * J.card + ∑ A ∈ G 2, e A := by
    calc (∑ A ∈ G 2, S A) + (∑ A ∈ G 2, u A)
        = ∑ A ∈ G 2, (S A + u A) := by rw [Finset.sum_add_distrib]
      _ = ∑ A ∈ G 2, (J.card + e A) := by
            apply Finset.sum_congr rfl
            intro A hA
            have hA' := hA
            simp only [hGdef] at hA'
            obtain ⟨hAF, hk2⟩ := Finset.mem_filter.mp hA'
            exact (key A hAF).2.2 hk2
      _ = (∑ A ∈ G 2, J.card) + ∑ A ∈ G 2, e A := Finset.sum_add_distrib
      _ = (G 2).card * J.card + ∑ A ∈ G 2, e A := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  have hkval : ∀ A ∈ F, k A = 0 ∨ k A = 1 ∨ k A = 2 := by
    intro A hA
    have h := hk_leF A hA
    omega
  have hgj : ∀ j : ℕ, ∑ A ∈ G j, S A = ∑ A ∈ F, (if k A = j then S A else 0) := by
    intro j
    simp only [hGdef]
    exact Finset.sum_filter (fun A => k A = j) S
  have hpartition : ∑ A ∈ F, S A = ∑ A ∈ G 0, S A + ∑ A ∈ G 1, S A + ∑ A ∈ G 2, S A := by
    have hsp : ∑ A ∈ F, S A = ∑ A ∈ F, ((if k A = 0 then S A else 0) + (if k A = 1 then S A else 0) + (if k A = 2 then S A else 0)) := by
      apply Finset.sum_congr rfl
      intro A hA
      rcases hkval A hA with h | h | h <;> simp [h]
    rw [hsp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hgj 0, ← hgj 1, ← hgj 2]
  have hmain : (∑ E ∈ J, (F.filter (fun A => (A ∩ (D ∪ E)).card = 2)).card)
      + 2 * (∑ A ∈ G 1, e A) + (∑ A ∈ G 2, u A)
      = (∑ A ∈ G 0, e A) + (∑ A ∈ G 1, u A) + (G 2).card * J.card + (∑ A ∈ G 2, e A) := by
    rw [hHsum, hpartition]
    have hre : ((∑ A ∈ G 0, S A) + ∑ A ∈ G 1, S A + ∑ A ∈ G 2, S A) + 2 * (∑ A ∈ G 1, e A) + (∑ A ∈ G 2, u A)
        = (∑ A ∈ G 0, S A) + ((∑ A ∈ G 1, S A) + 2 * (∑ A ∈ G 1, e A)) + ((∑ A ∈ G 2, S A) + (∑ A ∈ G 2, u A)) := by ac_rfl
    rw [hre, hG0, hG1, hG2]
    ac_rfl
  simpa only [hGdef, hkdef, hudef, hddef, hedef] using hmain
