import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

open scoped BigOperators

private lemma prod_dvd_of_pairwise_coprime (T : Finset ℕ) (d : ℕ)
    (hT : ∀ m ∈ T, ∀ n ∈ T, m ≠ n → Nat.Coprime m n)
    (h : ∀ m ∈ T, m ∣ d) : (∏ m ∈ T, m) ∣ d := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime a (∏ m ∈ s, m) := by
        rw [Nat.coprime_prod_right_iff]
        intro m hm
        exact hT a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm)
          (fun h => ha (h ▸ hm))
      have ihd : (∏ m ∈ s, m) ∣ d := ih
        (fun m hm n hn hne => hT m (Finset.mem_insert_of_mem hm) n (Finset.mem_insert_of_mem hn) hne)
        (fun m hm => h m (Finset.mem_insert_of_mem hm))
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s)) ihd

theorem Conjectures.Goldbach.Hpo18vHiddenProducts : (by
  classical
  exact
    ∀ (W k : ℕ) (T : Finset ℕ), 2 ≤ W → (∀ m ∈ T, 2 ≤ m) →
     (∀ m ∈ T, ∀ n ∈ T, m ≠ n → Nat.Coprime m n) →
     ((∃ D ⊆ Finset.Ico 1 W, D.card ≤ k ∧ ∀ m ∈ T, ∃ d ∈ D, m ∣ d) ↔
      (∃ f : ℕ → ℕ, (∀ m ∈ T, f m < k) ∧
       ∀ i < k, (∏ m ∈ T.filter (fun m => f m = i), m) < W))) := by
  classical
  intro W k T hW hT2 hcop
  constructor
  · rintro ⟨D, hDsub, hDcard, hcover⟩
    let dm : ℕ → ℕ := fun m => if hm : m ∈ T then Classical.choose (hcover m hm) else 0
    have hdmD : ∀ m ∈ T, dm m ∈ D := by
      intro m hm
      dsimp only [dm]
      rw [dif_pos hm]
      exact (Classical.choose_spec (hcover m hm)).1
    have hdm_dvd : ∀ m ∈ T, m ∣ dm m := by
      intro m hm
      dsimp only [dm]
      rw [dif_pos hm]
      exact (Classical.choose_spec (hcover m hm)).2
    let f : ℕ → ℕ := fun m => if hm : m ∈ T then (D.equivFin ⟨dm m, hdmD m hm⟩).val else 0
    refine ⟨f, ?_, ?_⟩
    · intro m hm
      have hfeq : f m = (D.equivFin ⟨dm m, hdmD m hm⟩).val := by simp [f, hm]
      rw [hfeq]
      exact lt_of_lt_of_le (D.equivFin ⟨dm m, hdmD m hm⟩).isLt hDcard
    · intro i hi
      by_cases hiD : i < D.card
      · let d0 : D := D.equivFin.symm ⟨i, hiD⟩
        have hd0D : d0.val ∈ D := d0.property
        have hd0mem : d0.val ∈ Finset.Ico 1 W := hDsub hd0D
        have hd0W : d0.val < W := (Finset.mem_Ico.1 hd0mem).2
        have hd0pos : 0 < d0.val := by
          have h := (Finset.mem_Ico.1 hd0mem).1
          omega
        have hmaps : ∀ m ∈ T.filter (fun m => f m = i), m ∣ d0.val := by
          intro m hmG
          rw [Finset.mem_filter] at hmG
          obtain ⟨hmT, hfmi⟩ := hmG
          have hfeq : f m = (D.equivFin ⟨dm m, hdmD m hmT⟩).val := by simp [f, hmT]
          have hval : (D.equivFin ⟨dm m, hdmD m hmT⟩).val = i := by
            rw [← hfeq]
            exact hfmi
          have hfin : D.equivFin ⟨dm m, hdmD m hmT⟩ = ⟨i, hiD⟩ := Fin.ext hval
          have hsubeq : (⟨dm m, hdmD m hmT⟩ : D) = d0 := by
            have h := congrArg (fun z : Fin D.card => D.equivFin.symm z) hfin
            simpa [d0] using h
          have hval_dm : dm m = d0.val := by
            exact congrArg Subtype.val hsubeq
          have hdvd := hdm_dvd m hmT
          rwa [hval_dm] at hdvd
        have hprodpos : 0 < ∏ m ∈ T.filter (fun m => f m = i), m := by
          apply Finset.prod_pos
          intro m hm
          have hmT := (Finset.mem_filter.1 hm).1
          have := hT2 m hmT
          omega
        have hpdiv : (∏ m ∈ T.filter (fun m => f m = i), m) ∣ d0.val :=
          prod_dvd_of_pairwise_coprime (T.filter (fun m => f m = i)) d0.val
            (fun m hm n hn hne =>
              hcop m (Finset.mem_filter.1 hm).1 n (Finset.mem_filter.1 hn).1 hne)
            hmaps
        exact lt_of_le_of_lt (Nat.le_of_dvd hd0pos hpdiv) hd0W
      · have hGempty : T.filter (fun m => f m = i) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.2
          intro m hm
          rw [Finset.mem_filter] at hm
          obtain ⟨hmT, hfmi⟩ := hm
          have hfeq : f m = (D.equivFin ⟨dm m, hdmD m hmT⟩).val := by simp [f, hmT]
          rw [hfeq] at hfmi
          have hlt : (D.equivFin ⟨dm m, hdmD m hmT⟩).val < D.card :=
            (D.equivFin ⟨dm m, hdmD m hmT⟩).isLt
          omega
        rw [hGempty]
        simp
        omega
  · rintro ⟨f, hf, hprod⟩
    let D : Finset ℕ := (Finset.range k).image
      (fun i => ∏ m ∈ T.filter (fun m => f m = i), m)
    refine ⟨D, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      have hik : i < k := Finset.mem_range.1 hi
      have hlt : (∏ m ∈ T.filter (fun m => f m = i), m) < W := hprod i hik
      have hpos : 1 ≤ ∏ m ∈ T.filter (fun m => f m = i), m := by
        have hppos : 0 < ∏ m ∈ T.filter (fun m => f m = i), m := by
          apply Finset.prod_pos
          intro m hm
          have hmT := (Finset.mem_filter.1 hm).1
          have := hT2 m hmT
          omega
        omega
      rw [Finset.mem_Ico]
      exact ⟨hpos, hlt⟩
    · calc
        D.card ≤ (Finset.range k).card := Finset.card_image_le
        _ = k := Finset.card_range k
    · intro m hm
      refine ⟨∏ m' ∈ T.filter (fun m' => f m' = f m), m', ?_, ?_⟩
      · apply Finset.mem_image.2
        exact ⟨f m, Finset.mem_range.2 (hf m hm), rfl⟩
      · apply Finset.dvd_prod_of_mem
        rw [Finset.mem_filter]
        exact ⟨hm, rfl⟩
