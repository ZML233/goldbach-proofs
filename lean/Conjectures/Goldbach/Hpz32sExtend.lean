import Mathlib

theorem Conjectures.Goldbach.Hpz32sExtend : (by
  classical
  exact
    ∀ (M Q : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ),
      (∑ C ∈ Q.powersetCard k, ((Q \ C).filter (fun q =>
        ∀ t ∈ M, Disjoint C (A t) → q ∈ A t)).card) =
      (k+1) * ((Q.powersetCard (k+1)).filter (fun S : Finset ℕ =>
        ∀ t ∈ M, (S ∩ A t).Nonempty)).card) := by
  classical
  intro M Q A k
  let H (C : Finset ℕ) := (Q \ C).filter (fun q =>
    ∀ t ∈ M, Disjoint C (A t) → q ∈ A t)
  let U := (Q.powersetCard (k+1)).filter (fun S : Finset ℕ =>
    ∀ t ∈ M, (S ∩ A t).Nonempty)
  have hcard : (U.sigma (fun S => S)).card = (k+1) * U.card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _x ∈ U, (k+1) := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      _ = _ := by simp [Nat.mul_comm]
  change (∑ C ∈ Q.powersetCard k, (H C).card) = (k+1) * U.card
  rw [← hcard, ← Finset.card_sigma]
  refine Finset.card_bij' (fun z _ => ⟨insert z.2 z.1, z.2⟩)
    (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨C,q⟩ h
    obtain ⟨hC,hq⟩ := Finset.mem_sigma.mp h
    obtain ⟨hs,hk⟩ := Finset.mem_powersetCard.mp hC
    obtain ⟨hqc,hh⟩ := Finset.mem_filter.mp hq
    obtain ⟨hQ,hn⟩ := Finset.mem_sdiff.mp hqc
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hQ hs,
        (Finset.card_insert_of_notMem hn).trans (congrArg Nat.succ hk)⟩, ?_⟩,
        Finset.mem_insert_self _ _⟩
    intro t ht
    rcases Finset.disjoint_or_nonempty_inter C (A t) with hd | ⟨a,ha⟩
    · exact ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hh t ht hd⟩⟩
    · obtain ⟨hac,hat⟩ := Finset.mem_inter.mp ha
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hac,hat⟩⟩
  · rintro ⟨S,q⟩ h
    obtain ⟨hS,hq⟩ := Finset.mem_sigma.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hS
    obtain ⟨hs,hk⟩ := Finset.mem_powersetCard.mp h1
    change q ∈ S at hq
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨
      (Finset.erase_subset q S).trans hs, ?_⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hs hq, Finset.notMem_erase _ _⟩, ?_⟩⟩
    · change (S.erase q).card = k
      rw [Finset.card_erase_of_mem hq, hk, Nat.add_sub_cancel]
    · intro t ht hd
      obtain ⟨a,ha⟩ := h2 t ht
      obtain ⟨has,hat⟩ := Finset.mem_inter.mp ha
      by_cases hq' : a = q
      · exact hq' ▸ hat
      · exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hq',has⟩) hat)
  · rintro ⟨C,q⟩ h
    have hq : q ∉ C := (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1).2
    change (⟨(insert q C).erase q,q⟩ : Σ _ : Finset ℕ, ℕ) = ⟨C,q⟩
    rw [Finset.erase_insert hq]
  · rintro ⟨S,q⟩ h
    have hq : q ∈ S := (Finset.mem_sigma.mp h).2
    change (⟨insert q (S.erase q),q⟩ : Σ _ : Finset ℕ, ℕ) = ⟨S,q⟩
    rw [Finset.insert_erase hq]
