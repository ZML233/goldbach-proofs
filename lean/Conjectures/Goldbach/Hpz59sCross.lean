import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz59sCross : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (f g : ℕ → ℕ), A.Nonempty → B.Nonempty →
      (∀ h, (A.filter (fun x => f x = h)).card ≤ 2) →
      (∀ h, (B.filter (fun y => g y = h)).card ≤ 2) →
      (∀ x ∈ A, ∀ y ∈ B, x ≠ y → f x = g y) →
      A.card + B.card ≤ 4) := by
  classical
  intro A B f g hA hB hf hg hcond
  have hkeyA : ∀ y ∈ B, (A.erase y).card ≤ 2 := by
    intro y hy
    have hsub : A.erase y ⊆ A.filter (fun x => f x = g y) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      exact Finset.mem_filter.mpr ⟨hx.2, hcond x hx.2 y hy hx.1⟩
    exact le_trans (Finset.card_le_card hsub) (hf (g y))
  have hkeyB : ∀ x ∈ A, (B.erase x).card ≤ 2 := by
    intro x hx
    have hsub : B.erase x ⊆ B.filter (fun y => g y = f x) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      exact Finset.mem_filter.mpr ⟨hy.2, (hcond x hx y hy.2 (fun hxy => hy.1 hxy.symm)).symm⟩
    exact le_trans (Finset.card_le_card hsub) (hg (f x))
  have hAle : A.card ≤ 3 := by
    obtain ⟨y, hy⟩ := hB
    have h := hkeyA y hy
    by_cases hyA : y ∈ A
    · have h1 := Finset.card_erase_add_one hyA
      omega
    · have heq : A.erase y = A := by
        ext x; simp only [Finset.mem_erase]
        constructor
        · intro hx; exact hx.2
        · intro hx; exact ⟨fun h => hyA (h ▸ hx), hx⟩
      rw [heq] at h
      omega
  have hBle : B.card ≤ 3 := by
    obtain ⟨x, hx⟩ := hA
    have h := hkeyB x hx
    by_cases hxA : x ∈ B
    · have h1 := Finset.card_erase_add_one hxA
      omega
    · have heq : B.erase x = B := by
        ext y; simp only [Finset.mem_erase]
        constructor
        · intro hy; exact hy.2
        · intro hy; exact ⟨fun h => hxA (h ▸ hy), hy⟩
      rw [heq] at h
      omega
  have hBeq3 : A.card = 3 → B ⊆ A := by
    intro h3 y hy
    by_contra hyA
    have h := hkeyA y hy
    have heq : A.erase y = A := by
      ext x; simp only [Finset.mem_erase]
      constructor
      · intro hx; exact hx.2
      · intro hx; exact ⟨fun h => hyA (h ▸ hx), hx⟩
    rw [heq] at h
    omega
  have hAeq3 : B.card = 3 → A ⊆ B := by
    intro h3 x hx
    by_contra hxA
    have h := hkeyB x hx
    have heq : B.erase x = B := by
      ext y; simp only [Finset.mem_erase]
      constructor
      · intro hy; exact hy.2
      · intro hy; exact ⟨fun h => hxA (h ▸ hy), hy⟩
    rw [heq] at h
    omega
  have contra : ∀ (A' B' : Finset ℕ) (f' g' : ℕ → ℕ),
      A'.Nonempty → B'.Nonempty →
      (∀ h, (A'.filter (fun x => f' x = h)).card ≤ 2) →
      (∀ h, (B'.filter (fun y => g' y = h)).card ≤ 2) →
      (∀ x ∈ A', ∀ y ∈ B', x ≠ y → f' x = g' y) →
      A'.card = 3 → 2 ≤ B'.card → False := by
    intro A' B' f' g' hA' hB' hf' hg' hc' h3 hk2
    have hkeyA' : ∀ y ∈ B', (A'.erase y).card ≤ 2 := by
      intro y hy
      have hsub : A'.erase y ⊆ A'.filter (fun x => f' x = g' y) := by
        intro x hx
        rw [Finset.mem_erase] at hx
        exact Finset.mem_filter.mpr ⟨hx.2, hc' x hx.2 y hy hx.1⟩
      exact le_trans (Finset.card_le_card hsub) (hf' (g' y))
    have hB'sub : B' ⊆ A' := by
      intro y hy
      by_contra hyA'
      have h := hkeyA' y hy
      have heq : A'.erase y = A' := by
        ext x; simp only [Finset.mem_erase]
        constructor
        · intro hx; exact hx.2
        · intro hx; exact ⟨fun h => hyA' (h ▸ hx), hx⟩
      rw [heq] at h
      omega
    obtain ⟨b1, hb1B, b2, hb2B, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B'.card)
    have hb1A := hB'sub hb1B
    have hb2A := hB'sub hb2B
    have hinter : 1 ≤ (A' \ {b1, b2}).card := by
      have hsub2 : ({b1, b2} : Finset ℕ) ⊆ A' := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hb1A
        · exact hb2A
      have hcard2 : ({b1, b2} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hc := Finset.card_sdiff_of_subset hsub2
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A' \ {b1, b2}).card)
    have haA : a ∈ A' := (Finset.mem_sdiff.mp ha).1
    have haneb : a ∉ ({b1, b2} : Finset ℕ) := (Finset.mem_sdiff.mp ha).2
    have haneb1 : a ≠ b1 := by
      intro h; exact haneb (by simp [h])
    have haneb2 : a ≠ b2 := by
      intro h; exact haneb (by simp [h])
    have hfa1 : f' a = g' b1 := hc' a haA b1 hb1B haneb1
    have hfa2 : f' a = g' b2 := hc' a haA b2 hb2B haneb2
    have hfb1 : f' b1 = g' b2 := hc' b1 hb1A b2 hb2B hne
    have hfb2 : f' b2 = g' b1 := hc' b2 hb2A b1 hb1B (Ne.symm hne)
    have hg12 : g' b1 = g' b2 := hfa1.symm.trans hfa2
    have hfib : 3 ≤ (A'.filter (fun x => f' x = g' b2)).card := by
      have hsub3 : ({a, b1, b2} : Finset ℕ) ⊆ A'.filter (fun x => f' x = g' b2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haA, hfa2⟩
        · exact Finset.mem_filter.mpr ⟨hb1A, hfb1⟩
        · exact Finset.mem_filter.mpr ⟨hb2A, hfb2.trans hg12⟩
      have hcard3 : ({a, b1, b2} : Finset ℕ).card = 3 := by
        simp [haneb1, haneb2, hne]
      have := Finset.card_le_card hsub3
      omega
    have := hf' (g' b2)
    omega
  by_cases h3 : A.card = 3
  · have hBlt : B.card < 2 := by
      by_contra hcon
      exact contra A B f g hA hB hf hg hcond h3 (by omega)
    omega
  · have hA2 : A.card ≤ 2 := by omega
    by_cases hk3 : B.card = 3
    · have hAlt : A.card < 2 := by
        by_contra hcon
        exact contra B A g f hB hA hg hf
          (fun x hx y hy hxy => (hcond y hy x hx (fun h => hxy h.symm)).symm) hk3 (by omega)
      omega
    · have hB2 : B.card ≤ 2 := by omega
      omega
