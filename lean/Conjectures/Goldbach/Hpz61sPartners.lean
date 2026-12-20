import Mathlib

theorem Conjectures.Goldbach.Hpz61sPartners : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (A H : Finset (ZMod p)), (0 : ZMod p) ∉ A →
        let b := fun j : ZMod p => -(2 * j^2)
        let L := fun t : ZMod p => H.filter (fun h => b (t+h) ∈ A)
        let D := fun t : ZMod p => (L t).filter (fun h => -(2*t) - h ∈ H)
        let G := fun t : ZMod p => A.filter (fun x => ∀ h ∈ H, x ≠ b (t+h))
        ∀ t, (D t).card + 2*A.card = 2*((L t).card + (G t).card)) := by
  classical
  intro p hp_fact hp A H h0A b L D G t
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := by
      have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
      exact (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let f : ZMod p → ZMod p := fun h => b (t + h)
  have hf_eq : ∀ h₁ h₂ : ZMod p, f h₁ = f h₂ ↔ h₁ = h₂ ∨ h₂ = -(2 * t) - h₁ := by
    intro h₁ h₂
    have h1 : f h₁ = f h₂ ↔ (t + h₁) ^ 2 = (t + h₂) ^ 2 := by
      change -(2 * (t + h₁) ^ 2) = -(2 * (t + h₂) ^ 2) ↔ _
      constructor
      · intro h
        have h' : 2 * (t + h₁) ^ 2 = 2 * (t + h₂) ^ 2 := neg_inj.mp h
        exact mul_left_cancel₀ h2_ne h'
      · intro h
        rw [h]
    rw [h1, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
  have hne_refl : ∀ h ∈ L t, -(2 * t) - h ≠ h := by
    intro h hh heq
    have hsum : (2 : ZMod p) * (t + h) = 0 := by linear_combination -heq
    have hth : t + h = 0 := (mul_eq_zero.mp hsum).resolve_left h2_ne
    have hfb : b (t + h) = 0 := by
      change -(2 * (t + h) ^ 2) = 0
      rw [hth]
      ring
    have hmemA : b (t + h) ∈ A := (Finset.mem_filter.mp hh).2
    rw [hfb] at hmemA
    exact h0A hmemA
  let M : Finset (ZMod p) := (L t).image f
  have hM_eq : M = A.filter (fun x => ¬ ∀ h ∈ H, x ≠ b (t + h)) := by
    ext x
    simp only [M, L, f, Finset.mem_image, Finset.mem_filter, not_forall, not_ne_iff]
    constructor
    · rintro ⟨h, ⟨hhH, hhA⟩, rfl⟩
      exact ⟨hhA, h, hhH, rfl⟩
    · rintro ⟨hxA, h, hhH, rfl⟩
      exact ⟨h, ⟨hhH, hxA⟩, rfl⟩
  have hA_card : (G t).card + M.card = A.card := by
    rw [hM_eq]
    have hdisj : Disjoint (G t) (A.filter (fun x => ¬ ∀ h ∈ H, x ≠ b (t + h))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : G t ∪ A.filter (fun x => ¬ ∀ h ∈ H, x ≠ b (t + h)) = A := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_filter]
      by_cases hx : ∀ h ∈ H, x ≠ b (t + h) <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hL_sum : (L t).card = ∑ x ∈ M, ((L t).filter (fun h => f h = x)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun h hh => Finset.mem_image_of_mem f hh)
  have hD_sum : (D t).card = ∑ x ∈ M, ((D t).filter (fun h => f h = x)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro h hh
    exact Finset.mem_image_of_mem f (Finset.mem_filter.mp hh).1
  have hfiber : ∀ x ∈ M,
      2 + ((D t).filter (fun h => f h = x)).card =
        2 * ((L t).filter (fun h => f h = x)).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨h₀, hh₀L, rfl⟩
    have hh₀H : h₀ ∈ H := (Finset.mem_filter.mp hh₀L).1
    have hh₀A : f h₀ ∈ A := (Finset.mem_filter.mp hh₀L).2
    let h₁ : ZMod p := -(2 * t) - h₀
    have hne : h₀ ≠ h₁ := (hne_refl h₀ hh₀L).symm
    have hfh₁ : f h₁ = f h₀ := (hf_eq h₀ h₁).mpr (Or.inr rfl) |>.symm
    have hrefl₁ : -(2 * t) - h₁ = h₀ := by
      dsimp [h₁]
      ring
    by_cases hh₁H : h₁ ∈ H
    · have hh₁L : h₁ ∈ L t := Finset.mem_filter.mpr ⟨hh₁H, by simpa [f, hfh₁] using hh₀A⟩
      have hLf : (L t).filter (fun h => f h = f h₀) = {h₀, h₁} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hfh⟩
          rcases (hf_eq h₀ h).mp hfh.symm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hh₀L, rfl⟩
          · exact ⟨hh₁L, hfh₁⟩
      have hDf : (D t).filter (fun h => f h = f h₀) = {h₀, h₁} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hfh⟩
          rcases (hf_eq h₀ h).mp hfh.symm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_filter.mpr ⟨hh₀L, hh₁H⟩, rfl⟩
          · exact ⟨Finset.mem_filter.mpr ⟨hh₁L, by rw [hrefl₁]; exact hh₀H⟩, hfh₁⟩
      rw [hLf, hDf, Finset.card_pair hne]
    · have hLf : (L t).filter (fun h => f h = f h₀) = {h₀} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hhL, hfh⟩
          rcases (hf_eq h₀ h).mp hfh.symm with rfl | rfl
          · rfl
          · exact False.elim (hh₁H (Finset.mem_filter.mp hhL).1)
        · rintro rfl
          exact ⟨hh₀L, rfl⟩
      have hDf : (D t).filter (fun h => f h = f h₀) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hhD hfh
        rcases (hf_eq h₀ h).mp hfh.symm with rfl | rfl
        · exact hh₁H (Finset.mem_filter.mp hhD).2
        · exact hh₁H (Finset.mem_filter.mp (Finset.mem_filter.mp hhD).1).1
      rw [hLf, hDf]
      simp
  have hsum : 2 * M.card + (D t).card = 2 * (L t).card := by
    calc
      2 * M.card + (D t).card
          = (∑ _x ∈ M, (2 : ℕ)) + ∑ x ∈ M, ((D t).filter (fun h => f h = x)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, hD_sum]
      _ = ∑ x ∈ M, (2 + ((D t).filter (fun h => f h = x)).card) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ x ∈ M, 2 * ((L t).filter (fun h => f h = x)).card :=
            Finset.sum_congr rfl hfiber
      _ = 2 * ∑ x ∈ M, ((L t).filter (fun h => f h = x)).card := by
            rw [← Finset.mul_sum]
      _ = 2 * (L t).card := by rw [← hL_sum]
  omega
