import Mathlib

theorem Conjectures.Goldbach.Hpz68vAvoid : (by
  classical
  exact
    ∀ (n p a s : ℕ) (q : Fin n → ℕ) (J : Finset ℕ),
      0 < p → J ⊆ Finset.range s →
      (∀ i, 0 < q i ∧ s ≤ q i ∧ Nat.Coprime p (q i)) →
      let Ω := (Finset.univ : Finset (∀ i, Fin (q i)))
      (Ω.filter (fun u => ∀ j ∈ J, ∀ i, (a+p*j) % (q i) ≠ (u i).val)).card =
        ∏ i, (q i - J.card)) := by
  classical
  intro n p a s q J hp hJ hq
  dsimp only
  let A : ∀ i, Finset (Fin (q i)) := fun i =>
    (Finset.univ : Finset (Fin (q i))).filter (fun r => ∀ j ∈ J, (a + p*j) % (q i) ≠ r.val)
  let Ω : Finset (∀ i, Fin (q i)) := Finset.univ
  change (Ω.filter (fun u => ∀ j ∈ J, ∀ i, (a+p*j) % (q i) ≠ (u i).val)).card = ∏ i, (q i - J.card)
  have heq : Ω.filter (fun u => ∀ j ∈ J, ∀ i, (a+p*j) % (q i) ≠ (u i).val) = Fintype.piFinset A := by
    ext u
    simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h i j hj
      exact h j hj i
    · intro h j hj i
      exact h i j hj
  rw [heq, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i hi
  set qi := q i with hqi
  have hqi0 : 0 < qi := (hq i).1
  have hsi : s ≤ qi := (hq i).2.1
  have hcop : Nat.Coprime p qi := (hq i).2.2
  let f : ℕ → Fin qi := fun j => ⟨(a + p*j) % qi, Nat.mod_lt _ hqi0⟩
  have hfinj : Set.InjOn f ↑J := by
    intro j1 hj1 j2 hj2 hfeq
    have hj1s : j1 < s := Finset.mem_range.mp (hJ hj1)
    have hj2s : j2 < s := Finset.mem_range.mp (hJ hj2)
    have hmodval : (a + p*j1) % qi = (a + p*j2) % qi := by
      have h := congrArg Fin.val hfeq
      simpa [f] using h
    have hmod : a + p*j1 ≡ a + p*j2 [MOD qi] := hmodval
    have hmod2 : p*j1 ≡ p*j2 [MOD qi] := Nat.ModEq.add_left_cancel' a hmod
    have hcancel : j1 ≡ j2 [MOD qi] := by
      have hmain : ∀ x y : ℕ, x ≤ y → p*x ≡ p*y [MOD qi] → x ≡ y [MOD qi] := by
        intro x y hxy hxy_mod
        have hle' : p*x ≤ p*y := Nat.mul_le_mul_left p hxy
        have hdvd0 : qi ∣ p*y - p*x := (Nat.modEq_iff_dvd' hle').mp hxy_mod
        have he : p*y - p*x = p*(y - x) := by
          rw [Nat.mul_sub_left_distrib]
        rw [he] at hdvd0
        have hcop' : Nat.Coprime qi p := hcop.symm
        have hdvdj : qi ∣ (y - x) := Nat.Coprime.dvd_of_dvd_mul_left hcop' hdvd0
        have h0 : (y - x) ≡ 0 [MOD qi] := (Nat.modEq_zero_iff_dvd).mpr hdvdj
        have h1 : x + (y - x) ≡ x + 0 [MOD qi] := h0.add_left x
        have h2 : x + (y - x) = y := Nat.add_sub_of_le hxy
        rw [h2, Nat.add_zero] at h1
        exact h1.symm
      rcases le_total j1 j2 with hle | hle
      · exact hmain j1 j2 hle hmod2
      · exact (hmain j2 j1 hle hmod2.symm).symm
    have hjmod : j1 % qi = j2 % qi := hcancel
    have hj1q : j1 % qi = j1 := Nat.mod_eq_of_lt (lt_of_lt_of_le hj1s hsi)
    have hj2q : j2 % qi = j2 := Nat.mod_eq_of_lt (lt_of_lt_of_le hj2s hsi)
    rw [hj1q, hj2q] at hjmod
    exact hjmod
  have hAi : A i = Finset.univ \ J.image f := by
    ext r
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · intro h hmem
      obtain ⟨j, hj, hfj⟩ := hmem
      exact h j hj (by rw [← hfj])
    · intro hnot j hj hval
      apply hnot
      exact ⟨j, hj, Fin.ext (by simpa [f] using hval)⟩
  rw [hAi, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have himg : (J.image f).card = J.card := Finset.card_image_of_injOn hfinj
  rw [himg]
  simp
