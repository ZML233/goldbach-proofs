import Mathlib

theorem Conjectures.Goldbach.Hpz29vPatchCap : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      ∀ (k c : ℕ), ∀ X ⊆ P, ∀ Y ⊆ Q, X.card + Y.card ≤ k →
      (M ∩ sums (A ∪ X) (B ∪ Y)).card ≤ k^2 / 4 + k*c +
        (∑ p ∈ P, ((M ∩ sums {p} B).card - c)) +
        (∑ q ∈ Q, ((M ∩ sums A {q}).card - c))) := by
  classical
  intro A B P Q M
  let sums : Finset ℕ → Finset ℕ → Finset ℕ := fun U V => (U ×ˢ V).image (fun z => z.1 + z.2)
  change Disjoint M (sums A B) →
    ∀ (k c : ℕ), ∀ X ⊆ P, ∀ Y ⊆ Q, X.card + Y.card ≤ k →
    (M ∩ sums (A ∪ X) (B ∪ Y)).card ≤ k^2 / 4 + k*c +
      (∑ p ∈ P, ((M ∩ sums {p} B).card - c)) +
      (∑ q ∈ Q, ((M ∩ sums A {q}).card - c))
  intro hdisj k c X hXP Y hYQ hxy
  let New : Finset ℕ := sums X Y
  let Left : Finset ℕ := X.biUnion (fun p => M ∩ sums {p} B)
  let Right : Finset ℕ := Y.biUnion (fun q => M ∩ sums A {q})
  let SP : ℕ := ∑ p ∈ P, ((M ∩ sums {p} B).card - c)
  let SQ : ℕ := ∑ q ∈ Q, ((M ∩ sums A {q}).card - c)
  change (M ∩ sums (A ∪ X) (B ∪ Y)).card ≤ k^2 / 4 + k*c + SP + SQ
  have hsub : M ∩ sums (A ∪ X) (B ∪ Y) ⊆ Left ∪ Right ∪ New := by
    intro m hm
    rw [Finset.mem_inter] at hm
    obtain ⟨hmM, hmSum⟩ := hm
    dsimp only [sums] at hmSum
    rw [Finset.mem_image] at hmSum
    obtain ⟨z, hzprod, hzsum⟩ := hmSum
    rw [Finset.mem_product] at hzprod
    obtain ⟨hz1, hz2⟩ := hzprod
    rw [Finset.mem_union] at hz1 hz2
    rcases hz1 with ha | hx
    · rcases hz2 with hb | hy
      · have hmOld : m ∈ sums A B := by
          dsimp only [sums]
          rw [Finset.mem_image]
          exact ⟨z, Finset.mem_product.mpr ⟨ha, hb⟩, hzsum⟩
        exact absurd hmOld ((Finset.disjoint_left.mp hdisj) hmM)
      · have hmR : m ∈ Right := by
          dsimp only [Right]
          rw [Finset.mem_biUnion]
          refine ⟨z.2, hy, ?_⟩
          rw [Finset.mem_inter]
          refine ⟨hmM, ?_⟩
          dsimp only [sums]
          rw [Finset.mem_image]
          exact ⟨z, Finset.mem_product.mpr ⟨ha, by simp⟩, hzsum⟩
        exact Finset.mem_union_left New (Finset.mem_union_right Left hmR)
    · rcases hz2 with hb | hy
      · have hmL : m ∈ Left := by
          dsimp only [Left]
          rw [Finset.mem_biUnion]
          refine ⟨z.1, hx, ?_⟩
          rw [Finset.mem_inter]
          refine ⟨hmM, ?_⟩
          dsimp only [sums]
          rw [Finset.mem_image]
          exact ⟨z, Finset.mem_product.mpr ⟨by simp, hb⟩, hzsum⟩
        exact Finset.mem_union_left New (Finset.mem_union_left Right hmL)
      · have hmN : m ∈ New := by
          dsimp only [New, sums]
          rw [Finset.mem_image]
          exact ⟨z, Finset.mem_product.mpr ⟨hx, hy⟩, hzsum⟩
        exact Finset.mem_union_right (Left ∪ Right) hmN
  have hLeft_le : Left.card ≤ X.card * c + ∑ p ∈ X, ((M ∩ sums {p} B).card - c) := by
    have h1 : Left.card ≤ ∑ p ∈ X, (M ∩ sums {p} B).card := by
      dsimp only [Left]
      exact Finset.card_biUnion_le
    have hpoint : ∀ p ∈ X, (M ∩ sums {p} B).card ≤ c + ((M ∩ sums {p} B).card - c) := by
      intro p hp
      omega
    calc
      Left.card ≤ ∑ p ∈ X, (M ∩ sums {p} B).card := h1
      _ ≤ ∑ p ∈ X, (c + ((M ∩ sums {p} B).card - c)) := Finset.sum_le_sum hpoint
      _ = X.card * c + ∑ p ∈ X, ((M ∩ sums {p} B).card - c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const]
            simp [mul_comm]
  have hLeft_leP : ∑ p ∈ X, ((M ∩ sums {p} B).card - c) ≤ SP := by
    dsimp only [SP]
    exact Finset.sum_le_sum_of_subset_of_nonneg hXP (fun p hpP hpX => Nat.zero_le _)
  have hLeftFinal : Left.card ≤ X.card * c + SP :=
    le_trans hLeft_le (Nat.add_le_add (le_refl _) hLeft_leP)
  have hRight_le : Right.card ≤ Y.card * c + ∑ q ∈ Y, ((M ∩ sums A {q}).card - c) := by
    have h1 : Right.card ≤ ∑ q ∈ Y, (M ∩ sums A {q}).card := by
      dsimp only [Right]
      exact Finset.card_biUnion_le
    have hpoint : ∀ q ∈ Y, (M ∩ sums A {q}).card ≤ c + ((M ∩ sums A {q}).card - c) := by
      intro q hq
      omega
    calc
      Right.card ≤ ∑ q ∈ Y, (M ∩ sums A {q}).card := h1
      _ ≤ ∑ q ∈ Y, (c + ((M ∩ sums A {q}).card - c)) := Finset.sum_le_sum hpoint
      _ = Y.card * c + ∑ q ∈ Y, ((M ∩ sums A {q}).card - c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const]
            simp [mul_comm]
  have hRight_leQ : ∑ q ∈ Y, ((M ∩ sums A {q}).card - c) ≤ SQ := by
    dsimp only [SQ]
    exact Finset.sum_le_sum_of_subset_of_nonneg hYQ (fun q hqQ hqY => Nat.zero_le _)
  have hRightFinal : Right.card ≤ Y.card * c + SQ :=
    le_trans hRight_le (Nat.add_le_add (le_refl _) hRight_leQ)
  have hNew_le : New.card ≤ X.card * Y.card := by
    dsimp only [New, sums]
    exact le_trans Finset.card_image_le (le_of_eq (Finset.card_product X Y))
  have hcard_unions : (Left ∪ Right ∪ New).card ≤ Left.card + Right.card + New.card := by
    calc
      (Left ∪ Right ∪ New).card ≤ (Left ∪ Right).card + New.card :=
        Finset.card_union_le _ _
      _ ≤ (Left.card + Right.card) + New.card :=
        Nat.add_le_add (Finset.card_union_le Left Right) (le_refl _)
  have hprod : X.card * Y.card ≤ k^2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0:ℕ) < 4)]
    have h4Z : (4:ℤ) * ((X.card * Y.card : ℕ) : ℤ) ≤ ((k^2 : ℕ) : ℤ) := by
      have hxyZ : (X.card : ℤ) + (Y.card : ℤ) ≤ (k : ℤ) := by exact_mod_cast hxy
      have hk : (0:ℤ) ≤ (k : ℤ) := by positivity
      have hxyn : (0:ℤ) ≤ (X.card : ℤ) + (Y.card : ℤ) := by positivity
      have hsq : ((X.card : ℤ) + (Y.card : ℤ))^2 ≤ (k : ℤ)^2 := by nlinarith
      have hdiff : (4:ℤ) * ((X.card : ℤ) * (Y.card : ℤ)) ≤
          ((X.card : ℤ) + (Y.card : ℤ))^2 := by
        nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
      have h3 := le_trans hdiff hsq
      push_cast
      nlinarith
    rw [mul_comm]
    exact_mod_cast h4Z
  have hkc : (X.card + Y.card) * c ≤ k * c :=
    Nat.mul_le_mul_right c hxy
  have htotal_le : (M ∩ sums (A ∪ X) (B ∪ Y)).card ≤
      X.card * Y.card + (X.card + Y.card) * c + SP + SQ := by
    calc
      (M ∩ sums (A ∪ X) (B ∪ Y)).card ≤ (Left ∪ Right ∪ New).card :=
        Finset.card_le_card hsub
      _ ≤ Left.card + Right.card + New.card := hcard_unions
      _ ≤ (X.card * c + SP) + (Y.card * c + SQ) + X.card * Y.card :=
        Nat.add_le_add (Nat.add_le_add hLeftFinal hRightFinal) hNew_le
      _ = X.card * Y.card + (X.card + Y.card) * c + SP + SQ := by ring
  have hfin : X.card * Y.card + (X.card + Y.card) * c + SP + SQ ≤
      k^2 / 4 + k * c + SP + SQ := by
    linarith
  exact le_trans htotal_le hfin

