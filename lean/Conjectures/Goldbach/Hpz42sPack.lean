import Mathlib

theorem Conjectures.Goldbach.Hpz42sPack : (by
  classical
  exact
    ∀ (I : Finset ℕ) (h : ℕ → ℕ) (k : ℕ),
      ∃ S : Finset ℕ, S ⊆ I ∧
        (∀ i ∈ S, ∀ j ∈ S, i < j → i+k < j ∧ h i ≠ h j) ∧
        (I.card - 2*k*S.card)^2 ≤
          S.card * ∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card^2) := by
  classical
  intro I h k
  let good : Finset (Finset ℕ) :=
    I.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → i + k < j ∧ h i ≠ h j)
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image good Finset.card hne
  have hSmem' := Finset.mem_filter.mp hSmem
  have hSI : S ⊆ I := Finset.mem_powerset.mp hSmem'.1
  have hScond : ∀ i ∈ S, ∀ j ∈ S, i < j → i + k < j ∧ h i ≠ h j := hSmem'.2
  refine ⟨S, hSI, hScond, ?_⟩
  let A : Finset ℕ := I.filter (fun x => h x ∈ S.image h)
  let B : Finset ℕ := S.biUnion (fun s => (Finset.Icc (s - k) (s + k)).erase s)
  have hcov : I ⊆ A ∪ B := by
    intro x hx
    by_cases hA : x ∈ A
    · exact Finset.mem_union_left B hA
    · apply Finset.mem_union_right A
      have hxnotimg : h x ∉ S.image h := by
        intro hm
        exact hA (Finset.mem_filter.mpr ⟨hx, hm⟩)
      have hxnotS : x ∉ S := fun hxS => hxnotimg (Finset.mem_image_of_mem h hxS)
      by_contra hxnotB
      have hfar : ∀ s ∈ S, ¬ (s ≤ x + k ∧ x ≤ s + k) := by
        intro s hs hband
        apply hxnotB
        refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
        refine Finset.mem_erase.mpr ⟨fun hxs => hxnotS (hxs ▸ hs), ?_⟩
        exact Finset.mem_Icc.mpr ⟨by omega, hband.2⟩
      have hins_good : insert x S ∈ good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hSI), ?_⟩
        intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hiS <;>
          rcases Finset.mem_insert.mp hj with rfl | hjS
        · omega
        · have hf := hfar j hjS
          have hneq : h i ≠ h j := fun heq => hxnotimg (heq ▸ Finset.mem_image_of_mem h hjS)
          exact ⟨by omega, hneq⟩
        · have hf := hfar i hiS
          have hneq : h i ≠ h j := fun heq => hxnotimg (heq.symm ▸ Finset.mem_image_of_mem h hiS)
          exact ⟨by omega, hneq⟩
        · exact hScond i hiS j hjS hij
      have hle := hSmax (insert x S) hins_good
      rw [Finset.card_insert_of_notMem hxnotS] at hle
      omega
  have hBcard : B.card ≤ 2 * k * S.card := by
    calc B.card
        ≤ ∑ s ∈ S, ((Finset.Icc (s - k) (s + k)).erase s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, (2 * k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hs_mem : s ∈ Finset.Icc (s - k) (s + k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.card_erase_of_mem hs_mem, Nat.card_Icc]
          omega
      _ = 2 * k * S.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hI_le : I.card - 2 * k * S.card ≤ A.card := by
    have h1 : I.card ≤ (A ∪ B).card := Finset.card_le_card hcov
    have h2 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    omega
  have hAcard : A.card = ∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card := by
    have hfib : A.card = ∑ u ∈ S.image h, (A.filter (fun i => h i = u)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := h) (s := A) (t := S.image h)]
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu => ?_
    congr 1
    ext i
    simp only [A, Finset.mem_filter]
    constructor
    · intro hi; exact ⟨hi.1.1, hi.2⟩
    · intro hi; exact ⟨⟨hi.1, hi.2 ▸ hu⟩, hi.2⟩
  have hcs : (∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card) ^ 2 ≤
      (S.image h).card * ∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card ^ 2 := by
    have hz : (∑ u ∈ S.image h, ((I.filter (fun i => h i = u)).card : ℤ)) ^ 2 ≤
        ((S.image h).card : ℤ) * ∑ u ∈ S.image h, ((I.filter (fun i => h i = u)).card : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    exact_mod_cast hz
  have hsub_img : S.image h ⊆ I.image h := Finset.image_subset_image hSI
  have hsum_le : ∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card ^ 2 ≤
      ∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card ^ 2 :=
    Finset.sum_le_sum_of_subset hsub_img
  calc (I.card - 2 * k * S.card) ^ 2
      ≤ A.card ^ 2 := Nat.pow_le_pow_left hI_le 2
    _ = (∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card) ^ 2 := by rw [hAcard]
    _ ≤ (S.image h).card * ∑ u ∈ S.image h, (I.filter (fun i => h i = u)).card ^ 2 := hcs
    _ ≤ S.card * ∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card ^ 2 :=
        Nat.mul_le_mul Finset.card_image_le hsum_le
