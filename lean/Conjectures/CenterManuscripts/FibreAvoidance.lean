import Mathlib

theorem Conjectures.CenterManuscripts.FibreAvoidance : (by
  classical
  exact ∀ (S : Finset ℚ) (R : ℚ → Finset ℚ) (d : ℕ), (∀ s ∈ S, (R s).card ≤ d) → ∃ c : ℕ, c ≤ d * S.card ∧ ∀ s ∈ S, (c : ℚ) ∉ R s) := by
  intro S R d hcard
  let U : Finset ℚ := S.biUnion R
  let N : Finset ℕ := Finset.Icc 0 (d * S.card)
  let bad : Finset ℕ := N.filter (fun c => (c : ℚ) ∈ U)
  have hbad_sub : bad.image (fun c : ℕ => (c : ℚ)) ⊆ U := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact (Finset.mem_filter.mp hc).2
  have hUcard : U.card ≤ d * S.card := by
    calc U.card ≤ ∑ s ∈ S, (R s).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, d := Finset.sum_le_sum fun s hs => hcard s hs
      _ = d * S.card := by rw [Finset.sum_const, Nat.mul_comm]; rfl
  have hbad_card_le : bad.card ≤ d * S.card := by
    have h1 : (bad.image (fun c : ℕ => (c : ℚ))).card ≤ U.card := Finset.card_le_card hbad_sub
    have hinj : Function.Injective (fun c : ℕ => (c : ℚ)) := Nat.cast_injective
    have h2 : bad.card = (bad.image (fun c : ℕ => (c : ℚ))).card :=
      (Finset.card_image_of_injective bad hinj).symm
    omega
  have hNcard : N.card = d * S.card + 1 := by simp [N]
  have hlt : bad.card < N.card := by omega
  have hex : ∃ c ∈ N, c ∉ bad := by
    by_contra h
    push_neg at h
    have hsub : N ⊆ bad := fun c hc => h c hc
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hcN, hcnot⟩ := hex
  have hcU : (c : ℚ) ∉ U := by
    intro hcU
    exact hcnot (Finset.mem_filter.mpr ⟨hcN, hcU⟩)
  refine ⟨c, (Finset.mem_Icc.mp hcN).2, ?_⟩
  intro s hs hmem
  exact hcU (Finset.mem_biUnion.mpr ⟨s, hs, hmem⟩)
