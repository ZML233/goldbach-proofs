import Mathlib

theorem Conjectures.Goldbach.Hpx24aModClean : (by
  classical
  exact
    ∀ (E Q S F : Finset ℕ) (i r : ℕ) (x y : ℕ → ℤ),
      i ∈ E → S ⊆ E.erase i → F ⊆ Q →
      (∀ j ∈ E.erase i, (Q.filter (fun q => i % q = j % q)).card ≤ r) →
      (∀ q ∈ Q \ F, y q = ∑ j ∈ E.filter (fun j => i % q = j % q), x j) →
      ∃ G ⊆ Q, (Q \ G).card ≤ F.card + r*S.card ∧
        (∑ q ∈ G, |y q - x i|) ≤ (r : ℤ) * ∑ j ∈ (E.erase i) \ S, |x j|) := by
  classical
  intro E Q S F i r x y hiE hSE hFQ hcap hy
  let B : Finset ℕ := F ∪ S.biUnion (fun j => Q.filter (fun q => i % q = j % q))
  let G : Finset ℕ := Q \ B
  refine ⟨G, Finset.sdiff_subset, ?_, ?_⟩
  · have hsub : Q \ G ⊆ B := by
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
      have hqG : q ∉ G := (Finset.mem_sdiff.mp hq).2
      by_contra hqB
      exact hqG (Finset.mem_sdiff.mpr ⟨hqQ, hqB⟩)
    have h1 : (Q \ G).card ≤ B.card := Finset.card_le_card hsub
    have h2 : B.card ≤ F.card + (S.biUnion (fun j => Q.filter (fun q => i % q = j % q))).card :=
      Finset.card_union_le _ _
    have h3 : (S.biUnion (fun j => Q.filter (fun q => i % q = j % q))).card ≤
        ∑ j ∈ S, (Q.filter (fun q => i % q = j % q)).card := Finset.card_biUnion_le
    have h4 : ∑ j ∈ S, (Q.filter (fun q => i % q = j % q)).card ≤ ∑ _j ∈ S, r :=
      Finset.sum_le_sum (fun j hj => hcap j (hSE hj))
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h4
    omega
  · have hterm : ∀ q ∈ G, |y q - x i| ≤
        ∑ j ∈ (E.erase i) \ S, if i % q = j % q then |x j| else 0 := by
      intro q hqG
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hqG).1
      have hqB : q ∉ B := (Finset.mem_sdiff.mp hqG).2
      have hqF : q ∉ F := fun h => hqB (Finset.mem_union_left _ h)
      have hyq : y q = ∑ j ∈ E.filter (fun j => i % q = j % q), x j :=
        hy q (Finset.mem_sdiff.mpr ⟨hqQ, hqF⟩)
      have hi_mem : i ∈ E.filter (fun j => i % q = j % q) := Finset.mem_filter.mpr ⟨hiE, rfl⟩
      have hsplit := Finset.add_sum_erase (E.filter (fun j => i % q = j % q)) x hi_mem
      have hyq_sub : y q - x i = ∑ j ∈ (E.filter (fun j => i % q = j % q)).erase i, x j := by
        linarith
      have hset_eq : (E.filter (fun j => i % q = j % q)).erase i =
          ((E.erase i) \ S).filter (fun j => i % q = j % q) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hne, hjE, hmod⟩
          refine ⟨⟨⟨hne, hjE⟩, ?_⟩, hmod⟩
          intro hjS
          apply hqB
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_filter.mpr ⟨hqQ, hmod⟩⟩
        · rintro ⟨⟨⟨hne, hjE⟩, _⟩, hmod⟩
          exact ⟨hne, hjE, hmod⟩
      rw [hyq_sub, hset_eq]
      calc |∑ j ∈ ((E.erase i) \ S).filter (fun j => i % q = j % q), x j|
          ≤ ∑ j ∈ ((E.erase i) \ S).filter (fun j => i % q = j % q), |x j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ (E.erase i) \ S, if i % q = j % q then |x j| else 0 :=
            Finset.sum_filter _ _
    calc ∑ q ∈ G, |y q - x i|
        ≤ ∑ q ∈ G, ∑ j ∈ (E.erase i) \ S, if i % q = j % q then |x j| else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ j ∈ (E.erase i) \ S, ∑ q ∈ G, if i % q = j % q then |x j| else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ (E.erase i) \ S, ((G.filter (fun q => i % q = j % q)).card : ℤ) * |x j| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ (E.erase i) \ S, (r : ℤ) * |x j| := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjE : j ∈ E.erase i := (Finset.mem_sdiff.mp hj).1
          have hcard_le : (G.filter (fun q => i % q = j % q)).card ≤ r := by
            have hsub : G.filter (fun q => i % q = j % q) ⊆ Q.filter (fun q => i % q = j % q) := by
              intro q hq
              have h1 := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
            exact le_trans (Finset.card_le_card hsub) (hcap j hjE)
          have hcard_z : ((G.filter (fun q => i % q = j % q)).card : ℤ) ≤ (r : ℤ) := by
            exact_mod_cast hcard_le
          exact mul_le_mul_of_nonneg_right hcard_z (abs_nonneg (x j))
      _ = (r : ℤ) * ∑ j ∈ (E.erase i) \ S, |x j| := by
          rw [Finset.mul_sum]
