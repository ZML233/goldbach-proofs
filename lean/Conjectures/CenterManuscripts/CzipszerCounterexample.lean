import Mathlib
import Conjectures.CenterManuscripts.CzipszerLargeCertificate

theorem Conjectures.CenterManuscripts.CzipszerCounterexample : (by
  classical
  exact ∃ A : Finset ℤ, A.card=66 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 66 → 24 ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card) := by
  obtain ⟨A, hA, hshift⟩ := Conjectures.CenterManuscripts.CzipszerLargeCertificate
  let S : Finset (Fin 3) := Finset.univ
  let f (j : Fin 3) (a : ℤ) := 3 * a + (j.val : ℤ)
  let blocks (D : Fin 3 → Finset ℤ) := S.biUnion (fun j => (D j).image (f j))
  have size (D : Fin 3 → Finset ℤ) : (blocks D).card = ∑ j ∈ S, (D j).card := by
    have hd : (S : Set (Fin 3)).PairwiseDisjoint (fun j => (D j).image (f j)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hi hj
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
      apply hij
      apply Fin.ext
      unfold f at ha hb
      omega
    unfold blocks
    rw [Finset.card_biUnion hd]
    refine Finset.sum_congr rfl (fun j _ => Finset.card_image_of_injective _ ?_)
    intro a b h
    unfold f at h
    omega
  let B := blocks (fun _ => A)
  refine ⟨B, ?_, ?_⟩
  · unfold B
    rw [size]
    simp [S, hA]
  intro k _ hk
  let q (j : Fin 3) := (k+j.val) / 3
  let D (j : Fin 3) := A.filter (fun a => a + (q j : ℤ) ∈ A)
  have low (j : Fin 3) : 8 ≤ (D j).card := by
    by_cases h : q j = 0
    · simp [D, h, hA]
    · exact hshift (q j) (by omega) (by unfold q; omega)
  have sub : blocks D ⊆ B.filter (fun x => x + (k : ℤ) ∈ B) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
    let r : Fin 3 := ⟨(k+j.val) % 3, by omega⟩
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨a + (q j : ℤ), ha', ?_⟩⟩
    simp only [f, q, r]
    omega
  calc
    24 = ∑ _j ∈ S, (8:ℕ) := by simp [S]
    _ ≤ (blocks D).card := by rw [size]; exact Finset.sum_le_sum (fun j _ => low j)
    _ ≤ _ := Finset.card_le_card sub
