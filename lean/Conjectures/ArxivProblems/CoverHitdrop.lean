import Mathlib

open Finset


theorem Conjectures.ArxivProblems.CoverHitdrop : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (H : Finset (Finset (Fin n))) (q : ℝ) (Z : Finset (Finset (Fin n)) → ℝ),
0 < q → (∀ F, 0 ≤ Z F) →
∃ G ∈ S.powerset, ∅ ∉ G ∧ 8*(∑ T ∈ G, q^T.card) ≤ Z H ∧
 let F := H.filter (fun E => ¬hit G E)
 ∀ T ∈ S, T ≠ ∅ → Z F - Z (F.filter (fun E => ¬T ⊆ E)) ≤ (8*q)^T.card) := by
  classical
  intro n U S hit H q Z hq hz
  letI := Classical.propDecidable
  let candidates := S.powerset.filter (fun G => ∅ ∉ G)
  let rest := fun G => H.filter (fun E => ¬hit G E)
  let value := fun G => 8*(∑ T ∈ G, q ^ (T:Finset (Fin n)).card) + Z (rest G)
  have empty : ∅ ∈ candidates := by simp [candidates]
  obtain ⟨G,hg,hm⟩ := exists_min_image candidates value ⟨_,empty⟩
  obtain ⟨hu,hn⟩ := mem_filter.mp hg
  have hv := hm ∅ empty
  have he : rest ∅ = H := by ext; simp [rest,hit]
  simp only [value,he,sum_empty,mul_zero,zero_add] at hv
  refine ⟨G,hu,hn,by linarith [hz (rest G)],?_⟩
  intro F T ht ht'
  have ht1 : (1:ℕ) ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ht')
  have hpow : 8 * q^T.card ≤ (8*q)^T.card := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) ht1)
      (by positivity)
  apply le_trans _ hpow
  by_cases tin : T ∈ G
  · have he' : F.filter (fun E => ¬T ⊆ E) = F := filter_eq_self.mpr (by
      intro E hE h
      exact (mem_filter.mp hE).2 ⟨T,tin,h⟩)
    rw [he',sub_self]
    positivity
  have hg' : insert T G ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht (mem_powerset.mp hu)),?_⟩
    simpa using And.intro (Ne.symm ht') hn
  have hrest : rest (insert T G) = F.filter (fun E => ¬T ⊆ E) := by
    ext E
    simp [rest,F,hit]
    tauto
  have h := hm _ hg'
  unfold value at h
  rw [hrest,sum_insert tin] at h
  change 8 * _ + Z F ≤ _ at h
  linarith
