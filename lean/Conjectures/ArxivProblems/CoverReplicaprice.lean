import Mathlib

open Finset


theorem Conjectures.ArxivProblems.CoverReplicaprice : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (m : ℕ) (q : ℝ) (H : Finset (Finset (Fin n))) (G : Finset (Finset (Fin m × Fin n))),
0 < m → 0 < q → ∅ ∉ G →
(∀ i : Fin m, ∀ E ∈ H, ∃ T ∈ G, T ⊆ E.image (fun j => (i,j))) →
∃ D ∈ S.powerset, ∅ ∉ D ∧ (∀ E ∈ H, hit D E) ∧
  (m:ℝ)*(∑ T ∈ D, q^T.card) ≤ ∑ T ∈ G, q^T.card) := by
  classical
  intro n U S hit m q H G hm hq he hc
  letI := Classical.propDecidable
  let P (i : Fin m) := G.filter (fun T => ∀ x ∈ T, x.1 = i)
  let cost (i) := ∑ T ∈ P i, q^T.card
  have hp : ((univ : Finset (Fin m)):Set _).PairwiseDisjoint P := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro T hi hj
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
      (show T ≠ ∅ from fun e => he (e ▸ (mem_filter.mp hi).1))
    exact h (((mem_filter.mp hi).2 x hx).symm.trans ((mem_filter.mp hj).2 x hx))
  have hb : ∑ i, cost i ≤ ∑ T ∈ G, q^T.card := by
    unfold cost
    rw [← sum_biUnion hp]
    exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun _ _ => filter_subset _ _)
      (fun _ _ _ => by positivity)
  obtain ⟨i,_,hi⟩ := exists_min_image univ cost ⟨⟨0,hm⟩,mem_univ _⟩
  refine ⟨(P i).image (fun T => T.image Prod.snd),mem_powerset.mpr
    (fun T _ => mem_powerset.mpr (subset_univ _)),?_,?_,?_⟩
  · intro h
    obtain ⟨T,ht,e⟩ := mem_image.mp h
    exact he (image_eq_empty.mp e ▸ (mem_filter.mp ht).1)
  · intro E hE
    obtain ⟨T,ht,hs⟩ := hc i E hE
    have hT : T ∈ P i := mem_filter.mpr ⟨ht,by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp (hs hx)
      rfl⟩
    refine ⟨_,mem_image_of_mem _ hT,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs hx)
    exact hz
  have hall : ∑ T ∈ (P i).image (fun T => T.image Prod.snd), q^T.card ≤ cost i := by
    apply le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity))
    apply sum_le_sum
    intro T ht
    have hin : Set.InjOn Prod.snd (T:Set _) := fun x hx y hy eq =>
      Prod.ext (((mem_filter.mp ht).2 x hx).trans ((mem_filter.mp ht).2 y hy).symm) eq
    rw [card_image_of_injOn hin]
  refine le_trans ?_ hb
  simpa [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=(univ : Finset (Fin m))) fun j hj => hall.trans (hi j hj))
