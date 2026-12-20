import Mathlib
open Finset
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Hpw23sCrossInvert : (by
  classical
  exact
    ∀ (I : Finset ℕ) (B : ℕ → Finset ℕ),
      let u := fun J : Finset ℕ => J.biUnion B
      let D := I.powerset.image u
      ∀ (U V : Finset ℕ) (A : ℕ → Finset ℕ) (f : Finset ℕ → ℕ),
      (∀ i ∈ I, A i ⊆ U ∧ B i ⊆ V) →
      (∀ T ∈ D, (∑ S ∈ D.filter (fun S => S ⊆ T), f S) =
        (U.filter (fun x => ∀ i ∈ I, x ∈ A i → B i ⊆ T)).card) →
      ((U ×ˢ V).filter (fun p => ∀ i ∈ I, p.1 ∈ A i → p.2 ∉ B i)).card =
        ∑ T ∈ D, f T * (V.card - T.card)) := by
  classical
  intro I B u D U V A f bounds hyp
  let key := fun x => u (I.filter (fun i => x ∈ A i))
  have kd (x) : key x ∈ D := mem_image.mpr ⟨_,mem_powerset.mpr (filter_subset _ _),rfl⟩
  have mem (x y) : y ∈ key x ↔ ∃ i ∈ I, x ∈ A i ∧ y ∈ B i := by
    simp only [key,u,mem_biUnion,mem_filter,and_assoc]
  have sub (x) : key x ⊆ V := by
    intro y hy
    obtain ⟨i,hi,_,hb⟩ := (mem _ _).mp hy
    exact (bounds i hi).2 hb
  let g := fun T => (U.filter fun x => key x = T).card
  have eq (T) (ht : T ∈ D) : f T = g T := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      let L := D.filter (fun S => S ⊆ T)
      have lt : T ∈ L := mem_filter.mpr ⟨ht,Subset.rfl⟩
      have h : (∑ S ∈ L, f S) = ∑ S ∈ L, g S := by
        rw [hyp T ht]
        unfold g
        rw [sum_card_fiberwise_eq_card_filter]
        congr 1
        apply filter_congr
        intro x _
        simp only [L,mem_filter,kd,true_and]
        constructor
        · intro h y hy
          obtain ⟨i,hi,hx,hb⟩ := (mem _ _).mp hy
          exact h i hi hx hb
        · intro h i hi hx y hy
          exact h ((mem _ _).mpr ⟨i,hi,hx,hy⟩)
      have rest : (∑ S ∈ L.erase T, f S) = ∑ S ∈ L.erase T, g S := by
        refine sum_congr rfl fun S hS => ?_
        obtain ⟨ne,h⟩ := mem_erase.mp hS
        obtain ⟨d,s⟩ := mem_filter.mp h
        exact ih S (show S ⊂ T from ⟨s,fun h => ne (Subset.antisymm s h)⟩) d
      rw [← add_sum_erase _ f lt,← add_sum_erase _ g lt,rest] at h
      exact Nat.add_right_cancel h
  calc
    _ = ∑ x ∈ U, (V.card - (key x).card) := by
      rw [card_filter,sum_product]
      refine sum_congr rfl fun x _ => ?_
      rw [← card_filter,← card_sdiff_of_subset (sub x)]
      congr 1
      ext y
      simp only [mem_filter,mem_sdiff,mem]
      simp
    _ = ∑ T ∈ D, g T * (V.card - T.card) := by
      calc
        _ = ∑ x ∈ U, ∑ T ∈ D, if key x = T then (V.card - T.card) else 0 := by
          exact sum_congr rfl fun x _ => by rw [sum_ite_eq,if_pos (kd x)]
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun T _ => by rw [← sum_filter]; simp [g]
    _ = _ := sum_congr rfl fun T ht => by rw [eq T ht]
