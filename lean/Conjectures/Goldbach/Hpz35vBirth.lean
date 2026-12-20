import Mathlib.Data.Nat.Choose.Sum

open Finset

theorem Conjectures.Goldbach.Hpz35vBirth : (by
  classical
  exact
    ∀ (I U Z : Finset ℕ) (A : ℕ → Finset ℕ), Disjoint U Z →
      let bad := fun X : Finset ℕ => ∀ i ∈ I, ¬ X ⊆ A i
      let low := fun (D W : Finset ℕ) => bad (D ∪ W) ∧
        ∀ E : Finset ℕ, E ⊆ D → bad (E ∪ W) → D = E
      let H := U.powerset.filter (fun D => low D Z)
      ((U.powerset.filter (fun D => low (D ∪ Z) ∅)).card : ℤ) =
        ∑ S ∈ Z.powerset, (-1 : ℤ)^S.card *
          ((H.filter (fun D : Finset ℕ => ∀ z ∈ S, bad (D ∪ Z.erase z))).card : ℤ)) := by
  classical
  intro I U Z A hdis
  let bad := fun X : Finset ℕ => ∀ i ∈ I, ¬ X ⊆ A i
  let low := fun (D W : Finset ℕ) => bad (D ∪ W) ∧
    ∀ E : Finset ℕ, E ⊆ D → bad (E ∪ W) → D = E
  let H := U.powerset.filter (fun D => low D Z)
  let B (D : Finset ℕ) := Z.filter (fun z => bad (D ∪ Z.erase z))
  have monoBad {X Y : Finset ℕ} (h : X ⊆ Y) (hx : bad X) : bad Y :=
    fun i hi e => hx i hi (h.trans e)
  have he : U.powerset.filter (fun D => low (D ∪ Z) ∅) =
      H.filter (fun D => B D = ∅) := by
    ext D
    simp only [H,mem_filter,mem_powerset,B,filter_eq_empty_iff]
    constructor
    · rintro ⟨hd,h⟩
      change low (D ∪ Z) ∅ at h
      simp only [low,union_empty] at h
      refine ⟨⟨hd,h.1,?_⟩,?_⟩
      · intro E hE hb
        have eq := h.2 (E ∪ Z) (union_subset_union hE (Subset.refl _)) hb
        refine Subset.antisymm ?_ hE
        intro x hx
        have hmem : x ∈ E ∪ Z := eq ▸ mem_union_left _ hx
        exact (mem_union.mp hmem).resolve_right (disjoint_left.mp hdis (hd hx))
      · intro z hz hb
        have eq := h.2 (D ∪ Z.erase z)
          (union_subset_union (Subset.refl _) (erase_subset _ _)) hb
        have hm : z ∈ D ∪ Z.erase z := eq ▸ mem_union_right _ hz
        exact (mem_union.mp hm).elim (fun h => disjoint_left.mp hdis (hd h) hz)
          (notMem_erase _ _)
    · rintro ⟨⟨hd,hb,hmin⟩,hn⟩
      refine ⟨hd,?_⟩
      simp only [low, union_empty]
      refine ⟨hb,?_⟩
      intro E hs hE
      have hz : Z ⊆ E := by
        intro z hZ
        by_contra hneg
        apply hn hZ
        refine monoBad ?_ hE
        intro x hx
        rcases mem_union.mp (hs hx) with hxD|hxZ
        · exact mem_union_left _ hxD
        · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hneg (h ▸ hx),hxZ⟩)
      have hd' := hmin (D ∩ E) inter_subset_left (monoBad (by
        intro x hx
        rcases mem_union.mp (hs hx) with h|h
        · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
        · exact mem_union_right _ h) hE)
      exact Subset.antisymm (union_subset (hd'.subset.trans inter_subset_right) hz) hs
  have hc : ∀ S ∈ Z.powerset, H.filter (fun D => S ⊆ B D) =
      H.filter (fun D => ∀ z ∈ S, bad (D ∪ Z.erase z)) := by
    intro S hS
    ext D
    simp only [mem_filter]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · exact fun h z hz => (mem_filter.mp (h hz)).2
    · exact fun h z hz => mem_filter.mpr ⟨mem_powerset.mp hS hz,h z hz⟩
  change ((U.powerset.filter (fun D => low (D ∪ Z) ∅)).card : ℤ) =
    ∑ S ∈ Z.powerset, (-1 : ℤ)^S.card *
      ((H.filter (fun D => ∀ z ∈ S, bad (D ∪ Z.erase z))).card : ℤ)
  rw [he, natCast_card_filter]
  calc
    _ = ∑ D ∈ H, ∑ S ∈ Z.powerset, if S ⊆ B D then (-1 : ℤ)^S.card else 0 := by
      refine sum_congr rfl fun D _ => ?_
      have eq : Z.powerset.filter (fun S => S ⊆ B D) = (B D).powerset := by
        ext S
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun h => ⟨h.trans (filter_subset _ Z),h⟩⟩
      rw [← sum_filter,eq,sum_powerset_neg_one_pow_card]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [← sum_filter,hc S hS,sum_const,nsmul_eq_mul,mul_comm]
