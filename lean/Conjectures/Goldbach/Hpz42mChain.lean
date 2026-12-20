import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose

theorem Conjectures.Goldbach.Hpz42mChain : (by
  classical
  exact
    ∀ (V : Finset ℕ) (F s : ℕ → Finset ℕ) (b : ℕ → ℕ), Monotone F →
      let h := fun (n : ℕ) (U : Finset ℕ) =>
        ((((F n).filter (fun e => s e ⊆ U)).card : ℤ) - ∑ i ∈ U, (b i : ℤ))
      ∃ L : ℕ → Finset ℕ, Monotone L ∧ ∀ n, L n ⊆ V ∧
        ∀ U : Finset ℕ, U ⊆ V →
          h n U ≤ h n (L n) ∧ (h n U = h n (L n) → L n ⊆ U)) := by
  classical
  intro V F s b hf h
  have ex (n : ℕ) : ∃ U : Finset ℕ, U ⊆ V ∧ ∀ W : Finset ℕ, W ⊆ V →
      h n W ≤ h n U ∧ (h n W = h n U → U.card ≤ W.card) := by
    obtain ⟨S,hs,hm⟩ := V.powerset.exists_max_image (h n) ⟨V,Finset.mem_powerset.mpr (by exact Finset.Subset.refl _)⟩
    obtain ⟨U,hu,hmin⟩ := (V.powerset.filter (fun W => h n W = h n S)).exists_min_image
      Finset.card ⟨S,Finset.mem_filter.mpr ⟨hs,rfl⟩⟩
    obtain ⟨hsu,he⟩ := Finset.mem_filter.mp hu
    refine ⟨U,Finset.mem_powerset.mp hsu,fun W hw => ?_⟩
    rw [he]
    exact ⟨hm W (Finset.mem_powerset.mpr hw), fun e =>
      hmin W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw,e⟩)⟩
  choose L hl using ex
  have aux (n m : ℕ) (hn : n ≤ m) (W : Finset ℕ) (hw : W ⊆ V) (he : h m W = h m (L m)) :
      L n ⊆ W := by
    let U := L n
    let R := fun (j : ℕ) K => (F j).filter (fun e => s e ⊆ K)
    have x : (R n U).card + (R m W).card ≤ (R n (U ∩ W)).card + (R m (U ∪ W)).card := by
      rw [← Finset.card_union_add_card_inter, ← Finset.card_union_add_card_inter (R n (U ∩ W)) _]
      apply Nat.add_le_add <;> apply Finset.card_le_card <;> intro i hi
      · apply Finset.mem_union_right
        simp only [R, Finset.mem_union, Finset.mem_filter] at hi ⊢
        rcases hi with a | a
        · exact ⟨hf hn a.1,a.2.trans Finset.subset_union_left⟩
        · exact ⟨a.1,a.2.trans Finset.subset_union_right⟩
      · simp only [R, Finset.mem_inter, Finset.mem_filter] at hi ⊢
        exact ⟨⟨hi.1.1,Finset.subset_inter hi.1.2 hi.2.2⟩,⟨hi.2.1,hi.2.2.trans Finset.subset_union_right⟩⟩
    have z : (∑ i ∈ U ∪ W, (b i : ℤ)) + (∑ i ∈ U ∩ W, (b i : ℤ)) = (∑ i ∈ U, (b i : ℤ)) + (∑ i ∈ W, (b i : ℤ)) := Finset.sum_union_inter
    have a := (hl n).2 (U ∩ W) (Finset.inter_subset_left.trans (hl n).1)
    have c := ((hl m).2 (U ∪ W) (Finset.union_subset (hl n).1 hw)).1
    have d : h n (U ∩ W) = h n (L n) := by
      unfold R at x
      unfold h at a c he ⊢
      unfold U at x z a c ⊢
      omega
    have q : U ∩ W = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (a.2 d)
    exact Finset.inter_eq_left.mp q
  exact ⟨L, fun n m hn => aux n m hn _ (hl m).1 rfl, fun n =>
    ⟨(hl n).1, fun U hu => ⟨((hl n).2 U hu).1, aux n n le_rfl U hu⟩⟩⟩
