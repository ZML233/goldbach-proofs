import Mathlib

theorem Conjectures.Goldbach.Hpu18sSeedBudget : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)),
      let ok := fun S : Finset ℕ => ∀ A ∈ F, ¬ A ⊆ S
      let L := fun j : ℕ => (X.powersetCard j).filter ok
      let D := fun S : Finset ℕ => (X \ S).filter (fun x => ok (insert x S))

      ∀ (r k : ℕ) (C : Finset (Finset ℕ)), r ≤ k →
        (∀ Y ∈ L k, Y.powersetCard r ⊆ C) →
        (L k).card * Nat.choose k r ≤
          ∑ S ∈ (L r) ∩ C, Nat.choose (D S).card (k-r)) := by
  classical
  intro X F ok L D r k C _ hC
  let S₀ := L r ∩ C
  have her (A B : Finset ℕ) (hs : A ⊆ B) (hb : ok B) : ok A :=
    fun U hU hu => hb U hU (hu.trans hs)
  have seed (Y : Finset ℕ) (hy : Y ∈ L k) :
      (S₀.filter (fun S => S ⊆ Y)) = Y.powersetCard r := by
    obtain ⟨hyP,hyOk⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyX,_⟩ := Finset.mem_powersetCard.mp hyP
    ext S
    constructor
    · intro hs
      obtain ⟨hsP,hsY⟩ := Finset.mem_filter.mp hs
      have hr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hsP).1).1).2
      exact Finset.mem_powersetCard.mpr ⟨hsY,hr⟩
    · intro hs
      obtain ⟨hsY,hsCard⟩ := Finset.mem_powersetCard.mp hs
      have hsL : S ∈ L r :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsY.trans hyX,hsCard⟩, her S Y hsY hyOk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hsL,hC Y hy hs⟩,hsY⟩
  have count (V : Finset (Finset ℕ)) (p : Finset ℕ → Prop) [DecidablePred p] :
      (∑ y ∈ V, if p y then (1 : ℕ) else 0) = (V.filter p).card := by
    rw [← Finset.sum_filter]
    simp
  have bound (S : Finset ℕ) (hs : S ∈ S₀) :
      ((L k).filter (fun Y => S ⊆ Y)).card ≤ Nat.choose (D S).card (k-r) := by
    have hsCard : S.card = r :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).1).2
    rw [← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun Y => Y \ S) ?_ ?_
    · intro Y hY
      obtain ⟨hYL,hSY⟩ := Finset.mem_filter.mp hY
      obtain ⟨hYP,hYOk⟩ := Finset.mem_filter.mp hYL
      obtain ⟨hYX,hYCard⟩ := Finset.mem_powersetCard.mp hYP
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by rw [Finset.card_sdiff_of_subset hSY, hYCard, hsCard]⟩
      intro x hx
      obtain ⟨hxY,hxS⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hYX hxY,hxS⟩,
        her (insert x S) Y (Finset.insert_subset_iff.mpr ⟨hxY,hSY⟩) hYOk⟩
    · intro Y hY Z hZ heq
      have hSY := (Finset.mem_filter.mp hY).2
      have hSZ := (Finset.mem_filter.mp hZ).2
      change Y \ S = Z \ S at heq
      rw [← Finset.union_sdiff_of_subset hSY, ← Finset.union_sdiff_of_subset hSZ, heq]
  change (L k).card * Nat.choose k r ≤ ∑ S ∈ S₀, Nat.choose (D S).card (k-r)
  calc
    _ = ∑ Y ∈ L k, Nat.choose k r := by simp
    _ = ∑ Y ∈ L k, (S₀.filter (fun S => S ⊆ Y)).card := by
      apply Finset.sum_congr rfl
      intro Y hy
      rw [seed Y hy,Finset.card_powersetCard,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2]
    _ = ∑ S ∈ S₀, ((L k).filter (fun Y => S ⊆ Y)).card := by
      simp_rw [← count]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum bound
