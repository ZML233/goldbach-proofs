import Mathlib

theorem Conjectures.Goldbach.Hpz32sSwitch : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (A B : Finset ℕ) (k : ℕ),
      A ∈ F → B ∈ F → A ≠ B → (∀ X ∈ F, X.card = k+1) →
      (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ 1) →
      (∀ X ∈ F, A ∩ B ⊆ X) ∨ (∀ X ∈ F, X ⊆ A ∪ B)) := by
  classical
  intro F A B k ha hb hne hcard hdiff
  have uniq (U V : Finset ℕ) (hU : U ∈ F) (hV : V ∈ F)
      (a b : ℕ) (haU : a ∈ U) (haV : a ∉ V) (hbU : b ∈ U) (hbV : b ∉ V) :
      a = b :=
    Finset.card_le_one_iff.mp (hdiff U hU V hV)
      (Finset.mem_sdiff.mpr ⟨haU, haV⟩) (Finset.mem_sdiff.mpr ⟨hbU, hbV⟩)
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨X, h₀⟩ := not_forall.mp h
  obtain ⟨hX, hx⟩ := not_imp.mp h₀
  obtain ⟨x, hxAB, hxX⟩ := Finset.not_subset.mp hx
  obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxAB
  have inside (Z : Finset ℕ) (hZ : Z ∈ F) (hz : x ∉ Z) : Z ⊆ A ∪ B := by
    intro z hzZ
    by_contra hz'
    have hza : z ∉ A := fun h0 => hz' (Finset.mem_union_left _ h0)
    have hzb : z ∉ B := fun h0 => hz' (Finset.mem_union_right _ h0)
    apply hne
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard A ha, hcard B hb])
    intro a haA
    by_contra haB
    by_cases haz : a ∈ Z
    · exact hza ((uniq Z B hZ hb a z haz haB hzZ hzb) ▸ haA)
    · exact haB ((uniq A Z ha hZ x a hxa hz haA haz) ▸ hxb)
  intro Y hY y hy
  by_contra hy'
  have hxY : x ∈ Y := by
    by_contra hh
    exact hy' (inside Y hY hh hy)
  have hyX : y ∉ X := fun h0 => hy' (inside X hX hxX h0)
  exact hy' (Finset.mem_union_left _ ((uniq Y X hY hX x y hxY hxX hy hyX) ▸ hxa))
