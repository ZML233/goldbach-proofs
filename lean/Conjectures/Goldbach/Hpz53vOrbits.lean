import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53vOrbits : (by
  classical
  exact
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (c : Fin n → ℕ),
      (∀ x y, c x = c y ↔ ∃ k : ℕ, (σ : Fin n → Fin n)^[k] x = y) →
      (A.image c ∩ (Finset.univ \ A).image c).card ≤
        (A.image σ \ A).card) := by
  classical
  intro n σ A c hc
  let U := A.image σ \ A
  suffices h : A.image c ∩ (univ \ A).image c ⊆ U.image c from
    (card_le_card h).trans card_image_le
  intro z hz
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  obtain ⟨x,hA,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hy
  obtain ⟨k,hk⟩ := (hc x y).mp he.symm
  have hs (t : Fin n) : c (σ t) = c t := ((hc t (σ t)).mpr ⟨1,rfl⟩).symm
  have aux (m : ℕ) : (σ : Fin n → Fin n)^[m] x ∈ A ∨ c x ∈ U.image c := by
    induction m with
    | zero => exact Or.inl hA
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h
      · by_cases h' : σ ((σ : Fin n → Fin n)^[m] x) ∈ A
        · exact Or.inl h'
        · exact Or.inr (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem σ h,h'⟩,
            (hs _).trans ((hc _ _).mpr ⟨m,rfl⟩).symm⟩)
      · exact Or.inr h
  exact (aux k).resolve_left (by rw [hk];exact (mem_sdiff.mp hy).2)
