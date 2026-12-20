import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz37mFamily : (by
  classical
  exact
    ∀ (U : Finset ℕ) (q t : ℕ), U.Nonempty → q ∉ U → t ∉ U → q ≠ t →
      let F := insert ({t} : Finset ℕ) (U.image (fun x => ({x,q} : Finset ℕ)))
      let G : Finset (Finset ℕ) := {U,{q}}
      let ok := fun A : Finset (Finset ℕ) =>
        ∃ D : Finset ℕ, ∀ X ∈ A, ∀ Y ∈ G, 2 ≤ (X ∩ D).card + (Y \ D).card
      ¬ ok F ∧ ∀ X ∈ F, ok (F.erase X)) := by
  classical
  intro U q t hu hq ht hqt F G ok
  constructor
  · rintro ⟨D,hD⟩
    have hm := hD {t} (mem_insert_self _ _) {q} (by simp [G])
    have hn : q ∉ D := by
      intro hx
      rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hx)] at hm
      have hh := card_le_card (inter_subset_left (s₁:={t}) (s₂:=D))
      simp at hm hh
      omega
    have hs : U ⊆ D := by
      intro x hx
      by_contra he
      have hv := hD {x,q} (by simp [F]; grind) {q} (by simp [G])
      have hz : ({x,q} : Finset ℕ) ∩ D = ∅ := by ext; simp;grind
      rw [hz] at hv
      have := card_le_card (show ({q} : Finset ℕ) \ D ⊆ {q} from sdiff_subset)
      simp at hv this
      omega
    have hv := hD {t} (mem_insert_self _ _) U (by simp [G])
    rw [sdiff_eq_empty_iff_subset.mpr hs] at hv
    have hh := card_le_card (inter_subset_left (s₁:={t}) (s₂:=D))
    simp at hv hh
    omega
  intro X hX
  rcases mem_insert.mp hX with h|h
  · subst X
    refine ⟨insert q U,?_⟩
    intro Z hZ Y _
    obtain ⟨hn,hz⟩ := mem_erase.mp hZ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_insert.mp hz).resolve_left hn)
    have he : x ≠ q := by grind
    have hs : ({x,q} : Finset ℕ) ⊆ insert q U := by intro a; simp; grind
    rw [inter_eq_left.mpr hs]
    simp [he]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  let D := insert t (U.erase x)
  refine ⟨D,?_⟩
  intro Z hZ Y hY
  have h1 : (Z ∩ D).Nonempty := by
    obtain ⟨hn,hz⟩ := mem_erase.mp hZ
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨t,by simp [D]⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have he : y ≠ x := by grind
    exact ⟨y,by simp [D,he,hy]⟩
  have h2 : (Y \ D).Nonempty := by
    rcases mem_insert.mp hY with rfl|hy
    · exact ⟨x,by simp [D,hx,show x ≠ t by grind]⟩
    rw [mem_singleton.mp hy]
    exact ⟨q,by simp [D,hqt,hq]⟩
  exact Nat.add_le_add (card_pos.mpr h1) (card_pos.mpr h2)
