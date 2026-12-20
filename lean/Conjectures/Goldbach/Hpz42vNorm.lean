import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz42vNorm : (by
  classical
  exact
    ∀ (T : Finset ℤ) (S Q : ℤ),
      let D := (T ×ˢ T).image (fun p => p.1-p.2)
      (((T ×ˢ T) ×ˢ T).filter (fun p =>
        p.1.1+p.1.2+p.2=S ∧ p.1.1^2+p.1.2^2+p.2^2=Q)).card =
      ((D ×ˢ D).filter (fun p =>
        2*(p.1^2-p.1*p.2+p.2^2)=3*Q-S^2 ∧
        ∃ z ∈ T, 3*z+p.1+p.2=S ∧ z+p.1 ∈ T ∧ z+p.2 ∈ T)).card) := by
  classical
  intro T S Q D
  refine card_bij (fun p _ => (p.1.1 - p.2, p.1.2 - p.2)) ?_ ?_ ?_
  · rintro ⟨⟨x,y⟩,z⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨hx,hy⟩,hz⟩,hs,hq⟩ := hp
    refine ⟨⟨mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,rfl⟩,
      mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,rfl⟩⟩, ?_, z,hz, ?_, ?_, ?_⟩
    · rw [← hs, ← hq]
      ring
    · omega
    · rwa [show z + (x-z) = x by omega]
    · rwa [show z + (y-z) = y by omega]
  · rintro ⟨⟨x,y⟩,z⟩ hp ⟨⟨a,b⟩,c⟩ hq he
    simp only [mem_filter, Prod.mk.injEq] at hp hq he ⊢
    omega
  · rintro ⟨a,b⟩ hp
    simp only [mem_filter] at hp
    obtain ⟨_,he,z,hz,hs,hx,hy⟩ := hp
    refine ⟨((z+a,z+b),z), ?_, ?_⟩
    · simp only [mem_filter, mem_product]
      refine ⟨⟨⟨hx,hy⟩,hz⟩, by omega, ?_⟩
      rw [← hs] at he
      linarith only [he]
    · simp only [Prod.mk.injEq]
      omega
