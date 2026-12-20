import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz38sMass : (by
  classical
  exact
    ∀ (X Y P Q H : Finset ℤ) (N : ℤ),
      let T := (X ×ˢ Y).image (fun z => z.1 + z.2)
      let A := fun h : ℤ => X.filter (fun x => x+h ∈ P)
      let B := fun h : ℤ => Y.filter (fun y => y+N-h ∈ Q)
      (∑ t ∈ T, ∑ h ∈ H, (((A h) ×ˢ (B h)).filter (fun z => z.1+z.2=t)).card) =
        ∑ h ∈ H, (A h).card * (B h).card) := by
  classical
  intro X Y P Q H N
  let T : Finset ℤ := (X ×ˢ Y).image (fun z => z.1 + z.2)
  let A : ℤ → Finset ℤ := fun h => X.filter (fun x => x + h ∈ P)
  let B : ℤ → Finset ℤ := fun h => Y.filter (fun y => y + N - h ∈ Q)
  change (∑ t ∈ T, ∑ h ∈ H,
      (((A h) ×ˢ (B h)).filter (fun z => z.1 + z.2 = t)).card) =
    ∑ h ∈ H, (A h).card * (B h).card
  have hinner : ∀ h ∈ H,
      (∑ t ∈ T,
        (((A h) ×ˢ (B h)).filter (fun z => z.1 + z.2 = t)).card) =
        (A h).card * (B h).card := by
    intro h hh
    have hmaps : Set.MapsTo (fun z : ℤ × ℤ => z.1 + z.2)
        ↑((A h) ×ˢ (B h)) ↑T := by
      intro z hz
      rw [Finset.mem_coe] at hz ⊢
      rcases Finset.mem_product.mp hz with ⟨hxz, hyz⟩
      have hxX : z.1 ∈ X := (Finset.mem_filter.mp hxz).1
      have hyY : z.2 ∈ Y := (Finset.mem_filter.mp hyz).1
      exact Finset.mem_image.mpr
        ⟨z, Finset.mem_product.mpr ⟨hxX, hyY⟩, rfl⟩
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun z : ℤ × ℤ => z.1 + z.2)
      (s := (A h) ×ˢ (B h)) (t := T) hmaps
    rw [Finset.card_product] at hcard
    exact hcard.symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl hinner
