import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose

theorem Conjectures.Goldbach.Hpz43mErase : (by
  classical
  exact
    ∀ (S T A : Finset ℕ), T ⊆ S →
      let D := fun U : Finset ℕ =>
        ((U ×ˢ U).filter (fun z => z.1 < z.2 ∧ z.1 ∈ A ∧ z.2 ∉ A ∧
          ∀ i ∈ U, i ≤ z.1 ∨ z.2 ≤ i)).card
      D T ≤ D S ∧ D S ≤ D T + (S \ T).card) := by
  classical
  intro S T A sub D
  let F := fun U : Finset ℕ => (U ×ˢ U).filter (fun z => z.1 < z.2 ∧ z.1 ∈ A ∧ z.2 ∉ A ∧
    ∀ i ∈ U, i ≤ z.1 ∨ z.2 ≤ i)
  have sep {U} {x y : ℕ × ℕ} (hx : x ∈ F U) (hy : y ∈ F U)
      (a : x.1 ≤ y.2) (b : y.1 ≤ x.2) : x = y := by
    simp only [F,Finset.mem_filter,Finset.mem_product] at hx hy
    have a1 := hx.2.2.2.2 _ hy.1.1
    have a2 := hx.2.2.2.2 _ hy.1.2
    have b1 := hy.2.2.2.2 _ hx.1.1
    have b2 := hy.2.2.2.2 _ hx.1.2
    have n : x.1 ≠ y.2 := fun e => hy.2.2.2.1 (e ▸ hx.2.2.1)
    have m : y.1 ≠ x.2 := fun e => hx.2.2.2.1 (e ▸ hy.2.2.1)
    apply Prod.ext <;> omega
  constructor
  · have ex (x : ℕ × ℕ) (hx : x ∈ F T) : ∃ y ∈ F S, x.1 ≤ y.1 ∧ y.2 ≤ x.2 := by
      simp only [F,Finset.mem_filter,Finset.mem_product] at hx
      obtain ⟨b,hb,hmin⟩ := (S.filter (fun i => x.1 < i ∧ i ∉ A)).exists_min_image id
        ⟨x.2,Finset.mem_filter.mpr ⟨sub hx.1.2,hx.2.1,hx.2.2.2.1⟩⟩
      have ble : b ≤ x.2 := hmin x.2 (Finset.mem_filter.mpr ⟨sub hx.1.2,hx.2.1,hx.2.2.2.1⟩)
      obtain ⟨bs,xb,ba⟩ := Finset.mem_filter.mp hb
      obtain ⟨a,ha,hmax⟩ := (S.filter (fun i => i < b)).exists_max_image id
        ⟨x.1,Finset.mem_filter.mpr ⟨sub hx.1.1,xb⟩⟩
      have xa : x.1 ≤ a := hmax x.1 (Finset.mem_filter.mpr ⟨sub hx.1.1,xb⟩)
      obtain ⟨as',ab⟩ := Finset.mem_filter.mp ha
      have aa : a ∈ A := by
        rcases xa.eq_or_lt with e|e
        · exact e ▸ hx.2.2.1
        · exact Classical.byContradiction fun h => (not_le.mpr ab) (hmin a (Finset.mem_filter.mpr ⟨as',e,h⟩))
      refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨as',bs⟩,ab,aa,ba,?_⟩,xa,ble⟩
      intro i hi
      exact (lt_or_ge i b).imp (fun h => hmax i (Finset.mem_filter.mpr ⟨hi,h⟩)) id
    choose! f hf using ex
    apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
    intro x hx y hy he
    have a := (hf x hx).2
    have b := (hf y hy).2
    have c := (Finset.mem_filter.mp (hf x hx).1).2.1
    rw [← he] at b
    exact sep hx hy (by omega) (by omega)
  · have ex (x : ℕ × ℕ) (hx : x ∈ F S \ F T) :
        ∃ i ∈ S \ T, x.1 ≤ i ∧ i ≤ x.2 := by
      obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hx
      simp only [F,Finset.mem_filter,Finset.mem_product] at hs ht
      by_cases a : x.1 ∈ T
      · by_cases b : x.2 ∈ T
        · exact False.elim (ht ⟨⟨a,b⟩,hs.2.1,hs.2.2.1,hs.2.2.2.1,
            fun i hi => hs.2.2.2.2 i (sub hi)⟩)
        · exact ⟨_,Finset.mem_sdiff.mpr ⟨hs.1.2,b⟩,hs.2.1.le,le_rfl⟩
      · exact ⟨_,Finset.mem_sdiff.mpr ⟨hs.1.1,a⟩,le_rfl,hs.2.1.le⟩
    choose! f hf using ex
    have a : (F S \ F T).card ≤ (S \ T).card := by
      apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
      intro x hx y hy he
      have p := (hf x hx).2
      have q := (hf y hy).2
      exact sep (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 (by omega) (by omega)
    have b := Finset.card_le_card (show F S ⊆ F T ∪ (F S \ F T) by intro x; simp; grind)
    exact b.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left a _))
