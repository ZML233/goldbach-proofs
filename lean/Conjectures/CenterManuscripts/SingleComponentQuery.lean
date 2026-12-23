import Mathlib

theorem Conjectures.CenterManuscripts.SingleComponentQuery : (by
  classical
  exact ∀ (f : ℚ → ℚ → ℚ) (S : Finset ℚ) (c : ℚ), (∀ s ∈ S, f s c ≠ 0) → (∀ s ∈ S, {y | f s y = 0}.Finite) → (let Z := {p : ℚ × ℚ | f p.1 p.2 = 0}; (Z.Finite → ∀ p ∈ Z, p.1 ∈ S) → ((∃ x t : ℚ, f x (c + (∏ s ∈ S, (x-s)) * t) = 0) ↔ Z.Infinite))) := by
  classical
  intro f S c good fib Z cover
  constructor
  · rintro ⟨x, t, h⟩ hz
    have hx : x ∈ S := cover hz (x, c + (∏ s ∈ S, (x-s)) * t) h
    have vanish : (∏ s ∈ S, (x-s)) = 0 := Finset.prod_eq_zero hx (sub_self x)
    exact good x hx (by simpa [vanish] using h)
  · intro hi
    have esc : ∃ p ∈ Z, p.1 ∉ S := by
      by_contra! hb
      let A := fun s : ℚ => (fun y : ℚ => (s, y)) '' {y | f s y = 0}
      have ha : (⋃ s ∈ (↑S : Set ℚ), A s).Finite :=
        S.finite_toSet.biUnion (fun s hs => (fib s hs).image _)
      apply hi
      apply ha.subset
      rintro ⟨x, y⟩ h
      exact Set.mem_iUnion₂.mpr ⟨x, hb (x, y) h, y, h, rfl⟩
    obtain ⟨⟨x, y⟩, he, hx⟩ := esc
    have hn : (∏ s ∈ S, (x-s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs =>
      sub_ne_zero.mpr (fun eq => hx (eq.symm ▸ hs))
    refine ⟨x, (y - c) / (∏ s ∈ S, (x-s)), ?_⟩
    rw [mul_div_cancel₀ _ hn, add_sub_cancel]
    exact he
