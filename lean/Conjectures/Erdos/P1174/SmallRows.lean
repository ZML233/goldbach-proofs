import Conjectures.Erdos.P1174.StarDefs

namespace E1174

variable {I : Type} [LinearOrder I]

/-- Keep exactly the points with a later point in the same set. -/
private def withLater (S : Set I) : Set I :=
  {x | x ∈ S ∧ ∃ y ∈ S, x < y}

private theorem countable_of_withLater {S : Set I} (h : (withLater S).Countable) :
    S.Countable := by
  have hlast : (S \ withLater S).Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with lt | eq | gt
    · exact (hx.2 ⟨hx.1, y, hy.1, lt⟩).elim
    · exact eq
    · exact (hy.2 ⟨hy.1, x, hx.1, gt⟩).elim
  apply (h.union hlast.countable).mono
  intro x hx
  by_cases hxl : x ∈ withLater S
  · exact Or.inl hxl
  · exact Or.inr ⟨hx, hxl⟩

theorem smallRows {H I J : Type} [LinearOrder I] [LinearOrder J]
    (T : Hist H) (B : Blocks H I J) : Small (meets T B) := by
  classical
  intro S hs
  rcases S.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact Set.countable_empty
  have : Nonempty (Action H I) := ⟨(hs x₀ hx₀).choose⟩
  choose! a ha using hs
  let node (x : I) := (a x).1
  let R := withLater (withLater S)
  -- Two later rows suffice, even when the ambient order is not well founded.
  have pair (x : I) (hx : x ∈ R) (y : I) (hy : y ∈ R) (lt : x < y) :
      node x ≠ node y ∧ (T.r (node x) (node y) ∨ T.r (node y) (node x)) := by
    obtain ⟨⟨hxS, _⟩, _⟩ := hx
    obtain ⟨⟨hyS, _⟩, u, ⟨huS, v, hvS, huv⟩, hyu⟩ := hy
    have xu := ha x hxS u huS (lt.trans hyu)
    have yu := ha y hyS u huS hyu
    have ne : node x ≠ node y := by
      intro eq
      apply (ha x hxS y hyS lt).1.ne
      exact xu.2.1.symm.trans ((congrArg (B.p u) eq).trans yu.2.1)
    refine ⟨ne, ?_⟩
    by_contra! inc
    obtain ⟨t, tx, ty, different⟩ := T.split ne inc.1 inc.2
    have xv := ha x hxS v hvS ((lt.trans hyu).trans huv)
    have yv := ha y hyS v hvS (hyu.trans huv)
    have buv := (ha u huS v hvS huv).1
    apply different
    calc
      T.tag (node x) t = (a x).2 t u := (xu.2.2 t tx).2.symm
      _ = B.q v t u := ((xv.2.2 t tx).1 u buv).symm
      _ = (a y).2 t u := (yv.2.2 t ty).1 u buv
      _ = T.tag (node y) t := (yu.2.2 t ty).2
  have hinj : Set.InjOn node R := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt | e | gt
    · exact ((pair x hx y hy lt).1 eq).elim
    · exact e
    · exact ((pair y hy x hx gt).1 eq.symm).elim
  apply countable_of_withLater
  apply countable_of_withLater
  apply Set.countable_of_injective_of_countable_image hinj
  apply T.tiny
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (pair x hx y hy lt).2
  · exact (ne (congrArg node eq)).elim
  · exact (pair y hy x hx gt).2.symm

end E1174
