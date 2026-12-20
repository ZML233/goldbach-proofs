import Conjectures.Erdos.P1174.HistBase

namespace E1174.HistTree

variable {A : Type} [LinearOrder A]

/-- All strict extensions in the chain agree at the end of the history.
    If there is no extension, any color works. -/
private theorem chain_color (S : Set (H A))
    (chain : ∀ h ∈ S, ∀ k ∈ S, h ≠ k → r h k ∨ r k h) (h : H A) :
    ∃ c : ℕ, ∀ k ∈ S, r h k → tag k h = c := by
  by_cases ex : ∃ u ∈ S, r h u
  · obtain ⟨u, hu, hhu⟩ := ex
    refine ⟨tag u h, ?_⟩
    intro k hk hhk
    by_cases he : k = u
    · exact congrArg (fun v => tag v h) he
    rcases chain k hk u hu he with hku | huk
    · exact tag_eq hhk hku
    · exact (tag_eq hhu huk).symm
  · exact ⟨0, fun k hk hhk => (ex ⟨k, hk, hhk⟩).elim⟩

private noncomputable def occurrences (h : H A) (c : ℕ) : ℕ :=
  {x | x < h.d ∧ h.f x = c}.ncard

private theorem occurrences_lt {h k : H A} {c : ℕ} (hreal : r h k)
    (hc : tag k h = c) : occurrences h c < occurrences k c := by
  apply Set.ncard_lt_ncard _ (k.finite c)
  constructor
  · rintro x ⟨hx, he⟩
    exact ⟨hx.trans hreal.1, (hreal.2 x hx).symm.trans he⟩
  · intro hsub
    have hx := hsub (show h.d ∈ {x | x < k.d ∧ k.f x = c} from ⟨hreal.1, hc⟩)
    exact (lt_irrefl h.d) hx.1

/-- Encode a chain member by its next color and the number of earlier
    occurrences of that color. This also covers a possible last member. -/
theorem tiny (S : Set (H A))
    (chain : ∀ h ∈ S, ∀ k ∈ S, h ≠ k → r h k ∨ r k h) : S.Countable := by
  classical
  choose color hcolor using chain_color S chain
  let code : H A → ℕ × ℕ := fun h => (color h, occurrences h (color h))
  have sep : ∀ h k : H A, k ∈ S → r h k → code h ≠ code k := by
    intro h k hk hhk he
    have ec : color h = color k := congrArg Prod.fst he
    have en : occurrences h (color h) = occurrences k (color k) := congrArg Prod.snd he
    rw [← ec] at en
    exact (occurrences_lt hhk (hcolor h k hk hhk)).ne en
  have inj : Set.InjOn code S := by
    intro h hh k hk he
    by_contra hne
    rcases chain h hh k hk hne with hhk | hkh
    · exact sep h k hk hhk he
    · exact sep k h hh hkh he.symm
  exact Set.countable_of_injective_of_countable_image inj (Set.to_countable _)

end E1174.HistTree
