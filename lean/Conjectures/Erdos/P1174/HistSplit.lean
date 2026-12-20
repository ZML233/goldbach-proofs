import Conjectures.Erdos.P1174.HistBase

namespace E1174.HistTree

variable {A : Type} [LinearOrder A] [WellFoundedLT A]

/-- The first disagreement of incomparable histories ends a shared proper initial segment. -/
theorem split {h k : H A} (hne : h ≠ k) (hnk : ¬ r h k) (hnh : ¬ r k h) :
    ∃ t, r t h ∧ r t k ∧ tag h t ≠ tag k t := by
  let D : Set A := {x | x < h.d ∧ x < k.d ∧ h.f x ≠ k.f x}
  have hD : D.Nonempty := by
    by_contra empty
    have agree (x : A) (hx : x < h.d) (kx : x < k.d) : h.f x = k.f x := by
      by_contra diff
      exact empty ⟨x, hx, kx, diff⟩
    rcases lt_trichotomy h.d k.d with lt | eq | gt
    · exact hnk ⟨lt, fun x hx => agree x hx (hx.trans lt)⟩
    · exact hne (eq_of_agree eq (fun x hx => agree x hx (hx.trans_le eq.le)))
    · exact hnh ⟨gt, fun x kx => (agree x (kx.trans gt) kx).symm⟩
  obtain ⟨d, ⟨dh, dk, diff⟩, first⟩ := wellFounded_lt.has_min D hD
  refine ⟨cut h d dh, cut_r h d dh, ⟨dk, ?_⟩, diff⟩
  intro x hx
  change x < d at hx
  refine (cut_lt h d dh x hx).trans ?_
  by_contra ne
  exact first x ⟨hx.trans dh, hx.trans dk, ne⟩ hx

end E1174.HistTree
