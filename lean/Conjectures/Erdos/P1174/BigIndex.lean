import Conjectures.Erdos.P1174.StarDefs

namespace E1174

open Cardinal Order

/-- A well-ordered set of block indices with cofinality larger than the history type. -/
theorem existsIndex (H : Type) :
    ∃ (J : Type) (_ : LinearOrder J),
      Nonempty J ∧ WellFounded ((· < ·) : J → J → Prop) ∧
      ∀ P : H → J, ∃ j : J, ∀ h, P h < j := by
  let c : Cardinal.{0} := max ℵ₀ (#H)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  have hsize : #H < Order.cof (succ c).ord.ToType := by
    rw [Ordinal.cof_toType, (Cardinal.isRegular_succ hc).cof_ord]
    exact lt_of_le_of_lt (le_max_right _ _) (lt_succ c)
  have hne : Nonempty (succ c).ord.ToType :=
    Order.cof_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt bot_le hsize))
  refine ⟨(succ c).ord.ToType, inferInstance, hne, wellFounded_lt, ?_⟩
  intro P
  have hsmall : ¬ IsCofinal (Set.range P) := by
    intro h
    exact hsize.not_ge ((Order.cof_le h).trans Cardinal.mk_range_le)
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp hsmall
  exact ⟨j, fun h => hj _ (Set.mem_range_self h)⟩

end E1174
