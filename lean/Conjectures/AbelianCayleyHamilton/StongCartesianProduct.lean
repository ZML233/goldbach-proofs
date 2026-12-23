import Mathlib
import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Reduction
import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.ThreePartB
import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Even
import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Prop2
import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Prop4

private lemma stong_cycleCase :
    HamDecomp.Stong.CycleCase (fun m t n => t ≤ 3 ∨ Even m ∨ 6 * t ≤ n + 3) := by
  intro m t V _ _ H hm ht hd hcond
  by_cases h2 : t ≤ 2
  · exact HamDecomp.Stong.cycleCase_two m t V H hm ht hd h2
  by_cases he : Even m
  · exact HamDecomp.StongEven.cycleCase_even m t V H hm (by omega) he hd
  have ho : Odd m := Nat.not_even_iff_odd.mp he
  by_cases h3 : t = 3
  · subst h3
    exact HamDecomp.StongThree.cycleCase_three m V H hm ho hd
  have ht4 : 4 ≤ t := by omega
  have h6 : 6 * t ≤ Fintype.card V + 3 := by
    rcases hcond with h | h | h
    · omega
    · exact absurd h he
    · exact h
  have hcV : 3 ≤ Fintype.card V := HamDecomp.Stong.card_ge ht hd
  obtain ⟨π, hc, ha, hdis, hcov⟩ := (HamDecomp.perm_iff H t hcV).1 hd
  have horth : HamDecomp.StongProp2.HasOrthogonalCollection π :=
    HamDecomp.StongProp4.prop4 t V H π ht4 h6 hc ha hdis
  exact HamDecomp.StongProp2.prop2_of_card m t V H π hm ho ht4 hc ha hdis hcov horth (Or.inr h6)

theorem Conjectures.AbelianCayleyHamilton.StongCartesianProduct : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  exact ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
    1 ≤ r → r ≤ s →
    HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
      6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) →
    HasHamiltonDecomp (SimpleGraph.boxProd G₁ G₂) (r + s)) := by
  exact HamDecomp.Stong.reduction stong_cycleCase
