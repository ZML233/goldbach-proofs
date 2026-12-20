import Mathlib
import Conjectures.Erdos.P595

/- The first assertion uses the verified P595 result of Toktatop.
   The layered construction below is inspired by Shift595 in the same module.
   Reference: https://github.com/Toktatop/erdos-595 (Apache-2.0). -/
namespace PA1174

theorem first :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
        c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z) := by
  classical
  obtain ⟨V, -, G, hf, hn⟩ := Conjectures.Erdos.P595
  refine ⟨V, G, hf, ?_⟩
  intro c
  by_contra h
  let H : ℕ → SimpleGraph V := fun i =>
    { Adj := fun u v => G.Adj u v ∧ c s(u, v) = i
      symm := ⟨fun u v huv => ⟨huv.1.symm, by rw [Sym2.eq_swap]; exact huv.2⟩⟩
      loopless := ⟨fun u hu => hu.1.ne rfl⟩ }
  refine hn ⟨H, ?_, ?_⟩
  · intro i S hS
    let f := (Finset.equivFinOfCardEq hS.card_eq).symm
    have edge (a b : Fin 3) (hab : a ≠ b) :
        G.Adj (f a).val (f b).val ∧ c s((f a).val, (f b).val) = i :=
      hS.isClique (f a).property (f b).property
        (fun he => hab (f.injective (Subtype.ext he)))
    have e := edge 0 1 (by decide)
    have d := edge 1 2 (by decide)
    have b := edge 0 2 (by decide)
    exact h ⟨_, _, _, e.1, d.1, b.1, e.2.trans d.2.symm, d.2.trans b.2.symm⟩
  · ext u v
    rw [SimpleGraph.iSup_adj]
    exact ⟨fun huv => ⟨c s(u, v), huv, rfl⟩, fun ⟨_, huv⟩ => huv.1⟩

end PA1174
