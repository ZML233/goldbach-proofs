import Conjectures.Erdos.P1174.First
import Conjectures.Erdos.P1174.BlockTower
import Conjectures.Erdos.P1174.BigIndex
import Conjectures.Erdos.P1174.SmallRows
import Conjectures.Erdos.P1174.ForceRows
import Conjectures.Erdos.P1174.HistTree
import Conjectures.Erdos.P1174.HistSplit
import Conjectures.Erdos.P1174.HistTiny

namespace E1174

theorem existsHist : ∃ H : Type, Nonempty H ∧ Nonempty (Hist H) := by
  suffices ∀ (A : Type) [LinearOrder A] [WellFoundedLT A] [Uncountable A],
      Nonempty (HistTree.H A) ∧ Nonempty (Hist (HistTree.H A)) by
    obtain ⟨ord,hw⟩ := exists_wellFoundedLT ℝ
    exact ⟨_, @this ℝ ord hw inferInstance⟩
  intro A ord hw huge
  refine ⟨HistTree.nonemptyH, ⟨?_⟩⟩
  exact {
    r := HistTree.r
    wf := HistTree.wf
    tag := HistTree.tag
    trans := fun a b => HistTree.trans a b
    split := fun h a b => HistTree.split h a b
    tiny := HistTree.tiny
    repeatColor := HistTree.repeatColor
  }

end E1174

theorem Conjectures.Erdos.P1174 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
(∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
  ∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)) ∧
(∃ (V : Type) (G : SimpleGraph V), (∀ S : Set V, G.IsClique S → S.Countable) ∧
  ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
    ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k)
) := by
  obtain ⟨H, hH, ⟨T⟩⟩ := E1174.existsHist
  obtain ⟨J, ordJ, hJ, hw, cof⟩ := E1174.existsIndex H
  obtain ⟨I, ordI, hI, well, ⟨B⟩⟩ := E1174.existsBlocks H hw cof
  exact ⟨PA1174.first, E1174.forward (E1174.meets T B) well
    (E1174.smallRows T B) (E1174.forceRows T B)⟩
