import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Embed
import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Disjoint
import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Parity
import Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

theorem regulars [Fintype E] (hall : EvenOrders) (hz : ZeroCore)
    (hg : Loop g) (hk : 4 ≤ k)
    (hr : Reg g S k) (hc : Plain g S k) (hL : Exact S k L) : Sol g S L := by
  refine by_components hg ?_ hr hc hL
  intro A ha ra ca la
  have he := even_order hg ra ca ha.1
  have hlow := lower_order hg ra ha.1
  let n := (Act g A).card
  have hn : k+1 ≤ n := hlow
  by_cases ht : k = n-1
  · rw [ht] at ra la
    exact hall n (by omega) he _ _ g hg A L ra rfl la
  have hlt : k ≤ n-2 := by omega
  have hsmall : n = 6 ∨ 8 ≤ n := by
    obtain ⟨m,hm⟩ := he
    change n = m+m at hm
    omega
  rcases hsmall with hs|hs
  · have hk' : k = 4 := by omega
    rw [hk'] at ra la
    exact six hg ra hs la
  by_cases hb : Bip g A
  · exact Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs
      V E g hg A k L hb la (Or.inl ca)
  obtain ⟨o,ho⟩ := order_exists (rfl : (Act g A).card = n)
  by_cases hp : PF g o A k = 0
  · exact hz V E g hg A k n o L hs he hk hlt ho ha ra ca hb hp la
  exact paint_lists hg ho ra hp L la

theorem assemble (plus : ∀ p : ℕ, Odd p → p.Prime → AtOrder (p+1))
    (twice : ∀ p : ℕ, Odd p → p.Prime → AtOrder (2*p)) :
    (Composite →
      ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
        Loop g → ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
          2 ≤ n → Reg g S (n-1) → (Act g S).card = n →
          Exact S (if Even n then n-1 else n) L → Sol g S L) ∧
    (Composite → ZeroCore →
      ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
        Loop g → ∀ (S : Finset E) (k : ℕ) (L : E → Finset ℕ),
          4 ≤ k → Reg g S k → Plain g S k → Exact S k L → Sol g S L) := by
  constructor
  · intro hc V E _ g hg A n L hn hr hv hl
    exact all_orders (even_rules hc plus twice) hg hn hr hv hl
  intro hc hz V E _ g hg A k L hk hr hp hl
  exact regulars (even_rules hc plus twice) hz hg hk hr hp hl

end
end LECDense
