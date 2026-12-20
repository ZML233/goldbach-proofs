import Conjectures.ArxivProblems.StrongFour.Blocks
import Conjectures.ArxivProblems.StrongFour.Nonzero

/- L-arxiv-problems-strong-four. Inspired by Chris Heddon's use of
   translation and alternation modulo five in strong colouring.
   https://github.com/9mdlr975/strong-coloring-cycles-four
   This proof uses two copies of the vertices, a maximal matching,
   and direct weighted sums over colours. It needs no cycle decomposition. -/

namespace FourBlocks
open Finset

variable {V : Type} [Fintype V]

lemma separates {M U : Edges V} {a : V → ℕ} {x y : V → R}
    (hn : network M U a x y ≠ 0) [DecidableEq V] {e : V × V} (he : e ∈ M ∪ U) :
    x e.1 ≠ x e.2 := by
  intro h
  have hz : rail e x y = 0 := by simp [rail,h]
  apply hn
  rcases mem_union.mp he with hm|hu
  · have hb : band e x y = 0 := by simp [band,hz]
    unfold network
    rw [prod_eq_zero hm hb,mul_zero]
  · unfold network
    rw [prod_eq_zero hu hz,mul_zero,zero_mul]

def encode (r : R) : Fin 4 := ⟨r.val - 1, by have := ZMod.val_lt r; omega⟩

lemma encode_inj : ∀ r s : R, r ≠ 0 → s ≠ 0 → encode r = encode s → r = s := by
  decide +kernel

theorem colour (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ i, G.degree i ≤ 2)
    (p : V → V) (hp : ∀ i, {j | p j = p i}.ncard = 4) :
    ∃ f : V → Fin 4, ∀ i j, i ≠ j → (G.Adj i j ∨ p i = p j) → f i ≠ f j := by
  classical
  obtain ⟨E,he,hd',he'⟩ := orient_edges G hd
  obtain ⟨M,U,a,hu,_,hc,hb⟩ := maximal_edges E hd'
  have hm : Clean M := he.sub (by rw [← hu]; exact subset_union_left)
  have hr : Clean U := he.sub (by rw [← hu]; exact subset_union_right)
  obtain ⟨x,y,hxy,hx,hdiff⟩ := choose_blocks (network_good hm hr hb)
    (network_ne hm hr hc hb) p hp
  refine ⟨fun i => encode (x i), ?_⟩
  intro i j hij hadj heq
  have h : x i = x j := encode_inj _ _ (hx i) (hx j) heq
  rcases hadj with hG|hP
  · rcases he' i j hG with h₁|h₂
    · rw [← hu] at h₁
      exact separates hxy h₁ h
    · rw [← hu] at h₂
      exact separates hxy h₂ h.symm
  exact hdiff _ _ hij hP h

end FourBlocks

theorem Conjectures.ArxivProblems.StrongFour : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ x, G.degree x=0 ∨ G.degree x=2) → ∀ p : V → V, (∀ x, {y | p y=p x}.ncard=4) → ∃ f : V → Fin (4), ∀ x y, x ≠ y → (G.Adj x y ∨ p x=p y) → f x ≠ f y) := by
  intro V _ G _ h
  apply FourBlocks.colour G
  intro i
  rcases h i with hi|hi <;> omega
