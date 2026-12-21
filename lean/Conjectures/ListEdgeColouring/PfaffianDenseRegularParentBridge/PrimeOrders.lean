import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Basics
import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

theorem below_prime {p : ℕ} (hpo : Odd p) (hp : Nat.Prime p) : AtOrder (p-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro V E _ g hg S L hr hn hL
  obtain ⟨o,ho⟩ := order_exists hn
  exact ((Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete p hpo).2
    V E g hg S o hr ho).2.1 L hL

theorem remove_six [Fintype E] (hg : Loop g) (hr : Reg g S 5)
    (hn : (Act g S).card = 6) {I : Finset E} (hi : PM g S I)
    (hL : Exact (S \ I) 4 L) : Sol g (S \ I) L := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨o,ho⟩ := order_exists hn
  exact ((Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete 7 (by decide)).2
    V E g hg S o hr ho).2.2 (by decide) I hi L hL

theorem finite_orders (hn : 2 ≤ n) (hn' : n < 50) (he : Even n) :
    (n-1).Prime ∨ (n+1).Prime ∨ Odd (n/2) ∧ (n/2).Prime := by
  have hall : ∀ i : Fin 50, 2 ≤ i.val → Even i.val →
      (i.val-1).Prime ∨ (i.val+1).Prime ∨ Odd (i.val/2) ∧ (i.val/2).Prime := by decide +kernel
  exact hall ⟨n,hn'⟩ hn he

theorem even_rules (hc : Composite)
    (plus : ∀ p : ℕ, Odd p → p.Prime → AtOrder (p+1))
    (twice : ∀ p : ℕ, Odd p → p.Prime → AtOrder (2*p)) : EvenOrders := by
  intro n hn he
  by_cases hm : (n-1).Prime
  · rw [show n = n-1+1 by omega]
    exact plus _ (by obtain ⟨i,hi⟩ := he;exact ⟨i-1,by omega⟩) hm
  by_cases hp : (n+1).Prime
  · simpa only [Nat.add_sub_cancel] using below_prime
      (p := n+1) (by obtain ⟨i,hi⟩ := he;exact ⟨i,by omega⟩) hp
  by_cases ht : Odd (n/2) ∧ (n/2).Prime
  · have hh : 2*(n/2) = n := by obtain ⟨i,hi⟩ := he;omega
    rw [← hh]
    exact twice _ ht.1 ht.2
  have h50 : 50 ≤ n := by
    by_contra! hh
    exact (finite_orders hn hh he).elim hm (fun h => h.elim hp ht)
  exact fun V E _ g hg S L => hc V E g hg S n L h50 he hm hp ht

end
end LECDense
