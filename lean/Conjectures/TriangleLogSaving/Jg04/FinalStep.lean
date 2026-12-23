import Conjectures.TriangleLogSaving.Jg04.Bridge
namespace JgFour
open Finset
open scoped Classical

def per (s b : ℕ) : Prop := ∀ K : Fam, uSet s ⊆ uD → (uSet s).card = 80 →
    K ⊆ uD.powerset → (∀ U ∈ K, Even (U ∩ uSet s).card) → cTest K →
    5 ≤ ((K \ cFamily b).filter (acts (cFamily b))).card →
    (∀ U ∈ K \ cFamily b, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V) →
    13 ≤ (K \ cFamily b).card

theorem complete (tbl : ∀ p ∈ cAll, per p.1 p.2)
    (jy : cBest.card = 13)
    (jz : ∀ b, ∀ U ∈ uD.powerset, cNo (insert U (cFamily b)) →
      ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V)
    {S : Pt} {K : Fam}
    (hs : S ∈ uD.powersetCard 80) (hc : (cOldBad S).card = 7)
    (hk : K ⊆ uD.powerset) (ho : cOldFix S ⊆ K)
    (he : ∀ U ∈ K, Even (U ∩ S).card) (ht : cTest K) (hno : cNo K)
    (heff : 5 ≤ ((K \ cOldFix S).filter (acts (cOldFix S))).card) :
    13 ≤ (K \ cOldFix S).card := by
  have hS : S ∈ cSups := (cFull maskEq oldCard okAll jy).symm ▸
    (show S ∈ cBest from mem_filter.mpr ⟨hs,hc⟩)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
  obtain ⟨⟨s,b⟩,hsb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨_,hx,_,eq⟩ := cValid maskEq oldCard (okAll (s,b) hsb)
  change cOldFix (uSet s) = cFamily b at eq
  change cOldFix (uSet s) ⊆ K at ho
  change 5 ≤ ((K \ cOldFix (uSet s)).filter (acts (cOldFix (uSet s)))).card at heff
  change 13 ≤ (K \ cOldFix (uSet s)).card
  rw [eq] at ho heff ⊢
  obtain ⟨ss,sz⟩ := mem_powersetCard.mp hx
  apply tbl _ hsb K ss sz hk he ht heff
  intro U h
  have hu := (mem_sdiff.mp h).1
  apply jz b U (hk hu)
  rintro ⟨W,hW,g⟩
  exact hno ⟨W,mem_powerset.mpr ((mem_powerset.mp hW).trans (insert_subset hu ho)),g⟩
end JgFour
