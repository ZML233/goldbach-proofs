import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees

namespace LeafCyclePeel
open Finset SimpleGraph AntimagicCSE
noncomputable section

theorem rankLabel {E : Type} [DecidableEq E] (S : Finset E) (g : E→ℕ) :
    ∃ F : E→ℕ, Set.BijOn F (S : Set E) (Set.Icc 1 S.card) ∧
      ∀ x∈S, ∀ y∈S,g x<g y → F x<F y := by
  classical
  obtain ⟨e,h⟩ := exists_monotone_equiv (fun x : S => g x)
  let F (x : E) := if hx : x∈S then (e.symm ⟨x,hx⟩).val+1 else 0
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    change x∈S at hx
    have hl := (e.symm ⟨x,hx⟩).isLt
    have hc : Fintype.card S=S.card := Fintype.card_coe _
    change 1≤F x ∧ F x≤S.card
    simp only [F,dif_pos hx]; omega
  · intro x hx y hy he
    change x∈S at hx
    change y∈S at hy
    simp only [F,dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (e.symm.injective (Fin.ext (Nat.add_right_cancel he)))
  · intro z hz
    have lo:=hz.1; have hi:=hz.2
    let i : Fin (Fintype.card S) := ⟨z-1,by rw [Fintype.card_coe];omega⟩
    refine ⟨(e i).val,(e i).property,?_⟩
    simp only [F,dif_pos (e i).property,Subtype.coe_eta,Equiv.symm_apply_apply,i]
    omega
  · intro x hx y hy hxy
    have he : e.symm ⟨x,hx⟩ < e.symm ⟨y,hy⟩ := by
      by_contra! bad
      have contra := h bad
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at contra
      omega
    simpa only [F,dif_pos hx,dif_pos hy,Nat.add_lt_add_iff_right] using (show (e.symm ⟨x,hx⟩).val < (e.symm ⟨y,hy⟩).val from he)

theorem reserveOrder {I E : Type} [Fintype I] (r : I→E) (hr : Function.Injective r)
    (g : I→ℕ) (F : E→ℕ) (hf : Function.Injective (F ∘ r)) :
    ∃ p : Equiv.Perm E, ∃ t : Equiv.Perm I,
      (∀ i,p (r i)=r (t i)) ∧ (∀ e,e∉Set.range r → p e=e) ∧
      Function.Injective (fun i => g i+F (p (r i))) := by
  classical
  obtain ⟨a,ha⟩ := exists_monotone_equiv g
  obtain ⟨b,hb⟩ := exists_monotone_equiv (F ∘ r)
  let t : Equiv.Perm I := a.symm.trans b
  let emb : I ≃ Set.range r := Equiv.ofInjective r hr
  let p := t.extendDomain emb
  have hp (i : I) : p (r i)=r (t i) := t.extendDomain_apply_image emb i
  refine ⟨p,t,hp,fun e he => t.extendDomain_apply_not_subtype emb he,?_⟩
  have strict := hb.strictMono_of_injective (hf.comp b.injective)
  have tot : StrictMono (fun j=>g (a j)+F (r (b j))) := fun _ _ h=>Nat.add_lt_add_of_le_of_lt (ha h.le) (strict h)
  intro i j e
  have h : a.symm i=a.symm j := by
    apply tot.injective
    simpa only [Equiv.apply_symm_apply,hp,t,Equiv.trans_apply] using e
  exact a.symm.injective h

end
end LeafCyclePeel
