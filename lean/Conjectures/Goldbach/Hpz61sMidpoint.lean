import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.Hpz61sMidpoint : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (A H : Finset (ZMod p)), (0 : ZMod p) ∉ A →
        let b := fun j : ZMod p => -(2 * j^2)
        let L := fun t : ZMod p => H.filter (fun h => b (t+h) ∈ A)
        let D := fun t : ZMod p => (L t).filter (fun h => -(2*t) - h ∈ H)
        let C := ((H.product H).filter (fun z => b ((z.1-z.2)/2) ∈ A)).card
        (∑ t : ZMod p, (D t).card) = C) := by
  classical
  intro p hp lt A H zero b L D C
  have two : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt lt
    intro z
    norm_num at h
    rw [z] at h
    simp at h
  let F := fun q : Σ _ : ZMod p, ZMod p => (q.2,-(2*q.1)-q.2)
  rw [← Finset.card_sigma]
  unfold C
  refine Finset.card_bij (fun q _ => F q) ?_ ?_ ?_
  · rintro ⟨t,x⟩ h
    obtain ⟨_,m⟩ := Finset.mem_sigma.mp h
    obtain ⟨u,v⟩ := Finset.mem_filter.mp m
    obtain ⟨hx,s⟩ := Finset.mem_filter.mp u
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,v⟩,?_⟩
    change b ((x-(-(2*t)-x))/2) ∈ A
    rw [show (x-(-(2*t)-x))/2 = t+x by field_simp;ring]
    exact s
  · rintro ⟨t,x⟩ _ ⟨u,y⟩ _ e
    simp only [F,Prod.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    have z := mul_left_cancel₀ two (neg_injective (sub_left_inj.mp h))
    rw [z]
  · rintro ⟨x,y⟩ h
    obtain ⟨m,k⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp m
    let t := -(x+y)/2
    have e : -(2*t)-x = y := by unfold t;field_simp;ring
    have z : t+x = (x-y)/2 := by unfold t;field_simp;ring
    refine ⟨⟨t,x⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx,?_⟩,?_⟩⟩,Prod.ext rfl e⟩
    · change b (t+x) ∈ A
      rw [z];exact k
    · change -(2*t)-x ∈ H
      rw [e];exact hy
