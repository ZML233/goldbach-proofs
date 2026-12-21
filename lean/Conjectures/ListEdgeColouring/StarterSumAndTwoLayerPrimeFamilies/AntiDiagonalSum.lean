import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset
open scoped Classical BigOperators

namespace GlynnAntiDiagonal

abbrev Edge (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

def incident {n : ℕ} (e : Edge n) (v : Fin n) : Prop := e.1.1 = v ∨ e.1.2 = v

def perfect {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ v : Fin n, ∃! e, e ∈ M ∧ incident e v

def supported {n : ℕ} (e : Edge n) : Prop :=
  e.1.1.val + e.1.2.val + 1 = n

def lower {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨i.val, by have := i.isLt; omega⟩

def nestedEdge {m : ℕ} (i : Fin m) : Edge (2*m) :=
  ⟨(lower i, (lower i).rev), by
    have hi := i.isLt
    change i.val < ((lower i).rev).val
    rw [Fin.val_rev]
    change i.val < 2*m-(i.val+1)
    omega⟩

@[simp] theorem nestedEdge_left {m : ℕ} (i : Fin m) : (nestedEdge i).1.1.val = i.val := rfl

@[simp] theorem nestedEdge_right {m : ℕ} (i : Fin m) :
    (nestedEdge i).1.2.val = 2*m-1-i.val := by
  change ((lower i).rev).val = _
  rw [Fin.val_rev]
  change 2*m-(i.val+1) = _
  omega

def nested (m : ℕ) : Finset (Edge (2*m)) := univ.image nestedEdge

theorem nestedEdge_injective (m : ℕ) : Function.Injective (nestedEdge (m := m)) := by
  intro i j h
  exact Fin.ext (congrArg (fun e : Edge (2*m) => e.1.1.val) h)

theorem nested_support {m : ℕ} {e : Edge (2*m)} (he : e ∈ nested m) : supported e := by
  obtain ⟨i,-,rfl⟩ := mem_image.mp he
  have hi := i.isLt
  simp only [supported, nestedEdge_left, nestedEdge_right]
  omega

theorem supported_mem_nested {m : ℕ} {e : Edge (2*m)} (he : supported e) : e ∈ nested m := by
  have h := e.prop
  change e.1.1.val < e.1.2.val at h
  change e.1.1.val + e.1.2.val + 1 = 2*m at he
  let i : Fin m := ⟨e.1.1.val, by omega⟩
  apply mem_image.mpr
  refine ⟨i,mem_univ _,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext rfl
  · apply Fin.ext
    rw [nestedEdge_right]
    change 2*m-1-e.1.1.val = e.1.2.val
    omega

theorem nested_incident_unique {m : ℕ} {e f : Edge (2*m)} {v : Fin (2*m)}
    (he : e ∈ nested m) (hf : f ∈ nested m) (hev : incident e v) (hfv : incident f v) : e = f := by
  obtain ⟨i,-,rfl⟩ := mem_image.mp he
  obtain ⟨j,-,rfl⟩ := mem_image.mp hf
  rcases hev with h | h <;> rcases hfv with h' | h'
  all_goals
    have h₁ := congrArg Fin.val h
    have h₂ := congrArg Fin.val h'
    simp only [nestedEdge_left,nestedEdge_right] at h₁ h₂
    have hi := i.isLt
    have hj := j.isLt
    have H : i.val = j.val := by omega
    rw [Fin.ext H]

theorem nested_perfect (m : ℕ) : perfect (nested m) := by
  intro v
  have hv := v.isLt
  by_cases h : v.val < m
  · let i : Fin m := ⟨v.val,h⟩
    have hi : nestedEdge i ∈ nested m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have he : incident (nestedEdge i) v := Or.inl (Fin.ext rfl)
    exact ⟨nestedEdge i,⟨hi,he⟩,fun e ⟨hf,hv⟩ => nested_incident_unique hf hi hv he⟩
  · let i : Fin m := ⟨2*m-1-v.val,by omega⟩
    have hi : nestedEdge i ∈ nested m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have he : incident (nestedEdge i) v := by
      right; apply Fin.ext; rw [nestedEdge_right]; change 2*m-1-(2*m-1-v.val) = v.val; omega
    exact ⟨nestedEdge i,⟨hi,he⟩,fun e ⟨hf,hv⟩ => nested_incident_unique hf hi hv he⟩

theorem eq_nested_of_perfect_supported {m : ℕ} {M : Finset (Edge (2*m))}
    (hM : perfect M) (h : ∀ e ∈ M, supported e) : M = nested m := by
  have hm : M ⊆ nested m := fun e he => supported_mem_nested (h e he)
  apply Finset.Subset.antisymm hm
  intro e he
  obtain ⟨f,⟨hf,hfv⟩,-⟩ := hM e.1.1
  rw [← nested_incident_unique (hm hf) he hfv (Or.inl rfl)]
  exact hf

abbrev crosses {n : ℕ} (e f : Edge n) : Prop :=
  e.1.1 < f.1.1 ∧ f.1.1 < e.1.2 ∧ e.1.2 < f.1.2

def crossPair {n : ℕ} (P : Finset (Edge n)) : Prop :=
  ∃ e ∈ P, ∃ f ∈ P, crosses e f

noncomputable def matchingSign {R : Type*} [Ring R] {n : ℕ} (M : Finset (Edge n)) : R :=
  (-1 : R) ^ ((M.powersetCard 2).filter crossPair).card

theorem nested_sign {R : Type*} [Ring R] (m : ℕ) : matchingSign (R := R) (nested m) = 1 := by
  have hEmpty : ((nested m).powersetCard 2).filter crossPair = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hp, e,he,f,hf,hcross⟩ := mem_filter.mp hP
    have hp' := (mem_powersetCard.mp hp).1
    obtain ⟨i,-,rfl⟩ := mem_image.mp (hp' he)
    obtain ⟨j,-,rfl⟩ := mem_image.mp (hp' hf)
    have h1 : i.val < j.val := hcross.1
    have h2 := hcross.2.2
    change (nestedEdge i).1.2.val < (nestedEdge j).1.2.val at h2
    rw [nestedEdge_right,nestedEdge_right] at h2
    omega
  simp [matchingSign,hEmpty]

noncomputable def kernel {R : Type*} [Field R] {n : ℕ} (e : Edge n) : R :=
  if supported e then - (((e.1.1.val + 1 : ℕ) : R)⁻¹) else 0

theorem nested_prod {R : Type*} [Field R] (m : ℕ) :
    (∏ e ∈ nested m, kernel (R := R) e) = (-1 : R)^m / (m.factorial : R) := by
  classical
  unfold nested
  rw [prod_image (fun a _ b _ h => nestedEdge_injective m h)]
  have h (i : Fin m) : kernel (R := R) (nestedEdge i) =
      (-1 : R) * (((i.val + 1 : ℕ) : R)⁻¹) := by
    have hp := nested_support (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    simp [kernel,hp]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_inv_distrib,
    div_eq_mul_inv]
  congr 2
  norm_cast
  rw [Nat.factorial_eq_prod_range_add_one]
  exact congrArg (fun x : ℕ => (x : R)) (Fin.prod_univ_eq_prod_range (fun i : ℕ => i+1) m)

noncomputable def expansion {R : Type*} [CommRing R] {n : ℕ} (A : Edge n → R) : R :=
  ∑ M ∈ (univ : Finset (Finset (Edge n))).filter perfect,
    matchingSign M * ∏ e ∈ M, A e

theorem antidiagonal_sum {R : Type*} [Field R] (m : ℕ) :
    expansion (kernel (R := R) (n := 2*m)) = (-1 : R)^m / (m.factorial : R) := by
  classical
  unfold expansion
  rw [Finset.sum_eq_single (nested m)]
  · rw [nested_sign,one_mul,nested_prod]
  · intro M hM hN
    have hp := (mem_filter.mp hM).2
    obtain ⟨e,he,hn⟩ : ∃ e ∈ M, ¬supported e := by
      by_contra! h
      exact hN (eq_nested_of_perfect_supported hp h)
    rw [Finset.prod_eq_zero he (by simp [kernel,hn]),mul_zero]
  · intro h
    exact (h (mem_filter.mpr ⟨mem_univ _,nested_perfect m⟩)).elim


end GlynnAntiDiagonal
