import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.GlynnPfaffMatching

open Finset
open scoped BigOperators

namespace StarterCofactor

open GlynnAntiDiagonal

def consecutive {n : ℕ} (e : Edge n) : Prop := e.1.2.val = e.1.1.val + 1

def pathEdge {m : ℕ} (i : Fin m) : Edge (m*2) :=
  ⟨(⟨i.val*2,by have := i.isLt; omega⟩,⟨i.val*2+1,by have := i.isLt; omega⟩),by simp⟩

@[simp] theorem pathEdge_left {m : ℕ} (i : Fin m) : (pathEdge i).1.1.val = i.val*2 := rfl
@[simp] theorem pathEdge_right {m : ℕ} (i : Fin m) : (pathEdge i).1.2.val = i.val*2+1 := rfl

noncomputable def pathMatching (m : ℕ) : Finset (Edge (m*2)) := univ.image pathEdge

private theorem pathEdge_inj {m : ℕ} : Function.Injective (pathEdge (m := m)) := by
  intro i j h
  have he := congrArg (fun e : Edge (m*2) => e.val.1.val) h
  simp only [pathEdge_left] at he
  exact Fin.ext (by omega)

theorem consecutive_path {m : ℕ} {e : Edge (m*2)} (he : e ∈ pathMatching m) :
    consecutive e := by
  rcases mem_image.mp he with ⟨i,_,rfl⟩
  rfl

theorem pathPerfect (m : ℕ) : perfect (pathMatching m) := by
  intro v
  let i : Fin m := ⟨v.val / 2, by have := v.isLt; omega⟩
  have h : incident (pathEdge i) v := by
    unfold incident
    by_cases hv : v.val % 2 = 0
    · exact Or.inl (Fin.ext (by simp [i]; omega))
    · exact Or.inr (Fin.ext (by simp [i]; omega))
  refine ⟨pathEdge i,⟨mem_image.mpr ⟨i, mem_univ _,rfl⟩,h⟩,?_⟩
  intro e ⟨he,hv⟩
  obtain ⟨j,-,rfl⟩ := mem_image.mp he
  have eq : j.val = i.val := by
    rcases hv with hn | hn <;>
      have heq := congrArg Fin.val hn <;>
      simp only [pathEdge_left, pathEdge_right] at heq <;>
      dsimp [i] <;> omega
  rw [Fin.ext eq]

theorem forced_path_edge {m : ℕ} {M : Finset (Edge (m*2))} (hm : perfect M)
    (hh : ∀ e ∈ M, consecutive e) :
    ∀ k (hk : k < m), pathEdge ⟨k,hk⟩ ∈ M := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let i : Fin m := ⟨k,hk⟩
    let v := (pathEdge i).val.1
    obtain ⟨e,⟨he,hev⟩,hu⟩ := hm v
    have hd := hh e he
    rcases hev with hl | hr
    · have hright : e.val.2 = (pathEdge i).val.2 := by
        apply Fin.ext
        have hl' := congrArg Fin.val hl
        unfold consecutive at hd
        simp only [v, pathEdge_left, i] at hl'
        simp only [pathEdge_right, i]
        omega
      have eq : e = pathEdge i := Subtype.ext (Prod.ext hl hright)
      exact eq ▸ he
    · have hr' := congrArg Fin.val hr
      simp only [v,pathEdge_left,i] at hr'
      unfold consecutive at hd
      have hkpos : 0 < k := by omega
      let j : Fin m := ⟨k-1,by omega⟩
      have hj : pathEdge j ∈ M := ih (k-1) (by omega) j.prop
      let u := (pathEdge j).val.2
      have eu : e.val.1 = u := Fin.ext (by simp [u,j]; omega)
      obtain ⟨f,-,hf⟩ := hm u
      have eq : e = pathEdge j := (hf e ⟨he,Or.inl eu⟩).trans
        (hf (pathEdge j) ⟨hj,Or.inr rfl⟩).symm
      rw [eq, pathEdge_right] at hr'
      simp [j] at hr'
      exfalso
      omega

theorem eq_path {m : ℕ} {M : Finset (Edge (m*2))} (hm : perfect M)
    (hh : ∀ e ∈ M, consecutive e) : M = pathMatching m := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨i,-,rfl⟩ := mem_image.mp he
    exact forced_path_edge hm hh i.val i.prop
  · rw [GlynnPfaffMatching.perfect_card hm, GlynnPfaffMatching.perfect_card (pathPerfect m)]

theorem pathSign {m : ℕ} {R : Type*} [CommRing R] :
    matchingSign (R := R) (pathMatching m) = 1 := by
  classical
  have h : ((pathMatching m).powersetCard 2).filter crossPair = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hp,e,he,f,hf,hcross⟩ := mem_filter.mp hP
    have hh := consecutive_path ((mem_powersetCard.mp hp).1 he)
    have h₀ : e.val.1.val < f.val.1.val := hcross.1
    have h₁ : f.val.1.val < e.val.2.val := hcross.2.1
    unfold consecutive at hh
    omega
  simp [matchingSign,h]

noncomputable def pathWeight {n : ℕ} {R : Type*} [CommRing R] (e : Edge n) : R := by
  classical
  exact if consecutive e then 1 else 0

theorem path_expansion {m : ℕ} {R : Type*} [CommRing R] :
    expansion (R := R) (n := m*2) pathWeight = 1 := by
  classical
  unfold expansion
  rw [Finset.sum_eq_single (pathMatching m)]
  · rw [pathSign,one_mul]
    exact prod_eq_one fun e he => by simp [pathWeight,consecutive_path he]
  · intro M hM hNe
    obtain ⟨e,he,hn⟩ : ∃ e ∈ M, ¬ consecutive e := by
      by_contra! h
      exact hNe (eq_path (mem_filter.mp hM).2 h)
    rw [Finset.prod_eq_zero he (by simp [pathWeight,hn]),mul_zero]
  · intro h
    exact (h (mem_filter.mpr ⟨mem_univ _,pathPerfect m⟩)).elim


end StarterCofactor
