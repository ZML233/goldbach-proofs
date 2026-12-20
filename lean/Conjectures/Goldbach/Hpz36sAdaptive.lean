import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz36sAdaptive : (by
  classical
  exact
    ∀ (I Q : Finset ℕ) (P : ℕ → Finset ℕ) (f : ℕ → ℕ) (b : ℕ),
      let ok := fun S : Finset ℕ => ∀ D ⊆ Q, D.card ≤ b → ∃ i ∈ S, Disjoint (P i) D
      let score := fun D : Finset ℕ => (I.filter (fun i => Disjoint (P i) D)).sup f
      ok I → ∃ D ⊆ Q, D.card ≤ b ∧ (∀ E ⊆ Q, E.card ≤ b → score D ≤ score E) ∧
        ∃ S ⊆ I, ok S ∧ (∀ i ∈ S, score D ≤ f i) ∧
          ∀ R ⊆ I, ok R → ∃ i ∈ R, f i ≤ score D) := by
  classical
  intro I Q P f b ok score h
  let C := Q.powerset.filter (fun D => D.card ≤ b)
  have hc : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨D,hd,hm⟩ := exists_min_image C score hc
  obtain ⟨hdq,hdb⟩ := mem_filter.mp hd
  have hd' := mem_powerset.mp hdq
  have hmin (E : Finset ℕ) (he : E ⊆ Q) (heb : E.card ≤ b) : score D ≤ score E :=
    hm E (mem_filter.mpr ⟨mem_powerset.mpr he,heb⟩)
  refine ⟨D,hd',hdb,hmin,I.filter (fun i => score D ≤ f i),filter_subset _ _,?_,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  · intro E he heb
    obtain ⟨i,hi,hdj⟩ := h E he heb
    obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup (I.filter fun j => Disjoint (P j) E)
      ⟨i,mem_filter.mpr ⟨hi,hdj⟩⟩ f
    have ha : score D ≤ f j := (hmin E he heb).trans_eq hj'
    exact ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,ha⟩,(mem_filter.mp hj).2⟩
  · intro R hr hR
    obtain ⟨i,hi,hh⟩ := hR D hd' hdb
    exact ⟨i, hi, Finset.le_sup (f := f) (s := I.filter fun i => Disjoint (P i) D)
      (mem_filter.mpr ⟨hr hi,hh⟩)⟩
