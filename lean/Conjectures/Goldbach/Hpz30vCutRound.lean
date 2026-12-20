import Mathlib


theorem Conjectures.Goldbach.Hpz30vCutRound : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      Disjoint A P → Disjoint B Q →
      let E : ℕ → Finset (ℕ × ℕ) := fun t : ℕ => ((A ∪ P) ×ˢ (B ∪ Q)).filter (fun z => z.1 + z.2 = t)
      let cuts : ℕ → Finset (Finset ℕ × Finset ℕ) := fun t : ℕ => (P.powerset ×ˢ Q.powerset).filter (fun z : Finset ℕ × Finset ℕ =>
        ∀ e : ℕ × ℕ, e ∈ E t → (e.1 ∈ z.1 ∨ e.2 ∈ z.2) ∧ ¬ (e.1 ∈ z.1 ∧ e.2 ∈ z.2))
      ∀ (u v : ℕ → ℕ) (r D : ℕ), 0 < D →
      (∀ t ∈ M, (E t).card ≤ r) →
      (∀ t ∈ M, ∀ z ∈ cuts t, D ≤ (∑ p ∈ z.1, u p) + (∑ q ∈ z.2, v q)) →
      let X := P.filter (fun p => D ≤ r * u p)
      let Y := Q.filter (fun q => D ≤ r * v q)
      M ⊆ sums (A ∪ X) (B ∪ Y) ∧
        D * (X.card + Y.card) ≤ r * ((∑ p ∈ P, u p) + (∑ q ∈ Q, v q))) := by
  classical
  intro A B P Q M sums hM hAP hBQ E cuts u v r D hD hE hCut X Y
  have hfst (t : ℕ) : Set.InjOn Prod.fst (E t : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have he₁ := (Finset.mem_filter.mp ha).2
    have he₂ := (Finset.mem_filter.mp hb).2
    exact Prod.ext h (by omega)
  have hsnd (t : ℕ) : Set.InjOn Prod.snd (E t : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have he₁ := (Finset.mem_filter.mp ha).2
    have he₂ := (Finset.mem_filter.mp hb).2
    exact Prod.ext (by omega) h
  constructor
  · intro t ht
    by_contra hmiss
    let sel (e : ℕ × ℕ) := e.1 ∉ A ∪ X
    let EL := (E t).filter sel
    let ER := (E t).filter (fun e => ¬ sel e)
    let L := EL.image Prod.fst
    let R := ER.image Prod.snd
    have hLS (e : ℕ × ℕ) (he : e ∈ E t) (h : sel e) : e.1 ∈ P ∧ r * u e.1 < D := by
      have heU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have hA : e.1 ∉ A := fun he' => h (Finset.mem_union_left _ he')
      have hp : e.1 ∈ P := (Finset.mem_union.mp heU).resolve_left hA
      refine ⟨hp, lt_of_not_ge ?_⟩
      exact fun hn => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hn⟩))
    have hRS (e : ℕ × ℕ) (he : e ∈ E t) (h : ¬ sel e) : e.2 ∈ Q ∧ r * v e.2 < D := by
      have hu : e.1 ∈ A ∪ X := Classical.byContradiction h
      have hv : e.2 ∉ B ∪ Y := by
        intro hv
        exact hmiss (Finset.mem_image.mpr
          ⟨e, Finset.mem_product.mpr ⟨hu,hv⟩, (Finset.mem_filter.mp he).2⟩)
      have heV := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
      have hB : e.2 ∉ B := fun he' => hv (Finset.mem_union_left _ he')
      have hq : e.2 ∈ Q := (Finset.mem_union.mp heV).resolve_left hB
      refine ⟨hq, lt_of_not_ge ?_⟩
      exact fun hn => hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hn⟩))
    have hLP : L ⊆ P := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      exact (hLS e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).1
    have hRQ : R ⊆ Q := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      exact (hRS e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).1
    have hlef (e : ℕ × ℕ) (he : e ∈ E t) : e.1 ∈ L ↔ sel e := by
      constructor
      · intro hh
        obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hh
        have hge : g = e := hfst t (Finset.mem_filter.mp hg).1 he heq
        exact hge ▸ (Finset.mem_filter.mp hg).2
      · intro hh
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, hh⟩)
    have hrig (e : ℕ × ℕ) (he : e ∈ E t) : e.2 ∈ R ↔ ¬ sel e := by
      constructor
      · intro hh
        obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hh
        have hge : g = e := hsnd t (Finset.mem_filter.mp hg).1 he heq
        exact hge ▸ (Finset.mem_filter.mp hg).2
      · intro hh
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, hh⟩)
    have hc : (L,R) ∈ cuts t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hLP, Finset.mem_powerset.mpr hRQ⟩, ?_⟩
      intro e he
      rw [hlef e he, hrig e he]
      tauto
    have hw := hCut t ht (L,R) hc
    change D ≤ (∑ p ∈ L, u p) + (∑ q ∈ R, v q) at hw
    have hEn : (E t).Nonempty := by
      by_contra hn
      have heq := Finset.not_nonempty_iff_eq_empty.mp hn
      have hz : D ≤ 0 := by simpa [L, R, EL, ER, heq] using hw
      omega
    let w (e : ℕ × ℕ) := if sel e then u e.1 else v e.2
    have hEq : (∑ p ∈ L, u p) + (∑ q ∈ R, v q) = ∑ e ∈ E t, w e := by
      change (∑ p ∈ EL.image Prod.fst, u p) + (∑ q ∈ ER.image Prod.snd, v q) = _
      have hIl : Set.InjOn Prod.fst (EL : Set (ℕ × ℕ)) :=
        (hfst t).mono (fun _ he => (Finset.mem_filter.mp he).1)
      have hIr : Set.InjOn Prod.snd (ER : Set (ℕ × ℕ)) :=
        (hsnd t).mono (fun _ he => (Finset.mem_filter.mp he).1)
      rw [Finset.sum_image hIl, Finset.sum_image hIr]
      change (∑ e ∈ (E t).filter sel, u e.1) +
        (∑ e ∈ (E t).filter (fun e => ¬ sel e), v e.2) = _
      rw [Finset.sum_filter sel (fun e => u e.1),
        Finset.sum_filter (fun e => ¬ sel e) (fun e => v e.2), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : sel e <;> simp [w, h]
    have hstrict : r * (∑ e ∈ E t, w e) < (E t).card * D := by
      rw [Finset.mul_sum]
      calc
        _ < ∑ _e ∈ E t, D := by
          apply Finset.sum_lt_sum_of_nonempty hEn
          intro e he
          by_cases h : sel e
          · simpa [w, h] using (hLS e he h).2
          · simpa [w, h] using (hRS e he h).2
        _ = _ := by simp
    rw [hEq] at hw
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left r hw))
      (hstrict.trans_le (Nat.mul_le_mul_right D (hE t ht)))
  · have hf (P : Finset ℕ) (u : ℕ → ℕ) :
        D * (P.filter (fun p => D ≤ r * u p)).card ≤ r * ∑ p ∈ P, u p := by
      let C := P.filter (fun p => D ≤ r * u p)
      calc
        D * C.card = ∑ _p ∈ C, D := by simp [Nat.mul_comm]
        _ ≤ ∑ p ∈ C, r * u p :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ P, r * u p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => Nat.zero_le _)
        _ = _ := (Finset.mul_sum ..).symm
    simp only [Nat.mul_add]
    exact Nat.add_le_add (hf P u) (hf Q v)

