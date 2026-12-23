import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset
variable {r k m d : ℕ} {P : Finset ℕ}

private theorem split_extend {A : Type} [Fintype A] (e : A ↪ Fin k)
    (hd : d = k - Fintype.card A) :
    ∃ f : A ⊕ Fin d ≃ Fin k, ∀ i, f (.inl i) = e i := by
  have hc : Fintype.card (Fin d) = Fintype.card {x // x ∉ Set.range e} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (· ∈ Set.range e),
      Fintype.card_range e, Fintype.card_fin, hd]
  let p := Equiv.ofInjective e e.injective
  let q := Fintype.equivOfCardEq hc
  exact ⟨(Equiv.sumCongr p q).trans (Equiv.sumCompl (· ∈ Set.range e)), fun _ => rfl⟩

private theorem split_arrange {v : Fin k → Lab r} (hv : witness v m) :
    3*m ≤ k ∧ ∃ e : Layout m (k-3*m) ≃ Fin k, arranged (v ∘ e) := by
  obtain ⟨u, hu, hv⟩ := hv
  unfold freq at hu
  unfold neigh at hv
  rw [two_mul, ← Fintype.card_fin m, ← Fintype.card_sum] at hu
  rw [← Fintype.card_fin m] at hv
  obtain ⟨a, ha⟩ := Function.Embedding.exists_of_card_le_finset hu
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset hv
  have ha' (i) : v (a i) = u := (mem_filter.mp (ha ⟨i, rfl⟩)).2
  have hb' (j) : touch u (v (b j)) ≠ 0 := (mem_filter.mp (hb ⟨j, rfl⟩)).2
  have hne (i j) : a i ≠ b j := by
    intro he
    apply hb' j
    rw [← he, ha', touch, CharTwo.add_self_eq_zero]
  let e : ((Fin m ⊕ Fin m) ⊕ Fin m) ↪ Fin k :=
    ⟨Sum.elim a b, Sum.elim_injective.mpr ⟨a.injective, b.injective, hne⟩⟩
  have hc : Fintype.card ((Fin m ⊕ Fin m) ⊕ Fin m) = 3*m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h := Fintype.card_le_of_embedding e
  rw [hc, Fintype.card_fin] at h
  obtain ⟨f, hf⟩ := split_extend (d := k-3*m) e (by rw [hc])
  refine ⟨h, (Equiv.sumAssoc _ _ _).symm.trans f, u, ?_, ?_⟩
  · intro i
    change v (f (.inl (.inl i))) = u
    rw [hf]
    exact ha' i
  · intro j
    change touch u (v (f (.inl (.inr j)))) ≠ 0
    rw [hf]
    exact hb' j

private theorem split_reindex {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (v : J → Lab r) (q : J → ℕ) :
    word (v ∘ e) (q ∘ e) = word v q := by
  unfold word
  apply congrArg ch
  refine Fintype.sum_equiv e _ _ fun i => ?_
  apply congrArg (node (v (e i)) + ·)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private abbrev SplitBlocks (P : Finset ℕ) (m d : ℕ) :=
  Pick P d × Pick P m × Pick P m × Pick P m

private def split_join (b : SplitBlocks P m d) : Layout m d → ↥P :=
  lay b.2.2.1 b.2.2.2 b.2.1 b.1

private def split_cut (q : Layout m d ↪ ↥P) : SplitBlocks P m d :=
  open Function.Embedding in
  ⟨(inr.trans inr).trans q, (inl.trans inr).trans q,
   (inl.trans inl).trans q, (inr.trans inl).trans q⟩

private theorem split_restore (q : Layout m d ↪ ↥P) : split_join (split_cut q) = q := by
  funext i
  rcases i with (i | i) | (i | i) <;> rfl

private theorem split_sum (w : Layout m d → Lab r) (P : Finset ℕ) :
    (∑ q : Layout m d ↪ ↥P, word w fun i => (q i).val) =
      ∑ t : Pick P d, ∑ y : Pick P m, ∑ x : Pick P m, ∑ z : Pick P m,
        if Function.Injective (lay x z y t) then word w (fun i => (lay x z y t i).val) else 0 := by
  have hi : Function.Injective (split_cut (P := P) (m := m) (d := d)) := by
    intro q q' he
    have h := congrArg split_join he
    rw [split_restore, split_restore] at h
    exact Function.Embedding.ext fun i => congrFun h i
  let g := fun b : SplitBlocks P m d =>
    if Function.Injective (split_join b) then word w (fun i => (split_join b i).val) else 0
  trans ∑ b, g b
  · refine Fintype.sum_of_injective split_cut hi _ _ ?_ ?_
    · intro b hb
      exact ite_eq_right fun hinj => hb ⟨⟨split_join b, hinj⟩, rfl⟩
    · intro q
      unfold g
      rw [split_restore, ite_eq_left q.injective]
  · simp only [SplitBlocks, Fintype.sum_prod_type]
    rfl

theorem split_word {v : Fin k → Lab r} (hv : witness v m) (n : ℕ) :
    3*m ≤ k ∧ ∃ w : Layout m (k-3*m) → Lab r, arranged w ∧
      (∑ q : Pick (Q n) k, word v fun i => (q i).val) =
       ∑ t : Pick (Q n) (k-3*m), ∑ y : Pick (Q n) m, ∑ x : Pick (Q n) m, ∑ z : Pick (Q n) m,
          if Function.Injective (lay x z y t) then word w (fun i => (lay x z y t i).val) else 0 := by
  obtain ⟨h, e, he⟩ := split_arrange hv
  refine ⟨h, v ∘ e, he, ?_⟩
  rw [← split_sum]
  refine Fintype.sum_equiv (e.symm.embeddingCongr (Equiv.refl ↥(Q n))) _ _ fun q => ?_
  exact (split_reindex e v (fun i => (q i).val)).symm

end BY
end
