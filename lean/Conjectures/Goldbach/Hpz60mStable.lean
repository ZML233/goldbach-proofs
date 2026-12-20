import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

open Finset

private def Valid (P N : Finset ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ S, e.1 ∈ P ∧ e.2 ∈ N ∧ e.1 < e.2) ∧
  (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f)

private def Stable (P N : Finset ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ N, x < y →
    ∃ e ∈ S, (e.1 = x ∧ e.2 ≤ y) ∨ (e.2 = y ∧ x ≤ e.1)

private def Short (P N : Finset ℕ) (p n : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ N, x < y → n-p ≤ y-x

private theorem forcedShort {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} {p n : ℕ}
    (hp : p ∈ P) (hn : n ∈ N) (hpn : p < n) (hshort : Short P N p n)
    (hv : Valid P N S) (hs : Stable P N S) : (p,n) ∈ S := by
  obtain ⟨e,he,h⟩ := hs p hp n hn hpn
  have hd := hv.1 e he
  have heMin := hshort e.1 hd.1 e.2 hd.2.1 hd.2.2
  have heq : e = (p,n) := by
    rcases h with h | h
    · exact Prod.ext h.1 (by simp only; omega)
    · exact Prod.ext (by simp only; omega) h.1
  exact heq ▸ he

private theorem eraseStable {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} {p n : ℕ}
    (hv : Valid P N S) (hs : Stable P N S) (he : (p,n) ∈ S) :
    Valid (P.erase p) (N.erase n) (S.erase (p,n)) ∧
      Stable (P.erase p) (N.erase n) (S.erase (p,n)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e h
    have he' := mem_of_mem_erase h
    have hh := hv.1 e he'
    have hne := ne_of_mem_erase h
    refine ⟨mem_erase.mpr ⟨?_,hh.1⟩,mem_erase.mpr ⟨?_,hh.2.1⟩,hh.2.2⟩
    · exact fun hd => hne (hv.2 e he' (p,n) he (Or.inl hd))
    · exact fun hd => hne (hv.2 e he' (p,n) he (Or.inr hd))
  · intro e h f hf hh
    exact hv.2 e (mem_of_mem_erase h) f (mem_of_mem_erase hf) hh
  · intro x hx y hy hxy
    obtain ⟨f,hf,h⟩ := hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    have hn' : f ≠ (p,n) := by
      intro hf'
      subst f
      exact h.elim (fun h' => (ne_of_mem_erase hx) h'.1.symm) (fun h' => (ne_of_mem_erase hy) h'.1.symm)
    exact ⟨f, mem_erase.mpr ⟨hn',hf⟩,h⟩

private theorem insertStable {P N : Finset ℕ} {R : Finset (ℕ × ℕ)} {p n : ℕ}
    (hp : p ∈ P) (hn : n ∈ N) (hpn : p < n) (hshort : Short P N p n)
    (hv : Valid (P.erase p) (N.erase n) R) (hs : Stable (P.erase p) (N.erase n) R) :
    Valid P N (insert (p,n) R) ∧ Stable P N (insert (p,n) R) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | heR
    · exact ⟨hp,hn,hpn⟩
    · have hh := hv.1 e heR
      exact ⟨mem_of_mem_erase hh.1,mem_of_mem_erase hh.2.1,hh.2.2⟩
  · intro e he f hf hh
    rcases mem_insert.mp he with he' | heR <;> rcases mem_insert.mp hf with hf' | hfR
    · exact he'.trans hf'.symm
    · subst e
      have h := hv.1 f hfR
      exact (hh.elim (fun q => (ne_of_mem_erase h.1) q.symm)
        (fun q => (ne_of_mem_erase h.2.1) q.symm)).elim
    · subst f
      have h := hv.1 e heR
      exact (hh.elim (ne_of_mem_erase h.1) (ne_of_mem_erase h.2.1)).elim
    · exact hv.2 e heR f hfR hh
  · intro x hx y hy hxy
    by_cases ex : x = p
    · subst x
      have hh := hshort p hp y hy hxy
      exact ⟨(p,n), mem_insert_self _ _, Or.inl ⟨rfl, by simp only; omega⟩⟩
    · by_cases ey : y = n
      · subst y
        have hh := hshort x hx n hn hxy
        exact ⟨(p,n),mem_insert_self _ _,Or.inr ⟨rfl,by simp only; omega⟩⟩
      · obtain ⟨e,he,h⟩ := hs x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) hxy
        exact ⟨e,mem_insert_of_mem he,h⟩

private theorem uniqueWithFuel (k : ℕ) :
    ∀ P N : Finset ℕ, P.card + N.card = k →
      ∃! S : Finset (ℕ × ℕ), Valid P N S ∧ Stable P N S := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P N hPN
    let E := (P.product N).filter (fun e => e.1 < e.2)
    by_cases hz : E.Nonempty
    · obtain ⟨e,he,hmin⟩ := exists_min_image E (fun e => e.2-e.1) hz
      let p := e.1
      let n := e.2
      have hmem := mem_product.mp (mem_filter.mp he).1
      have hp : p ∈ P := hmem.1
      have hn : n ∈ N := hmem.2
      have hpn : p < n := (mem_filter.mp he).2
      have hm : Short P N p n := by
        intro x hx y hy hxy
        exact hmin (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩)
      let P' := P.erase p
      let N' := N.erase n
      have hpCard : P'.card+1 = P.card := card_erase_add_one hp
      have hnCard : N'.card+1 = N.card := card_erase_add_one hn
      have hsmall : P'.card+N'.card < k := by omega
      obtain ⟨R,hR,hUnique⟩ := ih (P'.card+N'.card) hsmall P' N' rfl
      refine ⟨insert (p,n) R,insertStable hp hn hpn hm hR.1 hR.2,?_⟩
      intro W hW
      have hwe := forcedShort hp hn hpn hm hW.1 hW.2
      have heq := hUnique (W.erase (p,n)) (eraseStable hW.1 hW.2 hwe)
      rw [← heq, insert_erase hwe]
    · refine ⟨∅,⟨⟨by simp,by simp⟩,?_⟩,?_⟩
      · intro x hx y hy hxy
        exact (hz ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩).elim
      · intro S hS
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have h := hS.1.1 e he
        exact hz ⟨e,mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2⟩⟩


theorem Conjectures.Goldbach.Hpz60mStable : (by
  classical
  exact
    ∀ (P N : Finset ℕ), Disjoint P N →
      let valid := fun S : Finset (ℕ × ℕ) =>
        (∀ e ∈ S, e.1 ∈ P ∧ e.2 ∈ N ∧ e.1 < e.2) ∧
        (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
      let stable := fun S : Finset (ℕ × ℕ) =>
        ∀ x ∈ P, ∀ y ∈ N, x < y →
          ∃ e ∈ S, (e.1 = x ∧ e.2 ≤ y) ∨ (e.2 = y ∧ x ≤ e.1)
      ∃! S : Finset (ℕ × ℕ), valid S ∧ stable S) := by
  intro P N _
  exact uniqueWithFuel (P.card+N.card) P N rfl
