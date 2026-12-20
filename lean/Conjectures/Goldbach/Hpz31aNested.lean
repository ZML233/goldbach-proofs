import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset

theorem Conjectures.Goldbach.Hpz31aNested : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (k l : ℕ),
      (∀ x ∈ L, ∀ y ∈ L, x < y → ∀ z ∈ R, (x,z) ∈ E → (y,z) ∈ E) →
      let N := fun (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) =>
        (((L.powersetCard i) ×ˢ (R.powersetCard j)).filter
          (fun z => Disjoint E (z.1 ×ˢ z.2))).card
      N L R E (k+1) l = ∑ x ∈ L,
        Nat.choose (L.filter fun y => y < x).card k *
        Nat.choose (R.filter fun z => (x,z) ∉ E).card l) := by
  classical
  intro L R E k l hn
  let T (x : ℕ) := ((L.filter (fun y => y < x)).powersetCard k) ×ˢ
    ((R.filter (fun z => (x,z) ∉ E)).powersetCard l)
  have hc : (L.sigma (fun x => T x) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ)).card =
      ∑ x ∈ L, Nat.choose (L.filter fun y => y < x).card k *
        Nat.choose (R.filter fun z => (x,z) ∉ E).card l := by
    simp only [card_sigma, T, card_product, card_powersetCard]
  dsimp only
  rw [← hc]
  symm
  refine card_bij (fun z _ => (insert z.1 z.2.1, z.2.2)) ?_ ?_ ?_
  · rintro ⟨x,A,B⟩ h
    simp only [mem_sigma,T,mem_product,mem_powersetCard] at h
    obtain ⟨hx,⟨ha,hk⟩,hb,hl⟩ := h
    have hnx : x ∉ A := fun h => (lt_irrefl x) (mem_filter.mp (ha h)).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
      mem_powersetCard.mpr ⟨?_,hl⟩⟩, disjoint_left.mpr ?_⟩
    · exact insert_subset hx (ha.trans (filter_subset _ _))
    · rw [card_insert_of_notMem hnx,hk]
    · exact hb.trans (filter_subset _ _)
    · rintro ⟨y,z⟩ he hyz
      obtain ⟨hy,hz⟩ := mem_product.mp hyz
      obtain ⟨hzr,hno⟩ := mem_filter.mp (hb hz)
      rcases mem_insert.mp hy with hxy|hy
      · change y = x at hxy
        subst y
        exact hno he
      · obtain ⟨hyl,hlt⟩ := mem_filter.mp (ha hy)
        exact hno (hn _ hyl _ hx hlt _ hzr he)
  · rintro ⟨x,A,B⟩ h ⟨y,C,D⟩ g e
    simp only [mem_sigma,T,mem_product,mem_powersetCard] at h g
    simp only [Prod.mk.injEq] at e
    obtain ⟨he,hbd⟩ := e
    have le : ∀ (u v : ℕ) (I J : Finset ℕ), insert u I = insert v J →
        J ⊆ L.filter (fun t => t < v) → u ≤ v := by
      intro u v I J eq hj
      have hu : u ∈ insert v J := eq ▸ mem_insert_self u I
      exact (mem_insert.mp hu).elim le_of_eq (fun h => (mem_filter.mp (hj h)).2.le)
    have hxy := le_antisymm (le x y A C he g.2.1.1) (le y x C A he.symm h.2.1.1)
    subst y
    have h1 : x ∉ A := fun a => lt_irrefl _ (mem_filter.mp (h.2.1.1 a)).2
    have h2 : x ∉ C := fun a => lt_irrefl _ (mem_filter.mp (g.2.1.1 a)).2
    have he' := congrArg (fun s : Finset ℕ => s.erase x) he
    simp only [erase_insert h1, erase_insert h2] at he'
    subst C
    subst D
    rfl
  · rintro ⟨A,B⟩ h
    simp only [mem_filter,mem_product,mem_powersetCard] at h
    obtain ⟨⟨⟨ha,hk⟩,hb,hl⟩,hd⟩ := h
    have hne : A.Nonempty := card_pos.mp (by omega)
    let x := A.max' hne
    have hx : x ∈ A := A.max'_mem hne
    refine ⟨⟨x,A.erase x,B⟩,?_,?_⟩
    · simp only [mem_sigma,T,mem_product,mem_powersetCard]
      refine ⟨ha hx, ⟨?_,?_⟩, ?_,hl⟩
      · intro y hy
        exact mem_filter.mpr ⟨ha (mem_of_mem_erase hy), lt_max'_of_mem_erase_max' A hne hy⟩
      · rw [card_erase_of_mem hx,hk,Nat.add_sub_cancel]
      · intro z hz
        exact mem_filter.mpr ⟨hb hz, fun he => disjoint_left.mp hd he (mem_product.mpr ⟨hx,hz⟩)⟩
    · exact Prod.ext (insert_erase hx) rfl
