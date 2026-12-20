import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz36sSparse : (by
  classical
  exact
    ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ) (f : ℕ → ℕ) (k b : ℕ),
      (∀ i ∈ I, (P i).card ≤ k) →
      ∃ S ⊆ I, S.card ≤ (∑ j ∈ Finset.range (b+1), k^j) ∧
        ∀ D : Finset ℕ, D.card ≤ b →
          (S.filter (fun i => Disjoint (P i) D)).sup f =
          (I.filter (fun i => Disjoint (P i) D)).sup f) := by
  classical
  intro I P f k b
  induction b using Nat.strong_induction_on generalizing I with
  | ind b ih =>
    intro hk
    rcases I.eq_empty_or_nonempty with he|he
    · subst I
      exact ⟨∅, Subset.rfl, by simp, fun _ _ => rfl⟩
    obtain ⟨a,ha,hm⟩ := exists_max_image I f he
    let J := fun x => I.filter (fun i => x ∉ P i)
    have recu (x : ℕ) : ∃ T ⊆ J x, T.card ≤ (∑ j ∈ range b, k^j) ∧
        ∀ D : Finset ℕ, D.card < b →
          (T.filter (fun i => Disjoint (P i) D)).sup f =
          ((J x).filter (fun i => Disjoint (P i) D)).sup f := by
      cases b with
      | zero => exact ⟨∅,empty_subset _,by simp,fun _ h => by omega⟩
      | succ b =>
        obtain ⟨T,ht,hc,hd⟩ := ih b (by omega) (J x) (fun i hi => hk i (mem_filter.mp hi).1)
        exact ⟨T,ht,hc,fun D h => hd D (by omega)⟩
    choose T ht hc hd using recu
    let S := insert a ((P a).biUnion T)
    have sub : S ⊆ I := insert_subset ha (biUnion_subset.mpr
      fun x _ => (ht x).trans (filter_subset _ _))
    refine ⟨S,sub,?_,?_⟩
    · have hv : ((P a).biUnion T).card ≤ k * (∑ j ∈ range b, k^j) :=
        card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun x _ => hc x)).trans
          (Nat.mul_le_mul_right _ (hk a ha)))
      rw [sum_range_succ',pow_zero,show (∑ j ∈ range b, k^(j+1)) =
        k * (∑ j ∈ range b, k^j) by simp [mul_sum,pow_succ']]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hv _)
    intro D hD
    refine le_antisymm (sup_mono (filter_subset_filter _ sub)) (Finset.sup_le ?_)
    intro i hi
    obtain ⟨hi,hiD⟩ := mem_filter.mp hi
    by_cases h : Disjoint (P a) D
    · exact (hm i hi).trans (le_sup (f:=f) (mem_filter.mpr ⟨mem_insert_self _ _,h⟩))
    obtain ⟨x,hx,hxd⟩ := not_disjoint_iff.mp h
    have he := hd x (D.erase x) (by have := card_erase_add_one hxd;omega)
    have hu : f i ≤ ((J x).filter (fun j => Disjoint (P j) (D.erase x))).sup f :=
      le_sup (f:=f) (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,fun hxi =>
        disjoint_left.mp hiD hxi hxd⟩,hiD.mono_right (erase_subset _ _)⟩)
    rw [← he] at hu
    apply hu.trans
    apply sup_mono
    intro j hj
    obtain ⟨hj,hjd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,hj⟩),disjoint_left.mpr ?_⟩
    intro y hy hyD
    exact disjoint_left.mp hjd hy (mem_erase.mpr ⟨fun eq => (mem_filter.mp (ht x hj)).2
      (eq ▸ hy),hyD⟩)
