import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
open scoped BigOperators

private theorem pair_image_le (Y : Finset ℤ) (f : ℤ → ℤ) (cost : ℤ → ℤ)
    (h : ∀ i, 0 ≤ cost i) :
    (∑ i ∈ Y.image f, cost i) ≤ ∑ x ∈ Y, cost (f x) := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert x Y hx ih =>
    rw [Finset.image_insert, Finset.sum_insert hx]
    by_cases hmem : f x ∈ Y.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [h (f x)]
    · rw [Finset.sum_insert hmem]
      linarith

theorem Conjectures.Goldbach.Hpp18vRepairPairs : by
  classical
  exact
    ∀ (X I : Finset ℤ) (F : ℤ → Finset ℤ) (c s : ℤ → ℕ),
      (∀ i ∈ I, F i ⊆ X ∧ (F i).card ≤ 2) →
      (∀ x ∈ X, (∃ i ∈ I, x ∈ F i ∧ c i = s x) ∧ (∀ i ∈ I, x ∈ F i → s x ≤ c i)) →
      let ok := fun J : Finset ℤ => J ⊆ I ∧ (∀ i ∈ J, (F i).card = 2) ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)
      let save := fun J : Finset ℤ => ∑ i ∈ J, ((∑ x ∈ F i, (s x : ℤ)) - c i)
      let fee := fun U : Finset ℤ => ∑ i ∈ U, (c i : ℤ)
      ∃ U ⊆ I, U.biUnion F = X ∧ (∀ V ⊆ I, V.biUnion F = X → fee U ≤ fee V) ∧
        ∃ J, ok J ∧ (∀ K, ok K → save K ≤ save J) ∧ fee U + save J = ∑ x ∈ X, (s x : ℤ)
:= by
  intro X I F c s hF hmin
  dsimp only
  let ok := fun J : Finset ℤ => J ⊆ I ∧ (∀ i ∈ J, (F i).card = 2) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)
  let g := fun x => (s x : ℤ)
  let d := fun i => (c i : ℤ)
  let tot := fun Z : Finset ℤ => ∑ x ∈ Z, g x
  let fee := fun V : Finset ℤ => ∑ i ∈ V, d i
  let save := fun J : Finset ℤ => ∑ i ∈ J, (tot (F i) - d i)
  have Icov : I.biUnion F = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      exact (hF i hi).1 hxi
    · intro hx
      obtain ⟨i,hi,hxi,_⟩ := (hmin x hx).1
      exact Finset.mem_biUnion.mpr ⟨i,hi,hxi⟩
  let V := I.powerset.filter (fun U => U.biUnion F = X)
  have Vnon : V.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Icov⟩⟩
  obtain ⟨U,hU,hUmin⟩ := Finset.exists_min_image V fee Vnon
  obtain ⟨hUi,hUc⟩ := Finset.mem_filter.mp hU
  have hUI := Finset.mem_powerset.mp hUi
  have fmin (C : Finset ℤ) (hCI : C ⊆ I) (hC : C.biUnion F = X) : fee U ≤ fee C :=
    hUmin C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCI,hC⟩)
  let K := I.powerset.filter ok
  have Knon : K.Nonempty := ⟨∅, by simp [K,ok]⟩
  obtain ⟨J,hJ0,hJmax⟩ := Finset.exists_max_image K save Knon
  have hJ : ok J := (Finset.mem_filter.mp hJ0).2
  have smax (C : Finset ℤ) (hC : ok C) : save C ≤ save J :=
    hJmax C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1,hC⟩)
  refine ⟨U,hUI,hUc,fmin,J,hJ,smax,?_⟩
  change fee U + save J = tot X
  apply le_antisymm
  · let pick := fun x : ℤ => if hx : x ∈ X then Classical.choose ((hmin x hx).1) else 0
    have hpick (x : ℤ) (hx : x ∈ X) : pick x ∈ I ∧ x ∈ F (pick x) ∧ d (pick x) = g x := by
      simp only [pick,dite_eq_left hx]
      obtain ⟨a,b,h⟩ := Classical.choose_spec ((hmin x hx).1)
      exact ⟨a,b,by change (c _ : ℤ) = (s x : ℤ); exact_mod_cast h⟩
    let Y := X \ J.biUnion F
    let C := J ∪ Y.image pick
    have hCI : C ⊆ I := by
      apply Finset.union_subset hJ.1
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact (hpick x (Finset.mem_sdiff.mp hx).1).1
    have hC : C.biUnion F = X := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
        exact (hF i (hCI hi)).1 hxi
      · intro hx
        by_cases h : x ∈ J.biUnion F
        · obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_union_left _ hi,hxi⟩
        · exact Finset.mem_biUnion.mpr ⟨pick x,Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩,rfl⟩),(hpick x hx).2.1⟩
    have hfee : fee C ≤ fee J + ∑ x ∈ Y, g x := by
      have hCfee : fee C ≤ fee J + fee (Y.image pick) := by
        have he : fee C + fee (J ∩ Y.image pick) = fee J + fee (Y.image pick) :=
          Finset.sum_union_inter
        have hnon : 0 ≤ fee (J ∩ Y.image pick) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        linarith
      have hYfee : fee (Y.image pick) ≤ ∑ x ∈ Y, g x := by
        refine (pair_image_le Y pick d (fun i => Int.natCast_nonneg _)).trans_eq ?_
        exact Finset.sum_congr rfl (fun x hx => (hpick x (Finset.mem_sdiff.mp hx).1).2.2)
      linarith
    have hjSub : J.biUnion F ⊆ X := by
      intro x hx
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      exact (hF i (hJ.1 hi)).1 hxi
    have hjPair : (↑J : Set ℤ).PairwiseDisjoint F := by
      intro i hi j hj hne
      exact hJ.2.2 i hi j hj hne
    have hsum : tot (J.biUnion F) = ∑ i ∈ J, tot (F i) := Finset.sum_biUnion hjPair
    have hsave : save J = (∑ i ∈ J, tot (F i)) - fee J := Finset.sum_sub_distrib _ _
    have ht : (∑ x ∈ Y, g x) + tot (J.biUnion F) = tot X := Finset.sum_sdiff hjSub
    linarith [fmin C hCI hC]
  · have howner (x : ℤ) (hx : x ∈ X) : ∃ i ∈ U, x ∈ F i :=
      Finset.mem_biUnion.mp (hUc.symm ▸ hx)
    let owner := fun x : ℤ => if hx : x ∈ X then Classical.choose (howner x hx) else 0
    have ho (x : ℤ) (hx : x ∈ X) : owner x ∈ U ∧ x ∈ F (owner x) := by
      simpa only [owner,dite_eq_left hx] using Classical.choose_spec (howner x hx)
    let G := fun i => X.filter (fun x => owner x = i)
    have Gsub (i : ℤ) : G i ⊆ F i := by
      intro x hx
      obtain ⟨hxX,e⟩ := Finset.mem_filter.mp hx
      exact e ▸ (ho x hxX).2
    have Gdis : (↑U : Set ℤ).PairwiseDisjoint G := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
    have Gcov : U.biUnion G = X := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hxi).1
      · intro hx
        exact Finset.mem_biUnion.mpr ⟨owner x,(ho x hx).1,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    let J' := U.filter (fun i => (G i).card = 2)
    have Jsub : J' ⊆ U := Finset.filter_subset _ _
    have Gfull (i : ℤ) (hi : i ∈ J') : G i = F i :=
      Finset.eq_of_subset_of_card_le (Gsub i) ((hF i (hUI (Jsub hi))).2.trans_eq
        (Finset.mem_filter.mp hi).2.symm)
    have J'ok : ok J' := ⟨Jsub.trans hUI,
      fun i hi => (Gfull i hi) ▸ (Finset.mem_filter.mp hi).2,
      fun i hi j hj hne => (Gfull i hi) ▸ (Gfull j hj) ▸ Gdis (Jsub hi) (Jsub hj) hne⟩
    have Gother (i : ℤ) (hi : i ∈ U) (hm : i ∉ J') : tot (G i) ≤ d i := by
      have hcard : (G i).card ≤ 2 := (Finset.card_le_card (Gsub i)).trans (hF i (hUI hi)).2
      have hn : (G i).card ≠ 2 := fun e => hm (Finset.mem_filter.mpr ⟨hi,e⟩)
      by_cases he : (G i).card = 0
      · have he' := Finset.card_eq_zero.mp he
        simp [tot,he',d]
      · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (by omega : (G i).card = 1)
        have hg : x ∈ G i := by rw [hx]; simp
        have hix := Gsub i hg
        have hxX := (hF i (hUI hi)).1 hix
        have hh := (hmin x hxX).2 i (hUI hi) hix
        simpa [tot,hx,g,d] using (show (s x : ℤ) ≤ c i by exact_mod_cast hh)
    have heq : (∑ i ∈ U, (tot (G i) - d i)) = tot X - fee U := by
      rw [Finset.sum_sub_distrib]
      have hsum : tot X = ∑ i ∈ U, tot (G i) := by
        rw [← Gcov]
        exact Finset.sum_biUnion Gdis
      rw [hsum]
    have hle : (∑ i ∈ U, (tot (G i) - d i)) ≤ save J' := by
      unfold save J'
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : (G i).card = 2
      · have hg := Gfull i (Finset.mem_filter.mpr ⟨hi,h⟩)
        have hf : (F i).card = 2 := hg ▸ h
        simp [hg,hf]
      · simp only [h,ite_false]
        exact sub_nonpos.mpr (Gother i hi (fun hm => h (Finset.mem_filter.mp hm).2))
    linarith [smax J' J'ok]

