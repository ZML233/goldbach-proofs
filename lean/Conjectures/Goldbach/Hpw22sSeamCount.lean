import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

open scoped BigOperators

private theorem interUnion (L B R U : Finset ℕ) (h : U ⊆ L ∪ B ∪ R) :
    U ∩ L ∪ U ∩ B ∪ U ∩ R = U := by
  ext x
  have h' : x ∈ U → x ∈ L ∪ B ∪ R := fun hx => h hx
  simp only [Finset.mem_union, Finset.mem_inter] at h' ⊢
  tauto

private theorem projection {L B R A S C : Finset ℕ}
    (hlb : Disjoint L B) (hlr : Disjoint L R) (hbr : Disjoint B R)
    (ha : A ⊆ L) (hs : S ⊆ B) (hc : C ⊆ R) :
    ((A ∪ S ∪ C) ∩ L = A) ∧ ((A ∪ S ∪ C) ∩ B = S) ∧
    ((A ∪ S ∪ C) ∩ R = C) ∧ (A ∪ S ∪ C).card = A.card + S.card + C.card := by
  have hb := Finset.disjoint_left.mp hlb
  have hr := Finset.disjoint_left.mp hlr
  have hbr' := Finset.disjoint_left.mp hbr
  have hAS : Disjoint A S := Finset.disjoint_left.mpr (fun _ h₁ h₂ => hb (ha h₁) (hs h₂))
  have hASC : Disjoint (A ∪ S) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hcx
    rcases Finset.mem_union.mp hx with h | h
    · exact hr (ha h) (hc hcx)
    · exact hbr' (hs h) (hc hcx)
  refine ⟨?_, ?_, ?_, by rw [Finset.card_union_of_disjoint hASC, Finset.card_union_of_disjoint hAS]⟩
  all_goals
    ext x
    have h₁ : x ∈ A → x ∈ L := fun h => ha h
    have h₂ : x ∈ S → x ∈ B := fun h => hs h
    have h₃ : x ∈ C → x ∈ R := fun h => hc h
    have h₄ := @hb x
    have h₅ := @hr x
    have h₆ := @hbr' x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto

theorem Conjectures.Goldbach.Hpw22sSeamCount : (by
  classical
  exact
    ∀ (B : Finset ℕ),
      let ok := fun (W : Finset (Finset ℕ)) (T : Finset ℕ) => ∀ A ∈ W, ¬ A ⊆ T
      ∀ (L R : Finset ℕ) (F G : Finset (Finset ℕ)) (k : ℕ),
        Disjoint L B → Disjoint L R → Disjoint B R →
        (∀ A ∈ F, A ⊆ L ∪ B) → (∀ A ∈ G, A ⊆ R ∪ B) →
        let count := fun (X : Finset ℕ) (W : Finset (Finset ℕ)) (S : Finset ℕ) (j : ℕ) =>
          ((X.powersetCard j).filter (fun T => ok W (T ∪ S))).card
        (((L ∪ B ∪ R).powersetCard k).filter (ok (F ∪ G))).card =
          ∑ S ∈ B.powerset.filter (fun T => T.card ≤ k),
            ∑ j ∈ Finset.range (k - S.card + 1),
              count L F S j * count R G S (k - S.card - j)) := by
  classical
  intro B
  dsimp only
  intro L R F G k hlb hlr hbr hF hG
  let ok (W : Finset (Finset ℕ)) (U : Finset ℕ) := ∀ A ∈ W, ¬ A ⊆ U
  let Whole := ((L ∪ B ∪ R).powersetCard k).filter (ok (F ∪ G))
  let Bound := B.powerset.filter (fun S => S.card ≤ k)
  change Whole.card = _
  have hWhole {U} (h : U ∈ Whole) :
      U ⊆ L ∪ B ∪ R ∧ U.card = k ∧ ok (F ∪ G) U := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_powersetCard.mp h₁).1, (Finset.mem_powersetCard.mp h₁).2, h₂⟩
  have hsplit {U} (h : U ⊆ L ∪ B ∪ R) :
      (U ∩ L).card + (U ∩ B).card + (U ∩ R).card = U.card := by
    have pp := projection hlb hlr hbr
      (Finset.inter_subset_right (s₁ := U) (s₂ := L))
      (Finset.inter_subset_right (s₁ := U) (s₂ := B))
      (Finset.inter_subset_right (s₁ := U) (s₂ := R))
    exact pp.2.2.2.symm.trans (congrArg Finset.card (interUnion L B R U h))
  have side {A S C : Finset ℕ} (hA : A ⊆ L) (hS : S ⊆ B) (hC : C ⊆ R) :
      ok (F ∪ G) (A ∪ S ∪ C) ↔ ok F (A ∪ S) ∧ ok G (C ∪ S) := by
    have pF (D) (hd : D ∈ F) (hh : D ⊆ A ∪ S ∪ C) : D ⊆ A ∪ S := by
      intro x hx
      have he := hh hx
      have hq := hF D hd hx
      have hb := (fun h₁ h₂ => (Finset.disjoint_left.mp hlr) (a := x) h₁ h₂)
      have hr := (fun h₁ h₂ => (Finset.disjoint_left.mp hbr) (a := x) h₁ h₂)
      simp only [Finset.mem_union] at he hq ⊢
      by_contra! hn
      exact hq.elim (fun hl => hb hl (hC (he.resolve_left (fun h => h.elim hn.1 hn.2))))
        (fun hb' => hr hb' (hC (he.resolve_left (fun h => h.elim hn.1 hn.2))))
    have pG (D) (hd : D ∈ G) (hh : D ⊆ A ∪ S ∪ C) : D ⊆ C ∪ S := by
      intro x hx
      have he := hh hx
      have hq := hG D hd hx
      have hb := (fun h₁ h₂ => (Finset.disjoint_left.mp hlr) (a := x) h₁ h₂)
      have hr := (fun h₁ h₂ => (Finset.disjoint_left.mp hlb) (a := x) h₁ h₂)
      simp only [Finset.mem_union] at he hq ⊢
      by_contra! hn
      have ha' : x ∈ A := he.elim (fun h => h.resolve_right hn.2) (fun h => (hn.1 h).elim)
      exact hq.elim (fun hr' => hb (hA ha') hr') (fun hb' => hr (hA ha') hb')
    constructor
    · intro h
      constructor <;> intro D hd hh
      · exact h D (Finset.mem_union_left _ hd) (fun x hx => Finset.mem_union_left _ (hh hx))
      · exact h D (Finset.mem_union_right _ hd) (fun x hx => ((Finset.mem_union.mp (hh hx)).elim
          (Finset.mem_union_right _) (fun hs => Finset.mem_union_left _ (Finset.mem_union_right _ hs))))
    · rintro ⟨hf,hg⟩ D hd hh
      exact (Finset.mem_union.mp hd).elim (fun h => hf D h (pF D h hh)) (fun h => hg D h (pG D h hh))
  have hfiber {S : Finset ℕ} (hs : S ∈ Bound) :
      (Whole.filter (fun U => U ∩ B = S)).card =
      ∑ j ∈ Finset.range (k-S.card+1),
        ((L.powersetCard j).filter (fun A => ok F (A ∪ S))).card *
        ((R.powersetCard (k-S.card-j)).filter (fun C => ok G (C ∪ S))).card := by
    let Fiber := Whole.filter (fun U => U ∩ B = S)
    let J := Finset.range (k-S.card+1)
    have hsB := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hsk := (Finset.mem_filter.mp hs).2
    have hJ {U} (hu : U ∈ Fiber) : (U ∩ L).card ∈ J := by
      obtain ⟨hu, hb⟩ := Finset.mem_filter.mp hu
      obtain ⟨hsub,hk,_⟩ := hWhole hu
      have hh := hsplit hsub
      simp only [J, Finset.mem_range]
      rw [hb, hk] at hh
      omega
    have partition := Finset.sum_card_fiberwise_eq_card_filter Fiber J (fun U => (U ∩ L).card)
    rw [Finset.filter_true_of_mem (fun _ h => hJ h)] at partition
    change Fiber.card = _
    rw [← partition]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let LL := (L.powersetCard j).filter (fun A => ok F (A ∪ S))
    let RR := (R.powersetCard (k-S.card-j)).filter (fun C => ok G (C ∪ S))
    change _ = LL.card * RR.card
    rw [← Finset.card_product]
    refine Finset.card_bij' (fun U _ => (U ∩ L, U ∩ R)) (fun p _ => p.1 ∪ S ∪ p.2) ?_ ?_ ?_ ?_
    · intro U hU
      obtain ⟨hu,hjU⟩ := Finset.mem_filter.mp hU
      obtain ⟨hu,hbU⟩ := Finset.mem_filter.mp hu
      obtain ⟨hsub,hk,hok⟩ := hWhole hu
      have hh := hsplit hsub
      have hdecomp := interUnion L B R U hsub
      rw [hbU] at hdecomp
      have hBoth := (side Finset.inter_subset_right hsB Finset.inter_subset_right).mp (hdecomp ▸ hok)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hjU⟩,hBoth.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,by change (U ∩ R).card = k - S.card - j; change (U ∩ L).card = j at hjU; rw [hbU, hk] at hh; omega⟩,hBoth.2⟩⟩
    · rintro ⟨A,C⟩ h
      obtain ⟨hA,hC⟩ := Finset.mem_product.mp h
      obtain ⟨hA,hAF⟩ := Finset.mem_filter.mp hA
      obtain ⟨hC,hCG⟩ := Finset.mem_filter.mp hC
      obtain ⟨haL,haK⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hcR,hcK⟩ := Finset.mem_powersetCard.mp hC
      obtain ⟨pL,pB,pR,pK⟩ := projection hlb hlr hbr haL hsB hcR
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,pB⟩, by change ((A ∪ S ∪ C) ∩ L).card = j; rw [pL]; exact haK⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨?_, by omega⟩
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_union.mp h with hl | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (haL hl))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsB hb))
        · exact Finset.mem_union_right _ (hcR h)
      · exact (side haL hsB hcR).mpr ⟨hAF,hCG⟩
    · intro U hU
      obtain ⟨hu,_⟩ := Finset.mem_filter.mp hU
      obtain ⟨hu,hbU⟩ := Finset.mem_filter.mp hu
      have hdecomp := interUnion L B R U (hWhole hu).1
      rwa [hbU] at hdecomp
    · rintro ⟨A,C⟩ h
      obtain ⟨hA,hC⟩ := Finset.mem_product.mp h
      have haL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
      have hcR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).1
      obtain ⟨pL,pB,pR,pK⟩ := projection hlb hlr hbr haL hsB hcR
      exact Prod.ext pL pR
  have hbound {U} (hu : U ∈ Whole) : U ∩ B ∈ Bound := by
    obtain ⟨hsub,hk,_⟩ := hWhole hu
    have hh := hsplit hsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, by omega⟩
  have partition := Finset.sum_card_fiberwise_eq_card_filter Whole Bound (fun U => U ∩ B)
  rw [Finset.filter_true_of_mem (fun _ h => hbound h)] at partition
  rw [← partition]
  apply Finset.sum_congr rfl
  exact fun S hs => hfiber hs

