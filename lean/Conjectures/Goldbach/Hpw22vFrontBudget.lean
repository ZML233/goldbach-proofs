import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace Hpw22vFrontBudgetAux

private def isHit (X : Finset ℕ) (G : Finset (Finset ℕ)) (H : Finset ℕ) : Prop :=
  H ⊆ X ∧ ∀ e ∈ G, (e ∩ H).Nonempty

private noncomputable def minHit (X : Finset ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact X.powerset.filter (fun H => isHit X G H ∧
    ∀ H' ∈ X.powerset, isHit X G H' → H' ⊆ H → H' = H)

private lemma card_top_eq_card_minHit (X : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : ∀ e ∈ G, e ⊆ X) :
    let ok := fun (G : Finset (Finset ℕ)) (S : Finset ℕ) => ∀ e ∈ G, ¬ e ⊆ S
    let top := fun (G : Finset (Finset ℕ)) => X.powerset.filter (fun M => ok G M ∧
      ∀ T ∈ X.powerset, ok G T → M ⊆ T → M = T)
    (top G).card = (minHit X G).card := by
  classical
  intro ok top
  have hok_iff : ∀ M ⊆ X, ok G M ↔ isHit X G (X \ M) := by
    intro M hMX
    constructor
    · intro hok
      refine ⟨Finset.sdiff_subset, fun e he => ?_⟩
      have hnot : ¬ e ⊆ M := hok e he
      rw [Finset.not_subset] at hnot
      rcases hnot with ⟨x, hxe, hxM⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨hG e he hxe, hxM⟩⟩⟩
    · intro hhit e he hsub
      rcases hhit.2 e he with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxs⟩
      exact (Finset.mem_sdiff.mp hxs).2 (hsub hxe)
  have hinv : ∀ A ⊆ X, X \ (X \ A) = A := fun A hAX => Finset.sdiff_sdiff_eq_self hAX
  refine Finset.card_bij (fun M _ => X \ M) ?_ ?_ ?_
  · intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMp, hokM, hmaxM⟩
    have hMX : M ⊆ X := Finset.mem_powerset.mp hMp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      (hok_iff M hMX).mp hokM, ?_⟩
    intro H' hH'p hhitH' hsub
    have hH'X : H' ⊆ X := Finset.mem_powerset.mp hH'p
    let T := X \ H'
    have hTX : T ⊆ X := Finset.sdiff_subset
    have hokT : ok G T := by
      rw [hok_iff T hTX, hinv H' hH'X]
      exact hhitH'
    have hMT : M ⊆ T := by
      intro x hxM
      refine Finset.mem_sdiff.mpr ⟨hMX hxM, fun hxH' => ?_⟩
      exact (Finset.mem_sdiff.mp (hsub hxH')).2 hxM
    have hMeqT : M = T := hmaxM T (Finset.mem_powerset.mpr hTX) hokT hMT
    rw [hMeqT, hinv H' hH'X]
  · intro M1 hM1 M2 hM2 heq
    have h1X : M1 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hM1).1
    have h2X : M2 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hM2).1
    rw [← hinv M1 h1X, ← hinv M2 h2X, heq]
  · intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHp, hhitH, hminH⟩
    have hHX : H ⊆ X := Finset.mem_powerset.mp hHp
    refine ⟨X \ H, ?_, hinv H hHX⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_, ?_⟩
    · rw [hok_iff (X \ H) Finset.sdiff_subset, hinv H hHX]
      exact hhitH
    · intro T hTp hokT hsub
      have hTX : T ⊆ X := Finset.mem_powerset.mp hTp
      have hhitT : isHit X G (X \ T) := (hok_iff T hTX).mp hokT
      have hXT_sub : X \ T ⊆ H := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxT⟩
        by_contra hxH
        exact hxT (hsub (Finset.mem_sdiff.mpr ⟨hxX, hxH⟩))
      have heqH : X \ T = H := hminH (X \ T) (Finset.mem_powerset.mpr Finset.sdiff_subset) hhitT hXT_sub
      rw [← hinv T hTX, heqH]

private lemma exists_minHit_subset (X : Finset ℕ) (G : Finset (Finset ℕ)) (H : Finset ℕ)
    (hhit : isHit X G H) :
    ∃ H' ∈ minHit X G, H' ⊆ H := by
  classical
  let C := H.powerset.filter (fun A => isHit X G A)
  have hC_ne : C.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl H), hhit⟩⟩
  rcases Finset.exists_min_image C Finset.card hC_ne with ⟨H', hH'C, hH'min⟩
  rcases Finset.mem_filter.mp hH'C with ⟨hH'p, hH'hit⟩
  have hH'sub : H' ⊆ H := Finset.mem_powerset.mp hH'p
  refine ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hH'sub hhit.1),
    hH'hit, ?_⟩, hH'sub⟩
  intro H'' _ hH''hit hsub
  have hH''C : H'' ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hsub hH'sub), hH''hit⟩
  exact Finset.eq_of_subset_of_card_le hsub (hH'min H'' hH''C)

private lemma minHit_insert_subset_biUnion (X : Finset ℕ) (G : Finset (Finset ℕ)) (e0 : Finset ℕ)
    (he0X : e0 ⊆ X) :
    minHit X (insert e0 G) ⊆
      (minHit X G).biUnion (fun H' =>
        if (e0 ∩ H').Nonempty then {H'} else e0.image (fun x => insert x H')) := by
  classical
  intro H hH
  rcases Finset.mem_filter.mp hH with ⟨hHp, hhitH, hminH⟩
  have hhitG : isHit X G H := ⟨hhitH.1, fun e he => hhitH.2 e (Finset.mem_insert_of_mem he)⟩
  rcases exists_minHit_subset X G H hhitG with ⟨H', hH'min, hH'sub⟩
  have hH'hitG : isHit X G H' := (Finset.mem_filter.mp hH'min).2.1
  refine Finset.mem_biUnion.mpr ⟨H', hH'min, ?_⟩
  split_ifs with hne
  · have hhit_ins : isHit X (insert e0 G) H' := by
      refine ⟨hH'hitG.1, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | heG
      · exact hne
      · exact hH'hitG.2 e heG
    have heq : H' = H := hminH H' (Finset.mem_powerset.mpr hH'hitG.1) hhit_ins hH'sub
    rw [heq]
    exact Finset.mem_singleton_self H
  · rcases hhitH.2 e0 (Finset.mem_insert_self e0 G) with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxe0, hxH⟩
    have hins_sub : insert x H' ⊆ H := Finset.insert_subset_iff.mpr ⟨hxH, hH'sub⟩
    have hins_X : insert x H' ⊆ X := Finset.insert_subset_iff.mpr ⟨he0X hxe0, hH'hitG.1⟩
    have hhit_ins : isHit X (insert e0 G) (insert x H') := by
      refine ⟨hins_X, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | heG
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxe0, Finset.mem_insert_self x H'⟩⟩
      · rcases hH'hitG.2 e heG with ⟨y, hy⟩
        rcases Finset.mem_inter.mp hy with ⟨hye, hyH'⟩
        exact ⟨y, Finset.mem_inter.mpr ⟨hye, Finset.mem_insert_of_mem hyH'⟩⟩
    have heq : insert x H' = H := hminH (insert x H') (Finset.mem_powerset.mpr hins_X) hhit_ins hins_sub
    exact Finset.mem_image.mpr ⟨x, hxe0, heq⟩

private lemma card_minHit_insert_le (X : Finset ℕ) (G : Finset (Finset ℕ)) (e0 : Finset ℕ)
    (he0X : e0 ⊆ X) (he0ne : e0.Nonempty) :
    (minHit X (insert e0 G)).card ≤ e0.card * (minHit X G).card := by
  classical
  let ext : Finset ℕ → Finset (Finset ℕ) :=
    fun H' => if (e0 ∩ H').Nonempty then {H'} else e0.image (fun x => insert x H')
  have hsub := minHit_insert_subset_biUnion X G e0 he0X
  have hle_ext : ∀ H' ∈ minHit X G, (ext H').card ≤ e0.card := by
    intro H' _
    dsimp only [ext]
    split_ifs
    · rw [Finset.card_singleton]; exact Finset.card_pos.mpr he0ne
    · exact Finset.card_image_le
  calc (minHit X (insert e0 G)).card
      ≤ ((minHit X G).biUnion ext).card := Finset.card_le_card hsub
    _ ≤ ∑ H' ∈ minHit X G, (ext H').card := Finset.card_biUnion_le
    _ ≤ ∑ _H' ∈ minHit X G, e0.card := Finset.sum_le_sum hle_ext
    _ = (minHit X G).card * e0.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ = e0.card * (minHit X G).card := mul_comm _ _

private lemma card_minHit_insert_lt (X : Finset ℕ) (G : Finset (Finset ℕ)) (e0 : Finset ℕ)
    (he0X : e0 ⊆ X) (he0card : 2 ≤ e0.card)
    (hHitEx : ∃ H' ∈ minHit X G, (e0 ∩ H').Nonempty) :
    (minHit X (insert e0 G)).card < e0.card * (minHit X G).card := by
  classical
  let ext : Finset ℕ → Finset (Finset ℕ) :=
    fun H' => if (e0 ∩ H').Nonempty then {H'} else e0.image (fun x => insert x H')
  have hsub := minHit_insert_subset_biUnion X G e0 he0X
  have hle_ext : ∀ H' ∈ minHit X G, (ext H').card ≤ e0.card := by
    intro H' _
    dsimp only [ext]
    split_ifs
    · rw [Finset.card_singleton]; omega
    · exact Finset.card_image_le
  rcases hHitEx with ⟨H0, hH0, hH0ne⟩
  have hlt_H0 : (ext H0).card < e0.card := by
    dsimp only [ext]
    simp only [hH0ne, ↓reduceIte, Finset.card_singleton]
    omega
  calc (minHit X (insert e0 G)).card
      ≤ ((minHit X G).biUnion ext).card := Finset.card_le_card hsub
    _ ≤ ∑ H' ∈ minHit X G, (ext H').card := Finset.card_biUnion_le
    _ < ∑ _H' ∈ minHit X G, e0.card := Finset.sum_lt_sum hle_ext ⟨H0, hH0, hlt_H0⟩
    _ = (minHit X G).card * e0.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ = e0.card * (minHit X G).card := mul_comm _ _

private lemma card_minHit_empty (X : Finset ℕ) :
    (minHit X ∅).card = 1 := by
  classical
  have heq : minHit X ∅ = {∅} := by
    ext H
    simp only [minHit, isHit, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton]
    constructor
    · rintro ⟨hHX, _, hmin⟩
      exact (hmin ∅ (Finset.empty_subset X) (Finset.empty_subset X) (Finset.empty_subset H)).symm
    · rintro rfl
      refine ⟨Finset.empty_subset X, Finset.empty_subset X, fun H' _ _ hsub => Finset.subset_empty.mp hsub⟩
  rw [heq, Finset.card_singleton]

private lemma card_minHit_union_le (X : Finset ℕ) :
    ∀ R G : Finset (Finset ℕ), Disjoint R G →
      (∀ e ∈ R, e ⊆ X ∧ e.Nonempty) →
      (minHit X (R ∪ G)).card ≤ (∏ e ∈ R, e.card) * (minHit X G).card := by
  classical
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro G _ _
    simp
  | insert e0 R he0R ih =>
    intro G hdisj hR
    have hdisj' : Disjoint R G := Disjoint.mono_left (Finset.subset_insert e0 R) hdisj
    have hR' : ∀ e ∈ R, e ⊆ X ∧ e.Nonempty := fun e he => hR e (Finset.mem_insert_of_mem he)
    have he0 := hR e0 (Finset.mem_insert_self e0 R)
    rw [Finset.insert_union, Finset.prod_insert he0R]
    calc (minHit X (insert e0 (R ∪ G))).card
        ≤ e0.card * (minHit X (R ∪ G)).card := card_minHit_insert_le X (R ∪ G) e0 he0.1 he0.2
      _ ≤ e0.card * ((∏ e ∈ R, e.card) * (minHit X G).card) :=
            Nat.mul_le_mul_left e0.card (ih G hdisj' hR')
      _ = (e0.card * ∏ e ∈ R, e.card) * (minHit X G).card := (mul_assoc _ _ _).symm

end Hpw22vFrontBudgetAux

theorem Conjectures.Goldbach.Hpw22vFrontBudget : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      let ok := fun (G : Finset (Finset ℕ)) (S : Finset ℕ) => ∀ e ∈ G, ¬ e ⊆ S
      let top := fun (G : Finset (Finset ℕ)) => X.powerset.filter (fun M => ok G M ∧
        ∀ T ∈ X.powerset, ok G T → M ⊆ T → M = T)

      (∀ e ∈ F, e.Nonempty) →
      (top F).card ≤ (∏ e ∈ F, e.card) ∧
      ((top F).card = (∏ e ∈ F, e.card) ↔
        (∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f))) := by
  classical
  intro X F hFX ok top hFne
  have htop_eq : (top F).card = (Hpw22vFrontBudgetAux.minHit X F).card :=
    Hpw22vFrontBudgetAux.card_top_eq_card_minHit X F hFX
  rw [htop_eq]
  have hle : (Hpw22vFrontBudgetAux.minHit X F).card ≤ ∏ e ∈ F, e.card := by
    have h := Hpw22vFrontBudgetAux.card_minHit_union_le X F ∅ (Finset.disjoint_empty_right F)
      (fun e he => ⟨hFX e he, hFne e he⟩)
    rw [Finset.union_empty, Hpw22vFrontBudgetAux.card_minHit_empty X, mul_one] at h
    exact h
  refine ⟨hle, ?_⟩
  constructor
  · intro heq e1 he1 e2 he2 hne
    by_contra hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    rcases hnotdisj with ⟨x, hxe1, hxe2⟩
    have hge2 : 2 ≤ e1.card ∨ 2 ≤ e2.card := by
      by_contra hlt
      push Not at hlt
      have hc1 : e1.card = 1 := by
        have hp := Finset.card_pos.mpr (hFne e1 he1); omega
      have hc2 : e2.card = 1 := by
        have hp := Finset.card_pos.mpr (hFne e2 he2); omega
      have he1_eq : e1 = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxe1, fun y hy => by
        by_contra hyx
        have h2 : 2 ≤ ({x, y} : Finset ℕ).card := by
          rw [Finset.card_pair (Ne.symm hyx)]
        have hsub : ({x, y} : Finset ℕ) ⊆ e1 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxe1
          · rw [Finset.mem_singleton.mp hz']; exact hy
        have := Finset.card_le_card hsub
        omega⟩
      have he2_eq : e2 = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxe2, fun y hy => by
        by_contra hyx
        have h2 : 2 ≤ ({x, y} : Finset ℕ).card := by
          rw [Finset.card_pair (Ne.symm hyx)]
        have hsub : ({x, y} : Finset ℕ) ⊆ e2 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxe2
          · rw [Finset.mem_singleton.mp hz']; exact hy
        have := Finset.card_le_card hsub
        omega⟩
      exact hne (he1_eq.trans he2_eq.symm)
    have hstrict : ∀ a b : Finset ℕ, a ∈ F → b ∈ F → a ≠ b → x ∈ a → x ∈ b → 2 ≤ b.card →
        (Hpw22vFrontBudgetAux.minHit X F).card < ∏ e ∈ F, e.card := by
      intro a b ha hb hab hxa hxb hb2
      let G0 : Finset (Finset ℕ) := insert b {a}
      let R : Finset (Finset ℕ) := F \ G0
      have hG0_sub : G0 ⊆ F := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hb
        · rw [Finset.mem_singleton.mp he']; exact ha
      have hRG0 : R ∪ G0 = F := Finset.sdiff_union_of_subset hG0_sub
      have hdisjRG0 : Disjoint R G0 := Finset.sdiff_disjoint
      have hx_min : {x} ∈ Hpw22vFrontBudgetAux.minHit X {a} := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (hFX a ha hxa)), ?_, ?_⟩
        · refine ⟨Finset.singleton_subset_iff.mpr (hFX a ha hxa), fun e he => ?_⟩
          rw [Finset.mem_singleton.mp he]
          exact ⟨x, Finset.mem_inter.mpr ⟨hxa, Finset.mem_singleton_self x⟩⟩
        · intro H' _ hhitH' hsub
          rcases Finset.subset_singleton_iff.mp hsub with rfl | heq'
          · rcases hhitH'.2 a (Finset.mem_singleton_self a) with ⟨y, hy⟩
            simp at hy
          · exact heq'
      have hcard_a : (Hpw22vFrontBudgetAux.minHit X {a}).card ≤ a.card := by
        have h1 := Hpw22vFrontBudgetAux.card_minHit_insert_le X ∅ a (hFX a ha) (hFne a ha)
        rw [Hpw22vFrontBudgetAux.card_minHit_empty X, mul_one] at h1
        exact h1
      have hG0_lt : (Hpw22vFrontBudgetAux.minHit X G0).card < ∏ e ∈ G0, e.card := by
        have hlt1 := Hpw22vFrontBudgetAux.card_minHit_insert_lt X {a} b (hFX b hb) hb2
          ⟨{x}, hx_min, ⟨x, Finset.mem_inter.mpr ⟨hxb, Finset.mem_singleton_self x⟩⟩⟩
        have hba : b ∉ ({a} : Finset (Finset ℕ)) := by
          rw [Finset.mem_singleton]; exact hab.symm
        have hprod_G0 : ∏ e ∈ G0, e.card = b.card * a.card := by
          dsimp only [G0]
          rw [Finset.prod_insert hba, Finset.prod_singleton]
        rw [hprod_G0]
        exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left b.card hcard_a)
      have hprod_R_pos : 0 < ∏ e ∈ R, e.card :=
        Finset.prod_pos fun e he => Finset.card_pos.mpr (hFne e (Finset.mem_sdiff.mp he).1)
      have hF_le := Hpw22vFrontBudgetAux.card_minHit_union_le X R G0 hdisjRG0
        (fun e he => ⟨hFX e (Finset.mem_sdiff.mp he).1, hFne e (Finset.mem_sdiff.mp he).1⟩)
      rw [hRG0] at hF_le
      have hprod_split : (∏ e ∈ R, e.card) * (∏ e ∈ G0, e.card) = ∏ e ∈ F, e.card := by
        rw [← Finset.prod_union hdisjRG0, hRG0]
      rw [← hprod_split]
      exact lt_of_le_of_lt hF_le (Nat.mul_lt_mul_of_pos_left hG0_lt hprod_R_pos)
    rcases hge2 with h1 | h2
    · exact ne_of_lt (hstrict e2 e1 he2 he1 hne.symm hxe2 hxe1 h1) heq
    · exact ne_of_lt (hstrict e1 e2 he1 he2 hne hxe1 hxe2 h2) heq
  · intro hdisj
    refine le_antisymm hle ?_
    let Choice : Finset (∀ e : F, ℕ) := Fintype.piFinset (fun e : F => e.1)
    let φ : (∀ e : F, ℕ) → Finset ℕ := fun c => Finset.univ.image c
    have hcard_choice : Choice.card = ∏ e ∈ F, e.card := by
      dsimp only [Choice]
      rw [Fintype.card_piFinset]
      exact Finset.prod_attach F (fun e => e.card)
    have hmaps : ∀ c ∈ Choice, φ c ∈ Hpw22vFrontBudgetAux.minHit X F := by
      intro c hc
      have hc_mem : ∀ e : F, c e ∈ e.1 := fun e => (Fintype.mem_piFinset.mp hc) e
      have hsubX : φ c ⊆ X := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
        exact hFX e.1 e.2 (hc_mem e)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubX, ?_, ?_⟩
      · refine ⟨hsubX, fun e he => ?_⟩
        exact ⟨c ⟨e, he⟩, Finset.mem_inter.mpr ⟨hc_mem ⟨e, he⟩,
          Finset.mem_image_of_mem c (Finset.mem_univ _)⟩⟩
      · intro H' _ hhitH' hsub
        refine Finset.Subset.antisymm hsub ?_
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
        rcases hhitH'.2 e.1 e.2 with ⟨z, hz⟩
        rcases Finset.mem_inter.mp hz with ⟨hze, hzH'⟩
        rcases Finset.mem_image.mp (hsub hzH') with ⟨e', _, hze'⟩
        have heq_e : e' = e := by
          by_contra hne
          have hne_val : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
          have hd := hdisj e'.1 e'.2 e.1 e.2 hne_val
          exact Finset.disjoint_left.mp hd (hc_mem e') (hze'.symm ▸ hze)
        subst heq_e
        rw [hze']
        exact hzH'
    have hinj : Set.InjOn φ (Choice : Set (∀ e : F, ℕ)) := by
      intro c1 hc1 c2 hc2 heq
      have hc1_mem : ∀ e : F, c1 e ∈ e.1 := fun e => (Fintype.mem_piFinset.mp hc1) e
      have hc2_mem : ∀ e : F, c2 e ∈ e.1 := fun e => (Fintype.mem_piFinset.mp hc2) e
      funext e
      have hm1 : c1 e ∈ φ c2 := by
        rw [← heq]
        exact Finset.mem_image_of_mem c1 (Finset.mem_univ e)
      rcases Finset.mem_image.mp hm1 with ⟨e', _, hce⟩
      have heq_e : e' = e := by
        by_contra hne
        have hne_val : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
        have hd := hdisj e'.1 e'.2 e.1 e.2 hne_val
        exact Finset.disjoint_left.mp hd (hc2_mem e') (hce ▸ hc1_mem e)
      subst heq_e
      exact hce.symm
    have hsub_img : Choice.image φ ⊆ Hpw22vFrontBudgetAux.minHit X F := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨c, hc, rfl⟩
      exact hmaps c hc
    calc ∏ e ∈ F, e.card
        = Choice.card := hcard_choice.symm
      _ = (Choice.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Hpw22vFrontBudgetAux.minHit X F).card := Finset.card_le_card hsub_img
