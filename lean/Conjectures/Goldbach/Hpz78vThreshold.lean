import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Function
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

namespace Hpz78vReduceAux

private lemma card_eq_count_bool (X : Finset (ℕ × Bool)) :
    X.card = (X.filter fun p => p.2 = false).card + (X.filter fun p => p.2 = true).card := by
  have hunion : X = (X.filter fun p => p.2 = false) ∪ (X.filter fun p => p.2 = true) := by
    ext ⟨n, b⟩
    cases b <;> simp
  have hdisj : Disjoint (X.filter fun p => p.2 = false) (X.filter fun p => p.2 = true) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

private lemma pairs_eq_card_both (X : Finset (ℕ × Bool)) :
    X.card - (X.image Prod.fst).card =
      ((X.image Prod.fst).filter fun n => (n, false) ∈ X ∧ (n, true) ∈ X).card := by
  let I := X.image Prod.fst
  let B := I.filter fun n => (n, false) ∈ X ∧ (n, true) ∈ X
  have hpart : X.card = ∑ n ∈ I, (X.filter fun p => p.1 = n).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := X) (t := I) (f := Prod.fst)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
    exact h1
  have hfib : ∀ n ∈ I, (X.filter fun p => p.1 = n).card =
      1 + (if (n, false) ∈ X ∧ (n, true) ∈ X then 1 else 0) := by
    intro n hn
    have hmem : ∃ b : Bool, (n, b) ∈ X := by
      obtain ⟨⟨m, b⟩, hpX, hmn⟩ := Finset.mem_image.mp hn
      dsimp only at hmn; subst hmn; exact ⟨b, hpX⟩
    by_cases hf : (n, false) ∈ X
    · by_cases ht : (n, true) ∈ X
      · have hcond : (n, false) ∈ X ∧ (n, true) ∈ X := ⟨hf, ht⟩
        simp only [hcond, and_self, ↓reduceIte]
        have heq : (X.filter fun p => p.1 = n) = {(n, false), (n, true)} := by
          ext ⟨m, b⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          cases b
          · constructor
            · rintro ⟨_, rfl⟩; left; exact ⟨rfl, rfl⟩
            · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
              · exact ⟨hf, rfl⟩
              · exact absurd h Bool.false_ne_true
          · constructor
            · rintro ⟨_, rfl⟩; right; exact ⟨rfl, rfl⟩
            · rintro (⟨_, h⟩ | ⟨rfl, _⟩)
              · exact absurd h Bool.false_ne_true.symm
              · exact ⟨ht, rfl⟩
        rw [heq, Finset.card_pair (by simp)]
      · have hcond : ¬ ((n, false) ∈ X ∧ (n, true) ∈ X) := fun h => ht h.2
        simp only [hcond, ↓reduceIte, add_zero]
        have heq : (X.filter fun p => p.1 = n) = {(n, false)} := by
          ext ⟨m, b⟩
          simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
          cases b
          · exact ⟨fun h => ⟨h.2, rfl⟩, fun h => by rw [h.1]; exact ⟨hf, rfl⟩⟩
          · exact ⟨fun h => by rw [h.2] at h; exact absurd h.1 ht, fun h => absurd h.2 Bool.false_ne_true.symm⟩
        rw [heq, Finset.card_singleton]
    · have ht : (n, true) ∈ X := by
        obtain ⟨b, hb⟩ := hmem
        cases b
        · exact absurd hb hf
        · exact hb
      have hcond : ¬ ((n, false) ∈ X ∧ (n, true) ∈ X) := fun h => hf h.1
      simp only [hcond, ↓reduceIte, add_zero]
      have heq : (X.filter fun p => p.1 = n) = {(n, true)} := by
        ext ⟨m, b⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        cases b
        · exact ⟨fun h => by rw [h.2] at h; exact absurd h.1 hf, fun h => absurd h.2 Bool.false_ne_true⟩
        · exact ⟨fun h => ⟨h.2, rfl⟩, fun h => by rw [h.1]; exact ⟨ht, rfl⟩⟩
      rw [heq, Finset.card_singleton]
  have hsum : X.card = I.card + B.card := by
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id, mul_one, ← Finset.card_filter]
  dsimp only [I, B] at hsum
  omega

private lemma pick_inj_subset (A : Finset (ℕ × Bool)) (k : ℕ) (hk : k ≤ (A.image Prod.fst).card) :
    ∃ S ⊆ A, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) := by
  classical
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hk
  let pick : ℕ → ℕ × Bool := fun n => if (n, false) ∈ A then (n, false) else (n, true)
  have hpick_fst : ∀ n, (pick n).1 = n := fun n => by
    dsimp only [pick]; split_ifs <;> rfl
  have hpick_mem : ∀ n ∈ D, pick n ∈ A := by
    intro n hn
    have hmem : n ∈ A.image Prod.fst := hDsub hn
    obtain ⟨⟨m, b⟩, hmA, hmn⟩ := Finset.mem_image.mp hmem
    dsimp only at hmn; subst hmn
    dsimp only [pick]
    by_cases hf : (m, false) ∈ A
    · simp only [hf, ↓reduceIte]
    · simp only [hf, ↓reduceIte]
      cases b
      · exact absurd hmA hf
      · exact hmA
  let S := D.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact hpick_mem n hn
  · rw [Finset.card_image_of_injective D (fun n1 n2 h => by
      have := congrArg Prod.fst h; simpa only [hpick_fst] using this)]
    exact hDcard
  · intro p1 hp1 p2 hp2 hfst
    obtain ⟨n1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp1)
    obtain ⟨n2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp2)
    rw [hpick_fst, hpick_fst] at hfst
    rw [hfst]

end Hpz78vReduceAux

private lemma hpz78v_reduce_main : (by
  classical
  exact
    ∀ (T C : Finset (ℕ × Bool)), Disjoint T C →
      let pairs := fun X : Finset (ℕ × Bool) => X.card - (X.image Prod.fst).card
      let count := fun (X : Finset (ℕ × Bool)) (b : Bool) => (X.filter fun p => p.2 = b).card
      let E := C.filter fun p => p.1 ∉ T.image Prod.fst
      ∀ k : ℕ, k ≤ pairs T →
        let ok := fun X : Finset (ℕ × Bool) =>
          X ⊆ T ∪ C ∧ (∀ b, count X b = count T b) ∧ pairs X + k = pairs T
        (∀ X, ok X → ∃ S ⊆ X ∩ E, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool))) ∧
        (∀ S ⊆ E, S.card = k → Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) →
          ∃ X, ok X ∧ X ∩ C = S) ∧
        ((∃ X, ok X) ↔ k ≤ (E.image Prod.fst).card)) := by
  classical
  intro T C hTC
  dsimp only
  intro k hk
  let pairs : Finset (ℕ × Bool) → ℕ := fun X => X.card - (X.image Prod.fst).card
  let count : Finset (ℕ × Bool) → Bool → ℕ := fun X b => (X.filter fun p => p.2 = b).card
  let E : Finset (ℕ × Bool) := C.filter fun p => p.1 ∉ T.image Prod.fst
  have hpart1 : ∀ X, (X ⊆ T ∪ C ∧ (∀ b, count X b = count T b) ∧ pairs X + k = pairs T) →
      ∃ S ⊆ X ∩ E, S.card = k ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) := by
    rintro X ⟨hXsub, hXcnt, hXpairs⟩
    have hXcard : X.card = T.card := by
      dsimp only [count] at hXcnt
      rw [Hpz78vReduceAux.card_eq_count_bool X, Hpz78vReduceAux.card_eq_count_bool T,
        hXcnt false, hXcnt true]
    have hleX : (X.image Prod.fst).card ≤ X.card := Finset.card_image_le
    have hleT : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
    have himX : (X.image Prod.fst).card = (T.image Prod.fst).card + k := by
      dsimp only [pairs] at hXpairs
      omega
    have hsub_im : ((X.image Prod.fst) \ (T.image Prod.fst)) ⊆ (X ∩ E).image Prod.fst := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      obtain ⟨⟨m, b⟩, hmX, hmn⟩ := Finset.mem_image.mp hn.1
      dsimp only at hmn; subst hmn
      refine Finset.mem_image.mpr ⟨(m, b), Finset.mem_inter.mpr ⟨hmX, ?_⟩, rfl⟩
      have hnotT : (m, b) ∉ T := fun h => hn.2 (Finset.mem_image_of_mem Prod.fst h)
      have hmC : (m, b) ∈ C := by
        rcases Finset.mem_union.mp (hXsub hmX) with hT | hC
        · exact absurd hT hnotT
        · exact hC
      exact Finset.mem_filter.mpr ⟨hmC, hn.2⟩
    have hdiff_ge : k ≤ ((X.image Prod.fst) \ (T.image Prod.fst)).card := by
      have h1 : (X.image Prod.fst).card ≤
          ((X.image Prod.fst) \ (T.image Prod.fst)).card + (T.image Prod.fst).card := by
        calc (X.image Prod.fst).card
            ≤ (((X.image Prod.fst) \ (T.image Prod.fst)) ∪ (T.image Prod.fst)).card :=
              Finset.card_le_card (fun x hx => by
                by_cases h : x ∈ T.image Prod.fst
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
          _ ≤ ((X.image Prod.fst) \ (T.image Prod.fst)).card + (T.image Prod.fst).card :=
              Finset.card_union_le _ _
      omega
    have hk_le : k ≤ ((X ∩ E).image Prod.fst).card :=
      le_trans hdiff_ge (Finset.card_le_card hsub_im)
    exact Hpz78vReduceAux.pick_inj_subset (X ∩ E) k hk_le
  have hpart2 : ∀ S ⊆ E, S.card = k → Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) →
      ∃ X, (X ⊆ T ∪ C ∧ (∀ b, count X b = count T b) ∧ pairs X + k = pairs T) ∧ X ∩ C = S := by
    intro S hSE hScard hSinj
    let bothT := (T.image Prod.fst).filter fun n => (n, false) ∈ T ∧ (n, true) ∈ T
    have hboth_card : bothT.card = pairs T := (Hpz78vReduceAux.pairs_eq_card_both T).symm
    dsimp only [pairs] at hboth_card
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ bothT.card)
    have hcard_eq : Fintype.card {p // p ∈ S} = Fintype.card {n // n ∈ Q} := by
      simp only [Fintype.card_coe]; omega
    let e : {p // p ∈ S} ≃ {n // n ∈ Q} := Fintype.equivOfCardEq hcard_eq
    let rem : {p // p ∈ S} → ℕ × Bool := fun p => ((e p).1, p.1.2)
    have hrem_inj : Function.Injective rem := by
      intro p1 p2 heq
      have h1 : (e p1).1 = (e p2).1 := congrArg Prod.fst heq
      exact e.injective (Subtype.ext h1)
    let R : Finset (ℕ × Bool) := Finset.univ.image rem
    have hRT : R ⊆ T := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      have hqboth : (e q).1 ∈ bothT := hQsub (e q).2
      have hboth := (Finset.mem_filter.mp hqboth).2
      cases hb : q.1.2
      · simpa only [rem, hb] using hboth.1
      · simpa only [rem, hb] using hboth.2
    have hRcard : R.card = k := by
      rw [Finset.card_image_of_injective _ hrem_inj, Finset.card_univ, Fintype.card_coe, hScard]
    have hRcnt : ∀ b : Bool, count R b = count S b := by
      intro b
      dsimp only [count]
      symm
      refine Finset.card_bij (fun p hp => rem ⟨p, (Finset.mem_filter.mp hp).1⟩) ?_ ?_ ?_
      · intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hpb := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rem (Finset.mem_univ _), ?_⟩
        exact hpb
      · intro p1 hp1 p2 hp2 heq
        have h1 := hrem_inj heq
        exact congrArg Subtype.val h1
      · intro r hr
        obtain ⟨hrR, hrb⟩ := Finset.mem_filter.mp hr
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hrR
        exact ⟨q.1, Finset.mem_filter.mpr ⟨q.2, hrb⟩, rfl⟩
    have hSC : S ⊆ C := fun p hp => (Finset.mem_filter.mp (hSE hp)).1
    have hdisjTS : Disjoint T S := Disjoint.mono_right hSC hTC
    let X : Finset (ℕ × Bool) := (T \ R) ∪ S
    have hdisjTRS : Disjoint (T \ R) S := Disjoint.mono_left Finset.sdiff_subset hdisjTS
    refine ⟨X, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Finset.mem_union_left C (Finset.sdiff_subset h1)
      · exact Finset.mem_union_right T (hSC h2)
    · intro b
      dsimp only [count, X]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjTRS)]
      have hfilt_sdiff : ((T \ R).filter fun p => p.2 = b) =
          (T.filter fun p => p.2 = b) \ (R.filter fun p => p.2 = b) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hfilt_sdiff, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hRT)]
      have hle : (R.filter fun p => p.2 = b).card ≤ (T.filter fun p => p.2 = b).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hRT)
      have hcntb := hRcnt b
      dsimp only [count] at hcntb
      omega
    · have himTR : (T \ R).image Prod.fst = T.image Prod.fst := by
        refine Finset.Subset.antisymm (Finset.image_subset_image Finset.sdiff_subset) ?_
        intro n hn
        by_cases hnQ : n ∈ Q
        · let p0 := e.symm ⟨n, hnQ⟩
          have hboth := (Finset.mem_filter.mp (hQsub hnQ)).2
          let b' := !p0.1.2
          have hb'T : (n, b') ∈ T := by
            cases hb : p0.1.2
            · simpa only [b', hb, Bool.not_false] using hboth.2
            · simpa only [b', hb, Bool.not_true] using hboth.1
          have hb'notR : (n, b') ∉ R := by
            intro hmem
            obtain ⟨q, _, hqeq⟩ := Finset.mem_image.mp hmem
            have h1 : (e q).1 = n := congrArg Prod.fst hqeq
            have h2 : q.1.2 = b' := congrArg Prod.snd hqeq
            have hqeq' : q = p0 := by
              apply e.injective
              rw [Equiv.apply_symm_apply]
              exact Subtype.ext h1
            rw [hqeq'] at h2
            dsimp only [b'] at h2
            cases hb : p0.1.2 <;> simp [hb] at h2
          exact Finset.mem_image.mpr ⟨(n, b'), Finset.mem_sdiff.mpr ⟨hb'T, hb'notR⟩, rfl⟩
        · obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hn
          have hpnotR : p ∉ R := by
            intro hmem
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
            exact hnQ (e q).2
          exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpT, hpnotR⟩, rfl⟩
      have hdisj_im : Disjoint (T.image Prod.fst) (S.image Prod.fst) := by
        rw [Finset.disjoint_right]
        intro n hnS
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hnS
        exact (Finset.mem_filter.mp (hSE hpS)).2
      have himX : (X.image Prod.fst).card = (T.image Prod.fst).card + k := by
        dsimp only [X]
        rw [Finset.image_union, himTR, Finset.card_union_of_disjoint hdisj_im,
          Finset.card_image_of_injOn hSinj, hScard]
      have hXcard : X.card = T.card := by
        dsimp only [X]
        rw [Finset.card_union_of_disjoint hdisjTRS, Finset.card_sdiff_of_subset hRT, hRcard, hScard]
        have hle : k ≤ T.card := by rw [← hRcard]; exact Finset.card_le_card hRT
        omega
      dsimp only [pairs] at hk ⊢
      rw [hXcard, himX]
      omega
    · ext p
      simp only [X, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨(⟨hpT, _⟩ | hpS), hpC⟩
        · exact absurd hpC (Finset.disjoint_left.mp hTC hpT)
        · exact hpS
      · intro hpS
        exact ⟨Or.inr hpS, hSC hpS⟩
  refine ⟨hpart1, hpart2, ?_⟩
  constructor
  · rintro ⟨X, hok⟩
    obtain ⟨S, hSXE, hScard, hSinj⟩ := hpart1 X hok
    have hSE : S ⊆ E := fun p hp => (Finset.mem_inter.mp (hSXE hp)).2
    calc k = S.card := hScard.symm
      _ = (S.image Prod.fst).card := (Finset.card_image_of_injOn hSinj).symm
      _ ≤ (E.image Prod.fst).card := Finset.card_le_card (Finset.image_subset_image hSE)
  · intro hle
    obtain ⟨S, hSE, hScard, hSinj⟩ := Hpz78vReduceAux.pick_inj_subset E k hle
    obtain ⟨X, hok, _⟩ := hpart2 S hSE hScard hSinj
    exact ⟨X, hok⟩

namespace Hpz78vCutAux

private def leftN (E : Finset (ℕ × Bool)) (J : Finset (Finset (ℕ × Bool))) : ℕ :=
  ((E.filter fun p => p ∉ J.biUnion id).image Prod.fst).card

private def costN (E : Finset (ℕ × Bool)) (b : Finset (ℕ × Bool) → ℕ)
    (J : Finset (Finset (ℕ × Bool))) : ℕ :=
  leftN E J + ∑ A ∈ J, b A

private def okS (E : Finset (ℕ × Bool)) (F : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) : Prop :=
  S ⊆ E ∧ Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) ∧ ∀ A ∈ F, (S ∩ A).card ≤ b A

private lemma weak_duality (E : Finset (ℕ × Bool)) (F : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) (K : Finset (Finset (ℕ × Bool)))
    (hS : okS E F b S) (hKF : K ⊆ F) :
    S.card ≤ costN E b K := by
  classical
  have hpart : S.card =
      (S.filter fun p => p ∉ K.biUnion id).card + (S.filter fun p => p ∈ K.biUnion id).card := by
    have hunion : S = (S.filter fun p => p ∉ K.biUnion id) ∪ (S.filter fun p => p ∈ K.biUnion id) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (S.filter fun p => p ∉ K.biUnion id) (S.filter fun p => p ∈ K.biUnion id) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have h1 : (S.filter fun p => p ∉ K.biUnion id).card ≤ leftN E K := by
    have hinj : Set.InjOn Prod.fst (↑(S.filter fun p => p ∉ K.biUnion id) : Set (ℕ × Bool)) :=
      hS.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (Finset.image_subset_image ?_)
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hS.1 hp'.1, hp'.2⟩
  have h2 : (S.filter fun p => p ∈ K.biUnion id).card ≤ ∑ A ∈ K, b A := by
    have hsub : (S.filter fun p => p ∈ K.biUnion id) ⊆ K.biUnion (fun A => S ∩ A) := by
      intro p hp
      obtain ⟨hpS, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨A, hAK, hpA⟩ := Finset.mem_biUnion.mp hpU
      exact Finset.mem_biUnion.mpr ⟨A, hAK, Finset.mem_inter.mpr ⟨hpS, hpA⟩⟩
    calc (S.filter fun p => p ∈ K.biUnion id).card
        ≤ (K.biUnion (fun A => S ∩ A)).card := Finset.card_le_card hsub
      _ ≤ ∑ A ∈ K, (S ∩ A).card := Finset.card_biUnion_le
      _ ≤ ∑ A ∈ K, b A := Finset.sum_le_sum (fun A hAK => hS.2.2 A (hKF hAK))
  dsimp only [costN]
  omega

private inductive Vert
| left (x : ℕ)
| node (A : Finset (ℕ × Bool))
| sink
deriving DecidableEq

private noncomputable def minA (F' : Finset (Finset (ℕ × Bool))) (p : ℕ × Bool) :
    Option (Finset (ℕ × Bool)) := by
  classical
  let C := F'.filter fun A => p ∈ A
  exact if h : C.Nonempty then some (Classical.choose (Finset.exists_min_image C Finset.card h)) else none

private noncomputable def minAv (F' : Finset (Finset (ℕ × Bool))) (p : ℕ × Bool) : Vert :=
  match minA F' p with
  | some A => .node A
  | none => .sink

private noncomputable def parentA (F' : Finset (Finset (ℕ × Bool))) (A : Finset (ℕ × Bool)) :
    Option (Finset (ℕ × Bool)) := by
  classical
  let P := F'.filter fun B => A ⊂ B
  exact if h : P.Nonempty then some (Classical.choose (Finset.exists_min_image P Finset.card h)) else none

private noncomputable def parentAv (F' : Finset (Finset (ℕ × Bool))) (A : Finset (ℕ × Bool)) : Vert :=
  match parentA F' A with
  | some B => .node B
  | none => .sink

private lemma minA_none_iff (F' : Finset (Finset (ℕ × Bool))) (p : ℕ × Bool) :
    minA F' p = none ↔ ∀ A ∈ F', p ∉ A := by
  classical
  dsimp only [minA]
  by_cases h : (F'.filter fun A => p ∈ A).Nonempty
  · simp only [h, ↓reduceDIte]
    constructor
    · intro heq; exact absurd heq (Option.some_ne_none _)
    · intro hall
      obtain ⟨A, hA⟩ := h
      exact absurd (Finset.mem_filter.mp hA).2 (hall A (Finset.mem_filter.mp hA).1)
  · simp only [h, ↓reduceDIte, true_iff]
    intro A hAF hpA
    exact h ⟨A, Finset.mem_filter.mpr ⟨hAF, hpA⟩⟩

private lemma minA_some_spec (F' : Finset (Finset (ℕ × Bool)))
    (hlam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (p : ℕ × Bool) (M : Finset (ℕ × Bool)) (hM : minA F' p = some M) :
    M ∈ F' ∧ p ∈ M ∧ ∀ A ∈ F', p ∈ A ↔ M ⊆ A := by
  classical
  dsimp only [minA] at hM
  by_cases h : (F'.filter fun A => p ∈ A).Nonempty
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hM
    subst hM
    have hspec := Classical.choose_spec (Finset.exists_min_image (F'.filter fun A => p ∈ A) Finset.card h)
    have hMF : Classical.choose (Finset.exists_min_image (F'.filter fun A => p ∈ A) Finset.card h) ∈ F' :=
      (Finset.mem_filter.mp hspec.1).1
    have hpM : p ∈ Classical.choose (Finset.exists_min_image (F'.filter fun A => p ∈ A) Finset.card h) :=
      (Finset.mem_filter.mp hspec.1).2
    refine ⟨hMF, hpM, fun A hAF => ⟨fun hpA => ?_, fun hsub => hsub hpM⟩⟩
    have hmin := hspec.2 A (Finset.mem_filter.mpr ⟨hAF, hpA⟩)
    rcases hlam _ hMF A hAF with hsub | hsub | hdisj
    · exact hsub
    · have heq := Finset.eq_of_subset_of_card_le hsub hmin
      rw [heq]
    · exact absurd hpA (Finset.disjoint_left.mp hdisj hpM)
  · simp only [h, ↓reduceDIte] at hM
    cases hM

private lemma parentA_none_iff (F' : Finset (Finset (ℕ × Bool))) (A : Finset (ℕ × Bool)) :
    parentA F' A = none ↔ ∀ B ∈ F', ¬ (A ⊂ B) := by
  classical
  dsimp only [parentA]
  by_cases h : (F'.filter fun B => A ⊂ B).Nonempty
  · simp only [h, ↓reduceDIte]
    constructor
    · intro heq; exact absurd heq (Option.some_ne_none _)
    · intro hall
      obtain ⟨B, hB⟩ := h
      exact absurd (Finset.mem_filter.mp hB).2 (hall B (Finset.mem_filter.mp hB).1)
  · simp only [h, ↓reduceDIte, true_iff]
    intro B hBF hAB
    exact h ⟨B, Finset.mem_filter.mpr ⟨hBF, hAB⟩⟩

private lemma parentA_some_spec (F' : Finset (Finset (ℕ × Bool)))
    (hlam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hne : ∀ A ∈ F', A.Nonempty)
    (A : Finset (ℕ × Bool)) (hAF : A ∈ F') (P : Finset (ℕ × Bool)) (hP : parentA F' A = some P) :
    P ∈ F' ∧ A ⊂ P ∧ ∀ B ∈ F', A ⊂ B ↔ P ⊆ B := by
  classical
  dsimp only [parentA] at hP
  by_cases h : (F'.filter fun B => A ⊂ B).Nonempty
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hP
    subst hP
    have hspec := Classical.choose_spec (Finset.exists_min_image (F'.filter fun B => A ⊂ B) Finset.card h)
    have hPF : Classical.choose (Finset.exists_min_image (F'.filter fun B => A ⊂ B) Finset.card h) ∈ F' :=
      (Finset.mem_filter.mp hspec.1).1
    have hAP : A ⊂ Classical.choose (Finset.exists_min_image (F'.filter fun B => A ⊂ B) Finset.card h) :=
      (Finset.mem_filter.mp hspec.1).2
    refine ⟨hPF, hAP, fun B hBF => ⟨fun hAB => ?_, fun hPB => ssubset_of_ssubset_of_subset hAP hPB⟩⟩
    have hmin := hspec.2 B (Finset.mem_filter.mpr ⟨hBF, hAB⟩)
    obtain ⟨x, hxA⟩ := hne A hAF
    rcases hlam _ hPF B hBF with hsub | hsub | hdisj
    · exact hsub
    · have heq := Finset.eq_of_subset_of_card_le hsub hmin
      rw [heq]
    · exact absurd (hAB.subset hxA) (Finset.disjoint_left.mp hdisj (hAP.subset hxA))
  · simp only [h, ↓reduceDIte] at hP
    cases hP

private def ResEdge (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) : Vert → Vert → Prop
  | .left x, v => ∃ p ∈ E \ S, p.1 = x ∧ minAv F' p = v
  | .node A, .left x => ∃ p ∈ S, p.1 = x ∧ minAv F' p = .node A
  | .node A, v =>
      (A ∈ F' ∧ (S ∩ A).card < b A ∧ parentAv F' A = v) ∨
      (∃ C ∈ F', 0 < (S ∩ C).card ∧ parentAv F' C = .node A ∧ v = .node C)
  | .sink, _ => False

private def ValidPath (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) (vs : List Vert) (u : Vert) : Prop :=
  vs ≠ [] ∧ vs.Nodup ∧
  (∃ x0 ∈ E.image Prod.fst, x0 ∉ S.image Prod.fst ∧ vs.head? = some (.left x0)) ∧
  vs.getLast? = some u ∧
  ∀ i (hi : i + 1 < vs.length), ResEdge E F' b S vs[i] vs[i + 1]

private def Reach (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) (u : Vert) : Prop :=
  ∃ vs, ValidPath E F' b S vs u

private lemma reach_step (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ) (S : Finset (ℕ × Bool)) {u v : Vert}
    (hu : Reach E F' b S u) (he : ResEdge E F' b S u v) : Reach E F' b S v := by
  classical
  obtain ⟨vs, hne, hnodup, ⟨x0, hx0E, hx0S, hhead⟩, hlast, hchain⟩ := hu
  by_cases hv : v ∈ vs
  · obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv
    let vs' := vs.take (k + 1)
    have hlen' : vs'.length = k + 1 := by
      dsimp only [vs']; rw [List.length_take]; omega
    have hne' : vs' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    have hnodup' : vs'.Nodup := hnodup.take
    have hhead' : vs'.head? = some (.left x0) := by
      have hpos : 0 < vs.length := by omega
      have h0 : vs[0] = .left x0 := by
        rw [List.head?_eq_getElem?] at hhead
        rw [List.getElem?_eq_getElem hpos] at hhead
        exact Option.some.inj hhead
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < vs'.length)]
      congr 1
      dsimp only [vs']
      rw [List.getElem_take]
      exact h0
    have hlast' : vs'.getLast? = some v := by
      rw [List.getLast?_eq_getElem?, hlen']
      have hidx : (k + 1) - 1 = k := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega : k < vs'.length)]
      congr 1
      dsimp only [vs']
      rw [List.getElem_take]
      exact hvk
    refine ⟨vs', hne', hnodup', ⟨x0, hx0E, hx0S, hhead'⟩, hlast', ?_⟩
    intro i hi
    have hi_lt : i + 1 < vs.length := by omega
    have h1 : vs'[i] = vs[i] := by dsimp only [vs']; exact List.getElem_take
    have h2 : vs'[i + 1] = vs[i + 1] := by dsimp only [vs']; exact List.getElem_take
    rw [h1, h2]
    exact hchain i hi_lt
  · let vs' := vs ++ [v]
    have hne' : vs' ≠ [] := List.append_ne_nil_of_right_ne_nil vs (List.cons_ne_nil v [])
    have hnodup' : vs'.Nodup := by
      dsimp only [vs']
      rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton v, ?_⟩
      intro a ha b hb heq
      simp only [List.mem_singleton] at hb
      subst hb; subst heq
      exact hv ha
    have hhead' : vs'.head? = some (.left x0) := by
      dsimp only [vs']
      rw [List.head?_append_of_ne_nil _ hne]
      exact hhead
    have hlast' : vs'.getLast? = some v := by
      dsimp only [vs']
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]
      rfl
    have hpos : 0 < vs.length := List.length_pos_iff.mpr hne
    have hu_eq : vs[vs.length - 1] = u := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    refine ⟨vs', hne', hnodup', ⟨x0, hx0E, hx0S, hhead'⟩, hlast', ?_⟩
    intro i hi
    have hlen' : vs'.length = vs.length + 1 := by simp [vs']
    by_cases hilt : i + 1 < vs.length
    · have h1 : vs'[i] = vs[i] := List.getElem_append_left (by omega)
      have h2 : vs'[i + 1] = vs[i + 1] := List.getElem_append_left hilt
      rw [h1, h2]
      exact hchain i hilt
    · have hi_eq : i = vs.length - 1 := by omega
      have h1 : vs'[i] = u := by
        rw [List.getElem_append_left (by omega : i < vs.length)]
        simpa only [hi_eq] using hu_eq
      have h2 : vs'[i + 1] = v := by
        dsimp only [vs']
        rw [List.getElem_append_right (by omega : vs.length ≤ i + 1)]
        have hz : i + 1 - vs.length = 0 := by omega
        simp only [hz, List.getElem_cons_zero]
      rw [h1, h2]
      exact he

private lemma augment_cap_one (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ)
    (hlam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hne : ∀ A ∈ F', A.Nonempty)
    (S : Finset (ℕ × Bool)) (vs : List Vert) (hnodup : vs.Nodup) (x0 : ℕ)
    (L : ℕ) (hL_eq : L + 1 = vs.length)
    (hhead_val : vs[0]'(by omega) = .left x0)
    (hlast_val : vs[vs.length - 1]'(by omega) = .sink)
    (hchain : ∀ i (hi : i + 1 < vs.length), ResEdge E F' b S vs[i] vs[i + 1])
    (stepAdd stepRem : Fin L → Option (ℕ × Bool))
    (hstepAdd_spec : ∀ (i : Fin L) (p : ℕ × Bool), stepAdd i = some p →
      p ∈ E \ S ∧ vs[i.val]'(by omega) = .left p.1 ∧ minAv F' p = vs[i.val + 1]'(by omega))
    (hstepAdd_of_left : ∀ (i : Fin L) (x : ℕ), vs[i.val]'(by omega) = .left x →
      ∃ p, stepAdd i = some p ∧ p.1 = x)
    (hstepRem_spec : ∀ (i : Fin L) (p : ℕ × Bool), stepRem i = some p →
      p ∈ S ∧ vs[i.val + 1]'(by omega) = .left p.1 ∧ minAv F' p = vs[i.val]'(by omega))
    (hstepRem_of_left : ∀ (i : Fin L) (x : ℕ), vs[i.val + 1]'(by omega) = .left x →
      ∃ p, stepRem i = some p ∧ p.1 = x)
    (AddSet RemSet : Finset (ℕ × Bool))
    (hAdd_eq : AddSet = Finset.univ.biUnion (fun i : Fin L => (stepAdd i).toFinset))
    (hRem_eq : RemSet = Finset.univ.biUnion (fun i : Fin L => (stepRem i).toFinset))
    (hRem_sub : RemSet ⊆ S) (hdisj_SA : Disjoint (S \ RemSet) AddSet)
    (A : Finset (ℕ × Bool)) (hAF : A ∈ F') (hSA_le : (S ∩ A).card ≤ b A) :
    (((S \ RemSet) ∪ AddSet) ∩ A).card ≤ b A := by
  classical
  let inSub : Vert → ℤ := fun v => match v with | .node B => if B ⊆ A then 1 else 0 | _ => 0
  have hinSub_minAv : ∀ p : ℕ × Bool, inSub (minAv F' p) = if p ∈ A then 1 else 0 := by
    intro p
    dsimp only [minAv]
    cases hmp : minA F' p with
    | none =>
      have hnotA : p ∉ A := (minA_none_iff F' p).mp hmp A hAF
      simp only [inSub, hnotA, ↓reduceIte]
    | some M =>
      have hspec := minA_some_spec F' hlam p M hmp
      dsimp only [inSub]
      simp only [hspec.2.2 A hAF]
  have hstep_ineq : ∀ i : Fin L,
      ((if ∃ p, stepAdd i = some p ∧ p ∈ A then (1 : ℤ) else 0) -
       (if ∃ p, stepRem i = some p ∧ p ∈ A then (1 : ℤ) else 0)) ≤
      (inSub (vs[i.val + 1]'(by omega)) - inSub (vs[i.val]'(by omega))) +
      (if vs[i.val]'(by omega) = .node A ∧ (S ∩ A).card < b A then (1 : ℤ) else 0) := by
    intro i
    have he := hchain i.val (by omega)
    cases h1 : vs[i.val]'(by omega) with
    | sink =>
      rw [h1] at he; exact absurd he id
    | left x =>
      obtain ⟨p, hpAdd, _⟩ := hstepAdd_of_left i x h1
      have hspec := hstepAdd_spec i p hpAdd
      have hnoRem : ¬ ∃ q, stepRem i = some q ∧ q ∈ A := by
        rintro ⟨q, hq, _⟩
        have hv := (hstepRem_spec i q hq).2.2
        rw [h1] at hv
        dsimp only [minAv] at hv
        cases hm : minA F' q with
        | none => rw [hm] at hv; exact Vert.noConfusion hv
        | some M => rw [hm] at hv; exact Vert.noConfusion hv
      have hexAdd : (∃ q, stepAdd i = some q ∧ q ∈ A) ↔ p ∈ A := by
        constructor
        · rintro ⟨q, hq, hqA⟩; rw [Option.some.inj (hpAdd.symm.trans hq)]; exact hqA
        · intro hpA; exact ⟨p, hpAdd, hpA⟩
      simp only [hexAdd, hnoRem, ↓reduceIte, sub_zero]
      rw [← hspec.2.2, hinSub_minAv p]
      have hleft0 : inSub (.left x) = 0 := rfl
      rw [hleft0, sub_zero]
      have hnn : (0 : ℤ) ≤ if Vert.left x = .node A ∧ (S ∩ A).card < b A then 1 else 0 := by
        split_ifs <;> omega
      linarith
    | node B =>
      have hnoAdd : ¬ ∃ p, stepAdd i = some p ∧ p ∈ A := by
        rintro ⟨p, hp, _⟩
        have hv := (hstepAdd_spec i p hp).2.1
        rw [h1] at hv; exact Vert.noConfusion hv
      cases h2 : vs[i.val + 1]'(by omega) with
      | left x =>
        obtain ⟨p, hpRem, _⟩ := hstepRem_of_left i x h2
        have hspec := hstepRem_spec i p hpRem
        have hexRem : (∃ q, stepRem i = some q ∧ q ∈ A) ↔ p ∈ A := by
          constructor
          · rintro ⟨q, hq, hqA⟩; rw [Option.some.inj (hpRem.symm.trans hq)]; exact hqA
          · intro hpA; exact ⟨p, hpRem, hpA⟩
        simp only [hnoAdd, hexRem, ↓reduceIte, zero_sub]
        have hinB : inSub (.node B) = if p ∈ A then 1 else 0 := by
          rw [← h1, ← hspec.2.2, hinSub_minAv p]
        rw [hinB]
        have hnn : (0 : ℤ) ≤ if Vert.node B = .node A ∧ (S ∩ A).card < b A then 1 else 0 := by
          split_ifs <;> omega
        dsimp only [inSub]
        linarith
      | node D =>
        have hnoRem : ¬ ∃ q, stepRem i = some q ∧ q ∈ A := by
          rintro ⟨q, hq, _⟩
          have hv := (hstepRem_spec i q hq).2.1
          rw [h2] at hv; exact Vert.noConfusion hv
        simp only [hnoAdd, hnoRem, ↓reduceIte, sub_self]
        rw [h1, h2] at he
        rcases he with ⟨hBF, hlt, hpar⟩ | ⟨C, hCF, _, hpar, hDC⟩
        · by_cases hBA : B = A
          · subst hBA
            have hcond : Vert.node B = .node B ∧ (S ∩ B).card < b B := ⟨rfl, hlt⟩
            simp only [hcond, and_self, ↓reduceIte]
            dsimp only [inSub]
            split_ifs <;> omega
          · have hin_eq : inSub (.node D) = inSub (.node B) := by
              dsimp only [parentAv] at hpar
              cases hpB : parentA F' B with
              | none => rw [hpB] at hpar; exact Vert.noConfusion hpar
              | some P =>
                rw [hpB] at hpar
                have hPD : P = D := Vert.node.inj hpar
                subst hPD
                have hspec := parentA_some_spec F' hlam hne B hBF P hpB
                dsimp only [inSub]
                by_cases hBsub : B ⊆ A
                · have hBss : B ⊂ A := ssubset_of_subset_of_ne hBsub hBA
                  have hPsub : P ⊆ A := (hspec.2.2 A hAF).mp hBss
                  simp only [hBsub, hPsub, ↓reduceIte]
                · have hPnot : ¬ P ⊆ A := fun h => hBsub (hspec.2.1.subset.trans h)
                  simp only [hBsub, hPnot, ↓reduceIte]
            rw [hin_eq, sub_self, zero_add]
            split_ifs <;> omega
        · have hCD : C = D := Vert.node.inj hDC.symm
          subst hCD
          dsimp only [parentAv] at hpar
          cases hpC : parentA F' C with
          | none => rw [hpC] at hpar; exact Vert.noConfusion hpar
          | some P =>
            rw [hpC] at hpar
            have hPB : P = B := Vert.node.inj hpar
            subst hPB
            have hspec := parentA_some_spec F' hlam hne C hCF P hpC
            have hin_le : inSub (.node P) ≤ inSub (.node C) := by
              dsimp only [inSub]
              by_cases hPsub : P ⊆ A
              · have hCsub : C ⊆ A := hspec.2.1.subset.trans hPsub
                simp only [hPsub, hCsub, ↓reduceIte, le_rfl]
              · simp only [hPsub, ↓reduceIte]; split_ifs <;> omega
            have hnn : (0 : ℤ) ≤ if Vert.node P = .node A ∧ (S ∩ A).card < b A then 1 else 0 := by
              split_ifs <;> omega
            linarith
      | sink =>
        have hnoRem : ¬ ∃ q, stepRem i = some q ∧ q ∈ A := by
          rintro ⟨q, hq, _⟩
          have hv := (hstepRem_spec i q hq).2.1
          rw [h2] at hv; exact Vert.noConfusion hv
        simp only [hnoAdd, hnoRem, ↓reduceIte, sub_self]
        rw [h1, h2] at he
        rcases he with ⟨hBF, hlt, hpar⟩ | ⟨C, _, _, _, hbad⟩
        · by_cases hBA : B = A
          · subst hBA
            have hcond : Vert.node B = .node B ∧ (S ∩ B).card < b B := ⟨rfl, hlt⟩
            simp only [hcond, and_self, ↓reduceIte]
            dsimp only [inSub]
            split_ifs <;> omega
          · have hBnot : ¬ B ⊆ A := by
              intro hBsub
              have hBss : B ⊂ A := ssubset_of_subset_of_ne hBsub hBA
              dsimp only [parentAv] at hpar
              cases hpB : parentA F' B with
              | none => exact (parentA_none_iff F' B).mp hpB A hAF hBss
              | some P => rw [hpB] at hpar; exact Vert.noConfusion hpar
            dsimp only [inSub]
            simp only [hBnot, ↓reduceIte, sub_self, zero_add]
            split_ifs <;> omega
        · exact Vert.noConfusion hbad
  have hsum_step := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => hstep_ineq i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_step
  have htele : (∑ i : Fin L, (inSub (vs[i.val + 1]'(by omega)) - inSub (vs[i.val]'(by omega)))) = 0 := by
    have hgen : ∀ m (hm : m ≤ L),
        (∑ k ∈ Finset.range m, (inSub (vs.getD (k + 1) .sink) - inSub (vs.getD k .sink))) =
        inSub (vs.getD m .sink) - inSub (vs.getD 0 .sink) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        omega
    have hfin : (∑ i : Fin L, (inSub (vs[i.val + 1]'(by omega)) - inSub (vs[i.val]'(by omega)))) =
        ∑ k ∈ Finset.range L, (inSub (vs.getD (k + 1) .sink) - inSub (vs.getD k .sink)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => inSub (vs.getD (k + 1) .sink) - inSub (vs.getD k .sink))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val + 1 < vs.length),
        List.getElem?_eq_getElem (by omega : i.val < vs.length), Option.getD_some]
    rw [hfin, hgen L le_rfl]
    have hgetL : vs.getD L .sink = .sink := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : L < vs.length),
        Option.getD_some]
      have hidx : L = vs.length - 1 := by omega
      simpa only [hidx] using hlast_val
    have hget0 : vs.getD 0 .sink = .left x0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < vs.length),
        Option.getD_some]
      exact hhead_val
    rw [hgetL, hget0]
    simp [inSub]
  have hsum_add : (∑ i : Fin L, if ∃ p, stepAdd i = some p ∧ p ∈ A then (1 : ℤ) else 0) =
      ((AddSet ∩ A).card : ℤ) := by
    have hcard : (AddSet ∩ A).card =
        (Finset.univ.filter fun i : Fin L => ∃ p, stepAdd i = some p ∧ p ∈ A).card := by
      symm
      refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
      · intro i hi
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hi).2
        rw [hAdd_eq]
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Option.mem_toFinset.mpr hspec.1⟩, hspec.2⟩
      · intro i1 hi1 i2 hi2 heq
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hi1).2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hi2).2
        have hv1 := (hstepAdd_spec i1 _ hs1.1).2.1
        have hv2 := (hstepAdd_spec i2 _ hs2.1).2.1
        rw [heq] at hv1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (hv1.trans hv2.symm))
      · intro p hp
        obtain ⟨hpAdd, hpA⟩ := Finset.mem_inter.mp hp
        rw [hAdd_eq] at hpAdd
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hpAdd
        rw [Option.mem_toFinset] at hi
        have hmem : i ∈ Finset.univ.filter fun j : Fin L => ∃ q, stepAdd j = some q ∧ q ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨p, hi, hpA⟩⟩
        refine ⟨i, hmem, ?_⟩
        have hs := Classical.choose_spec (Finset.mem_filter.mp hmem).2
        exact Option.some.inj (hs.1.symm.trans hi)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
  have hsum_rem : (∑ i : Fin L, if ∃ p, stepRem i = some p ∧ p ∈ A then (1 : ℤ) else 0) =
      ((RemSet ∩ A).card : ℤ) := by
    have hcard : (RemSet ∩ A).card =
        (Finset.univ.filter fun i : Fin L => ∃ p, stepRem i = some p ∧ p ∈ A).card := by
      symm
      refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
      · intro i hi
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hi).2
        rw [hRem_eq]
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Option.mem_toFinset.mpr hspec.1⟩, hspec.2⟩
      · intro i1 hi1 i2 hi2 heq
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hi1).2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hi2).2
        have hv1 := (hstepRem_spec i1 _ hs1.1).2.1
        have hv2 := (hstepRem_spec i2 _ hs2.1).2.1
        rw [heq] at hv1
        have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hv1.trans hv2.symm)
        exact Fin.ext (by omega)
      · intro p hp
        obtain ⟨hpRem, hpA⟩ := Finset.mem_inter.mp hp
        rw [hRem_eq] at hpRem
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hpRem
        rw [Option.mem_toFinset] at hi
        have hmem : i ∈ Finset.univ.filter fun j : Fin L => ∃ q, stepRem j = some q ∧ q ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨p, hi, hpA⟩⟩
        refine ⟨i, hmem, ?_⟩
        have hs := Classical.choose_spec (Finset.mem_filter.mp hmem).2
        exact Option.some.inj (hs.1.symm.trans hi)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
  have hsum_bump : (∑ i : Fin L, if vs[i.val]'(by omega) = .node A ∧ (S ∩ A).card < b A then (1 : ℤ) else 0) ≤
      if (S ∩ A).card < b A then 1 else 0 := by
    by_cases hlt : (S ∩ A).card < b A
    · simp only [hlt, and_true, ↓reduceIte]
      have hsub : (Finset.univ.filter fun i : Fin L => vs[i.val]'(by omega) = .node A).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun i1 hi1 i2 hi2 => ?_)
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (h1.trans h2.symm))
      have heq : (∑ i : Fin L, if vs[i.val]'(by omega) = .node A then (1 : ℤ) else 0) =
          ((Finset.univ.filter fun i : Fin L => vs[i.val]'(by omega) = .node A).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
      rw [heq]
      exact Int.ofNat_le.mpr hsub
    · simp only [hlt, and_false, ↓reduceIte, Finset.sum_const_zero, le_refl]
  have hS'A : (((S \ RemSet) ∪ AddSet) ∩ A).card = (S ∩ A).card - (RemSet ∩ A).card + (AddSet ∩ A).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_SA)]
    have hsdiff : (S \ RemSet) ∩ A = (S ∩ A) \ (RemSet ∩ A) := by
      ext p; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.inter_subset_inter_right hRem_sub)]
  have hrem_le : (RemSet ∩ A).card ≤ (S ∩ A).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hRem_sub)
  have htele' : (∑ i : Fin L, inSub (vs[i.val + 1]'(by omega))) -
      (∑ i : Fin L, inSub (vs[i.val]'(by omega))) = 0 := by
    rw [← Finset.sum_sub_distrib]; exact htele
  rw [htele', hsum_add, hsum_rem] at hsum_step
  have hdiff_le : ((AddSet ∩ A).card : ℤ) - ((RemSet ∩ A).card : ℤ) ≤
      if (S ∩ A).card < b A then 1 else 0 := by linarith
  by_cases hlt : (S ∩ A).card < b A
  · simp only [hlt, ↓reduceIte] at hdiff_le
    omega
  · simp only [hlt, ↓reduceIte] at hdiff_le
    omega

private lemma augment_of_reach_sink (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ)
    (hlam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hne : ∀ A ∈ F', A.Nonempty)
    (S : Finset (ℕ × Bool)) (hS : okS E F' b S)
    (hreach : Reach E F' b S .sink) :
    ∃ S', okS E F' b S' ∧ S'.card = S.card + 1 := by
  classical
  obtain ⟨vs, hne_vs, hnodup, ⟨x0, hx0E, hx0S, hhead⟩, hlast, hchain⟩ := hreach
  have hlen_ge2 : 2 ≤ vs.length := by
    have hpos : 0 < vs.length := List.length_pos_iff.mpr hne_vs
    by_contra hlt
    have hlen1 : vs.length = 1 := by omega
    have h0 : vs[0] = .left x0 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hhead
      exact Option.some.inj hhead
    have hlast0 : vs[0] = .sink := by
      rw [List.getLast?_eq_getElem?, hlen1] at hlast
      simp only [Nat.sub_self, List.getElem?_eq_getElem hpos, Option.some.injEq] at hlast
      exact hlast
    rw [h0] at hlast0
    exact Vert.noConfusion hlast0
  have hhead_val : vs[0] = .left x0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hlast_val : vs[vs.length - 1] = .sink := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  let L := vs.length - 1
  have hL_eq : L + 1 = vs.length := by omega
  let stepAdd : Fin L → Option (ℕ × Bool) := fun i =>
    match h : vs[i.val]'(by omega) with
    | .left x =>
        have he : ResEdge E F' b S (.left x) (vs[i.val + 1]'(by omega)) := by
          have := hchain i.val (by omega)
          rwa [h] at this
        some (Classical.choose he)
    | _ => none
  let stepRem : Fin L → Option (ℕ × Bool) := fun i =>
    match h2 : vs[i.val + 1]'(by omega) with
    | .left x =>
        match h1 : vs[i.val]'(by omega) with
        | .node A =>
            have he : ResEdge E F' b S (.node A) (.left x) := by
              have := hchain i.val (by omega)
              rwa [h1, h2] at this
            some (Classical.choose he)
        | _ => none
    | _ => none
  have hstepAdd_spec : ∀ (i : Fin L) (p : ℕ × Bool), stepAdd i = some p →
      p ∈ E \ S ∧ vs[i.val]'(by omega) = .left p.1 ∧ minAv F' p = vs[i.val + 1]'(by omega) := by
    intro i p hp
    dsimp only [stepAdd] at hp
    split at hp
    · rename_i x hx
      have hpeq : Classical.choose (by
        have := hchain i.val (by omega); rwa [hx] at this :
          ResEdge E F' b S (.left x) (vs[i.val + 1]'(by omega))) = p := Option.some.inj hp
      have hspec := Classical.choose_spec (by
        have := hchain i.val (by omega); rwa [hx] at this :
          ResEdge E F' b S (.left x) (vs[i.val + 1]'(by omega)))
      rw [hpeq] at hspec
      exact ⟨hspec.1, by rw [hspec.2.1]; exact hx, hspec.2.2⟩
    · cases hp
  have hstepAdd_of_left : ∀ (i : Fin L) (x : ℕ), vs[i.val]'(by omega) = .left x →
      ∃ p, stepAdd i = some p ∧ p.1 = x := by
    intro i x hx
    dsimp only [stepAdd]
    split
    · rename_i x' hx'
      have hxx : x' = x := Vert.left.inj (hx'.symm.trans hx)
      subst hxx
      have hspec := Classical.choose_spec (by
        have := hchain i.val (by omega); rwa [hx'] at this :
          ResEdge E F' b S (.left x') (vs[i.val + 1]'(by omega)))
      exact ⟨_, rfl, hspec.2.1⟩
    · rename_i hnot; exact absurd hx (hnot x)
  have hstepRem_spec : ∀ (i : Fin L) (p : ℕ × Bool), stepRem i = some p →
      p ∈ S ∧ vs[i.val + 1]'(by omega) = .left p.1 ∧ minAv F' p = vs[i.val]'(by omega) := by
    intro i p hp
    dsimp only [stepRem] at hp
    split at hp
    · rename_i x hx
      split at hp
      · rename_i A hA
        have hpeq := Option.some.inj hp
        have hspec := Classical.choose_spec (by
          have := hchain i.val (by omega); rwa [hA, hx] at this :
            ResEdge E F' b S (.node A) (.left x))
        rw [hpeq] at hspec
        exact ⟨hspec.1, by rw [hspec.2.1]; exact hx, by rw [hspec.2.2, ← hA]⟩
      · cases hp
    · cases hp
  have hstepRem_of_left : ∀ (i : Fin L) (x : ℕ), vs[i.val + 1]'(by omega) = .left x →
      ∃ p, stepRem i = some p ∧ p.1 = x := by
    intro i x hx
    have he := hchain i.val (by omega)
    rw [hx] at he
    cases h1 : vs[i.val]'(by omega) with
    | left y =>
      rw [h1] at he
      obtain ⟨p, _, _, hmin⟩ := he
      dsimp only [minAv] at hmin
      cases hm : minA F' p with
      | none => rw [hm] at hmin; exact Vert.noConfusion hmin
      | some M => rw [hm] at hmin; exact Vert.noConfusion hmin
    | sink =>
      rw [h1] at he
      exact absurd he id
    | node A =>
      dsimp only [stepRem]
      split
      · rename_i x' hx'
        have hxx : x' = x := Vert.left.inj (hx'.symm.trans hx)
        subst hxx
        split
        · rename_i A' hA'
          have hspec := Classical.choose_spec (by
            have := hchain i.val (by omega); rwa [hA', hx'] at this :
              ResEdge E F' b S (.node A') (.left x'))
          exact ⟨_, rfl, hspec.2.1⟩
        · rename_i hnot; exact absurd h1 (hnot A)
      · rename_i hnot; exact absurd hx (hnot x)
  let AddSet : Finset (ℕ × Bool) := Finset.univ.biUnion (fun i : Fin L => (stepAdd i).toFinset)
  let RemSet : Finset (ℕ × Bool) := Finset.univ.biUnion (fun i : Fin L => (stepRem i).toFinset)
  have hAdd_sub : AddSet ⊆ E \ S := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    rw [Option.mem_toFinset] at hpi
    exact (hstepAdd_spec i p hpi).1
  have hRem_sub : RemSet ⊆ S := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    rw [Option.mem_toFinset] at hpi
    exact (hstepRem_spec i p hpi).1
  have hAdd_inj : Set.InjOn Prod.fst (↑AddSet : Set (ℕ × Bool)) := by
    intro p1 hp1 p2 hp2 hfst
    obtain ⟨i1, _, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp1)
    obtain ⟨i2, _, h2⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp2)
    rw [Option.mem_toFinset] at h1 h2
    have hv1 := (hstepAdd_spec i1 p1 h1).2.1
    have hv2 := (hstepAdd_spec i2 p2 h2).2.1
    have hveq : vs[i1.val]'(by omega) = vs[i2.val]'(by omega) := by rw [hv1, hv2, hfst]
    have hieq : i1 = i2 := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hveq)
    subst hieq
    exact Option.some.inj (h1.symm.trans h2)
  have hRem_inj : Set.InjOn Prod.fst (↑RemSet : Set (ℕ × Bool)) :=
    hS.2.1.mono (Finset.coe_subset.mpr hRem_sub)
  have hAdd_im : AddSet.image Prod.fst = insert x0 (RemSet.image Prod.fst) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, AddSet, RemSet, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Option.mem_toFinset]
    constructor
    · rintro ⟨p, ⟨i, hi⟩, rfl⟩
      have hvi := (hstepAdd_spec i p hi).2.1
      by_cases hi0 : i.val = 0
      · left
        have hv0 : vs[i.val]'(by omega) = .left x0 := by simpa only [hi0] using hhead_val
        exact Vert.left.inj (hvi.symm.trans hv0)
      · right
        let j : Fin L := ⟨i.val - 1, by omega⟩
        have hvj : vs[j.val + 1]'(by omega) = .left p.1 := by
          have : j.val + 1 = i.val := by dsimp only [j]; omega
          simpa only [this] using hvi
        obtain ⟨q, hq, hqfst⟩ := hstepRem_of_left j p.1 hvj
        exact ⟨q, ⟨j, hq⟩, hqfst⟩
    · rintro (hx0 | ⟨q, ⟨j, hj⟩, rfl⟩)
      · rw [hx0]
        let i0 : Fin L := ⟨0, by omega⟩
        obtain ⟨p, hp, hpfst⟩ := hstepAdd_of_left i0 x0 hhead_val
        exact ⟨p, ⟨i0, hp⟩, hpfst⟩
      · have hvj := (hstepRem_spec j q hj).2.1
        have hltL : j.val + 1 < L := by
          by_contra hge
          have heq : j.val + 1 = vs.length - 1 := by omega
          have hsink : vs[j.val + 1]'(by omega) = .sink := by simpa only [heq] using hlast_val
          rw [hvj] at hsink
          exact Vert.noConfusion hsink
        let i : Fin L := ⟨j.val + 1, hltL⟩
        obtain ⟨p, hp, hpfst⟩ := hstepAdd_of_left i q.1 hvj
        exact ⟨p, ⟨i, hp⟩, hpfst⟩
  have hx0_not_Rem : x0 ∉ RemSet.image Prod.fst := by
    intro hmem
    exact hx0S (Finset.image_subset_image hRem_sub hmem)
  have hAdd_card : AddSet.card = RemSet.card + 1 := by
    rw [← Finset.card_image_of_injOn hAdd_inj, ← Finset.card_image_of_injOn hRem_inj,
      hAdd_im, Finset.card_insert_of_notMem hx0_not_Rem]
  let S' : Finset (ℕ × Bool) := (S \ RemSet) ∪ AddSet
  have hdisj_SA : Disjoint (S \ RemSet) AddSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (hAdd_sub hp2)).2 (Finset.sdiff_subset hp1)
  have hS'_card : S'.card = S.card + 1 := by
    dsimp only [S']
    rw [Finset.card_union_of_disjoint hdisj_SA, Finset.card_sdiff_of_subset hRem_sub, hAdd_card]
    have hle := Finset.card_le_card hRem_sub
    omega
  have hS'_sub : S' ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact hS.1 (Finset.sdiff_subset h1)
    · exact (Finset.mem_sdiff.mp (hAdd_sub h2)).1
  have hS'_inj : Set.InjOn Prod.fst (↑S' : Set (ℕ × Bool)) := by
    intro p1 hp1 p2 hp2 hfst
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp1) with h1 | h1 <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp2) with h2 | h2
    · exact hS.2.1 (Finset.mem_coe.mpr (Finset.sdiff_subset h1))
        (Finset.mem_coe.mpr (Finset.sdiff_subset h2)) hfst
    · exfalso
      have hx_in : p2.1 ∈ insert x0 (RemSet.image Prod.fst) := by
        rw [← hAdd_im]; exact Finset.mem_image_of_mem Prod.fst h2
      rw [← hfst] at hx_in
      rcases Finset.mem_insert.mp hx_in with heq | hrem
      · rw [← heq] at hx0S
        exact hx0S (Finset.mem_image_of_mem Prod.fst (Finset.sdiff_subset h1))
      · obtain ⟨q, hqR, hqfst⟩ := Finset.mem_image.mp hrem
        have hpeq : p1 = q := hS.2.1 (Finset.mem_coe.mpr (Finset.sdiff_subset h1))
          (Finset.mem_coe.mpr (hRem_sub hqR)) hqfst.symm
        exact (Finset.mem_sdiff.mp h1).2 (hpeq ▸ hqR)
    · exfalso
      have hx_in : p1.1 ∈ insert x0 (RemSet.image Prod.fst) := by
        rw [← hAdd_im]; exact Finset.mem_image_of_mem Prod.fst h1
      rw [hfst] at hx_in
      rcases Finset.mem_insert.mp hx_in with heq | hrem
      · rw [← heq] at hx0S
        exact hx0S (Finset.mem_image_of_mem Prod.fst (Finset.sdiff_subset h2))
      · obtain ⟨q, hqR, hqfst⟩ := Finset.mem_image.mp hrem
        have hpeq : p2 = q := hS.2.1 (Finset.mem_coe.mpr (Finset.sdiff_subset h2))
          (Finset.mem_coe.mpr (hRem_sub hqR)) hqfst.symm
        exact (Finset.mem_sdiff.mp h2).2 (hpeq ▸ hqR)
    · exact hAdd_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hfst
  have hS'_cap : ∀ A ∈ F', (S' ∩ A).card ≤ b A := fun A hAF =>
    augment_cap_one E F' b hlam hne S vs hnodup x0 L hL_eq hhead_val hlast_val hchain
      stepAdd stepRem hstepAdd_spec hstepAdd_of_left hstepRem_spec hstepRem_of_left
      AddSet RemSet rfl rfl hRem_sub hdisj_SA A hAF (hS.2.2 A hAF)
  exact ⟨S', ⟨hS'_sub, hS'_inj, hS'_cap⟩, hS'_card⟩

private lemma cut_of_no_reach_sink (E : Finset (ℕ × Bool)) (F' : Finset (Finset (ℕ × Bool)))
    (b : Finset (ℕ × Bool) → ℕ)
    (hlam : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hne : ∀ A ∈ F', A.Nonempty)
    (S : Finset (ℕ × Bool)) (hS : okS E F' b S)
    (hno : ¬ Reach E F' b S .sink) :
    ∃ J ⊆ F', costN E b J ≤ S.card := by
  classical
  let J : Finset (Finset (ℕ × Bool)) :=
    F'.filter fun A => Reach E F' b S (.node A) ∧ ¬ Reach E F' b S (parentAv F' A)
  have hJF' : J ⊆ F' := Finset.filter_subset _ F'
  have hJ_sat : ∀ A ∈ J, (S ∩ A).card = b A := by
    intro A hAJ
    obtain ⟨hAF, hRA, hnotP⟩ := Finset.mem_filter.mp hAJ
    have hle := hS.2.2 A hAF
    by_contra hne_b
    have hlt : (S ∩ A).card < b A := by omega
    have he : ResEdge E F' b S (.node A) (parentAv F' A) := by
      dsimp only [parentAv]
      cases hpA : parentA F' A with
      | none => exact Or.inl ⟨hAF, hlt, by simp only [parentAv, hpA]⟩
      | some P => exact Or.inl ⟨hAF, hlt, by simp only [parentAv, hpA]⟩
    exact hnotP (reach_step E F' b S hRA he)
  have hJ_disj : ∀ A1 ∈ J, ∀ A2 ∈ J, A1 ≠ A2 → Disjoint (S ∩ A1) (S ∩ A2) := by
    intro A1 hA1 A2 hA2 hne12
    have hclaim : ∀ X ∈ J, ∀ Y ∈ J, X ⊂ Y → Disjoint (S ∩ X) (S ∩ Y) := by
      intro X hXJ Y hYJ hXY
      rw [Finset.disjoint_left]
      intro p hpX hpY
      obtain ⟨hXF, _, hnotPX⟩ := Finset.mem_filter.mp hXJ
      obtain ⟨hYF, hRY, _⟩ := Finset.mem_filter.mp hYJ
      let M : Finset (Finset (ℕ × Bool)) :=
        F'.filter fun C => X ⊆ C ∧ C ⊂ Y ∧ ¬ Reach E F' b S (.node C)
      have hMne : M.Nonempty := by
        cases hpX : parentA F' X with
        | none => exact absurd hXY ((parentA_none_iff F' X).mp hpX Y hYF)
        | some P =>
          have hPspec := parentA_some_spec F' hlam hne X hXF P hpX
          have hPY : P ⊆ Y := (hPspec.2.2 Y hYF).mp hXY
          have hnotP : ¬ Reach E F' b S (.node P) := by
            simpa only [parentAv, hpX] using hnotPX
          have hPneY : P ≠ Y := fun heq => hnotP (heq ▸ hRY)
          exact ⟨P, Finset.mem_filter.mpr ⟨hPspec.1, hPspec.2.1.subset,
            ssubset_of_subset_of_ne hPY hPneY, hnotP⟩⟩
      obtain ⟨C, hCM, hCmax⟩ := Finset.exists_max_image M Finset.card hMne
      obtain ⟨hCF, hXC, hCY, hnotRC⟩ := Finset.mem_filter.mp hCM
      cases hpC : parentA F' C with
      | none => exact absurd hCY ((parentA_none_iff F' C).mp hpC Y hYF)
      | some Q =>
        have hQspec := parentA_some_spec F' hlam hne C hCF Q hpC
        have hQY : Q ⊆ Y := (hQspec.2.2 Y hYF).mp hCY
        have hRQ : Reach E F' b S (.node Q) := by
          by_cases hQYeq : Q = Y
          · exact hQYeq ▸ hRY
          · by_contra hnotRQ
            have hQM : Q ∈ M := Finset.mem_filter.mpr ⟨hQspec.1, hXC.trans hQspec.2.1.subset,
              ssubset_of_subset_of_ne hQY hQYeq, hnotRQ⟩
            have hle := hCmax Q hQM
            have hlt := Finset.card_lt_card hQspec.2.1
            omega
        have hpos : 0 < (S ∩ C).card := Finset.card_pos.mpr
          ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpX).1, hXC (Finset.mem_inter.mp hpX).2⟩⟩
        have he : ResEdge E F' b S (.node Q) (.node C) :=
          Or.inr ⟨C, hCF, hpos, by simp only [parentAv, hpC], rfl⟩
        exact hnotRC (reach_step E F' b S hRQ he)
    have hF1 := (Finset.mem_filter.mp hA1).1
    have hF2 := (Finset.mem_filter.mp hA2).1
    rcases hlam A1 hF1 A2 hF2 with hsub | hsub | hdisj
    · exact hclaim A1 hA1 A2 hA2 (ssubset_of_subset_of_ne hsub hne12)
    · exact (hclaim A2 hA2 A1 hA1 (ssubset_of_subset_of_ne hsub hne12.symm)).symm
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have hsum_b : (∑ A ∈ J, b A) = (S.filter fun p => p ∈ J.biUnion id).card := by
    have h1 : (∑ A ∈ J, b A) = ∑ A ∈ J, (S ∩ A).card :=
      Finset.sum_congr rfl (fun A hAJ => (hJ_sat A hAJ).symm)
    have h2 : (J.biUnion (fun A => S ∩ A)).card = ∑ A ∈ J, (S ∩ A).card :=
      Finset.card_biUnion (fun A1 hA1 A2 hA2 hne12 => hJ_disj A1 hA1 A2 hA2 hne12)
    have h3 : J.biUnion (fun A => S ∩ A) = S.filter fun p => p ∈ J.biUnion id := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, id_eq]
      constructor
      · rintro ⟨A, hAJ, hpS, hpA⟩; exact ⟨hpS, ⟨A, hAJ, hpA⟩⟩
      · rintro ⟨hpS, ⟨A, hAJ, hpA⟩⟩; exact ⟨A, hAJ, hpS, hpA⟩
    rw [h1, ← h2, h3]
  have hleft_le : leftN E J ≤ (S.filter fun p => p ∉ J.biUnion id).card := by
    have hsub_im : (E.filter fun p => p ∉ J.biUnion id).image Prod.fst ⊆
        (S.filter fun p => p ∉ J.biUnion id).image Prod.fst := by
      intro x hx
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpE, hpNotJ⟩ := Finset.mem_filter.mp hpF
      by_cases hpS : p ∈ S
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpNotJ⟩, rfl⟩
      · have hnotRx : ¬ Reach E F' b S (.left p.1) := by
          intro hRx
          have he : ResEdge E F' b S (.left p.1) (minAv F' p) :=
            ⟨p, Finset.mem_sdiff.mpr ⟨hpE, hpS⟩, rfl, rfl⟩
          have hRmin := reach_step E F' b S hRx he
          cases hmp : minA F' p with
          | none =>
            simp only [minAv, hmp] at hRmin
            exact hno hRmin
          | some M =>
            simp only [minAv, hmp] at hRmin
            have hMspec := minA_some_spec F' hlam p M hmp
            let U := F'.filter fun A => M ⊆ A ∧ Reach E F' b S (.node A)
            have hUne : U.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hMspec.1, le_rfl, hRmin⟩⟩
            obtain ⟨A, hAU, hAmax⟩ := Finset.exists_max_image U Finset.card hUne
            obtain ⟨hAF, hMA, hRA⟩ := Finset.mem_filter.mp hAU
            have hnotPA : ¬ Reach E F' b S (parentAv F' A) := by
              cases hpA : parentA F' A with
              | none => simp only [parentAv, hpA]; exact hno
              | some Q =>
                simp only [parentAv, hpA]
                intro hRQ
                have hQspec := parentA_some_spec F' hlam hne A hAF Q hpA
                have hQU : Q ∈ U := Finset.mem_filter.mpr
                  ⟨hQspec.1, hMA.trans hQspec.2.1.subset, hRQ⟩
                have hle := hAmax Q hQU
                have hlt := Finset.card_lt_card hQspec.2.1
                omega
            have hAJ : A ∈ J := Finset.mem_filter.mpr ⟨hAF, hRA, hnotPA⟩
            exact hpNotJ (Finset.mem_biUnion.mpr ⟨A, hAJ, hMA hMspec.2.1⟩)
        have hxS : p.1 ∈ S.image Prod.fst := by
          by_contra hxNotS
          apply hnotRx
          refine ⟨[.left p.1], List.cons_ne_nil _ _, List.nodup_singleton _,
            ⟨p.1, Finset.mem_image_of_mem Prod.fst hpE, hxNotS, rfl⟩, rfl, ?_⟩
          intro i hi; simp at hi
        obtain ⟨q, hqS, hqfst⟩ := Finset.mem_image.mp hxS
        have hqNotJ : q ∉ J.biUnion id := by
          intro hqJ
          obtain ⟨A, hAJ, hqA⟩ := Finset.mem_biUnion.mp hqJ
          obtain ⟨hAF, hRA, _⟩ := Finset.mem_filter.mp hAJ
          cases hmq : minA F' q with
          | none => exact absurd hqA ((minA_none_iff F' q).mp hmq A hAF)
          | some M =>
            have hMspec := minA_some_spec F' hlam q M hmq
            have hMA : M ⊆ A := (hMspec.2.2 A hAF).mp hqA
            let W := F'.filter fun C => M ⊆ C ∧ C ⊆ A ∧ Reach E F' b S (.node C)
            have hWne : W.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAF, hMA, le_rfl, hRA⟩⟩
            obtain ⟨C, hCW, hCmin⟩ := Finset.exists_min_image W Finset.card hWne
            obtain ⟨hCF, hMC, hCA, hRC⟩ := Finset.mem_filter.mp hCW
            by_cases hCM : C = M
            · subst hCM
              have he : ResEdge E F' b S (.node C) (.left q.1) :=
                ⟨q, hqS, rfl, by simp only [minAv, hmq]⟩
              have hRq := reach_step E F' b S hRC he
              rw [hqfst] at hRq
              exact hnotRx hRq
            · let Below := F'.filter fun D => M ⊆ D ∧ D ⊂ C
              have hBne : Below.Nonempty := ⟨M, Finset.mem_filter.mpr
                ⟨hMspec.1, le_rfl, ssubset_of_subset_of_ne hMC (Ne.symm hCM)⟩⟩
              obtain ⟨D, hDB, hDmax⟩ := Finset.exists_max_image Below Finset.card hBne
              obtain ⟨hDF, hMD, hDC⟩ := Finset.mem_filter.mp hDB
              have hparD : parentA F' D = some C := by
                cases hpD : parentA F' D with
                | none => exact absurd hDC ((parentA_none_iff F' D).mp hpD C hCF)
                | some Q =>
                  have hQspec := parentA_some_spec F' hlam hne D hDF Q hpD
                  have hQC : Q ⊆ C := (hQspec.2.2 C hCF).mp hDC
                  by_cases hQCeq : Q = C
                  · rw [hQCeq]
                  · exfalso
                    have hQB : Q ∈ Below := Finset.mem_filter.mpr
                      ⟨hQspec.1, hMD.trans hQspec.2.1.subset, ssubset_of_subset_of_ne hQC hQCeq⟩
                    have hle := hDmax Q hQB
                    have hlt := Finset.card_lt_card hQspec.2.1
                    omega
              have hposD : 0 < (S ∩ D).card := Finset.card_pos.mpr
                ⟨q, Finset.mem_inter.mpr ⟨hqS, hMD hMspec.2.1⟩⟩
              have he : ResEdge E F' b S (.node C) (.node D) :=
                Or.inr ⟨D, hDF, hposD, by simp only [parentAv, hparD], rfl⟩
              have hRD := reach_step E F' b S hRC he
              have hDW : D ∈ W := Finset.mem_filter.mpr ⟨hDF, hMD, hDC.subset.trans hCA, hRD⟩
              have hle := hCmin D hDW
              have hlt := Finset.card_lt_card hDC
              omega
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, hqNotJ⟩, hqfst⟩
    calc leftN E J
        ≤ ((S.filter fun p => p ∉ J.biUnion id).image Prod.fst).card := Finset.card_le_card hsub_im
      _ ≤ (S.filter fun p => p ∉ J.biUnion id).card := Finset.card_image_le
  have hpart : S.card =
      (S.filter fun p => p ∉ J.biUnion id).card + (S.filter fun p => p ∈ J.biUnion id).card := by
    have hunion : S = (S.filter fun p => p ∉ J.biUnion id) ∪ (S.filter fun p => p ∈ J.biUnion id) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (S.filter fun p => p ∉ J.biUnion id) (S.filter fun p => p ∈ J.biUnion id) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  refine ⟨J, hJF', ?_⟩
  dsimp only [costN]
  omega

end Hpz78vCutAux

private lemma hpz78v_cut_main : (by
  classical
  exact
    ∀ (E : Finset (ℕ × Bool)) (F : Finset (Finset (ℕ × Bool))) (b : Finset (ℕ × Bool) → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
      let left := fun J : Finset (Finset (ℕ × Bool)) =>
        ((E.filter fun p => p ∉ J.biUnion id).image Prod.fst).card
      let cost := fun J => left J + ∑ A ∈ J, b A
      let ok := fun S : Finset (ℕ × Bool) => S ⊆ E ∧
        Set.InjOn Prod.fst (↑S : Set (ℕ × Bool)) ∧ ∀ A ∈ F, (S ∩ A).card ≤ b A
      ∃ J ⊆ F, (∀ K ⊆ F, cost J ≤ cost K) ∧
        IsGreatest {m : ℕ | ∃ S, ok S ∧ S.card = m} (cost J)) := by
  classical
  intro E F b hlam
  dsimp only
  let F' : Finset (Finset (ℕ × Bool)) := F.erase ∅
  have hF'sub : F' ⊆ F := Finset.erase_subset ∅ F
  have hlam' : ∀ A ∈ F', ∀ B ∈ F', A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
    fun A hA B hB => hlam A (hF'sub hA) B (hF'sub hB)
  have hne' : ∀ A ∈ F', A.Nonempty := fun A hA =>
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
  have hok_iff : ∀ S, Hpz78vCutAux.okS E F b S ↔ Hpz78vCutAux.okS E F' b S := by
    intro S
    dsimp only [Hpz78vCutAux.okS]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun A hA => h3 A (hF'sub hA)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun A hA => ?_⟩
      by_cases hAe : A = ∅
      · subst hAe; simp
      · exact h3 A (Finset.mem_erase.mpr ⟨hAe, hA⟩)
  let Feas : Finset (Finset (ℕ × Bool)) := E.powerset.filter (Hpz78vCutAux.okS E F' b)
  have hFeas_ne : Feas.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset E),
      Finset.empty_subset E, by simp, fun A _ => by simp⟩⟩
  obtain ⟨S, hSFeas, hSmax⟩ := Finset.exists_max_image Feas Finset.card hFeas_ne
  have hSok' : Hpz78vCutAux.okS E F' b S := (Finset.mem_filter.mp hSFeas).2
  have hno_sink : ¬ Hpz78vCutAux.Reach E F' b S .sink := by
    intro hreach
    obtain ⟨S', hS'ok, hS'card⟩ := Hpz78vCutAux.augment_of_reach_sink E F' b hlam' hne' S hSok' hreach
    have hS'Feas : S' ∈ Feas := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'ok.1, hS'ok⟩
    have hle := hSmax S' hS'Feas
    omega
  obtain ⟨J, hJF', hJle⟩ := Hpz78vCutAux.cut_of_no_reach_sink E F' b hlam' hne' S hSok' hno_sink
  have hJF : J ⊆ F := hJF'.trans hF'sub
  have hSok : Hpz78vCutAux.okS E F b S := (hok_iff S).mpr hSok'
  have hS_le_J : S.card ≤ Hpz78vCutAux.costN E b J := Hpz78vCutAux.weak_duality E F b S J hSok hJF
  have hcost_eq : Hpz78vCutAux.costN E b J = S.card := le_antisymm hJle hS_le_J
  refine ⟨J, hJF, fun K hKF => ?_, ?_, ?_⟩
  · change Hpz78vCutAux.costN E b J ≤ Hpz78vCutAux.costN E b K
    rw [hcost_eq]
    exact Hpz78vCutAux.weak_duality E F b S K hSok hKF
  · exact ⟨S, hSok, hcost_eq.symm⟩
  · rintro m ⟨T, hTok, rfl⟩
    change T.card ≤ Hpz78vCutAux.costN E b J
    exact Hpz78vCutAux.weak_duality E F b T J hTok hJF

private lemma ceil_div_le_iff {d s t : ℕ} (hs : 0 < s) :
    (d + s - 1) / s ≤ t ↔ d ≤ t * s := by
  rw [Nat.div_le_iff_le_mul_add_pred hs, mul_comm s t]
  omega

theorem Conjectures.Goldbach.Hpz78vThreshold : (by
  classical
  exact
    ∀ (T C : Finset (ℕ × Bool)), Disjoint T C →
      let pairs := fun X : Finset (ℕ × Bool) => X.card - (X.image Prod.fst).card
      let count := fun (X : Finset (ℕ × Bool)) (b : Bool) => (X.filter fun p => p.2 = b).card
      let E := C.filter fun p => p.1 ∉ T.image Prod.fst
      pairs T ≤ (E.image Prod.fst).card →
      ∀ (F : Finset (Finset (ℕ × Bool))) (b r : Finset (ℕ × Bool) → ℕ),
      (∀ A ∈ F, 0 < r A) →
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
      let left := fun J : Finset (Finset (ℕ × Bool)) =>
        ((E.filter fun p => p ∉ J.biUnion id).image Prod.fst).card
      let time := fun J =>
        let s := ∑ A ∈ J, r A
        let d := pairs T - (left J + ∑ A ∈ J, b A)
        (d+s-1)/s
      IsLeast {t : ℕ | ∃ X ⊆ T ∪ C, pairs X = 0 ∧ (∀ i, count X i = count T i) ∧
        ∀ A ∈ F, ((X ∩ C) ∩ A).card ≤ b A + t*r A}
        ((F.powerset.filter fun J => J.Nonempty).sup time)) := by
  classical
  intro T C hTC
  dsimp only
  intro hEge F b r hr_pos hlam
  let pairs : Finset (ℕ × Bool) → ℕ := fun X => X.card - (X.image Prod.fst).card
  let count : Finset (ℕ × Bool) → Bool → ℕ := fun X i => (X.filter fun p => p.2 = i).card
  let E : Finset (ℕ × Bool) := C.filter fun p => p.1 ∉ T.image Prod.fst
  let left : Finset (Finset (ℕ × Bool)) → ℕ :=
    fun J => ((E.filter fun p => p ∉ J.biUnion id).image Prod.fst).card
  let time : Finset (Finset (ℕ × Bool)) → ℕ := fun J =>
    let s := ∑ A ∈ J, r A
    let d := pairs T - (left J + ∑ A ∈ J, b A)
    (d + s - 1) / s
  let tStar : ℕ := (F.powerset.filter fun J => J.Nonempty).sup time
  have hsum_r_pos : ∀ J ⊆ F, J.Nonempty → 0 < ∑ A ∈ J, r A := by
    intro J hJF ⟨A0, hA0⟩
    have h0 : 0 < r A0 := hr_pos A0 (hJF hA0)
    have hle : r A0 ≤ ∑ A ∈ J, r A :=
      Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hA0
    omega
  have hred := hpz78v_reduce_main T C hTC (pairs T) le_rfl
  refine ⟨?_, ?_⟩
  · have hcut := hpz78v_cut_main E F (fun A => b A + tStar * r A) hlam
    obtain ⟨J, hJF, _, hgreatest⟩ := hcut
    obtain ⟨S, hSok, hScard⟩ := hgreatest.1
    have hcost_ge : pairs T ≤ left J + ∑ A ∈ J, (b A + tStar * r A) := by
      by_cases hJne : J.Nonempty
      · have hJmem : J ∈ F.powerset.filter fun J => J.Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJF, hJne⟩
        have hle_t : time J ≤ tStar := Finset.le_sup (f := time) hJmem
        have hs_pos : 0 < ∑ A ∈ J, r A := hsum_r_pos J hJF hJne
        have hd_le : pairs T - (left J + ∑ A ∈ J, b A) ≤ tStar * (∑ A ∈ J, r A) :=
          (ceil_div_le_iff hs_pos).mp hle_t
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        subst hJne
        have hleft0 : left ∅ = (E.image Prod.fst).card := by
          dsimp only [left]; simp
        rw [hleft0, Finset.sum_empty, add_zero]
        exact hEge
    have hSge : pairs T ≤ S.card := by
      rw [hScard]; exact hcost_ge
    obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hSge
    have hS'E : S' ⊆ E := hS'S.trans hSok.1
    have hS'inj : Set.InjOn Prod.fst (↑S' : Set (ℕ × Bool)) :=
      hSok.2.1.mono (Finset.coe_subset.mpr hS'S)
    obtain ⟨X, ⟨hXsub, hXcnt, hXpairs⟩, hXC⟩ := hred.2.1 S' hS'E hS'card hS'inj
    refine ⟨X, hXsub, by dsimp only [pairs] at hXpairs ⊢; omega, hXcnt, fun A hAF => ?_⟩
    rw [hXC]
    calc (S' ∩ A).card ≤ (S ∩ A).card := Finset.card_le_card (Finset.inter_subset_inter_right hS'S)
      _ ≤ b A + tStar * r A := hSok.2.2 A hAF
  · rintro t ⟨X, hXsub, hXpairs0, hXcnt, hXcap⟩
    have hXok : X ⊆ T ∪ C ∧ (∀ i, count X i = count T i) ∧ pairs X + pairs T = pairs T :=
      ⟨hXsub, hXcnt, by dsimp only [pairs] at hXpairs0 ⊢; omega⟩
    obtain ⟨S, hSXE, hScard, hSinj⟩ := hred.1 X hXok
    have hSE : S ⊆ E := fun p hp => (Finset.mem_inter.mp (hSXE hp)).2
    have hSXC : S ⊆ X ∩ C := fun p hp =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hSXE hp)).1,
        (Finset.mem_filter.mp (hSE hp)).1⟩
    have hSok : Hpz78vCutAux.okS E F (fun A => b A + t * r A) S :=
      ⟨hSE, hSinj, fun A hAF =>
        le_trans (Finset.card_le_card (Finset.inter_subset_inter_right hSXC)) (hXcap A hAF)⟩
    refine Finset.sup_le (fun J hJmem => ?_)
    obtain ⟨hJpow, hJne⟩ := Finset.mem_filter.mp hJmem
    have hJF : J ⊆ F := Finset.mem_powerset.mp hJpow
    have hweak : S.card ≤ Hpz78vCutAux.costN E (fun A => b A + t * r A) J :=
      Hpz78vCutAux.weak_duality E F (fun A => b A + t * r A) S J hSok hJF
    have hs_pos : 0 < ∑ A ∈ J, r A := hsum_r_pos J hJF hJne
    refine (ceil_div_le_iff hs_pos).mpr ?_
    dsimp only [Hpz78vCutAux.costN, Hpz78vCutAux.leftN] at hweak
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc] at hweak
    rw [hScard] at hweak
    exact Nat.sub_le_iff_le_add'.mpr hweak
