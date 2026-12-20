import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpz71sRepairAux

private lemma j_nonneg_of_k_pos {k j : ℤ} (hk : 0 < k) (hkj : 0 ≤ k * j) : 0 ≤ j := by
  by_contra h
  push Not at h
  nlinarith

private lemma j_nonpos_of_k_neg {k j : ℤ} (hk : k < 0) (hkj : 0 ≤ k * j) : j ≤ 0 := by
  by_contra h
  push Not at h
  nlinarith

private lemma split_k_blocks (k j : ℕ → ℤ) :
    ∀ (n : ℕ) (I : Finset ℕ), I.card = n →
      (∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i) →
      (∑ i ∈ I, k i) = 0 →
      ∃ Q : Finset (Finset ℕ), Q.biUnion id = I ∧
        (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B) ∧
        ∀ A ∈ Q, A.Nonempty ∧ A.card ≤ 3 ∧ (∑ i ∈ A, k i) = 0 ∧ |∑ i ∈ A, j i| ≤ 30 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hcard hbnd hsum
    by_cases hI : I = ∅
    · subst hI
      exact ⟨∅, by simp, by simp, by simp⟩
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
    have hstep : ∀ B : Finset ℕ, B ⊆ I → B.Nonempty → B.card ≤ 3 →
        (∑ i ∈ B, k i) = 0 → |∑ i ∈ B, j i| ≤ 30 →
        ∃ Q : Finset (Finset ℕ), Q.biUnion id = I ∧
          (∀ A ∈ Q, ∀ C ∈ Q, A ≠ C → Disjoint A C) ∧
          ∀ A ∈ Q, A.Nonempty ∧ A.card ≤ 3 ∧ (∑ i ∈ A, k i) = 0 ∧ |∑ i ∈ A, j i| ≤ 30 := by
      intro B hBI hBne hBcard hBk hBj
      have hcard_lt : (I \ B).card < n := by
        rw [Finset.card_sdiff_of_subset hBI, ← hcard]
        have hpos : 0 < B.card := Finset.card_pos.mpr hBne
        have hle : B.card ≤ I.card := Finset.card_le_card hBI
        omega
      have hbnd' : ∀ i ∈ I \ B, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i :=
        fun i hi => hbnd i (Finset.mem_sdiff.mp hi).1
      have hsum' : (∑ i ∈ I \ B, k i) = 0 := by
        have h := Finset.sum_sdiff hBI (f := k)
        linarith
      rcases ih (I \ B).card hcard_lt (I \ B) rfl hbnd' hsum' with ⟨Q', hQ'u, hQ'd, hQ'p⟩
      refine ⟨insert B Q', ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, id_eq, hQ'u, Finset.union_sdiff_of_subset hBI]
      · intro A hA C hC hne
        rcases Finset.mem_insert.mp hA with rfl | hAQ' <;>
          rcases Finset.mem_insert.mp hC with rfl | hCQ'
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]
          intro x hxA hxC
          have hxsub : x ∈ Q'.biUnion id := Finset.mem_biUnion.mpr ⟨C, hCQ', hxC⟩
          rw [hQ'u] at hxsub
          exact (Finset.mem_sdiff.mp hxsub).2 hxA
        · rw [Finset.disjoint_left]
          intro x hxA hxC
          have hxsub : x ∈ Q'.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAQ', hxA⟩
          rw [hQ'u] at hxsub
          exact (Finset.mem_sdiff.mp hxsub).2 hxC
        · exact hQ'd A hAQ' C hCQ' hne
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hAQ'
        · exact ⟨hBne, hBcard, hBk, hBj⟩
        · exact hQ'p A hAQ'
    by_cases h0 : ∃ a ∈ I, k a = 0
    · rcases h0 with ⟨a, haI, hka⟩
      have hja : |j a| ≤ 15 := (hbnd a haI).2.1
      refine hstep {a} (Finset.singleton_subset_iff.mpr haI) (Finset.singleton_nonempty a)
        (by simp) (by simp [hka]) ?_
      simp only [Finset.sum_singleton]
      omega
    by_cases h2 : ∃ a ∈ I, ∃ b ∈ I, k a = 2 ∧ k b = -2
    · rcases h2 with ⟨a, haI, b, hbI, hka, hkb⟩
      have hab : a ≠ b := by intro h; subst h; omega
      have hja0 : 0 ≤ j a := j_nonneg_of_k_pos (by omega) (hbnd a haI).2.2
      have hjb0 : j b ≤ 0 := j_nonpos_of_k_neg (by omega) (hbnd b hbI).2.2
      have hja_le : j a ≤ 15 := (abs_le.mp (hbnd a haI).2.1).2
      have hjb_ge : -15 ≤ j b := (abs_le.mp (hbnd b hbI).2.1).1
      refine hstep {a, b} ?_ (Finset.insert_nonempty _ _) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haI
        · rw [Finset.mem_singleton.mp hx]; exact hbI
      · rw [Finset.card_pair hab]; omega
      · rw [Finset.sum_pair hab]; omega
      · rw [Finset.sum_pair hab, abs_le]; omega
    by_cases h1 : ∃ a ∈ I, ∃ b ∈ I, k a = 1 ∧ k b = -1
    · rcases h1 with ⟨a, haI, b, hbI, hka, hkb⟩
      have hab : a ≠ b := by intro h; subst h; omega
      have hja0 : 0 ≤ j a := j_nonneg_of_k_pos (by omega) (hbnd a haI).2.2
      have hjb0 : j b ≤ 0 := j_nonpos_of_k_neg (by omega) (hbnd b hbI).2.2
      have hja_le : j a ≤ 15 := (abs_le.mp (hbnd a haI).2.1).2
      have hjb_ge : -15 ≤ j b := (abs_le.mp (hbnd b hbI).2.1).1
      refine hstep {a, b} ?_ (Finset.insert_nonempty _ _) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haI
        · rw [Finset.mem_singleton.mp hx]; exact hbI
      · rw [Finset.card_pair hab]; omega
      · rw [Finset.sum_pair hab]; omega
      · rw [Finset.sum_pair hab, abs_le]; omega
    let P2 := I.filter (fun i => k i = 2)
    let P1 := I.filter (fun i => k i = 1)
    let M1 := I.filter (fun i => k i = -1)
    let M2 := I.filter (fun i => k i = -2)
    have hfour : ∀ i ∈ I, k i = 2 ∨ k i = 1 ∨ k i = -1 ∨ k i = -2 := by
      intro i hi
      have hki := abs_le.mp (hbnd i hi).1
      have hne0 : k i ≠ 0 := fun h => h0 ⟨i, hi, h⟩
      omega
    have hsum_cnt : 2 * (P2.card : ℤ) + (P1.card : ℤ) - (M1.card : ℤ) - 2 * (M2.card : ℤ) = 0 := by
      have hpw : ∀ i ∈ I, k i =
          (if k i = 2 then (2 : ℤ) else 0) + (if k i = 1 then 1 else 0) +
          (if k i = -1 then -1 else 0) + (if k i = -2 then -2 else 0) := by
        intro i hi
        rcases hfour i hi with hk | hk | hk | hk <;> simp [hk]
      have hs := Finset.sum_congr rfl hpw
      rw [hsum] at hs
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul] at hs
      dsimp only [P2, P1, M1, M2]
      linarith
    have htot_cnt : P2.card + P1.card + M1.card + M2.card = I.card := by
      have hpw : ∀ i ∈ I, (1 : ℕ) =
          (if k i = 2 then 1 else 0) + (if k i = 1 then 1 else 0) +
          (if k i = -1 then 1 else 0) + (if k i = -2 then 1 else 0) := by
        intro i hi
        rcases hfour i hi with hk | hk | hk | hk <;> simp [hk]
      have hs := Finset.sum_congr rfl hpw
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_id, mul_one] at hs
      dsimp only [P2, P1, M1, M2]
      exact hs.symm
    have hnoP2M2 : P2.card = 0 ∨ M2.card = 0 := by
      by_contra hc
      push Not at hc
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hc.1) with ⟨a, ha⟩
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hc.2) with ⟨b, hb⟩
      exact h2 ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hnoP1M1 : P1.card = 0 ∨ M1.card = 0 := by
      by_contra hc
      push Not at hc
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hc.1) with ⟨a, ha⟩
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hc.2) with ⟨b, hb⟩
      exact h1 ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hIpos : 0 < I.card := Finset.card_pos.mpr hIne
    by_cases hP2pos : 0 < P2.card
    · have hM2z : M2.card = 0 := by omega
      have hM1ge : 1 < M1.card := by omega
      rcases Finset.card_pos.mp hP2pos with ⟨a, ha⟩
      rcases Finset.one_lt_card.mp hM1ge with ⟨b1, hb1, b2, hb2, hbne⟩
      have haI : a ∈ I := (Finset.mem_filter.mp ha).1
      have hka : k a = 2 := (Finset.mem_filter.mp ha).2
      have hb1I : b1 ∈ I := (Finset.mem_filter.mp hb1).1
      have hkb1 : k b1 = -1 := (Finset.mem_filter.mp hb1).2
      have hb2I : b2 ∈ I := (Finset.mem_filter.mp hb2).1
      have hkb2 : k b2 = -1 := (Finset.mem_filter.mp hb2).2
      have hab1 : a ≠ b1 := by intro h; subst h; omega
      have hab2 : a ≠ b2 := by intro h; subst h; omega
      have ha_not : a ∉ ({b1, b2} : Finset ℕ) := by simp [hab1, hab2]
      have hja0 : 0 ≤ j a := j_nonneg_of_k_pos (by omega) (hbnd a haI).2.2
      have hjb10 : j b1 ≤ 0 := j_nonpos_of_k_neg (by omega) (hbnd b1 hb1I).2.2
      have hjb20 : j b2 ≤ 0 := j_nonpos_of_k_neg (by omega) (hbnd b2 hb2I).2.2
      have hja_le : j a ≤ 15 := (abs_le.mp (hbnd a haI).2.1).2
      have hjb1_ge : -15 ≤ j b1 := (abs_le.mp (hbnd b1 hb1I).2.1).1
      have hjb2_ge : -15 ≤ j b2 := (abs_le.mp (hbnd b2 hb2I).2.1).1
      refine hstep ({a, b1, b2} : Finset ℕ) ?_ (Finset.insert_nonempty _ _) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbne]
      · rw [Finset.sum_insert ha_not, Finset.sum_pair hbne]; omega
      · rw [Finset.sum_insert ha_not, Finset.sum_pair hbne, abs_le]; omega
    · have hP2z : P2.card = 0 := by omega
      have hM2pos : 0 < M2.card := by omega
      have hP1ge : 1 < P1.card := by omega
      rcases Finset.card_pos.mp hM2pos with ⟨b, hb⟩
      rcases Finset.one_lt_card.mp hP1ge with ⟨a1, ha1, a2, ha2, hane⟩
      have hbI : b ∈ I := (Finset.mem_filter.mp hb).1
      have hkb : k b = -2 := (Finset.mem_filter.mp hb).2
      have ha1I : a1 ∈ I := (Finset.mem_filter.mp ha1).1
      have hka1 : k a1 = 1 := (Finset.mem_filter.mp ha1).2
      have ha2I : a2 ∈ I := (Finset.mem_filter.mp ha2).1
      have hka2 : k a2 = 1 := (Finset.mem_filter.mp ha2).2
      have hba1 : b ≠ a1 := by intro h; subst h; omega
      have hba2 : b ≠ a2 := by intro h; subst h; omega
      have hb_not : b ∉ ({a1, a2} : Finset ℕ) := by simp [hba1, hba2]
      have hjb0 : j b ≤ 0 := j_nonpos_of_k_neg (by omega) (hbnd b hbI).2.2
      have hja10 : 0 ≤ j a1 := j_nonneg_of_k_pos (by omega) (hbnd a1 ha1I).2.2
      have hja20 : 0 ≤ j a2 := j_nonneg_of_k_pos (by omega) (hbnd a2 ha2I).2.2
      have hjb_ge : -15 ≤ j b := (abs_le.mp (hbnd b hbI).2.1).1
      have hja1_le : j a1 ≤ 15 := (abs_le.mp (hbnd a1 ha1I).2.1).2
      have hja2_le : j a2 ≤ 15 := (abs_le.mp (hbnd a2 ha2I).2.1).2
      refine hstep ({b, a1, a2} : Finset ℕ) ?_ (Finset.insert_nonempty _ _) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem hb_not, Finset.card_pair hane]
      · rw [Finset.sum_insert hb_not, Finset.sum_pair hane]; omega
      · rw [Finset.sum_insert hb_not, Finset.sum_pair hane, abs_le]; omega

private lemma exists_pos_of_sum_nonneg_nz {α : Type*} [DecidableEq α] (R : Finset α) (w : α → ℤ)
    (hne : R.Nonempty) (hnz : ∀ x ∈ R, w x ≠ 0) (hs : 0 ≤ ∑ x ∈ R, w x) :
    ∃ x ∈ R, 0 < w x := by
  by_contra h
  push Not at h
  have hneg : ∀ x ∈ R, w x ≤ -1 := by
    intro x hx
    have h1 := h x hx
    have h2 := hnz x hx
    omega
  have hle : (∑ x ∈ R, w x) ≤ ∑ _x ∈ R, (-1 : ℤ) := Finset.sum_le_sum hneg
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hc : 0 < R.card := Finset.card_pos.mpr hne
  omega

private lemma exists_neg_of_sum_neg {α : Type*} [DecidableEq α] (R : Finset α) (w : α → ℤ)
    (hs : (∑ x ∈ R, w x) < 0) :
    ∃ x ∈ R, w x < 0 := by
  by_contra h
  push Not at h
  have hge : 0 ≤ ∑ x ∈ R, w x := Finset.sum_nonneg h
  omega

private lemma greedy_zero_subset_1d {α : Type*} [DecidableEq α] (M : ℕ) (hM : 0 < M)
    (S : Finset α) (w : α → ℤ)
    (hbnd : ∀ x ∈ S, |w x| ≤ (M : ℤ))
    (hsum : (∑ x ∈ S, w x) = 0)
    (hbig : 2 * M < S.card) :
    ∃ T : Finset α, T.Nonempty ∧ T ⊂ S ∧ (∑ x ∈ T, w x) = 0 := by
  by_cases hz : ∃ x ∈ S, w x = 0
  · rcases hz with ⟨x, hxS, hwx⟩
    refine ⟨{x}, Finset.singleton_nonempty x, ?_, by simp [hwx]⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hxS, ?_⟩
    intro heq
    have hc : ({x} : Finset α).card = S.card := congrArg Finset.card heq
    rw [Finset.card_singleton] at hc
    omega
  have hnz : ∀ x ∈ S, w x ≠ 0 := fun x hx h => hz ⟨x, hx, h⟩
  have hwalk : ∀ t : ℕ, t ≤ S.card →
      ∃ f : Fin (t + 1) → Finset α,
        (∀ a b : Fin (t + 1), a ≤ b → f a ⊆ f b) ∧
        (∀ a : Fin (t + 1), f a ⊆ S ∧ (f a).card = a.val ∧
          -(M : ℤ) + 1 ≤ (∑ x ∈ f a, w x) ∧ (∑ x ∈ f a, w x) ≤ (M : ℤ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ _ _ => Finset.Subset.refl _, fun a => ?_⟩
      have ha0 : a.val = 0 := by omega
      simp only [Finset.empty_subset, Finset.card_empty, ha0, Finset.sum_empty, true_and]
      omega
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨f, hmono, hinv⟩
      let A := f ⟨t, by omega⟩
      have hAinv := hinv ⟨t, by omega⟩
      have hAS : A ⊆ S := hAinv.1
      have hAcard : A.card = t := hAinv.2.1
      have hAlow : -(M : ℤ) + 1 ≤ ∑ x ∈ A, w x := hAinv.2.2.1
      have hAhigh : (∑ x ∈ A, w x) ≤ (M : ℤ) := hAinv.2.2.2
      have hRne : (S \ A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAS, hAcard]
        omega
      have hRsum : (∑ x ∈ S \ A, w x) = -(∑ x ∈ A, w x) := by
        have h := Finset.sum_sdiff hAS (f := w)
        linarith
      have hpick : ∃ x ∈ S \ A,
          -(M : ℤ) + 1 ≤ (∑ y ∈ A, w y) + w x ∧ (∑ y ∈ A, w y) + w x ≤ (M : ℤ) := by
        by_cases hle0 : (∑ y ∈ A, w y) ≤ 0
        · rcases exists_pos_of_sum_nonneg_nz (S \ A) w hRne
            (fun y hy => hnz y (Finset.mem_sdiff.mp hy).1) (by linarith) with ⟨x, hxR, hwx⟩
          have hxb := abs_le.mp (hbnd x (Finset.mem_sdiff.mp hxR).1)
          exact ⟨x, hxR, by omega, by omega⟩
        · push Not at hle0
          rcases exists_neg_of_sum_neg (S \ A) w (by linarith) with ⟨x, hxR, hwx⟩
          have hxb := abs_le.mp (hbnd x (Finset.mem_sdiff.mp hxR).1)
          exact ⟨x, hxR, by omega, by omega⟩
      rcases hpick with ⟨x, hxR, hlow', hhigh'⟩
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxR).1
      have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hxR).2
      let f' : Fin (t + 2) → Finset α := fun a =>
        if h : a.val ≤ t then f ⟨a.val, by omega⟩ else insert x A
      refine ⟨f', ?_, ?_⟩
      · intro a b hab
        dsimp only [f']
        by_cases hb : b.val ≤ t
        · have ha : a.val ≤ t := le_trans hab hb
          simp only [ha, hb, ↓reduceDIte]
          exact hmono ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
        · by_cases ha : a.val ≤ t
          · simp only [ha, hb, ↓reduceDIte]
            exact Finset.Subset.trans (hmono ⟨a.val, by omega⟩ ⟨t, by omega⟩ ha)
              (Finset.subset_insert x A)
          · simp only [ha, hb, ↓reduceDIte]
            exact Finset.Subset.refl _
      · intro a
        dsimp only [f']
        by_cases ha : a.val ≤ t
        · simp only [ha, ↓reduceDIte]
          exact hinv ⟨a.val, by omega⟩
        · simp only [ha, ↓reduceDIte]
          have haeq : a.val = t + 1 := by omega
          refine ⟨Finset.insert_subset hxS hAS, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hxnotA, hAcard, haeq]
          · rw [Finset.sum_insert hxnotA]; linarith
          · rw [Finset.sum_insert hxnotA]; linarith
  rcases hwalk S.card (le_refl _) with ⟨f, hmono, hinv⟩
  let g : Fin S.card → ℤ := fun a => ∑ x ∈ f ⟨a.val, by omega⟩, w x
  let B : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin S.card)), g a ∈ B := by
    intro a _
    have h := hinv ⟨a.val, by omega⟩
    exact Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩
  have hBcard : B.card < (Finset.univ : Finset (Fin S.card)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [B]
    rw [Int.card_Icc]
    have h2M : ((M : ℤ) + 1 - (-(M : ℤ) + 1)).toNat = 2 * M := by omega
    rw [h2M]
    exact hbig
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hBcard hmaps with ⟨a, _, b, _, hab, hgab⟩
  have hord : ∃ u v : Fin S.card, u.val < v.val ∧ g u = g v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hgab⟩
    · exact ⟨b, a, hgt, hgab.symm⟩
  rcases hord with ⟨u, v, huv, hguv⟩
  let Fu := f ⟨u.val, by omega⟩
  let Fv := f ⟨v.val, by omega⟩
  have hsub : Fu ⊆ Fv := hmono ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ (by exact le_of_lt huv)
  have hFvS : Fv ⊆ S := (hinv ⟨v.val, by omega⟩).1
  have hFucard : Fu.card = u.val := (hinv ⟨u.val, by omega⟩).2.1
  have hFvcard : Fv.card = v.val := (hinv ⟨v.val, by omega⟩).2.1
  refine ⟨Fv \ Fu, ?_, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hFvcard, hFucard]
    omega
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Subset.trans Finset.sdiff_subset hFvS, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_sdiff_of_subset hsub, hFvcard, hFucard] at hc
    omega
  · have hs := Finset.sum_sdiff hsub (f := w)
    dsimp only [g] at hguv
    linarith

private lemma partition_1d {α : Type*} [DecidableEq α] (M : ℕ) (hM : 0 < M) (w : α → ℤ) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → S.Nonempty →
      (∀ x ∈ S, |w x| ≤ (M : ℤ)) →
      (∑ x ∈ S, w x) = 0 →
      ∃ P : Finset (Finset α), P.biUnion id = S ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
        ∀ A ∈ P, A.Nonempty ∧ A.card ≤ 2 * M ∧ (∑ x ∈ A, w x) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hSne hbnd hsum
    by_cases hle : S.card ≤ 2 * M
    · refine ⟨{S}, by simp, ?_, ?_⟩
      · intro A hA B hB hne
        rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB] at hne
        exact absurd rfl hne
      · intro A hA
        rw [Finset.mem_singleton.mp hA]
        exact ⟨hSne, hle, hsum⟩
    · push Not at hle
      rcases greedy_zero_subset_1d M hM S w hbnd hsum hle with ⟨T, hTne, hTss, hTsum⟩
      have hTS : T ⊆ S := hTss.subset
      have hTcard_lt : T.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hTss
      have hRne : (S \ T).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS]
        have hlt := Finset.card_lt_card hTss
        omega
      have hRcard_lt : (S \ T).card < n := by
        rw [Finset.card_sdiff_of_subset hTS, ← hcard]
        have hpos : 0 < T.card := Finset.card_pos.mpr hTne
        have hle' : T.card ≤ S.card := Finset.card_le_card hTS
        omega
      have hRsum : (∑ x ∈ S \ T, w x) = 0 := by
        have h := Finset.sum_sdiff hTS (f := w)
        linarith
      rcases ih T.card hTcard_lt T rfl hTne (fun x hx => hbnd x (hTS hx)) hTsum with ⟨P1, hP1u, hP1d, hP1p⟩
      rcases ih (S \ T).card hRcard_lt (S \ T) rfl hRne (fun x hx => hbnd x (Finset.mem_sdiff.mp hx).1) hRsum with
        ⟨P2, hP2u, hP2d, hP2p⟩
      refine ⟨P1 ∪ P2, ?_, ?_, ?_⟩
      · rw [Finset.union_biUnion, hP1u, hP2u, Finset.union_sdiff_of_subset hTS]
      · intro A hA B hB hne
        rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
          rcases Finset.mem_union.mp hB with hB1 | hB2
        · exact hP1d A hA1 B hB1 hne
        · rw [Finset.disjoint_left]
          intro x hxA hxB
          have hx1 : x ∈ T := by rw [← hP1u]; exact Finset.mem_biUnion.mpr ⟨A, hA1, hxA⟩
          have hx2 : x ∈ S \ T := by rw [← hP2u]; exact Finset.mem_biUnion.mpr ⟨B, hB2, hxB⟩
          exact (Finset.mem_sdiff.mp hx2).2 hx1
        · rw [Finset.disjoint_left]
          intro x hxA hxB
          have hx1 : x ∈ S \ T := by rw [← hP2u]; exact Finset.mem_biUnion.mpr ⟨A, hA2, hxA⟩
          have hx2 : x ∈ T := by rw [← hP1u]; exact Finset.mem_biUnion.mpr ⟨B, hB1, hxB⟩
          exact (Finset.mem_sdiff.mp hx1).2 hx2
        · exact hP2d A hA2 B hB2 hne
      · intro A hA
        rcases Finset.mem_union.mp hA with hA1 | hA2
        · exact hP1p A hA1
        · exact hP2p A hA2

private lemma packets_main (I : Finset ℕ) (k j : ℕ → ℤ)
    (hIne : I.Nonempty)
    (hbnd : ∀ i ∈ I, |k i| ≤ 2 ∧ |j i| ≤ 15 ∧ 0 ≤ k i * j i)
    (hsumk : (∑ i ∈ I, k i) = 0)
    (hsumj : (∑ i ∈ I, j i) = 0) :
    ∃ P : Finset (Finset ℕ), P.biUnion id = I ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ P, A.Nonempty ∧ A.card ≤ 180 ∧
        (∑ i ∈ A, k i) = 0 ∧ (∑ i ∈ A, j i) = 0 := by
  rcases split_k_blocks k j I.card I rfl hbnd hsumk with ⟨Q, hQu, hQd, hQp⟩
  have hQne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [Finset.biUnion_empty] at hQu
    exact hIne.ne_empty hQu.symm
  let w : Finset ℕ → ℤ := fun B => ∑ i ∈ B, j i
  have hQpw : Set.PairwiseDisjoint (↑Q : Set (Finset ℕ)) id := by
    intro A hA B hB hne
    dsimp only [Function.onFun, id_eq]
    exact hQd A hA B hB hne
  have hQwsum : (∑ B ∈ Q, w B) = 0 := by
    have h1 := Finset.sum_biUnion hQpw (f := j)
    dsimp only [id_eq] at h1
    rw [hQu] at h1
    dsimp only [w]
    rw [← h1]
    exact hsumj
  have hQwbnd : ∀ B ∈ Q, |w B| ≤ (30 : ℤ) := fun B hB => (hQp B hB).2.2.2
  rcases partition_1d 30 (by omega) w Q.card Q rfl hQne hQwbnd hQwsum with ⟨RR, hRRu, hRRd, hRRp⟩
  let merge : Finset (Finset ℕ) → Finset ℕ := fun R => R.biUnion id
  refine ⟨RR.image merge, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      rcases Finset.mem_image.mp hA with ⟨R, hR, rfl⟩
      rcases Finset.mem_biUnion.mp hxA with ⟨B, hBR, hxB⟩
      have hBQ : B ∈ Q := by rw [← hRRu]; exact Finset.mem_biUnion.mpr ⟨R, hR, hBR⟩
      rw [← hQu]
      exact Finset.mem_biUnion.mpr ⟨B, hBQ, hxB⟩
    · intro hxI
      rw [← hQu] at hxI
      rcases Finset.mem_biUnion.mp hxI with ⟨B, hBQ, hxB⟩
      rw [← hRRu] at hBQ
      rcases Finset.mem_biUnion.mp hBQ with ⟨R, hR, hBR⟩
      exact Finset.mem_biUnion.mpr
        ⟨merge R, Finset.mem_image.mpr ⟨R, hR, rfl⟩, Finset.mem_biUnion.mpr ⟨B, hBR, hxB⟩⟩
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨R1, hR1, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨R2, hR2, rfl⟩
    have hRne : R1 ≠ R2 := fun h => hne (congrArg merge h)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨B1, hB1, hxB1⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨B2, hB2, hxB2⟩
    have hB1Q : B1 ∈ Q := by rw [← hRRu]; exact Finset.mem_biUnion.mpr ⟨R1, hR1, hB1⟩
    have hB2Q : B2 ∈ Q := by rw [← hRRu]; exact Finset.mem_biUnion.mpr ⟨R2, hR2, hB2⟩
    have hBne : B1 ≠ B2 := by
      intro heq
      subst heq
      exact Finset.disjoint_left.mp (hRRd R1 hR1 R2 hR2 hRne) hB1 hB2
    exact Finset.disjoint_left.mp (hQd B1 hB1Q B2 hB2Q hBne) hxB1 hxB2
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨R, hR, rfl⟩
    have hRp := hRRp R hR
    have hRsub : R ⊆ Q := by
      intro B hBR
      rw [← hRRu]
      exact Finset.mem_biUnion.mpr ⟨R, hR, hBR⟩
    have hRpw : Set.PairwiseDisjoint (↑R : Set (Finset ℕ)) id := by
      intro B1 hB1 B2 hB2 hne
      dsimp only [Function.onFun, id_eq]
      exact hQd B1 (hRsub hB1) B2 (hRsub hB2) hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hRp.1 with ⟨B, hBR⟩
      rcases (hQp B (hRsub hBR)).1 with ⟨x, hxB⟩
      exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBR, hxB⟩⟩
    · calc (R.biUnion id).card
          ≤ ∑ B ∈ R, B.card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ R, 3 := Finset.sum_le_sum (fun B hB => (hQp B (hRsub hB)).2.1)
        _ = R.card * 3 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ 180 := by have := hRp.2.1; omega
    · dsimp only [merge]
      rw [Finset.sum_biUnion hRpw]
      exact Finset.sum_eq_zero (fun B hB => (hQp B (hRsub hB)).2.2.1)
    · dsimp only [merge]
      rw [Finset.sum_biUnion hRpw]
      exact hRp.2.2

private def vec (k j : ℤ) : Fin 6 → ℤ
  | ⟨0, _⟩ => -4 * k
  | ⟨1, _⟩ => 15 * k - j
  | ⟨2, _⟩ => 2 * j - 5 * k
  | ⟨3, _⟩ => -15 * k
  | ⟨4, _⟩ => 9 * k - 2 * j
  | ⟨5, _⟩ => j

private lemma vec_add (k1 j1 k2 j2 : ℤ) (r : Fin 6) :
    vec (k1 + k2) (j1 + j2) r = vec k1 j1 r + vec k2 j2 r := by
  rcases r with ⟨v, hv⟩
  interval_cases v <;> dsimp only [vec] <;> omega

private lemma vec_neg (k j : ℤ) (r : Fin 6) :
    vec (-k) (-j) r = -(vec k j r) := by
  rcases r with ⟨v, hv⟩
  interval_cases v <;> dsimp only [vec] <;> omega

private lemma vec_zero (r : Fin 6) : vec 0 0 r = 0 := by
  rcases r with ⟨v, hv⟩
  interval_cases v <;> rfl

private lemma vec_mul (c k j : ℤ) (r : Fin 6) :
    vec (c * k) (c * j) r = c * vec k j r := by
  rcases r with ⟨v, hv⟩
  interval_cases v <;> dsimp only [vec] <;> ring

private lemma vec_sum {α : Type*} (S : Finset α) (k j : α → ℤ) (r : Fin 6) :
    (∑ a ∈ S, vec (k a) (j a) r) = vec (∑ a ∈ S, k a) (∑ a ∈ S, j a) r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, vec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, vec_add]

private lemma ker_param (x y : Fin 6 → ℕ)
    (h1 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = y 0 + y 1 + y 2 + y 3 + y 4 + y 5)
    (h2 : x 0 + x 2 + x 4 = y 0 + y 2 + y 4)
    (h3 : 2 * x 1 + 3 * x 2 + 4 * x 3 + 5 * x 4 + 6 * x 5 =
          2 * y 1 + 3 * y 2 + 4 * y 3 + 5 * y 4 + 6 * y 5)
    (h4 : x 1 + 3 * x 2 + 6 * x 3 + 10 * x 4 + 15 * x 5 =
          y 1 + 3 * y 2 + 6 * y 3 + 10 * y 4 + 15 * y 5) :
    ∃ k j : ℤ, ∀ r : Fin 6, (y r : ℤ) - (x r : ℤ) = vec k j r := by
  let d : Fin 6 → ℤ := fun r => (y r : ℤ) - (x r : ℤ)
  have hd1 : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 0 := by dsimp only [d]; omega
  have hd2 : d 0 + d 2 + d 4 = 0 := by dsimp only [d]; omega
  have hd3 : 2 * d 1 + 3 * d 2 + 4 * d 3 + 5 * d 4 + 6 * d 5 = 0 := by dsimp only [d]; omega
  have hd4 : d 1 + 3 * d 2 + 6 * d 3 + 10 * d 4 + 15 * d 5 = 0 := by dsimp only [d]; omega
  refine ⟨-(d 3) / 15, d 5, ?_⟩
  intro r
  rcases r with ⟨v, hv⟩
  interval_cases v
  · change d 0 = -4 * (-(d 3) / 15); omega
  · change d 1 = 15 * (-(d 3) / 15) - d 5; omega
  · change d 2 = 2 * d 5 - 5 * (-(d 3) / 15); omega
  · change d 3 = -15 * (-(d 3) / 15); omega
  · change d 4 = 9 * (-(d 3) / 15) - 2 * d 5; omega
  · change d 5 = d 5; rfl

private lemma sector3_step (k j q : ℤ) (hq5 : 5 ≤ q) (hq14 : q ≤ 14)
    (hlo : q * k ≤ j) (hhi : j ≤ (q + 1) * k) :
    ∃ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
      k = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 ∧
      j = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 ∧
      |k1| ≤ 2 ∧ |j1| ≤ 15 ∧ 0 ≤ k1 * j1 ∧
      |k2| ≤ 2 ∧ |j2| ≤ 15 ∧ 0 ≤ k2 * j2 ∧
      (∀ r : Fin 6,
        (0 ≤ vec k j r → 0 ≤ (c1 : ℤ) * vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * vec k2 j2 r) ∧
        (vec k j r ≤ 0 → (c1 : ℤ) * vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * vec k2 j2 r ≤ 0)) := by
  have hk0 : 0 ≤ k := by nlinarith
  have hc1_nn : 0 ≤ (q + 1) * k - j := by linarith
  have hc2_nn : 0 ≤ j - q * k := by linarith
  refine ⟨((q + 1) * k - j).toNat, (j - q * k).toNat, 1, q, 1, q + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hc1_nn, Int.toNat_of_nonneg hc2_nn]; ring
  · rw [Int.toNat_of_nonneg hc1_nn, Int.toNat_of_nonneg hc2_nn]; ring
  · rw [abs_le]; omega
  · rw [abs_le]; omega
  · nlinarith
  · rw [abs_le]; omega
  · rw [abs_le]; omega
  · nlinarith
  · intro r
    rw [Int.toNat_of_nonneg hc1_nn, Int.toNat_of_nonneg hc2_nn]
    rcases r with ⟨v, hv⟩
    interval_cases v <;> dsimp only [vec]
    · constructor <;> intro hs <;> constructor <;> nlinarith
    · constructor <;> intro hs <;> constructor <;> nlinarith
    · constructor <;> intro hs <;> constructor <;> nlinarith
    · constructor <;> intro hs <;> constructor <;> nlinarith
    · constructor <;> intro hs <;> constructor <;> nlinarith
    · constructor <;> intro hs <;> constructor <;> nlinarith

private lemma conformal_decomp_nonneg (k j : ℤ) (hk : 0 ≤ k) :
    ∃ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
      k = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 ∧
      j = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 ∧
      |k1| ≤ 2 ∧ |j1| ≤ 15 ∧ 0 ≤ k1 * j1 ∧
      |k2| ≤ 2 ∧ |j2| ≤ 15 ∧ 0 ≤ k2 * j2 ∧
      (∀ r : Fin 6,
        (0 ≤ vec k j r → 0 ≤ (c1 : ℤ) * vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * vec k2 j2 r) ∧
        (vec k j r ≤ 0 → (c1 : ℤ) * vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * vec k2 j2 r ≤ 0)) := by
  have check_pair : ∀ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
      k = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 →
      j = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 →
      |k1| ≤ 2 → |j1| ≤ 15 → 0 ≤ k1 * j1 →
      |k2| ≤ 2 → |j2| ≤ 15 → 0 ≤ k2 * j2 →
      (∀ r : Fin 6,
        (0 ≤ vec k j r → 0 ≤ (c1 : ℤ) * vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * vec k2 j2 r) ∧
        (vec k j r ≤ 0 → (c1 : ℤ) * vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * vec k2 j2 r ≤ 0)) →
      ∃ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
        k = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 ∧
        j = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 ∧
        |k1| ≤ 2 ∧ |j1| ≤ 15 ∧ 0 ≤ k1 * j1 ∧
        |k2| ≤ 2 ∧ |j2| ≤ 15 ∧ 0 ≤ k2 * j2 ∧
        (∀ r : Fin 6,
          (0 ≤ vec k j r → 0 ≤ (c1 : ℤ) * vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * vec k2 j2 r) ∧
          (vec k j r ≤ 0 → (c1 : ℤ) * vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * vec k2 j2 r ≤ 0)) :=
    fun c1 c2 k1 j1 k2 j2 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      ⟨c1, c2, k1, j1, k2, j2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  by_cases hj0 : j ≤ 0
  · refine check_pair k.toNat (-j).toNat 1 0 0 (-1)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  push Not at hj0
  by_cases hk0 : k = 0
  · refine check_pair j.toNat 0 0 1 0 0
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h1 : j ≤ k
  · refine check_pair (k - j).toNat j.toNat 1 0 1 1
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h2 : j ≤ 2 * k
  · refine check_pair (2 * k - j).toNat (j - k).toNat 1 1 1 2
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h3 : 2 * j ≤ 5 * k
  · refine check_pair (5 * k - 2 * j).toNat (j - 2 * k).toNat 1 2 2 5
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h4 : j ≤ 3 * k
  · refine check_pair (3 * k - j).toNat (2 * j - 5 * k).toNat 2 5 1 3
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h5 : j ≤ 4 * k
  · refine check_pair (4 * k - j).toNat (j - 3 * k).toNat 1 3 1 4
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h6 : 2 * j ≤ 9 * k
  · refine check_pair (9 * k - 2 * j).toNat (j - 4 * k).toNat 1 4 2 9
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h7 : j ≤ 5 * k
  · refine check_pair (5 * k - j).toNat (2 * j - 9 * k).toNat 2 9 1 5
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega
  by_cases h8 : j ≤ 15 * k
  · by_cases hs6 : j ≤ 6 * k
    · exact sector3_step k j 5 (by omega) (by omega) (by omega) hs6
    by_cases hs7 : j ≤ 7 * k
    · exact sector3_step k j 6 (by omega) (by omega) (by omega) hs7
    by_cases hs8 : j ≤ 8 * k
    · exact sector3_step k j 7 (by omega) (by omega) (by omega) hs8
    by_cases hs9 : j ≤ 9 * k
    · exact sector3_step k j 8 (by omega) (by omega) (by omega) hs9
    by_cases hs10 : j ≤ 10 * k
    · exact sector3_step k j 9 (by omega) (by omega) (by omega) hs10
    by_cases hs11 : j ≤ 11 * k
    · exact sector3_step k j 10 (by omega) (by omega) (by omega) hs11
    by_cases hs12 : j ≤ 12 * k
    · exact sector3_step k j 11 (by omega) (by omega) (by omega) hs12
    by_cases hs13 : j ≤ 13 * k
    · exact sector3_step k j 12 (by omega) (by omega) (by omega) hs13
    by_cases hs14 : j ≤ 14 * k
    · exact sector3_step k j 13 (by omega) (by omega) (by omega) hs14
    exact sector3_step k j 14 (by omega) (by omega) (by omega) h8
  · refine check_pair k.toNat (j - 15 * k).toNat 1 15 0 1
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro r; rcases r with ⟨v, hv⟩; interval_cases v <;> dsimp only [vec] <;> omega

private lemma conformal_decomp (k j : ℤ) :
    ∃ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
      k = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 ∧
      j = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 ∧
      |k1| ≤ 2 ∧ |j1| ≤ 15 ∧ 0 ≤ k1 * j1 ∧
      |k2| ≤ 2 ∧ |j2| ≤ 15 ∧ 0 ≤ k2 * j2 ∧
      (∀ r : Fin 6,
        (0 ≤ vec k j r → 0 ≤ (c1 : ℤ) * vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * vec k2 j2 r) ∧
        (vec k j r ≤ 0 → (c1 : ℤ) * vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * vec k2 j2 r ≤ 0)) := by
  by_cases hk : 0 ≤ k
  · exact conformal_decomp_nonneg k j hk
  · rcases conformal_decomp_nonneg (-k) (-j) (by omega) with
      ⟨c1, c2, k1, j1, k2, j2, hk_eq, hj_eq, hk1, hj1, hkj1, hk2, hj2, hkj2, hsign⟩
    refine ⟨c1, c2, -k1, -j1, -k2, -j2, by linarith, by linarith,
      by rw [abs_neg]; exact hk1, by rw [abs_neg]; exact hj1, by nlinarith,
      by rw [abs_neg]; exact hk2, by rw [abs_neg]; exact hj2, by nlinarith, ?_⟩
    intro r
    have hr := hsign r
    rw [vec_neg k j r] at hr
    rw [vec_neg k1 j1 r, vec_neg k2 j2 r]
    constructor
    · intro h
      have h' := hr.2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    · intro h
      have h' := hr.1 (by linarith)
      exact ⟨by linarith, by linarith⟩

private lemma convex_inc_step (f : ℕ → ℚ)
    (hconv : ∀ n, f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ∀ (d a b : ℕ), a ≤ b → f (a + d) - f a ≤ f (b + d) - f b := by
  intro d
  induction d with
  | zero =>
    intro a b _
    simp only [Nat.add_zero, sub_self, le_refl]
  | succ d ih =>
    intro a b hab
    have hstep1 : ∀ u v : ℕ, u ≤ v → f (u + 1) - f u ≤ f (v + 1) - f v := by
      intro u v huv
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
      clear huv
      induction t with
      | zero => simp
      | succ t iht =>
        have h1 := hconv (u + t)
        have h2 : u + (t + 1) + 1 = u + t + 2 := by omega
        have h3 : u + (t + 1) = u + t + 1 := by omega
        rw [h2, h3]
        linarith
    have h1 := ih a b hab
    have h2 := hstep1 (a + d) (b + d) (by omega)
    have ha : a + (d + 1) = a + d + 1 := by omega
    have hb : b + (d + 1) = b + d + 1 := by omega
    rw [ha, hb]
    linarith

private lemma convex_sum_le {α : Type*} [DecidableEq α]
    (f : ℕ → ℚ) (hconv : ∀ n, f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (x : ℕ) (S : Finset α) (δ : α → ℤ) :
    ((∀ a ∈ S, 0 ≤ δ a) ∨ (∀ a ∈ S, δ a ≤ 0)) →
    (0 ≤ (x : ℤ) + ∑ a ∈ S, δ a) →
    ∑ a ∈ S, (f ((x : ℤ) + δ a).toNat - f x) ≤ f ((x : ℤ) + ∑ a ∈ S, δ a).toNat - f x := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.sum_empty, add_zero, Int.toNat_natCast, sub_self, le_refl]
  | insert a s ha ih =>
    intro hsign hnn
    rw [Finset.sum_insert ha] at hnn
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases hsign with hpos | hneg
    · have hda : 0 ≤ δ a := hpos a (Finset.mem_insert_self a s)
      have hds : ∀ b ∈ s, 0 ≤ δ b := fun b hb => hpos b (Finset.mem_insert_of_mem hb)
      have hus : 0 ≤ ∑ b ∈ s, δ b := Finset.sum_nonneg hds
      have hih := ih (Or.inl hds) (by omega)
      have hstep := convex_inc_step f hconv (δ a).toNat x (x + (∑ b ∈ s, δ b).toNat) (by omega)
      have heq1 : ((x : ℤ) + δ a).toNat = x + (δ a).toNat := by omega
      have heq2 : ((x : ℤ) + ∑ b ∈ s, δ b).toNat = x + (∑ b ∈ s, δ b).toNat := by omega
      have heq3 : ((x : ℤ) + (δ a + ∑ b ∈ s, δ b)).toNat =
          x + (∑ b ∈ s, δ b).toNat + (δ a).toNat := by omega
      rw [heq1, heq3]
      rw [heq2] at hih
      linarith
    · have hda : δ a ≤ 0 := hneg a (Finset.mem_insert_self a s)
      have hds : ∀ b ∈ s, δ b ≤ 0 := fun b hb => hneg b (Finset.mem_insert_of_mem hb)
      have hus : (∑ b ∈ s, δ b) ≤ 0 := Finset.sum_nonpos hds
      have hnn_s : 0 ≤ (x : ℤ) + ∑ b ∈ s, δ b := by omega
      have hih := ih (Or.inr hds) hnn_s
      let y : ℕ := ((x : ℤ) + (δ a + ∑ b ∈ s, δ b)).toNat
      let d' : ℕ := (-δ a).toNat
      let u' : ℕ := (-(∑ b ∈ s, δ b)).toNat
      have hstep := convex_inc_step f hconv d' y (y + u') (by omega)
      have heq_x : x = y + u' + d' := by dsimp only [y, d', u']; omega
      have heq_a : ((x : ℤ) + δ a).toNat = y + u' := by dsimp only [y, d', u']; omega
      have heq_s : ((x : ℤ) + ∑ b ∈ s, δ b).toNat = y + d' := by dsimp only [y, d', u']; omega
      have heq_all : ((x : ℤ) + (δ a + ∑ b ∈ s, δ b)).toNat = y := rfl
      rw [heq_all, heq_a]
      rw [heq_s] at hih
      rw [heq_x] at hih ⊢
      linarith

end Hpz71sRepairAux

theorem Conjectures.Goldbach.Hpz71sRepair : (by
  classical
  exact
    let R := fun x : Fin 6 → ℕ =>
      (x 0 + x 1 + x 2 + x 3 + x 4 + x 5, x 0 + x 2 + x 4,
       2*x 1 + 3*x 2 + 4*x 3 + 5*x 4 + 6*x 5,
       x 1 + 3*x 2 + 6*x 3 + 10*x 4 + 15*x 5)
    ∀ (I : Finset ℕ) (L U X : ℕ → Fin 6 → ℕ) (c : ℕ → Fin 6 → ℕ → ℚ),
      let ok := fun Y : ℕ → Fin 6 → ℕ =>
        (∀ i ∈ I, R (Y i) = R (X i) ∧ ∀ j, L i j ≤ Y i j ∧ Y i j ≤ U i j) ∧
        ∀ j, (∑ i ∈ I, Y i j) = (∑ i ∈ I, X i j)
      let cost := fun Y : ℕ → Fin 6 → ℕ => ∑ i ∈ I, ∑ j, c i j (Y i j)
      ok X →
      (∀ i ∈ I, ∀ j n, c i j (n+1) - c i j n ≤ c i j (n+2) - c i j (n+1)) →
      (∃ Y, ok Y ∧ cost Y < cost X) →
      ∃ Z, ok Z ∧ cost Z < cost X ∧ (I.filter (fun i => Z i ≠ X i)).card ≤ 180) := by
  classical
  intro R I L U X c
  dsimp only [R]
  intro hokX hconv ⟨Y, hokY, hcost⟩
  have hparam : ∀ i : ℕ, ∃ k j : ℤ,
      (i ∈ I → ∀ r : Fin 6, (Y i r : ℤ) - (X i r : ℤ) = Hpz71sRepairAux.vec k j r) := by
    intro i
    by_cases hi : i ∈ I
    · have hR := (hokY.1 i hi).1
      simp only [Prod.mk.injEq] at hR
      rcases Hpz71sRepairAux.ker_param (X i) (Y i) hR.1.symm hR.2.1.symm hR.2.2.1.symm hR.2.2.2.symm
        with ⟨k, j, hkj⟩
      exact ⟨k, j, fun _ => hkj⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose ki ji hkj_spec using hparam
  have hdec : ∀ i : ℕ, ∃ (c1 c2 : ℕ) (k1 j1 k2 j2 : ℤ),
      ki i = (c1 : ℤ) * k1 + (c2 : ℤ) * k2 ∧
      ji i = (c1 : ℤ) * j1 + (c2 : ℤ) * j2 ∧
      |k1| ≤ 2 ∧ |j1| ≤ 15 ∧ 0 ≤ k1 * j1 ∧
      |k2| ≤ 2 ∧ |j2| ≤ 15 ∧ 0 ≤ k2 * j2 ∧
      (∀ r : Fin 6,
        (0 ≤ Hpz71sRepairAux.vec (ki i) (ji i) r →
          0 ≤ (c1 : ℤ) * Hpz71sRepairAux.vec k1 j1 r ∧ 0 ≤ (c2 : ℤ) * Hpz71sRepairAux.vec k2 j2 r) ∧
        (Hpz71sRepairAux.vec (ki i) (ji i) r ≤ 0 →
          (c1 : ℤ) * Hpz71sRepairAux.vec k1 j1 r ≤ 0 ∧ (c2 : ℤ) * Hpz71sRepairAux.vec k2 j2 r ≤ 0)) :=
    fun i => Hpz71sRepairAux.conformal_decomp (ki i) (ji i)
  choose c1 c2 k1 j1 k2 j2 hki_eq hji_eq hk1b hj1b hkj1b hk2b hj2b hkj2b hsign_dec using hdec
  let M : ℕ := (∑ i ∈ I, (c1 i + c2 i)) + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hcltM : ∀ i ∈ I, c1 i + c2 i < M := by
    intro i hi
    have hle : c1 i + c2 i ≤ ∑ a ∈ I, (c1 a + c2 a) :=
      Finset.single_le_sum (f := fun a => c1 a + c2 a) (fun _ _ => Nat.zero_le _) hi
    omega
  let block : ℕ → Finset ℕ := fun i => (Finset.range (c1 i + c2 i)).image (fun t => i * M + t)
  let E : Finset ℕ := I.biUnion block
  let orig : ℕ → ℕ := fun e => e / M
  let K : ℕ → ℤ := fun e => if e % M < c1 (e / M) then k1 (e / M) else k2 (e / M)
  let J : ℕ → ℤ := fun e => if e % M < c1 (e / M) then j1 (e / M) else j2 (e / M)
  have horig_of : ∀ i ∈ I, ∀ t < c1 i + c2 i, (i * M + t) / M = i ∧ (i * M + t) % M = t := by
    intro i hi t ht
    have htM : t < M := lt_trans ht (hcltM i hi)
    constructor
    · rw [Nat.mul_comm i M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt htM, add_zero]
    · rw [Nat.mul_comm i M, Nat.mul_add_mod, Nat.mod_eq_of_lt htM]
  have hblock_disj : Set.PairwiseDisjoint (↑I : Set ℕ) block := by
    intro a ha b hb hne
    dsimp only [Function.onFun, block]
    rw [Finset.disjoint_left]
    intro e hea heb
    rcases Finset.mem_image.mp hea with ⟨ta, hta, rfl⟩
    rcases Finset.mem_image.mp heb with ⟨tb, htb, heq⟩
    have h1 := (horig_of a ha ta (Finset.mem_range.mp hta)).1
    have h2 := (horig_of b hb tb (Finset.mem_range.mp htb)).1
    rw [heq] at h2
    exact hne (h1.symm.trans h2)
  have hblock_sumK : ∀ i ∈ I, (∑ e ∈ block i, K e) = ki i := by
    intro i hi
    dsimp only [block]
    rw [Finset.sum_image]
    · have hcongr : (∑ t ∈ Finset.range (c1 i + c2 i), K (i * M + t)) =
          ∑ t ∈ Finset.range (c1 i + c2 i), if t < c1 i then k1 i else k2 i := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        have h := horig_of i hi t (Finset.mem_range.mp ht)
        dsimp only [K]
        rw [h.1, h.2]
      rw [hcongr, Finset.sum_range_add]
      have hL : (∑ t ∈ Finset.range (c1 i), if t < c1 i then k1 i else k2 i) = (c1 i : ℤ) * k1 i := by
        have h1 : (∑ t ∈ Finset.range (c1 i), if t < c1 i then k1 i else k2 i) =
            ∑ _t ∈ Finset.range (c1 i), k1 i := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          have hlt := Finset.mem_range.mp ht
          simp only [hlt, ↓reduceIte]
        rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR : (∑ t ∈ Finset.range (c2 i), if c1 i + t < c1 i then k1 i else k2 i) = (c2 i : ℤ) * k2 i := by
        have h1 : (∑ t ∈ Finset.range (c2 i), if c1 i + t < c1 i then k1 i else k2 i) =
            ∑ _t ∈ Finset.range (c2 i), k2 i := by
          refine Finset.sum_congr rfl ?_
          intro t _
          have hlt : ¬(c1 i + t < c1 i) := by omega
          simp only [hlt, ↓reduceIte]
        rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hL, hR, ← hki_eq i]
    · intro t1 _ t2 _ heq; dsimp only at heq; omega
  have hblock_sumJ : ∀ i ∈ I, (∑ e ∈ block i, J e) = ji i := by
    intro i hi
    dsimp only [block]
    rw [Finset.sum_image]
    · have hcongr : (∑ t ∈ Finset.range (c1 i + c2 i), J (i * M + t)) =
          ∑ t ∈ Finset.range (c1 i + c2 i), if t < c1 i then j1 i else j2 i := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        have h := horig_of i hi t (Finset.mem_range.mp ht)
        dsimp only [J]
        rw [h.1, h.2]
      rw [hcongr, Finset.sum_range_add]
      have hL : (∑ t ∈ Finset.range (c1 i), if t < c1 i then j1 i else j2 i) = (c1 i : ℤ) * j1 i := by
        have h1 : (∑ t ∈ Finset.range (c1 i), if t < c1 i then j1 i else j2 i) =
            ∑ _t ∈ Finset.range (c1 i), j1 i := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          have hlt := Finset.mem_range.mp ht
          simp only [hlt, ↓reduceIte]
        rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR : (∑ t ∈ Finset.range (c2 i), if c1 i + t < c1 i then j1 i else j2 i) = (c2 i : ℤ) * j2 i := by
        have h1 : (∑ t ∈ Finset.range (c2 i), if c1 i + t < c1 i then j1 i else j2 i) =
            ∑ _t ∈ Finset.range (c2 i), j2 i := by
          refine Finset.sum_congr rfl ?_
          intro t _
          have hlt : ¬(c1 i + t < c1 i) := by omega
          simp only [hlt, ↓reduceIte]
        rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hL, hR, ← hji_eq i]
    · intro t1 _ t2 _ heq; dsimp only at heq; omega
  have hsum_ki : (∑ i ∈ I, ki i) = 0 := by
    have h0 := hokY.2 ⟨0, by omega⟩
    have h0z : (∑ i ∈ I, ((Y i ⟨0, by omega⟩ : ℤ) - (X i ⟨0, by omega⟩ : ℤ))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hcast : (∑ i ∈ I, (Y i ⟨0, by omega⟩ : ℤ)) = ∑ i ∈ I, (X i ⟨0, by omega⟩ : ℤ) := by
        exact_mod_cast h0
      linarith
    have hcongr : (∑ i ∈ I, ((Y i ⟨0, by omega⟩ : ℤ) - (X i ⟨0, by omega⟩ : ℤ))) =
        ∑ i ∈ I, (-4 * ki i) :=
      Finset.sum_congr rfl (fun i hi => hkj_spec i hi ⟨0, by omega⟩)
    rw [hcongr, ← Finset.mul_sum] at h0z
    omega
  have hsum_ji : (∑ i ∈ I, ji i) = 0 := by
    have h5 := hokY.2 ⟨5, by omega⟩
    have h5z : (∑ i ∈ I, ((Y i ⟨5, by omega⟩ : ℤ) - (X i ⟨5, by omega⟩ : ℤ))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hcast : (∑ i ∈ I, (Y i ⟨5, by omega⟩ : ℤ)) = ∑ i ∈ I, (X i ⟨5, by omega⟩ : ℤ) := by
        exact_mod_cast h5
      linarith
    have hcongr : (∑ i ∈ I, ((Y i ⟨5, by omega⟩ : ℤ) - (X i ⟨5, by omega⟩ : ℤ))) =
        ∑ i ∈ I, ji i :=
      Finset.sum_congr rfl (fun i hi => hkj_spec i hi ⟨5, by omega⟩)
    rw [hcongr] at h5z
    exact h5z
  have hEsumK : (∑ e ∈ E, K e) = 0 := by
    dsimp only [E]
    rw [Finset.sum_biUnion hblock_disj]
    rw [Finset.sum_congr rfl hblock_sumK, hsum_ki]
  have hEsumJ : (∑ e ∈ E, J e) = 0 := by
    dsimp only [E]
    rw [Finset.sum_biUnion hblock_disj]
    rw [Finset.sum_congr rfl hblock_sumJ, hsum_ji]
  have hEbnd : ∀ e ∈ E, |K e| ≤ 2 ∧ |J e| ≤ 15 ∧ 0 ≤ K e * J e := by
    intro e _
    dsimp only [K, J]
    split_ifs
    · exact ⟨hk1b _, hj1b _, hkj1b _⟩
    · exact ⟨hk2b _, hj2b _, hkj2b _⟩
  have hEne : E.Nonempty := by
    by_contra hEemp
    rw [Finset.not_nonempty_iff_eq_empty] at hEemp
    have hYX : ∀ i ∈ I, Y i = X i := by
      intro i hi
      have hbe : block i = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        have heE : e ∈ E := Finset.mem_biUnion.mpr ⟨i, hi, he⟩
        rw [hEemp] at heE
        exact Finset.notMem_empty e heE
      have hk0 : ki i = 0 := by rw [← hblock_sumK i hi, hbe, Finset.sum_empty]
      have hj0 : ji i = 0 := by rw [← hblock_sumJ i hi, hbe, Finset.sum_empty]
      funext r
      have hr := hkj_spec i hi r
      rw [hk0, hj0, Hpz71sRepairAux.vec_zero] at hr
      omega
    have hceq : (∑ i ∈ I, ∑ j, c i j (Y i j)) = ∑ i ∈ I, ∑ j, c i j (X i j) :=
      Finset.sum_congr rfl (fun i hi => by rw [hYX i hi])
    linarith
  rcases Hpz71sRepairAux.packets_main E K J hEne hEbnd hEsumK hEsumJ with ⟨P, hPu, hPd, hPp⟩
  have hatom_sign : ∀ i ∈ I, ∀ e ∈ block i, ∀ r : Fin 6,
      (0 ≤ Hpz71sRepairAux.vec (ki i) (ji i) r → 0 ≤ Hpz71sRepairAux.vec (K e) (J e) r) ∧
      (Hpz71sRepairAux.vec (ki i) (ji i) r ≤ 0 → Hpz71sRepairAux.vec (K e) (J e) r ≤ 0) := by
    intro i hi e he r
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    have htr := Finset.mem_range.mp ht
    have ho := horig_of i hi t htr
    have hs := hsign_dec i r
    dsimp only [K, J]
    rw [ho.1, ho.2]
    by_cases ht1 : t < c1 i
    · simp only [ht1, ↓reduceIte]
      have hc1pos : (0 : ℤ) < (c1 i : ℤ) := by omega
      constructor
      · intro h; have h1 := (hs.1 h).1; nlinarith
      · intro h; have h1 := (hs.2 h).1; nlinarith
    · simp only [ht1, ↓reduceIte]
      have hc2pos : (0 : ℤ) < (c2 i : ℤ) := by omega
      constructor
      · intro h; have h1 := (hs.1 h).2; nlinarith
      · intro h; have h1 := (hs.2 h).2; nlinarith
  let dA : Finset ℕ → ℕ → Fin 6 → ℤ := fun A i r =>
    ∑ e ∈ A.filter (fun e => orig e = i), Hpz71sRepairAux.vec (K e) (J e) r
  have hfilter_eq : ∀ A ∈ P, ∀ i ∈ I, A.filter (fun e => orig e = i) = A ∩ block i := by
    intro A hA i hi
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨heA, hor⟩
      have heE : e ∈ E := by rw [← hPu]; exact Finset.mem_biUnion.mpr ⟨A, hA, heA⟩
      rcases Finset.mem_biUnion.mp heE with ⟨i', hi', heb⟩
      rcases Finset.mem_image.mp heb with ⟨t, ht, rfl⟩
      have ho := (horig_of i' hi' t (Finset.mem_range.mp ht)).1
      have hi_eq : i' = i := ho.symm.trans hor
      subst hi_eq
      exact ⟨heA, heb⟩
    · rintro ⟨heA, heb⟩
      rcases Finset.mem_image.mp heb with ⟨t, ht, rfl⟩
      exact ⟨heA, (horig_of i hi t (Finset.mem_range.mp ht)).1⟩
  have hdA_sign : ∀ i ∈ I, ∀ r : Fin 6,
      (∀ A ∈ P, 0 ≤ dA A i r) ∨ (∀ A ∈ P, dA A i r ≤ 0) := by
    intro i hi r
    rcases le_total 0 (Hpz71sRepairAux.vec (ki i) (ji i) r) with hpos | hneg
    · left
      intro A hA
      dsimp only [dA]
      rw [hfilter_eq A hA i hi]
      exact Finset.sum_nonneg (fun e he => (hatom_sign i hi e (Finset.mem_inter.mp he).2 r).1 hpos)
    · right
      intro A hA
      dsimp only [dA]
      rw [hfilter_eq A hA i hi]
      exact Finset.sum_nonpos (fun e he => (hatom_sign i hi e (Finset.mem_inter.mp he).2 r).2 hneg)
  have hdA_sumP : ∀ i ∈ I, ∀ r : Fin 6,
      (∑ A ∈ P, dA A i r) = (Y i r : ℤ) - (X i r : ℤ) := by
    intro i hi r
    have hcongr : (∑ A ∈ P, dA A i r) =
        ∑ A ∈ P, ∑ e ∈ A ∩ block i, Hpz71sRepairAux.vec (K e) (J e) r :=
      Finset.sum_congr rfl (fun A hA => by dsimp only [dA]; rw [hfilter_eq A hA i hi])
    rw [hcongr]
    have hpw : Set.PairwiseDisjoint (↑P : Set (Finset ℕ)) (fun A => A ∩ block i) := by
      intro A hA B hB hne
      dsimp only [Function.onFun]
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hPd A hA B hB hne)
    rw [← Finset.sum_biUnion hpw]
    have hunion : P.biUnion (fun A => A ∩ block i) = block i := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, heb⟩; exact heb
      · intro heb
        have heE : e ∈ E := Finset.mem_biUnion.mpr ⟨i, hi, heb⟩
        rw [← hPu] at heE
        rcases Finset.mem_biUnion.mp heE with ⟨A, hA, heA⟩
        exact ⟨A, hA, heA, heb⟩
    rw [hunion, Hpz71sRepairAux.vec_sum, hblock_sumK i hi, hblock_sumJ i hi, hkj_spec i hi r]
  let ZA : Finset ℕ → ℕ → Fin 6 → ℕ := fun A i r => ((X i r : ℤ) + dA A i r).toNat
  have hZA_bounds : ∀ A ∈ P, ∀ i ∈ I, ∀ r : Fin 6,
      (ZA A i r : ℤ) = (X i r : ℤ) + dA A i r ∧ L i r ≤ ZA A i r ∧ ZA A i r ≤ U i r := by
    intro A hA i hi r
    have hsum := hdA_sumP i hi r
    have hLXi := (hokX.1 i hi).2 r
    have hLYi := (hokY.1 i hi).2 r
    rcases hdA_sign i hi r with hpos | hneg
    · have h1 : 0 ≤ dA A i r := hpos A hA
      have h2 : dA A i r ≤ ∑ B ∈ P, dA B i r :=
        Finset.single_le_sum (f := fun B => dA B i r) hpos hA
      dsimp only [ZA]
      omega
    · have h1 : dA A i r ≤ 0 := hneg A hA
      have h2 : (∑ B ∈ P, dA B i r) ≤ dA A i r := by
        have h3 : (∑ B ∈ P.erase A, dA B i r) ≤ 0 :=
          Finset.sum_nonpos (fun B hB => hneg B (Finset.mem_of_mem_erase hB))
        rw [← Finset.add_sum_erase P (fun B => dA B i r) hA]
        linarith
      dsimp only [ZA]
      omega
  have hZA_ok : ∀ A ∈ P,
      (∀ i ∈ I,
        (ZA A i 0 + ZA A i 1 + ZA A i 2 + ZA A i 3 + ZA A i 4 + ZA A i 5,
         ZA A i 0 + ZA A i 2 + ZA A i 4,
         2 * ZA A i 1 + 3 * ZA A i 2 + 4 * ZA A i 3 + 5 * ZA A i 4 + 6 * ZA A i 5,
         ZA A i 1 + 3 * ZA A i 2 + 6 * ZA A i 3 + 10 * ZA A i 4 + 15 * ZA A i 5) =
        (X i 0 + X i 1 + X i 2 + X i 3 + X i 4 + X i 5,
         X i 0 + X i 2 + X i 4,
         2 * X i 1 + 3 * X i 2 + 4 * X i 3 + 5 * X i 4 + 6 * X i 5,
         X i 1 + 3 * X i 2 + 6 * X i 3 + 10 * X i 4 + 15 * X i 5) ∧
        ∀ r, L i r ≤ ZA A i r ∧ ZA A i r ≤ U i r) ∧
      ∀ r, (∑ i ∈ I, ZA A i r) = ∑ i ∈ I, X i r := by
    intro A hA
    constructor
    · intro i hi
      have hb := fun r => hZA_bounds A hA i hi r
      have hdk : ∀ r : Fin 6, dA A i r =
          Hpz71sRepairAux.vec
            (∑ e ∈ A.filter (fun e => orig e = i), K e)
            (∑ e ∈ A.filter (fun e => orig e = i), J e) r :=
        fun r => Hpz71sRepairAux.vec_sum _ K J r
      have h0 := (hb 0).1; rw [hdk 0] at h0; dsimp only [Hpz71sRepairAux.vec] at h0
      have h1 := (hb 1).1; rw [hdk 1] at h1; dsimp only [Hpz71sRepairAux.vec] at h1
      have h2 := (hb 2).1; rw [hdk 2] at h2; dsimp only [Hpz71sRepairAux.vec] at h2
      have h3 := (hb 3).1; rw [hdk 3] at h3; dsimp only [Hpz71sRepairAux.vec] at h3
      have h4 := (hb 4).1; rw [hdk 4] at h4; dsimp only [Hpz71sRepairAux.vec] at h4
      have h5 := (hb 5).1; rw [hdk 5] at h5; dsimp only [Hpz71sRepairAux.vec] at h5
      refine ⟨?_, fun r => ⟨(hb r).2.1, (hb r).2.2⟩⟩
      simp only [Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · intro r
      have hsumZ : (∑ i ∈ I, (ZA A i r : ℤ)) = (∑ i ∈ I, (X i r : ℤ)) + ∑ i ∈ I, dA A i r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i hi => (hZA_bounds A hA i hi r).1)
      have hdsum : (∑ i ∈ I, dA A i r) = 0 := by
        have hcongr : (∑ i ∈ I, dA A i r) =
            ∑ i ∈ I, ∑ e ∈ A ∩ block i, Hpz71sRepairAux.vec (K e) (J e) r :=
          Finset.sum_congr rfl (fun i hi => by dsimp only [dA]; rw [hfilter_eq A hA i hi])
        rw [hcongr]
        have hpw : Set.PairwiseDisjoint (↑I : Set ℕ) (fun i => A ∩ block i) := by
          intro a ha b hb hne
          dsimp only [Function.onFun]
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hblock_disj ha hb hne)
        rw [← Finset.sum_biUnion hpw]
        have hunion : I.biUnion (fun i => A ∩ block i) = A := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · rintro ⟨_, _, heA, _⟩; exact heA
          · intro heA
            have heE : e ∈ E := by rw [← hPu]; exact Finset.mem_biUnion.mpr ⟨A, hA, heA⟩
            rcases Finset.mem_biUnion.mp heE with ⟨i, hi, heb⟩
            exact ⟨i, hi, heA, heb⟩
        rw [hunion, Hpz71sRepairAux.vec_sum, (hPp A hA).2.2.1, (hPp A hA).2.2.2, Hpz71sRepairAux.vec_zero]
      rw [hdsum, add_zero] at hsumZ
      exact_mod_cast hsumZ
  have hcost_sum :
      (∑ A ∈ P, ((∑ i ∈ I, ∑ r, c i r (ZA A i r)) - (∑ i ∈ I, ∑ r, c i r (X i r)))) ≤
        (∑ i ∈ I, ∑ r, c i r (Y i r)) - (∑ i ∈ I, ∑ r, c i r (X i r)) := by
    have hLHS :
        (∑ A ∈ P, ((∑ i ∈ I, ∑ r, c i r (ZA A i r)) - (∑ i ∈ I, ∑ r, c i r (X i r)))) =
          ∑ i ∈ I, ∑ r : Fin 6, ∑ A ∈ P, (c i r (ZA A i r) - c i r (X i r)) := by
      have h1 : ∀ A ∈ P,
          (∑ i ∈ I, ∑ r : Fin 6, c i r (ZA A i r)) - (∑ i ∈ I, ∑ r : Fin 6, c i r (X i r)) =
            ∑ i ∈ I, ∑ r : Fin 6, (c i r (ZA A i r) - c i r (X i r)) := by
        intro A _
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_sub_distrib])
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    have hRHS :
        (∑ i ∈ I, ∑ r : Fin 6, c i r (Y i r)) - (∑ i ∈ I, ∑ r : Fin 6, c i r (X i r)) =
          ∑ i ∈ I, ∑ r : Fin 6, (c i r (Y i r) - c i r (X i r)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_sub_distrib])
    rw [hLHS, hRHS]
    refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun r _ => ?_))
    have hstep := Hpz71sRepairAux.convex_sum_le (c i r) (hconv i hi r) (X i r) P
      (fun A => dA A i r) (hdA_sign i hi r) (by rw [hdA_sumP i hi r]; omega)
    have hYeq : ((X i r : ℤ) + ∑ A ∈ P, dA A i r).toNat = Y i r := by
      rw [hdA_sumP i hi r]; omega
    rw [hYeq] at hstep
    exact hstep
  have hex_neg : ∃ A ∈ P,
      (∑ i ∈ I, ∑ r, c i r (ZA A i r)) - (∑ i ∈ I, ∑ r, c i r (X i r)) < 0 := by
    by_contra h
    push Not at h
    have hge : 0 ≤ ∑ A ∈ P,
        ((∑ i ∈ I, ∑ r, c i r (ZA A i r)) - (∑ i ∈ I, ∑ r, c i r (X i r))) :=
      Finset.sum_nonneg h
    linarith
  rcases hex_neg with ⟨A, hA, hAcost⟩
  refine ⟨ZA A, hZA_ok A hA, by linarith, ?_⟩
  have hsub_supp : I.filter (fun i => ZA A i ≠ X i) ⊆ A.image orig := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hne⟩
    have hex_e : (A.filter (fun e => orig e = i)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      funext r
      have hd0 : dA A i r = 0 := by dsimp only [dA]; rw [hemp, Finset.sum_empty]
      have hz := (hZA_bounds A hA i hiI r).1
      rw [hd0, add_zero] at hz
      omega
    rcases hex_e with ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨heA, hor⟩
    exact Finset.mem_image.mpr ⟨e, heA, hor⟩
  calc (I.filter (fun i => ZA A i ≠ X i)).card
      ≤ (A.image orig).card := Finset.card_le_card hsub_supp
    _ ≤ A.card := Finset.card_image_le
    _ ≤ 180 := (hPp A hA).2.1
