import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma my_sum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℚ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm

private lemma exists_nonzero_kernel :
    ∀ (m k : ℕ), m < k → ∀ (M : Fin m → Fin k → ℚ),
      ∃ v : Fin k → ℚ, (∃ j : Fin k, v j ≠ 0) ∧ ∀ i : Fin m, (∑ j : Fin k, M i j * v j) = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk _
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_, fun i => Fin.elim0 i⟩
    refine ⟨⟨0, hk⟩, ?_⟩
    simp
  | succ m ih =>
    intro k hk M
    by_cases hrow0 : ∀ j : Fin k, M 0 j = 0
    · obtain ⟨v, hv_ne, hv_eq⟩ := ih k (by omega) (fun i j => M i.succ j)
      refine ⟨v, hv_ne, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => hv_eq i') i
      exact Finset.sum_eq_zero fun j _ => by rw [hrow0 j, zero_mul]
    · have hex : ∃ j0 : Fin k, M 0 j0 ≠ 0 := by
        by_contra hno
        apply hrow0
        intro j
        by_contra hne
        exact hno ⟨j, hne⟩
      obtain ⟨j0, hj0⟩ := hex
      cases k with
      | zero => omega
      | succ k' =>
        let M' : Fin m → Fin k' → ℚ := fun i j =>
          M i.succ (j0.succAbove j) - (M i.succ j0 / M 0 j0) * M 0 (j0.succAbove j)
        obtain ⟨v', hv'_ne, hv'_eq⟩ := ih k' (by omega) M'
        let v0 : ℚ := -(∑ j : Fin k', M 0 (j0.succAbove j) * v' j) / M 0 j0
        let v : Fin (k' + 1) → ℚ := j0.insertNth v0 v'
        have hv_j0 : v j0 = v0 := by simp [v]
        have hv_succ : ∀ j : Fin k', v (j0.succAbove j) = v' j := fun j => by simp [v]
        refine ⟨v, ?_, ?_⟩
        · obtain ⟨j1, hj1⟩ := hv'_ne
          exact ⟨j0.succAbove j1, by rw [hv_succ j1]; exact hj1⟩
        · intro i
          have hsplit : (∑ j : Fin (k' + 1), M i j * v j) =
              M i j0 * v0 + ∑ j : Fin k', M i (j0.succAbove j) * v' j := by
            rw [Fin.sum_univ_succAbove _ j0, hv_j0]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [hv_succ j]
          rw [hsplit]
          refine Fin.cases ?_ (fun i' => ?_) i
          · dsimp only [v0]
            field_simp [hj0]
            ring
          · have hrow := hv'_eq i'
            have hexp :
                (∑ j : Fin k', M' i' j * v' j) =
                  (∑ j : Fin k', M i'.succ (j0.succAbove j) * v' j) -
                    (M i'.succ j0 / M 0 j0) * (∑ j : Fin k', M 0 (j0.succAbove j) * v' j) := by
              have hterm :
                  (∑ j : Fin k', M' i' j * v' j) =
                    ∑ j : Fin k',
                      (M i'.succ (j0.succAbove j) * v' j -
                        (M i'.succ j0 / M 0 j0) * (M 0 (j0.succAbove j) * v' j)) :=
                Finset.sum_congr rfl fun j _ => by dsimp only [M']; ring
              rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hexp] at hrow
            dsimp only [v0]
            have hmul : M i'.succ j0 * (-(∑ j : Fin k', M 0 (j0.succAbove j) * v' j) / M 0 j0) =
                -((M i'.succ j0 / M 0 j0) * ∑ j : Fin k', M 0 (j0.succAbove j) * v' j) := by ring
            rw [hmul]
            linarith

private lemma exists_nonzero_kernel_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (C : Finset β) (hlt : R.card < C.card) (M : α → β → ℚ) :
    ∃ d : β → ℚ, (∀ j, j ∉ C → d j = 0) ∧ (∃ j ∈ C, d j ≠ 0) ∧
      ∀ r ∈ R, (∑ j ∈ C, M r j * d j) = 0 := by
  classical
  let eR : Fin R.card ≃ {a // a ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eC : Fin C.card ≃ {b // b ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  obtain ⟨v, ⟨j1, hj1⟩, hv⟩ :=
    exists_nonzero_kernel R.card C.card hlt (fun i j => M (eR i).1 (eC j).1)
  let d : β → ℚ := fun b => if hb : b ∈ C then v (eC.symm ⟨b, hb⟩) else 0
  have hd_mem : ∀ j : Fin C.card, d (eC j).1 = v j := by
    intro j
    simp only [d, (eC j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  refine ⟨d, fun b hb => by simp only [d, hb, ↓reduceDIte], ⟨(eC j1).1, (eC j1).2, ?_⟩, ?_⟩
  · rw [hd_mem j1]; exact hj1
  · intro r hr
    let i0 : Fin R.card := eR.symm ⟨r, hr⟩
    have hi0 : (eR i0).1 = r := by simp [i0]
    have hsum_eq : (∑ j ∈ C, M r j * d j) = ∑ j : Fin C.card, M (eR i0).1 (eC j).1 * v j := by
      symm
      refine Finset.sum_bij (fun (j : Fin C.card) _ => (eC j).1) (fun j _ => (eC j).2) ?_ ?_ ?_
      · intro j1 _ j2 _ heq
        exact eC.injective (Subtype.ext heq)
      · intro b hb
        exact ⟨eC.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        rw [hi0, hd_mem j]
    rw [hsum_eq]
    exact hv i0

private lemma sum_fibers_eq {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ) (f : α → ℚ) :
    (∑ h ∈ S.image g, ∑ i ∈ S.filter (fun i => g i = h), f i) = ∑ i ∈ S, f i := by
  classical
  have hbi : (S.image g).biUnion (fun h => S.filter (fun i => g i = h)) = S := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hiS, _⟩; exact hiS
    · intro hiS; exact ⟨g i, ⟨i, hiS, rfl⟩, hiS, rfl⟩
  have hdisj : Set.PairwiseDisjoint ((S.image g) : Set ℕ)
      (fun h => S.filter (fun i => g i = h)) := by
    intro h1 _ h2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  rw [← Finset.sum_biUnion hdisj, hbi]

private lemma pressure_direction {β : Type*} [DecidableEq β]
    (F : Finset ℕ) (J : Finset β) (g : ℕ → ℕ) (k : ℕ → ℕ) (x : ℕ → ℚ) (a : ℕ → β → ℚ)
    (hFne : F.Nonempty)
    (hx : ∀ i ∈ F, 0 < x i ∧ x i < 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2)
    (hsum : ∀ h ∈ F.image g, (∑ i ∈ F.filter (fun i => g i = h), x i) = (k h : ℚ)) :
    ∃ d : ℕ → ℚ, (∀ i, i ∉ F → d i = 0) ∧ (∃ i ∈ F, d i ≠ 0) ∧
      (∀ h ∈ F.image g, (∑ i ∈ F.filter (fun i => g i = h), d i) = 0) ∧
      (∀ j ∈ J, 2 ≤ (∑ i ∈ F, a i j * (1 - x i)) → (∑ i ∈ F, a i j * d i) = 0) := by
  classical
  set H := F.image g
  set Jbig := J.filter (fun j => 2 ≤ ∑ i ∈ F, a i j * (1 - x i))
  have hH_le_sumx : (H.card : ℚ) ≤ ∑ i ∈ F, x i := by
    rw [← sum_fibers_eq F g x]
    calc
      (H.card : ℚ) = ∑ _h ∈ H, (1 : ℚ) := by simp
      _ ≤ ∑ h ∈ H, ∑ i ∈ F.filter (fun i => g i = h), x i := by
            apply Finset.sum_le_sum
            intro h hh
            rw [hsum h hh]
            rcases Finset.mem_image.mp hh with ⟨i0, hi0F, rfl⟩
            have hi0_mem : i0 ∈ F.filter (fun i => g i = g i0) :=
              Finset.mem_filter.mpr ⟨hi0F, rfl⟩
            have hpos : 0 < ∑ i ∈ F.filter (fun i => g i = g i0), x i :=
              lt_of_lt_of_le (hx i0 hi0F).1
                (Finset.single_le_sum (fun i hi => le_of_lt (hx i (Finset.mem_filter.mp hi).1).1) hi0_mem)
            rw [hsum (g i0) hh] at hpos
            have hkpos : 0 < k (g i0) := by exact_mod_cast hpos
            exact_mod_cast hkpos
  have hsum_big_le2 : ∀ i ∈ F, (∑ j ∈ Jbig, a i j) ≤ 2 := by
    intro i hi
    have hsub : Jbig ⊆ J := Finset.filter_subset _ _
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => (hx i hi).2.2.1 j hj)
      (hx i hi).2.2.2
  have hchain1 : 2 * (Jbig.card : ℚ) ≤ ∑ j ∈ Jbig, ∑ i ∈ F, a i j * (1 - x i) := by
    calc
      2 * (Jbig.card : ℚ) = ∑ _j ∈ Jbig, (2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Jbig, ∑ i ∈ F, a i j * (1 - x i) :=
            Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  have hswap : (∑ j ∈ Jbig, ∑ i ∈ F, a i j * (1 - x i)) =
      ∑ i ∈ F, (∑ j ∈ Jbig, a i j) * (1 - x i) := by
    rw [my_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hchain2 : (∑ i ∈ F, (∑ j ∈ Jbig, a i j) * (1 - x i)) ≤ ∑ i ∈ F, (2 : ℚ) * (1 - x i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h1mx : 0 ≤ 1 - x i := by linarith [(hx i hi).2.1]
    exact mul_le_mul_of_nonneg_right (hsum_big_le2 i hi) h1mx
  have hchain3 : (∑ i ∈ F, (2 : ℚ) * (1 - x i)) = 2 * ((F.card : ℚ) - ∑ i ∈ F, x i) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : Jbig.card + H.card ≤ F.card := by
    have hq : (Jbig.card : ℚ) + (H.card : ℚ) ≤ (F.card : ℚ) := by linarith
    exact_mod_cast hq
  let M : (ℕ ⊕ β) → ℕ → ℚ := fun r i =>
    match r with
    | Sum.inl h => if g i = h then 1 else 0
    | Sum.inr j => a i j
  have hM_inl : ∀ (h : ℕ) (d : ℕ → ℚ),
      (∑ i ∈ F, M (Sum.inl h) i * d i) = ∑ i ∈ F.filter (fun i => g i = h), d i := by
    intro h d
    have h1 : (∑ i ∈ F, M (Sum.inl h) i * d i) =
        ∑ i ∈ F, if g i = h then d i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [M]
      by_cases hg : g i = h <;> simp [hg]
    rw [h1, ← Finset.sum_filter]
  rcases lt_or_eq_of_le hcard_le with hlt | heq
  · let R : Finset (ℕ ⊕ β) := H.image Sum.inl ∪ Jbig.image Sum.inr
    have hdisj : Disjoint (H.image Sum.inl) (Jbig.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rcases Finset.mem_image.mp hr1 with ⟨h, _, rfl⟩
      rcases Finset.mem_image.mp hr2 with ⟨j, _, heq⟩
      cases heq
    have hRcard : R.card < F.card := by
      dsimp only [R]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
      omega
    obtain ⟨d, hd0, hdne, hdrow⟩ := exists_nonzero_kernel_finset R F hRcard M
    refine ⟨d, hd0, hdne, ?_, ?_⟩
    · intro h hh
      rw [← hM_inl h d]
      exact hdrow (Sum.inl h) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
    · intro j hj hbig
      have hjbig : j ∈ Jbig := Finset.mem_filter.mpr ⟨hj, hbig⟩
      exact hdrow (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjbig))
  · have hJbig_ne : Jbig.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hHF : H.card = F.card := by rw [hempty, Finset.card_empty, zero_add] at heq; exact heq
      have hlt_x : (∑ i ∈ F, x i) < (F.card : ℚ) := by
        calc
          (∑ i ∈ F, x i) < ∑ _i ∈ F, (1 : ℚ) :=
            Finset.sum_lt_sum_of_nonempty hFne fun i hi => (hx i hi).2.1
          _ = (F.card : ℚ) := by simp
      have hHFq : (H.card : ℚ) = (F.card : ℚ) := by exact_mod_cast hHF
      linarith
    have hsum_diff_zero :
        (∑ i ∈ F, (2 - ∑ j ∈ Jbig, a i j) * (1 - x i)) = 0 := by
      have hheq : (Jbig.card : ℚ) + (H.card : ℚ) = (F.card : ℚ) := by exact_mod_cast heq
      have h1 : (∑ i ∈ F, (∑ j ∈ Jbig, a i j) * (1 - x i)) =
          ∑ i ∈ F, (2 : ℚ) * (1 - x i) := by linarith
      have h2 : (∑ i ∈ F, (2 - ∑ j ∈ Jbig, a i j) * (1 - x i)) =
          (∑ i ∈ F, (2 : ℚ) * (1 - x i)) - ∑ i ∈ F, (∑ j ∈ Jbig, a i j) * (1 - x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have htight : ∀ i ∈ F, (∑ j ∈ Jbig, a i j) = 2 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => by
        have h1 : 0 ≤ 2 - ∑ j ∈ Jbig, a i j := by linarith [hsum_big_le2 i hi]
        have h2 : 0 ≤ 1 - x i := by linarith [(hx i hi).2.1]
        exact mul_nonneg h1 h2)).mp hsum_diff_zero
      intro i hi
      have hprod := hall i hi
      have h1mx_ne : 1 - x i ≠ 0 := by linarith [(hx i hi).2.1]
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · exact False.elim (h1mx_ne h0)
    obtain ⟨j0, hj0⟩ := hJbig_ne
    set J' := Jbig.erase j0
    let R' : Finset (ℕ ⊕ β) := H.image Sum.inl ∪ J'.image Sum.inr
    have hdisj : Disjoint (H.image Sum.inl) (J'.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rcases Finset.mem_image.mp hr1 with ⟨h, _, rfl⟩
      rcases Finset.mem_image.mp hr2 with ⟨j, _, heq⟩
      cases heq
    have hR'card : R'.card < F.card := by
      dsimp only [R']
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_erase_of_mem hj0]
      have hpos : 0 < Jbig.card := Finset.card_pos.mpr ⟨j0, hj0⟩
      omega
    obtain ⟨d, hd0, hdne, hdrow⟩ := exists_nonzero_kernel_finset R' F hR'card M
    have hd_H : ∀ h ∈ H, (∑ i ∈ F.filter (fun i => g i = h), d i) = 0 := by
      intro h hh
      rw [← hM_inl h d]
      exact hdrow (Sum.inl h) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
    have hd_sum_zero : (∑ i ∈ F, d i) = 0 := by
      rw [← sum_fibers_eq F g d]
      exact Finset.sum_eq_zero hd_H
    have hd_J' : ∀ j ∈ J', (∑ i ∈ F, a i j * d i) = 0 := fun j hj =>
      hdrow (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
    refine ⟨d, hd0, hdne, hd_H, ?_⟩
    intro j hj hbig
    have hjbig : j ∈ Jbig := Finset.mem_filter.mpr ⟨hj, hbig⟩
    by_cases hjj0 : j = j0
    · subst hjj0
      have htot : (∑ j' ∈ Jbig, ∑ i ∈ F, a i j' * d i) = 0 := by
        rw [my_sum_comm]
        calc
          (∑ i ∈ F, ∑ j' ∈ Jbig, a i j' * d i)
            = ∑ i ∈ F, (∑ j' ∈ Jbig, a i j') * d i :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ i ∈ F, 2 * d i :=
                Finset.sum_congr rfl fun i hi => by rw [htight i hi]
          _ = 2 * ∑ i ∈ F, d i := (Finset.mul_sum _ _ _).symm
          _ = 0 := by rw [hd_sum_zero, mul_zero]
      rw [← Finset.add_sum_erase Jbig (fun j' => ∑ i ∈ F, a i j' * d i) hj0] at htot
      have hrest : (∑ j' ∈ J', ∑ i ∈ F, a i j' * d i) = 0 := Finset.sum_eq_zero hd_J'
      linarith
    · exact hd_J' j (Finset.mem_erase.mpr ⟨hjj0, hjbig⟩)

private lemma deterministic_round {β : Type*} [DecidableEq β]
    (I : Finset ℕ) (g k : ℕ → ℕ) (c : ℕ → ℚ) (a : ℕ → β → ℚ) :
    ∀ (m : ℕ) (J : Finset β) (x : ℕ → ℚ),
      (I.filter (fun i => 0 < x i ∧ x i < 1)).card ≤ m →
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2) →
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = (k h : ℚ)) →
      ∃ S ⊆ I,
        (∀ i ∈ I, x i = 0 → i ∉ S) ∧
        (∀ i ∈ I, x i = 1 → i ∈ S) ∧
        (∀ h ∈ I.image g, (S.filter (fun i => g i = h)).card = k h) ∧
        (∑ i ∈ S, c i) ≤ (∑ i ∈ I, c i * x i) ∧
        (∀ j ∈ J, (∑ i ∈ S, a i j) < (∑ i ∈ I, a i j * x i) + 2) := by
  classical
  intro m
  induction m with
  | zero =>
    intro J x hF0 hx hsum
    have hFempty : I.filter (fun i => 0 < x i ∧ x i < 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF0)
    have h01 : ∀ i ∈ I, x i = 0 ∨ x i = 1 := by
      intro i hi
      rcases eq_or_lt_of_le (hx i hi).1 with h0 | hpos
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le (hx i hi).2.1 with h1 | hlt1
        · exact Or.inr h1
        · exfalso
          have hmem : i ∈ I.filter (fun i => 0 < x i ∧ x i < 1) :=
            Finset.mem_filter.mpr ⟨hi, hpos, hlt1⟩
          rw [hFempty] at hmem
          exact Finset.notMem_empty i hmem
    let S := I.filter (fun i => x i = 1)
    have hSsub : S ⊆ I := Finset.filter_subset _ _
    have hsum_eq : ∀ f : ℕ → ℚ, (∑ i ∈ S, f i) = ∑ i ∈ I, f i * x i := by
      intro f
      dsimp only [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rcases h01 i hi with h0 | h1
      · simp [h0]
      · simp [h1]
    refine ⟨S, hSsub, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ h0 hiS
      have h1 : x i = 1 := (Finset.mem_filter.mp hiS).2
      linarith
    · intro i hi h1
      exact Finset.mem_filter.mpr ⟨hi, h1⟩
    · intro h hh
      have hfil : S.filter (fun i => g i = h) = (I.filter (fun i => g i = h)).filter (fun i => x i = 1) := by
        ext i; simp only [S, Finset.mem_filter]; tauto
      have hq : ((S.filter (fun i => g i = h)).card : ℚ) = (k h : ℚ) := by
        rw [hfil, ← hsum h hh]
        have h1 : (((I.filter (fun i => g i = h)).filter (fun i => x i = 1)).card : ℚ) =
            ∑ i ∈ (I.filter (fun i => g i = h)).filter (fun i => x i = 1), (1 : ℚ) := by simp
        rw [h1, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        rcases h01 i (Finset.mem_filter.mp hi).1 with h0 | h1'
        · simp [h0]
        · simp [h1']
      exact_mod_cast hq
    · rw [hsum_eq c]
    · intro j _
      rw [hsum_eq (fun i => a i j)]
      linarith
  | succ m ih =>
    intro J x hFm hx hsum
    set F := I.filter (fun i => 0 < x i ∧ x i < 1)
    by_cases hFne : F.Nonempty
    · let k' : ℕ → ℕ := fun h => k h - (I.filter (fun i => g i = h ∧ x i = 1)).card
      have hsumF : ∀ h ∈ F.image g, (∑ i ∈ F.filter (fun i => g i = h), x i) = (k' h : ℚ) := by
        intro h hh
        have hhI : h ∈ I.image g := by
          rcases Finset.mem_image.mp hh with ⟨i0, hi0F, rfl⟩
          exact Finset.mem_image_of_mem g (Finset.mem_filter.mp hi0F).1
        have hIh := hsum h hhI
        set Ih := I.filter (fun i => g i = h)
        set I1 := I.filter (fun i => g i = h ∧ x i = 1)
        set Fh := F.filter (fun i => g i = h)
        have hdisj : Disjoint I1 Fh := by
          rw [Finset.disjoint_left]
          intro i hi1 hiF
          have h1 : x i = 1 := (Finset.mem_filter.mp hi1).2.2
          have hlt : x i < 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hiF).1).2.2
          linarith
        have hsub : I1 ∪ Fh ⊆ Ih := by
          intro i hi
          rcases Finset.mem_union.mp hi with hi1 | hiF
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi1).1, (Finset.mem_filter.mp hi1).2.1⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hiF).1).1,
              (Finset.mem_filter.mp hiF).2⟩
        have hzero : ∀ i ∈ Ih, i ∉ I1 ∪ Fh → x i = 0 := by
          intro i hi hnot
          have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
          have hgi : g i = h := (Finset.mem_filter.mp hi).2
          rcases eq_or_lt_of_le (hx i hiI).1 with h0 | hpos
          · exact h0.symm
          · rcases eq_or_lt_of_le (hx i hiI).2.1 with h1 | hlt1
            · exfalso; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hgi, h1⟩))
            · exfalso
              exact hnot (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiI, hpos, hlt1⟩, hgi⟩))
        have hdecomp : (∑ i ∈ Ih, x i) = (I1.card : ℚ) + ∑ i ∈ Fh, x i := by
          rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
          congr 1
          calc
            (∑ i ∈ I1, x i) = ∑ _i ∈ I1, (1 : ℚ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2
            _ = (I1.card : ℚ) := by simp
        have hFsum_nonneg : 0 ≤ ∑ i ∈ Fh, x i :=
          Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
        have hI1_le_k : I1.card ≤ k h := by
          have hq : (I1.card : ℚ) ≤ (k h : ℚ) := by linarith
          exact_mod_cast hq
        dsimp only [k']
        rw [Nat.cast_sub hI1_le_k]
        linarith
      obtain ⟨d0, hd0_out, hd0_ne, hd0_H, hd0_J⟩ :=
        pressure_direction F J g k' x a hFne
          (fun i hi => ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2,
            (hx i (Finset.mem_filter.mp hi).1).2.2.1, (hx i (Finset.mem_filter.mp hi).1).2.2.2⟩)
          hsumF
      let d : ℕ → ℚ := if 0 < ∑ i ∈ F, c i * d0 i then fun i => -d0 i else d0
      have hd_out : ∀ i, i ∉ F → d i = 0 := by
        intro i hi
        dsimp only [d]
        by_cases hpos : 0 < ∑ i ∈ F, c i * d0 i
        · simp [hpos, hd0_out i hi]
        · simp [hpos, hd0_out i hi]
      have hd_ne : ∃ i ∈ F, d i ≠ 0 := by
        rcases hd0_ne with ⟨i, hiF, hne⟩
        refine ⟨i, hiF, ?_⟩
        dsimp only [d]
        by_cases hpos : 0 < ∑ j ∈ F, c j * d0 j
        · simp [hpos, hne]
        · simp [hpos, hne]
      have hd_H : ∀ h ∈ F.image g, (∑ i ∈ F.filter (fun i => g i = h), d i) = 0 := by
        intro h hh
        dsimp only [d]
        by_cases hpos : 0 < ∑ j ∈ F, c j * d0 j
        · simp only [hpos, ↓reduceIte, Finset.sum_neg_distrib, hd0_H h hh, neg_zero]
        · simp only [hpos, ↓reduceIte, hd0_H h hh]
      have hd_J : ∀ j ∈ J, 2 ≤ (∑ i ∈ F, a i j * (1 - x i)) → (∑ i ∈ F, a i j * d i) = 0 := by
        intro j hj hbig
        dsimp only [d]
        by_cases hpos : 0 < ∑ i ∈ F, c i * d0 i
        · simp only [hpos, ↓reduceIte, mul_neg, Finset.sum_neg_distrib, hd0_J j hj hbig, neg_zero]
        · simp only [hpos, ↓reduceIte, hd0_J j hj hbig]
      have hd_cost : (∑ i ∈ F, c i * d i) ≤ 0 := by
        dsimp only [d]
        by_cases hpos : 0 < ∑ i ∈ F, c i * d0 i
        · simp only [hpos, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
          linarith
        · simp only [hpos, ↓reduceIte]
          linarith
      set Ppos := F.filter (fun i => d i ≠ 0)
      have hPpos_ne : Ppos.Nonempty := by
        rcases hd_ne with ⟨i, hiF, hne⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hne⟩⟩
      let step : ℕ → ℚ := fun i => if 0 < d i then (1 - x i) / d i else x i / (-d i)
      have hstep_pos : ∀ i ∈ Ppos, 0 < step i := by
        intro i hi
        have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
        have hne : d i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hx0 : 0 < x i := (Finset.mem_filter.mp hiF).2.1
        have hx1 : x i < 1 := (Finset.mem_filter.mp hiF).2.2
        dsimp only [step]
        by_cases hpos : 0 < d i
        · simp only [hpos, ↓reduceIte]
          exact div_pos (by linarith) hpos
        · simp only [hpos, ↓reduceIte]
          have hneg : 0 < -d i := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · linarith
            · exact False.elim (hpos hgt)
          exact div_pos hx0 hneg
      set t := (Ppos.image step).min' (hPpos_ne.image step)
      have ht_mem : t ∈ Ppos.image step := Finset.min'_mem _ _
      obtain ⟨i0, hi0P, hi0_eq⟩ := Finset.mem_image.mp ht_mem
      have ht_pos : 0 < t := by rw [← hi0_eq]; exact hstep_pos i0 hi0P
      have ht_le : ∀ i ∈ Ppos, t ≤ step i := fun i hi =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem step hi)
      let x' : ℕ → ℚ := fun i => x i + t * d i
      have hx'_out : ∀ i, i ∉ F → x' i = x i := fun i hi => by
        dsimp only [x']; rw [hd_out i hi, mul_zero, add_zero]
      have hx'_bounds : ∀ i ∈ I, 0 ≤ x' i ∧ x' i ≤ 1 := by
        intro i hi
        by_cases hiF : i ∈ F
        · have hx0 : 0 < x i := (Finset.mem_filter.mp hiF).2.1
          have hx1 : x i < 1 := (Finset.mem_filter.mp hiF).2.2
          by_cases hd0i : d i = 0
          · dsimp only [x']; rw [hd0i, mul_zero, add_zero]; exact ⟨le_of_lt hx0, le_of_lt hx1⟩
          · have hiP : i ∈ Ppos := Finset.mem_filter.mpr ⟨hiF, hd0i⟩
            have hle := ht_le i hiP
            dsimp only [step] at hle
            dsimp only [x']
            by_cases hpos : 0 < d i
            · simp only [hpos, ↓reduceIte] at hle
              have hmul : t * d i ≤ 1 - x i := (le_div_iff₀ hpos).mp hle
              have hprod : 0 ≤ t * d i := mul_nonneg (le_of_lt ht_pos) (le_of_lt hpos)
              exact ⟨by linarith, by linarith⟩
            · simp only [hpos, ↓reduceIte] at hle
              have hneg : 0 < -d i := by
                rcases lt_or_gt_of_ne hd0i with hlt | hgt
                · linarith
                · exact False.elim (hpos hgt)
              have hmul : t * (-d i) ≤ x i := (le_div_iff₀ hneg).mp hle
              have hprod : 0 ≤ t * (-d i) := mul_nonneg (le_of_lt ht_pos) (le_of_lt hneg)
              exact ⟨by linarith, by linarith⟩
        · rw [hx'_out i hiF]; exact ⟨(hx i hi).1, (hx i hi).2.1⟩
      set F' := I.filter (fun i => 0 < x' i ∧ x' i < 1)
      have hF'_sub : F' ⊆ F := by
        intro i hi
        have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
        have hfrac : 0 < x' i ∧ x' i < 1 := (Finset.mem_filter.mp hi).2
        by_contra hnotF
        rw [hx'_out i hnotF] at hfrac
        exact hnotF (Finset.mem_filter.mpr ⟨hiI, hfrac⟩)
      have hi0_not_F' : i0 ∉ F' := by
        have hi0F : i0 ∈ F := (Finset.mem_filter.mp hi0P).1
        have hd0ne : d i0 ≠ 0 := (Finset.mem_filter.mp hi0P).2
        intro hmem
        have hfrac : 0 < x' i0 ∧ x' i0 < 1 := (Finset.mem_filter.mp hmem).2
        dsimp only [x'] at hfrac
        rw [← hi0_eq] at hfrac
        dsimp only [step] at hfrac
        by_cases hpos : 0 < d i0
        · simp only [hpos, ↓reduceIte] at hfrac
          have h1 : (1 - x i0) / d i0 * d i0 = 1 - x i0 := div_mul_cancel₀ _ (ne_of_gt hpos)
          linarith
        · simp only [hpos, ↓reduceIte] at hfrac
          have hneg : -d i0 ≠ 0 := by intro h0; exact hd0ne (by linarith)
          have h1 : x i0 / (-d i0) * d i0 = -x i0 := by
            have h2 : x i0 / (-d i0) * (-d i0) = x i0 := div_mul_cancel₀ _ hneg
            linarith
          linarith
      have hF'_card : F'.card ≤ m := by
        have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun heq => by
          have hi0F : i0 ∈ F := (Finset.mem_filter.mp hi0P).1
          rw [← heq] at hi0F
          exact hi0_not_F' hi0F⟩
        have hlt := Finset.card_lt_card hss
        omega
      have hsumI_d : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0 := by
        intro h _
        have hsub : F.filter (fun i => g i = h) ⊆ I.filter (fun i => g i = h) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
            (Finset.mem_filter.mp hi).2⟩
        rw [← Finset.sum_subset hsub (fun i hi hnot => by
          apply hd_out i
          intro hiF
          exact hnot (Finset.mem_filter.mpr ⟨hiF, (Finset.mem_filter.mp hi).2⟩))]
        by_cases hhF : h ∈ F.image g
        · exact hd_H h hhF
        · apply Finset.sum_eq_zero
          intro i hi
          exfalso
          exact hhF (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      have hsum_x' : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x' i) = (k h : ℚ) := by
        intro h hh
        dsimp only [x']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumI_d h hh, mul_zero, add_zero, hsum h hh]
      set Jbig := J.filter (fun j => 2 ≤ ∑ i ∈ F, a i j * (1 - x i))
      have hJbig_sub : Jbig ⊆ J := Finset.filter_subset _ _
      have hx'_hyp : ∀ i ∈ I, 0 ≤ x' i ∧ x' i ≤ 1 ∧
          (∀ j ∈ Jbig, 0 ≤ a i j) ∧ (∑ j ∈ Jbig, a i j) ≤ 2 := by
        intro i hi
        refine ⟨(hx'_bounds i hi).1, (hx'_bounds i hi).2,
          fun j hj => (hx i hi).2.2.1 j (hJbig_sub hj), ?_⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJbig_sub fun j hj _ => (hx i hi).2.2.1 j hj)
          (hx i hi).2.2.2
      obtain ⟨S, hSsub, hS0, hS1, hScard, hScost, hSload⟩ := ih Jbig x' hF'_card hx'_hyp hsum_x'
      have hcost_x' : (∑ i ∈ I, c i * x' i) ≤ ∑ i ∈ I, c i * x i := by
        have h1 : (∑ i ∈ I, c i * x' i) = (∑ i ∈ I, c i * x i) + t * (∑ i ∈ I, c i * d i) := by
          dsimp only [x']
          have hterm : (∑ i ∈ I, c i * (x i + t * d i)) =
              ∑ i ∈ I, (c i * x i + t * (c i * d i)) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : (∑ i ∈ I, c i * d i) = ∑ i ∈ F, c i * d i :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => by
            rw [hd_out i hnot, mul_zero]).symm
        rw [h1, h2]
        nlinarith
      refine ⟨S, hSsub, ?_, ?_, hScard, le_trans hScost hcost_x', ?_⟩
      · intro i hi h0
        have hnotF : i ∉ F := fun hmem => by linarith [(Finset.mem_filter.mp hmem).2.1]
        exact hS0 i hi (by rw [hx'_out i hnotF, h0])
      · intro i hi h1
        have hnotF : i ∉ F := fun hmem => by linarith [(Finset.mem_filter.mp hmem).2.2]
        exact hS1 i hi (by rw [hx'_out i hnotF, h1])
      · intro j hj
        by_cases hbig : 2 ≤ ∑ i ∈ F, a i j * (1 - x i)
        · have hjbig : j ∈ Jbig := Finset.mem_filter.mpr ⟨hj, hbig⟩
          have hload_eq : (∑ i ∈ I, a i j * x' i) = ∑ i ∈ I, a i j * x i := by
            have h1 : (∑ i ∈ I, a i j * x' i) = (∑ i ∈ I, a i j * x i) + t * (∑ i ∈ I, a i j * d i) := by
              dsimp only [x']
              have hterm : (∑ i ∈ I, a i j * (x i + t * d i)) =
                  ∑ i ∈ I, (a i j * x i + t * (a i j * d i)) :=
                Finset.sum_congr rfl fun i _ => by ring
              rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h2 : (∑ i ∈ I, a i j * d i) = ∑ i ∈ F, a i j * d i :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => by
                rw [hd_out i hnot, mul_zero]).symm
            rw [h1, h2, hd_J j hj hbig, mul_zero, add_zero]
          rw [← hload_eq]
          exact hSload j hjbig
        · have hlt2 : (∑ i ∈ F, a i j * (1 - x i)) < 2 := lt_of_not_ge hbig
          have hSsum : (∑ i ∈ S, a i j) = ∑ i ∈ I, if i ∈ S then a i j else 0 := by
            rw [← Finset.sum_filter]
            have hfil : I.filter (fun i => i ∈ S) = S := by
              ext i
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
            rw [hfil]
          have hdiff : (∑ i ∈ S, a i j) - (∑ i ∈ I, a i j * x i) ≤ ∑ i ∈ F, a i j * (1 - x i) := by
            rw [hSsum, ← Finset.sum_sub_distrib]
            have hFsub : F ⊆ I := Finset.filter_subset _ _
            have hrewrite : (∑ i ∈ F, a i j * (1 - x i)) =
                ∑ i ∈ I, if i ∈ F then a i j * (1 - x i) else 0 := by
              rw [← Finset.sum_filter]
              have hfil : I.filter (fun i => i ∈ F) = F := by
                ext i
                simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hFsub h, h⟩⟩
              rw [hfil]
            rw [hrewrite]
            apply Finset.sum_le_sum
            intro i hi
            have haij : 0 ≤ a i j := (hx i hi).2.2.1 j hj
            by_cases hiF : i ∈ F
            · simp only [hiF, ↓reduceIte]
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte]; linarith
              · simp only [hiS, ↓reduceIte]
                have hx0 : 0 ≤ x i := (hx i hi).1
                have hx1 : x i ≤ 1 := (hx i hi).2.1
                nlinarith
            · simp only [hiF, ↓reduceIte]
              have h01 : x i = 0 ∨ x i = 1 := by
                rcases eq_or_lt_of_le (hx i hi).1 with h0 | hpos
                · exact Or.inl h0.symm
                · rcases eq_or_lt_of_le (hx i hi).2.1 with h1 | hlt1
                  · exact Or.inr h1
                  · exact False.elim (hiF (Finset.mem_filter.mpr ⟨hi, hpos, hlt1⟩))
              rcases h01 with h0 | h1
              · have hnotS : i ∉ S := by
                  have hnotF' : i ∉ F := hiF
                  exact hS0 i hi (by rw [hx'_out i hnotF', h0])
                simp [hnotS, h0]
              · have hinS : i ∈ S := hS1 i hi (by rw [hx'_out i hiF, h1])
                simp [hinS, h1]
          linarith
    · have hFcard0 : F.card ≤ m := by
        have h0 : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hFne)
        omega
      exact ih J x hFcard0 hx hsum

theorem Conjectures.Goldbach.Hpz70sDispatch : (by
  classical
  exact
    ∀ (I : Finset ℕ) (g : ℕ → ℕ) (u : Fin 2 → ℕ → ℕ)
      (b : Fin 2 → ℕ → ℚ) (x w c : ℕ → ℚ),
      (∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ w i ∧ ∀ s, 0 < b s (u s i) ∧ w i ≤ b s (u s i)) →
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = 1) →
      ∃ S ⊆ I, (∀ i ∈ S, 0 < x i) ∧
        (∀ h ∈ I.image g, (S.filter (fun i => g i = h)).card = 1) ∧
        (∑ i ∈ S, c i) ≤ (∑ i ∈ I, c i * x i) ∧
        ∀ s, ∀ j ∈ I.image (u s),
          (∑ i ∈ S.filter (fun i => u s i = j), w i) <
          (∑ i ∈ I.filter (fun i => u s i = j), w i * x i) + 2*b s j) := by
  classical
  intro I g u b x w c hI hgrp
  set J0 : Finset (Fin 2 × ℕ) := (I.image (u 0)).image (fun j => ((0 : Fin 2), j))
  set J1 : Finset (Fin 2 × ℕ) := (I.image (u 1)).image (fun j => ((1 : Fin 2), j))
  set J : Finset (Fin 2 × ℕ) := J0 ∪ J1
  let a : ℕ → Fin 2 × ℕ → ℚ := fun i e => if u e.1 i = e.2 then w i / b e.1 e.2 else 0
  have hJdisj : Disjoint J0 J1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    rcases Finset.mem_image.mp he0 with ⟨j0, _, rfl⟩
    rcases Finset.mem_image.mp he1 with ⟨j1, _, heq⟩
    have h01 : (1 : Fin 2) = (0 : Fin 2) := congrArg Prod.fst heq
    exact absurd h01 (by decide)
  have hb_pos : ∀ s : Fin 2, ∀ j ∈ I.image (u s), 0 < b s j := by
    intro s j hj
    rcases Finset.mem_image.mp hj with ⟨i, hiI, rfl⟩
    exact ((hI i hiI).2.2 s).1
  have hx_hyp : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 ∧ (∀ e ∈ J, 0 ≤ a i e) ∧ (∑ e ∈ J, a i e) ≤ 2 := by
    intro i hi
    have hx0 : 0 ≤ x i := (hI i hi).1
    have hx1 : x i ≤ 1 := by
      have hgi : g i ∈ I.image g := Finset.mem_image_of_mem g hi
      have hmem : i ∈ I.filter (fun i' => g i' = g i) := Finset.mem_filter.mpr ⟨hi, rfl⟩
      rw [← hgrp (g i) hgi]
      exact Finset.single_le_sum (fun i' hi' => (hI i' (Finset.mem_filter.mp hi').1).1) hmem
    have ha_nonneg : ∀ e ∈ J, 0 ≤ a i e := by
      intro e he
      dsimp only [a]
      by_cases hu : u e.1 i = e.2
      · simp only [hu, ↓reduceIte]
        rw [← hu]
        exact div_nonneg (hI i hi).2.1 (le_of_lt ((hI i hi).2.2 e.1).1)
      · simp [hu]
    have hhalf : ∀ s : Fin 2,
        (∑ e ∈ (I.image (u s)).image (fun j => (s, j)), a i e) ≤ 1 := by
      intro s
      have hmem : (s, u s i) ∈ (I.image (u s)).image (fun j => (s, j)) :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem (u s) hi)
      rw [Finset.sum_eq_single (s, u s i)]
      · dsimp only [a]
        simp only [↓reduceIte]
        exact (div_le_iff₀ ((hI i hi).2.2 s).1).mpr (by linarith [((hI i hi).2.2 s).2])
      · intro e he hne
        rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        have hjne : u s i ≠ j := fun h => hne (by rw [h])
        dsimp only [a]
        simp [hjne]
      · intro hnot
        exact False.elim (hnot hmem)
    have hsum_a : (∑ e ∈ J, a i e) ≤ 2 := by
      dsimp only [J]
      rw [Finset.sum_union hJdisj]
      have h0 := hhalf 0
      have h1 := hhalf 1
      linarith
    exact ⟨hx0, hx1, ha_nonneg, hsum_a⟩
  obtain ⟨S, hSsub, hS0, _, hScard, hScost, hSload⟩ :=
    deterministic_round I g (fun _ => 1) c a I.card J x
      (Finset.card_le_card (Finset.filter_subset _ _)) hx_hyp
      (fun h hh => by simpa using hgrp h hh)
  refine ⟨S, hSsub, ?_, hScard, hScost, ?_⟩
  · intro i hiS
    rcases eq_or_lt_of_le (hI i (hSsub hiS)).1 with h0 | hpos
    · exact False.elim (hS0 i (hSsub hiS) h0.symm hiS)
    · exact hpos
  · intro s j hj
    have heJ : (s, j) ∈ J := by
      fin_cases s
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    have hload := hSload (s, j) heJ
    have hbsj : 0 < b s j := hb_pos s j hj
    have hbsj_ne : b s j ≠ 0 := ne_of_gt hbsj
    have hmul_lt := mul_lt_mul_of_pos_right hload hbsj
    have hL : (∑ i ∈ S, a i (s, j)) * b s j = ∑ i ∈ S.filter (fun i => u s i = j), w i := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [a]
      by_cases hu : u s i = j
      · simp only [hu, ↓reduceIte]
        exact div_mul_cancel₀ _ hbsj_ne
      · simp [hu]
    have hR : (∑ i ∈ I, a i (s, j) * x i) * b s j =
        ∑ i ∈ I.filter (fun i => u s i = j), w i * x i := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [a]
      by_cases hu : u s i = j
      · simp only [hu, ↓reduceIte]
        field_simp [hbsj_ne]
      · simp [hu]
    rw [hL, add_mul, hR] at hmul_lt
    linarith
