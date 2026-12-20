import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

private def fd (f : Finset ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  ∑ T ∈ S.powerset, (-1:ℚ)^(S.card-T.card) * f T

private theorem power_split (S : Finset ℕ) (a : ℕ) (ha : a ∉ S)
    (g : Finset ℕ → ℚ) :
    (∑ T ∈ (insert a S).powerset, g T) =
      (∑ T ∈ S.powerset, g T) + ∑ T ∈ S.powerset, g (insert a T) := by
  classical
  have hn : ∀ T ∈ S.powerset, a ∉ T :=
    fun T hT h => ha (mem_powerset.mp hT h)
  rw [powerset_insert, sum_union]
  · congr 1
    apply sum_image
    intro x hx y hy e
    simpa [erase_insert, hn x hx, hn y hy] using congrArg (fun W : Finset ℕ => W.erase a) e
  · apply disjoint_left.mpr
    intro T hT h
    obtain ⟨U, _, rfl⟩ := mem_image.mp h
    exact hn _ hT (mem_insert_self a U)

private theorem fd_insert (S : Finset ℕ) (a : ℕ) (ha : a ∉ S)
    (f : Finset ℕ → ℚ) :
    fd f (insert a S) = fd (fun T => f (insert a T) - f T) S := by
  classical
  unfold fd
  rw [power_split S a ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  have hsub := mem_powerset.mp hT
  have hcard := card_le_card hsub
  have hat : a ∉ T := fun h => ha (hsub h)
  rw [card_insert_of_notMem ha, card_insert_of_notMem hat]
  have h1 : S.card + 1 - T.card = S.card - T.card + 1 := by omega
  have h2 : S.card + 1 - (T.card + 1) = S.card - T.card := by omega
  rw [h1, h2, pow_succ]
  ring

private def keep (F : Finset (Finset ℕ)) (f : Finset ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  if S ∈ F then fd f S else 0

private def descend (F : Finset (Finset ℕ)) (S : Finset ℕ) (a : ℕ) :=
  S.powerset.filter (fun T => insert a T ∈ F)

private theorem keep_split (F : Finset (Finset ℕ)) (S : Finset ℕ) (a : ℕ)
    (ha : a ∉ S) (f : Finset ℕ → ℚ) :
    (∑ T ∈ (insert a S).powerset, keep F f T) =
      (∑ T ∈ S.powerset, keep F f T) +
      ∑ T ∈ S.powerset, keep (descend F S a) (fun T => f (insert a T) - f T) T := by
  classical
  rw [power_split S a ha]
  congr 1
  apply sum_congr rfl
  intro T hT
  have ht : a ∉ T := fun h => ha (mem_powerset.mp hT h)
  simp [keep, descend, hT, fd_insert T a ht]

private def isFront (F : Finset (Finset ℕ)) (B : Finset ℕ) : Prop :=
  B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F

private noncomputable def fw (F : Finset (Finset ℕ)) (B : Finset ℕ) : ℚ := by
  classical
  exact if isFront F B then (2:ℚ)^(B.card-1) else 0

private def her (F : Finset (Finset ℕ)) : Prop :=
  ∀ S ∈ F, ∀ T ⊆ S, T ∈ F

private theorem descend_her {F : Finset (Finset ℕ)} {S : Finset ℕ} {a : ℕ}
    (hF : her F) : her (descend F S a) := by
  intro X hX Y hYX
  simp only [descend, mem_filter, mem_powerset] at hX ⊢
  exact ⟨hYX.trans hX.1, hF _ hX.2 _ (insert_subset_insert _ hYX)⟩

private theorem front_lift {F : Finset (Finset ℕ)} {S T : Finset ℕ} {a : ℕ}
    (hT : T ⊆ S) (hlt : ∀ j ∈ T, a < j) (hT0 : T.Nonempty) :
    isFront F (insert a T) ↔ isFront (descend F S a) T := by
  classical
  have hErase : ∀ m, T.erase m ⊆ S := fun m => (erase_subset m T).trans hT
  simp only [isFront, descend, mem_filter, mem_powerset, hT, true_and]
  constructor
  · rintro ⟨hN, m, hm, hMax, hE⟩
    have hne : m ≠ a := by
      intro e
      obtain ⟨j,hj⟩ := hT0
      exact (not_lt_of_ge (by simpa [e] using hMax j (mem_insert_of_mem hj))) (hlt j hj)
    have hm' : m ∈ T := (mem_insert.mp hm).resolve_left hne
    refine ⟨hN, m, hm', fun j hj => hMax j (mem_insert_of_mem hj), hErase m, ?_⟩
    simpa only [erase_insert_of_ne hne.symm] using hE
  · rintro ⟨hN, m, hm, hMax, _, hE⟩
    have hne : m ≠ a := (hlt m hm).ne'
    refine ⟨hN, m, mem_insert_of_mem hm, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (hlt m hm).le
      · exact hMax j hj
    · simpa only [erase_insert_of_ne hne.symm] using hE

private theorem fw_lift {F : Finset (Finset ℕ)} {S T : Finset ℕ} {a : ℕ}
    (hT : T ⊆ S) (hlt : ∀ j ∈ T, a < j) (h0 : {a} ∈ F) :
    fw F (insert a T) = 2 * fw (descend F S a) T := by
  classical
  rcases T.eq_empty_or_nonempty with h | h
  · subst T
    simp [fw, isFront, h0]
  · have hna : a ∉ T := fun hh => (lt_irrefl a) (hlt _ hh)
    unfold fw
    rw [front_lift hT hlt h]
    split
    · rw [card_insert_of_notMem hna]
      have hc := h.card_pos
      have he : T.card + 1 - 1 = T.card - 1 + 1 := by omega
      rw [he, pow_succ, mul_comm]
    · simp

private theorem fw_unavailable {F : Finset (Finset ℕ)} {T : Finset ℕ} {a : ℕ}
    (hF : her F) (h0 : ∅ ∈ F) (hN : {a} ∉ F) (hlt : ∀ j ∈ T, a < j) :
    fw F (insert a T) = if T = ∅ then 1 else 0 := by
  classical
  rcases T.eq_empty_or_nonempty with h | h
  · subst T
    simp [fw, isFront, hN, h0]
  · rw [ite_eq_right h.ne_empty]
    unfold fw
    rw [ite_eq_right]
    rintro ⟨_, m, hm, hMax, hE⟩
    have hne : m ≠ a := by
      intro e
      obtain ⟨j,hj⟩ := h
      exact (not_lt_of_ge (by simpa [e] using hMax j (mem_insert_of_mem hj))) (hlt j hj)
    exact hN (hF _ hE _ (singleton_subset_iff.mpr
      (mem_erase.mpr ⟨hne.symm, mem_insert_self a T⟩)))

private theorem frontier_general (A : Finset ℕ) :
    ∀ (F : Finset (Finset ℕ)) (f : Finset ℕ → ℚ) (L W : ℚ),
      ∅ ∈ F → her F → (∀ T, L ≤ f T ∧ f T ≤ L + W) →
      |f A - ∑ S ∈ A.powerset, keep F f S| ≤
        W * ∑ B ∈ A.powerset, fw F B := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro F f L W h0 hF hf
    have hw : 0 ≤ W := by linarith [(hf ∅).1, (hf ∅).2]
    rcases A.eq_empty_or_nonempty with he | hA
    · subst A
      simp [keep, fd, fw, isFront, h0]
    · let a := A.min' hA
      have haA : a ∈ A := min'_mem _ _
      let S := A.erase a
      have hsub : S ⊂ A := erase_ssubset haA
      have ha : a ∉ S := notMem_erase _ _
      have hlt : ∀ j ∈ S, a < j := by
        intro j hj
        exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have hAeq : insert a S = A := insert_erase haA
      rw [← hAeq, keep_split F S a ha f, power_split S a ha (fw F)]
      have hOut := ih S hsub F f L W h0 hF hf
      by_cases hIn : {a} ∈ F
      · have h0' : ∅ ∈ descend F S a := by simp [descend, hIn]
        have hF' := descend_her (S := S) (a := a) hF
        let g : Finset ℕ → ℚ := fun T => f (insert a T) - f T
        have hg : ∀ T, -W ≤ g T ∧ g T ≤ -W + (2 * W) := by
          intro T
          dsimp [g]
          constructor <;> linarith [(hf T).1, (hf T).2, (hf (insert a T)).1, (hf (insert a T)).2]
        have hInBound := ih S hsub (descend F S a) g (-W) (2 * W) h0' hF' hg
        change |f (insert a S) - ((∑ T ∈ S.powerset, keep F f T) +
          ∑ T ∈ S.powerset, keep (descend F S a) g T)| ≤ _
        have hFw : (∑ T ∈ S.powerset, fw F (insert a T)) =
            2 * ∑ T ∈ S.powerset, fw (descend F S a) T := by
          rw [mul_sum]
          apply sum_congr rfl
          intro T hT
          exact fw_lift (mem_powerset.mp hT) (fun j hj => hlt j (mem_powerset.mp hT hj)) hIn
        rw [hFw]
        have he : f (insert a S) - ((∑ T ∈ S.powerset, keep F f T) +
              ∑ T ∈ S.powerset, keep (descend F S a) g T) =
            (f S - ∑ T ∈ S.powerset, keep F f T) +
              (g S - ∑ T ∈ S.powerset, keep (descend F S a) g T) := by
          dsimp [g]
          ring
        rw [he]
        refine (abs_add_le ..).trans ?_
        calc
          _ ≤ W * (∑ B ∈ S.powerset, fw F B) +
              (2*W) * ∑ B ∈ S.powerset, fw (descend F S a) B := add_le_add hOut hInBound
          _ = _ := by ring
      · have hK : ∀ T, T ∉ descend F S a := by
          intro T hT
          have hm : insert a T ∈ F := (mem_filter.mp hT).2
          exact hIn (hF _ hm _ (singleton_subset_iff.mpr (mem_insert_self a T)))
        have hz : (∑ T ∈ S.powerset,
            keep (descend F S a) (fun U => f (insert a U) - f U) T) = 0 := by
          simp [keep, hK]
        have hFw : (∑ T ∈ S.powerset, fw F (insert a T)) = 1 := by
          calc
            _ = ∑ T ∈ S.powerset, (if T = ∅ then (1:ℚ) else 0) := by
              apply sum_congr rfl
              intro T hT
              exact fw_unavailable hF h0 hIn (fun j hj => hlt j (mem_powerset.mp hT hj))
            _ = 1 := by
              rw [sum_eq_single ∅]
              · simp
              · intro b _ hb
                simp [hb]
              · intro h
                exact (h (mem_powerset.mpr (empty_subset _))).elim
        rw [hz, add_zero, hFw]
        have hgap : |f (insert a S) - f S| ≤ W := by
          rw [abs_le]
          constructor <;> linarith [(hf S).1, (hf S).2, (hf (insert a S)).1, (hf (insert a S)).2]
        have he : f (insert a S) - (∑ T ∈ S.powerset, keep F f T) =
            (f S - ∑ T ∈ S.powerset, keep F f T) + (f (insert a S) - f S) := by ring
        rw [he]
        refine (abs_add_le ..).trans ?_
        calc
          _ ≤ W * (∑ B ∈ S.powerset, fw F B) + W := add_le_add hOut hgap
          _ = _ := by ring


theorem Conjectures.Goldbach.Hpz51mFrontier : (by
  classical
  exact
    ∀ (A : Finset ℕ) (F : Finset (Finset ℕ)) (f : Finset ℕ → ℚ),
      ∅ ∈ F → (∀ S ∈ F, ∀ T ⊆ S, T ∈ F) → (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      let D := fun S : Finset ℕ => ∑ T ∈ S.powerset, (-1:ℚ)^(S.card-T.card) * f T
      let H := A.powerset.filter (fun B => B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F)
      |f A - ∑ S ∈ A.powerset.filter (fun S => S ∈ F), D S| ≤
        ∑ B ∈ H, (2:ℚ)^(B.card-1)) := by
  classical
  intro A F f h0 hF hf
  dsimp only
  rw [sum_filter, sum_filter]
  have hweight : (∑ B ∈ A.powerset,
      if B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F
      then (2:ℚ)^(B.card-1) else 0) = ∑ B ∈ A.powerset, fw F B := by
    apply sum_congr rfl
    intro B _
    by_cases h : B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F <;>
      simp [fw, isFront, h]
  rw [hweight]
  simpa only [keep, fd, one_mul] using
    frontier_general A F f 0 1 h0 hF (by simpa only [zero_add] using hf)
