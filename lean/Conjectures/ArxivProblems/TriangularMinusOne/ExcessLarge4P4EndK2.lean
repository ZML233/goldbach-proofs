import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P4
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwo

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.3f (ExcessLarge4P4EndK2):
- Cyclic-link helpers and p4_end_k2_contra (weight contradiction for k = 2 / k = 5).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 7.3.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4P4EndK2

variable {D V : Type*}

/-! ### Local cyclic-link and arithmetic helpers -/

lemma rotVInv_add_fin7' (G : PlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (a b : Fin 7) :
    G.T.rotVInv^[a.val] (G.T.rotVInv^[b.val] e₀) = G.T.rotVInv^[(a + b).val] e₀ := by
  rw [← Function.iterate_add_apply]
  have hmod : (a + b).val = (a.val + b.val) % 7 := rfl
  have hpow : G.T.rotVInv^[7] e₀ = e₀ := by
    rw [← hdu, ← he0]; exact rotVInv_pow_deg G e₀
  by_cases hlt : a.val + b.val < 7
  · rw [hmod, Nat.mod_eq_of_lt hlt]
  · have hsub : a.val + b.val = (a.val + b.val - 7) + 7 := by omega
    rw [hsub, Function.iterate_add_apply, hpow, hmod]
    congr 1; omega

lemma nbr7_adj_center' (G : SimplePlaneTri D V) {u : V} {e₀ : D}
    (he0 : G.T.vert e₀ = u) (i : Fin 7) : G.toPlaneTri.adj u (nbr7 G.T e₀ i) :=
  ⟨G.T.rotVInv^[i.val] e₀, by rw [vert_rotVInv_iter, he0], rfl⟩

lemma adj_center_iff_nbr7' (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (x : V) :
    G.toPlaneTri.adj u x ↔ ∃ i : Fin 7, nbr7 G.T e₀ i = x := by
  constructor
  · rintro ⟨d, hdv, hdh⟩
    obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ d (he0.trans hdv.symm)
    rw [he0, hdu] at hk
    exact ⟨⟨k, hk⟩, by unfold nbr7; rw [hkeq]; exact hdh⟩
  · rintro ⟨i, rfl⟩; exact nbr7_adj_center' G he0 i

lemma nbr7_of_boundsFace (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) {i : Fin 7} {y : V}
    (hbf : G.toPlaneTri.boundsFace u (nbr7 G.T e₀ i) y) :
    y = nbr7 G.T e₀ (i + 1) ∨ y = nbr7 G.T e₀ (i + 6) := by
  have huy : G.toPlaneTri.adj u y := by
    rcases hbf with ⟨d, h1, _, h3⟩ | ⟨d, _, h2, h3⟩
    · exact h1 ▸ h3 ▸ G.toPlaneTri.adj_vert_oppLeft d
    · exact h2 ▸ h3 ▸ G.toPlaneTri.adj_head_oppLeft d
  have hiy : G.toPlaneTri.adj (nbr7 G.T e₀ i) y := by
    rcases hbf with ⟨d, _, h2, h3⟩ | ⟨d, h1, _, h3⟩
    · exact h2 ▸ h3 ▸ G.toPlaneTri.adj_head_oppLeft d
    · exact h1 ▸ h3 ▸ G.toPlaneTri.adj_vert_oppLeft d
  obtain ⟨j, rfl⟩ := (adj_center_iff_nbr7' G hdu he0 y).mp huy
  rcases (nbr7_adj_iff G hdu he0 i j).mp hiy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma boundsFace_adj_pair (G : PlaneTri D V) {u v w : V} (hbf : G.boundsFace u v w) :
    G.adj u v ∧ G.adj u w ∧ G.adj v w := by
  rcases hbf with ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩
  · exact ⟨⟨d, h1, h2⟩, h1 ▸ h3 ▸ G.adj_vert_oppLeft d, h2 ▸ h3 ▸ G.adj_head_oppLeft d⟩
  · exact ⟨G.adj_symm ⟨d, h1, h2⟩, h2 ▸ h3 ▸ G.adj_head_oppLeft d, h1 ▸ h3 ▸ G.adj_vert_oppLeft d⟩

lemma boundsFace_opp_of_deg5 (G : PhysPlane D V) {u : V} (hdu : G.deg u = 5) :
    ∃ (f : Fin 5 → D),
      (∀ i : Fin 5, G.T.vert (f i) = u) ∧
      (∀ i : Fin 5, G.T.rotVInv (f i) = f (i + 1)) ∧
      Function.Injective (fun i : Fin 5 => G.T.head (f i)) ∧
      (∀ i : Fin 5, G.toPlaneTri.boundsFace u (G.T.head (f i)) (G.T.head (f (i + 1)))) ∧
      (∀ x : V, G.toPlaneTri.adj u x ↔ ∃ i : Fin 5, G.T.head (f i) = x) ∧
      (∀ i j : Fin 5, G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f j)) ↔
        j = i + 1 ∨ j = i + 4) := by
  have hdeg4 : ∀ v : V, 4 ≤ G.deg v := G.deg_ge_four
  obtain ⟨d₀, hd₀⟩ := G.exists_dart u
  let f : Fin 5 → D := fun i => G.T.rotVInv^[i.val] d₀
  have hfv : ∀ i : Fin 5, G.T.vert (f i) = u := fun i => by
    dsimp only [f]; rw [vert_rotVInv_iter, hd₀]
  have hf_rot : ∀ i : Fin 5, G.T.rotVInv (f i) = f (i + 1) := fun i => by
    dsimp only [f]; rw [← Function.iterate_succ_apply' G.T.rotVInv i.val d₀]
    by_cases h4 : i.val = 4
    · have hi1 : i + 1 = 0 := Fin.ext (by change (i.val + 1) % 5 = 0; omega)
      rw [hi1]; simp only [Fin.val_zero, Function.iterate_zero_apply]
      rw [show i.val.succ = G.deg (G.T.vert d₀) by rw [hd₀, hdu]; omega]
      exact rotVInv_pow_deg G.toPlaneTri d₀
    · rw [show (i + 1).val = i.val + 1 by change (i.val + 1) % 5 = i.val + 1; omega]
  have hf_inj : Function.Injective (fun i : Fin 5 => G.T.head (f i)) := by
    intro i j hij
    have hdeq : f i = f j := G.no_parallel _ _ ((hfv i).trans (hfv j).symm) hij
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hstep : G.T.rotVInv^[j.val - i.val] (f i) = f i := by
        dsimp only [f] at hdeq ⊢
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hfv i, hdu]; omega) hstep
    · have hstep : G.T.rotVInv^[i.val - j.val] (f j) = f j := by
        dsimp only [f] at hdeq ⊢
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ← hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hfv j, hdu]; omega) hstep
  have hf_oppR : ∀ i : Fin 5, G.toPlaneTri.oppRight (f i) = G.T.head (f (i + 1)) := fun i => by
    unfold PlaneTri.oppRight; rw [← hf_rot i]; unfold DartTri.rotVInv DartTri.head
    rw [← G.T.vert_nextF]; rfl
  have hf_oppL : ∀ i : Fin 5, G.toPlaneTri.oppLeft (f i) = G.T.head (f (i + 4)) := fun i => by
    have h1 : G.toPlaneTri.oppLeft (f i) = G.T.head (G.T.rotV (f i)) := by
      unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [G.T.twin_invol]
    have h2 : G.T.rotVInv (f (i + 4)) = f i := by
      rw [hf_rot (i + 4), show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide]
    rw [h1, ← h2, G.T.rotV_rotVInv]
  have hf_bf : ∀ i : Fin 5, G.toPlaneTri.boundsFace u (G.T.head (f i)) (G.T.head (f (i + 1))) :=
    fun i => Or.inr ⟨G.T.twin (f i), rfl,
      by unfold DartTri.head; rw [G.T.twin_invol]; exact hfv i,
      by change G.toPlaneTri.oppRight (f i) = _; exact hf_oppR i⟩
  have hf_adj_iff : ∀ x : V, G.toPlaneTri.adj u x ↔ ∃ i : Fin 5, G.T.head (f i) = x := by
    intro x; constructor
    · rintro ⟨d, hdv, hdh⟩
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ d (hd₀.trans hdv.symm)
      rw [hd₀, hdu] at hk
      exact ⟨⟨k, hk⟩, by dsimp only [f]; rw [hkeq]; exact hdh⟩
    · rintro ⟨i, rfl⟩; exact ⟨f i, hfv i, rfl⟩
  have hf_nbr_adj : ∀ i j : Fin 5,
      G.toPlaneTri.adj (G.T.head (f i)) (G.T.head (f j)) ↔ j = i + 1 ∨ j = i + 4 := by
    intro i j; constructor
    · intro hij
      have hor := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp (hfv i) rfl
        ⟨f j, hfv j, rfl⟩ hij
      rcases hor with h | h
      · right; exact hf_inj (h.trans (hf_oppL i))
      · left; exact hf_inj (h.trans (hf_oppR i))
    · rintro (rfl | rfl)
      · rw [← hf_oppR i]; exact G.toPlaneTri.adj_head_oppRight _
      · rw [← hf_oppL i]; exact G.toPlaneTri.adj_head_oppLeft _
  exact ⟨f, hfv, hf_rot, hf_inj, hf_bf, hf_adj_iff, hf_nbr_adj⟩

lemma link5_unord_of_deg5 (G : PhysPlane D V) {u x y : V}
    (hdu : G.deg u = 5) (hbf : G.toPlaneTri.boundsFace u x y) :
    ∃ (v : Fin 5 → V),
      Function.Injective v ∧ v 0 = x ∧ v 1 = y ∧
      (∀ i : Fin 5, G.toPlaneTri.boundsFace u (v i) (v (i + 1))) ∧
      (∀ w : V, G.toPlaneTri.adj u w ↔ ∃ i : Fin 5, v i = w) ∧
      (∀ i j : Fin 5, G.toPlaneTri.adj (v i) (v j) ↔ j = i + 1 ∨ j = i + 4) := by
  obtain ⟨f, hfv, _, hf_inj, hf_bf, hf_adj_iff, hf_nbr_adj⟩ := boundsFace_opp_of_deg5 G hdu
  obtain ⟨hux, huy, hxy⟩ := boundsFace_adj_pair G.toPlaneTri hbf
  obtain ⟨i0, hi0⟩ := (hf_adj_iff x).mp hux
  obtain ⟨j0, hj0⟩ := (hf_adj_iff y).mp huy
  have hij : j0 = i0 + 1 ∨ j0 = i0 + 4 := (hf_nbr_adj i0 j0).mp (by rwa [hi0, hj0])
  rcases hij with rfl | rfl
  · refine ⟨fun i => G.T.head (f (i0 + i)), fun a b h => ?_,
      by simpa using hi0, by simpa using hj0,
      fun i => by simpa [add_assoc] using hf_bf (i0 + i),
      fun w => ⟨fun hw => let ⟨k, hk⟩ := (hf_adj_iff w).mp hw
        ⟨k - i0, by simpa [add_sub_cancel] using hk⟩,
        fun ⟨i, hi⟩ => (hf_adj_iff w).mpr ⟨i0 + i, hi⟩⟩,
      fun i j => by
        rw [hf_nbr_adj]
        constructor
        · rintro (h | h)
          · left; exact add_left_cancel (by rwa [add_assoc] at h : i0 + j = i0 + (i + 1))
          · right; exact add_left_cancel (by rwa [add_assoc] at h : i0 + j = i0 + (i + 4))
        · rintro (rfl | rfl)
          · left; rw [add_assoc]
          · right; rw [add_assoc]⟩
    exact add_left_cancel (hf_inj h)
  · have hsub1 : i0 - (1 : Fin 5) = i0 + 4 := by
      rw [sub_eq_add_neg]; congr 1
    have hsub_step : ∀ i : Fin 5, i0 - (i + 1) + 1 = i0 - i := fun i => by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]; congr 1; revert i; decide
    have hneg_adj : ∀ i j : Fin 5,
        (i0 - j = i0 - i + 1 ∨ i0 - j = i0 - i + 4) ↔ (j = i + 1 ∨ j = i + 4) := by
      intro i j
      have hneg1 : ∀ x : Fin 5, -(x + 4) = -x + 1 := by decide
      have hneg4 : ∀ x : Fin 5, -(x + 1) = -x + 4 := by decide
      have h1 : (i0 - j = i0 - i + 1) ↔ (j = i + 4) := by
        constructor
        · intro h
          have : -j = -i + 1 := add_left_cancel (a := i0) (by simpa [sub_eq_add_neg, add_assoc] using h)
          have h' : j = -1 + i := by simpa [neg_add] using congrArg Neg.neg this
          rw [h', add_comm]; exact congrArg (i + ·) (by decide)
        · intro h; subst h; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]; exact congrArg (i0 + ·) (hneg1 i)
      have h2 : (i0 - j = i0 - i + 4) ↔ (j = i + 1) := by
        constructor
        · intro h
          have : -j = -i + 4 := add_left_cancel (a := i0) (by simpa [sub_eq_add_neg, add_assoc] using h)
          have h' : j = -4 + i := by simpa [neg_add] using congrArg Neg.neg this
          rw [h', add_comm]; exact congrArg (i + ·) (by decide)
        · intro h; subst h; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]; exact congrArg (i0 + ·) (hneg4 i)
      rw [h1, h2]; exact or_comm
    refine ⟨fun i => G.T.head (f (i0 - i)), fun a b h => ?_,
      by simpa using hi0,
      by dsimp only; rwa [hsub1],
      fun i => ?_,
      fun w => ⟨fun hw => let ⟨k, hk⟩ := (hf_adj_iff w).mp hw
        ⟨i0 - k, by dsimp only; rwa [sub_sub_cancel]⟩,
        fun ⟨i, hi⟩ => (hf_adj_iff w).mpr ⟨i0 - i, hi⟩⟩,
      fun i j => by rw [hf_nbr_adj]; exact hneg_adj i j⟩
    · exact sub_right_inj.mp (hf_inj h)
    · have hbf' := hf_bf (i0 - (i + 1))
      rw [hsub_step i] at hbf'
      rcases hbf' with h1 | h2
      · obtain ⟨d, d1, d2, d3⟩ := h1
        refine Or.inr ⟨G.T.prevF d, ?_, ?_, ?_⟩
        · change G.toPlaneTri.oppLeft d = _; exact d3
        · unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact d1
        · unfold PlaneTri.oppLeft
          have : G.T.prevF (G.T.prevF d) = G.T.nextF d := by
            unfold DartTri.prevF; rw [G.T.nextF_cube]
          rw [this, G.T.vert_nextF]; exact d2
      · obtain ⟨d, d1, d2, d3⟩ := h2
        refine Or.inl ⟨G.T.nextF d, ?_, ?_, ?_⟩
        · rw [G.T.vert_nextF]; exact d2
        · unfold DartTri.head; rw [← G.T.vert_nextF]; change G.toPlaneTri.oppLeft d = _; exact d3
        · unfold PlaneTri.oppLeft; rw [G.T.prevF_nextF]; exact d1

lemma boundsFace_symm (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) :
    G.boundsFace v u w := h.symm

lemma boundsFace_rot (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) :
    G.boundsFace v w u := by
  rcases h with ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩
  · refine Or.inl ⟨G.T.nextF d, ?_, ?_, ?_⟩
    · rw [G.T.vert_nextF]; exact h2
    · unfold DartTri.head; rw [← G.T.vert_nextF]; change G.oppLeft d = _; exact h3
    · unfold PlaneTri.oppLeft; rw [G.T.prevF_nextF]; exact h1
  · refine Or.inr ⟨G.T.prevF d, ?_, ?_, ?_⟩
    · change G.oppLeft d = _; exact h3
    · unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]; exact h1
    · unfold PlaneTri.oppLeft; change G.T.vert (G.T.prevF (G.T.prevF d)) = _
      have : G.T.prevF (G.T.prevF d) = G.T.nextF d := by
        unfold DartTri.prevF; rw [G.T.nextF_cube]
      rw [this, G.T.vert_nextF]; exact h2

lemma boundsFace_rot2 (G : PlaneTri D V) {u v w : V} (h : G.boundsFace u v w) :
    G.boundsFace w u v := boundsFace_rot G (boundsFace_rot G h)

lemma exists_other_opp (G : PlaneTri D V) {u v w : V} (huv : G.adj u v)
    (hbf : G.boundsFace u v w) (hdeg4 : ∀ x : V, 4 ≤ G.deg x)
    (hsimp : SimplePlaneTri D V) (hS : hsimp.toPlaneTri = G) :
    ∃ z : V, z ≠ w ∧ G.boundsFace u v z := by
  obtain ⟨d, hd1, hd2⟩ := huv
  have hne := hsimp.oppLeft_ne_oppRight (by intro x; have := hdeg4 x; rwa [← hS] at this) d
  rw [hS] at hne
  by_cases hw : G.oppLeft d = w
  · refine ⟨G.oppRight d, fun h => hne (hw.trans h.symm), Or.inr ⟨G.T.twin d, ?_, ?_, ?_⟩⟩
    · exact hd2
    · unfold DartTri.head; rw [G.T.twin_invol]; exact hd1
    · exact rfl
  · refine ⟨G.oppLeft d, hw, Or.inl ⟨d, hd1, hd2, rfl⟩⟩

lemma opp_pair_eq_of_boundsFace (G : SimplePlaneTri D V) {d : D} {x : V}
    (hbf : G.toPlaneTri.boundsFace (G.T.vert d) (G.T.head d) x) :
    x = G.toPlaneTri.oppLeft d ∨ x = G.toPlaneTri.oppRight d := by
  rcases hbf with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  · left; rw [← h3, G.no_parallel e d h1 h2]
  · right
    have heq : e = G.T.twin d := G.no_parallel e (G.T.twin d)
      h1 (h2.trans (by unfold DartTri.head; rw [G.T.twin_invol]))
    rw [← h3, heq]; rfl

lemma fin7_gap_cases (k : Fin 7) (hk : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6) :
    k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  revert k; decide

lemma fin7_rot_neg_eq {d₁ d₂ : D} (T : DartTri D V) {k1 k2 : ℕ}
    (h1 : k1 < 7) (h2 : k2 < 7) (hdeg : ∀ v : V, v = T.vert d₁ → True)
    (G : PlaneTri D V) (hG : G.T = T) (hd7 : G.deg (T.vert d₁) = 7)
    (heq1 : T.rotVInv^[k1] d₁ = d₂) (heq2 : T.rotVInv^[k2] d₁ = d₂) : k1 = k2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : G.T.rotVInv^[k2 - k1] d₂ = d₂ := by
      rw [hG, ← heq1, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), heq2, heq1]
    have hvd2 : G.T.vert d₂ = G.T.vert d₁ := by rw [hG, ← heq1, vert_rotVInv_iter]
    exact rotVInv_inj_lt G d₂ (by omega) (by rw [hvd2, hG, hd7]; omega) hstep
  · have hstep : G.T.rotVInv^[k1 - k2] d₂ = d₂ := by
      rw [hG, ← heq2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), heq1, heq2]
    have hvd2 : G.T.vert d₂ = G.T.vert d₁ := by rw [hG, ← heq2, vert_rotVInv_iter]
    exact rotVInv_inj_lt G d₂ (by omega) (by rw [hvd2, hG, hd7]; omega) hstep

set_option maxHeartbeats 800000 in
private lemma p4_k2_weight_contra (G_p : PhysPlane D V)
    {a b c d p o q w : V} {e_dw : D}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_ad : a ≠ d)
    (h_bc : b ≠ c) (h_bd : b ≠ d) (h_cd : c ≠ d)
    (hp_ne_o : p ≠ o) (hp_ne_q : p ≠ q) (ho_ne_q : o ≠ q)
    (hw_ne_poq : w ≠ p ∧ w ≠ o ∧ w ≠ q)
    (hneg_p : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d)
    (hneg_o : o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ o ≠ d)
    (hneg_q : q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d)
    (hneg_w : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hp5 : G_p.deg p = 5) (ho5 : G_p.deg o = 5) (hq5 : G_p.deg q = 5) (hw5 : G_p.deg w = 5)
    (hneg_only : ∀ x : V, G_p.deg x < 6 → x = p ∨ x = o ∨ x = q ∨ x = w)
    (hne_pos_only : ∀ x : V, 6 < G_p.deg x → x = a ∨ x = b ∨ x = c ∨ x = d)
    (hedw_v : G_p.T.vert e_dw = d) (hedw_h : G_p.T.head e_dw = w)
    (hno_ad : ¬ G_p.toPlaneTri.adj a d) (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hno_pd : ¬ G_p.toPlaneTri.adj p d) (hno_od : ¬ G_p.toPlaneTri.adj o d)
    (hno_qd : ¬ G_p.toPlaneTri.adj q d) (hno_aq : ¬ G_p.toPlaneTri.adj a q)
    (hdisj_ad : ∀ z : V, G_p.toPlaneTri.adj a z → G_p.toPlaneTri.adj d z → False)
    (hc_pos : c = nbr7 G_p.T e_dw 2 ∨ c = nbr7 G_p.T e_dw 5) : False := by
  have hdeg4 : ∀ x : V, 4 ≤ G_p.deg x := G_p.deg_ge_four
  have hasym_b : ∀ i : Fin 7, 0 ≤ asym7W i ∧ asym7W i ≤ 8 := by decide
  have hasym_ge2 : ∀ i : Fin 7, i ≠ 0 → 2 ≤ asym7W i := by decide
  have hasym_face1 : ∀ i : Fin 7,
      10 + asym7W i - 2 * asym7W (i + 1) ≤ 12 ∧
      asym7W i + asym7W (i + 1) - 2 * 10 ≤ 12 ∧
      10 + asym7W (i + 1) - 2 * asym7W i ≤ 12 := by decide
  have hasym_face6 : ∀ i : Fin 7,
      10 + asym7W i - 2 * asym7W (i + 6) ≤ 12 ∧
      asym7W i + asym7W (i + 6) - 2 * 10 ≤ 12 ∧
      10 + asym7W (i + 6) - 2 * asym7W i ≤ 12 := by decide
  have hasym_adj0 : ∀ i : Fin 7, ((0 : Fin 7) = i + 1 ∨ (0 : Fin 7) = i + 6) → asym7W i ≤ 3 := by decide
  have hasym_mid : ∀ i : Fin 7, ¬(i = 0 ∨ i = 1 ∨ i = 6) →
      ¬((0 : Fin 7) = i + 1 ∨ (0 : Fin 7) = i + 6) := by decide
  have hasym_ge3_hi : ∀ i j : Fin 7, ¬(i = 0 ∨ i = 1 ∨ i = 6) → ¬(i = 2 ∨ i = 5) →
      (j = i + 1 ∨ j = i + 6) → 3 ≤ asym7W j := by decide
  have hasym_hi34 : ∀ i : Fin 7, ¬(i = 0 ∨ i = 1 ∨ i = 6) → ¬(i = 2 ∨ i = 5) →
      (i = 3 ∨ i = 4) := by decide
  have hasym_hi_gt6 : ∀ i : Fin 7, 6 < asym7W i → (i = 3 ∨ i = 4) := by decide
  have hasym_hi_no0 : ∀ i : Fin 7, (i = 3 ∨ i = 4) →
      ¬((0 : Fin 7) = i + 1 ∨ (0 : Fin 7) = i + 6) := by decide
  have hfin7_34 : ∀ i : Fin 7, (3 : Fin 7) + (i + 4) = i := by decide
  have hfin7_43 : ∀ i : Fin 7, (i + 4 : Fin 7) + 3 = i := by decide
  -- Weight contradiction at scale `m = 6`:
  -- `W(d) = 10`, `W(nbr7 e_dw i) = asym7W i`, `W(a) = 9`, `W(q) = 2`, `W = 3` elsewhere.
  have hd_d7 : G_p.deg d = 7 := hdeg7.2.2.2
  have hinj_d : Function.Injective (nbr7 G_p.T e_dw) :=
    nbr7_inj G_p.toSimplePlaneTri hd_d7 hedw_v
  have hne_d_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ d := fun i =>
    nbr7_ne_center G_p.toSimplePlaneTri hedw_v i
  have hne_a_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ a := fun i h =>
    hno_ad (G_p.toPlaneTri.adj_symm (h ▸ nbr7_adj_center' G_p.toSimplePlaneTri hedw_v i))
  have hne_q_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ q := fun i h =>
    hno_qd (h ▸ G_p.toPlaneTri.adj_symm (nbr7_adj_center' G_p.toSimplePlaneTri hedw_v i))
  have hne_b_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ b := fun i h =>
    hno_bd (G_p.toPlaneTri.adj_symm (h ▸ nbr7_adj_center' G_p.toSimplePlaneTri hedw_v i))
  have hne_p_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ p := fun i h =>
    hno_pd (h ▸ G_p.toPlaneTri.adj_symm (nbr7_adj_center' G_p.toSimplePlaneTri hedw_v i))
  have hne_o_nbr : ∀ i : Fin 7, nbr7 G_p.T e_dw i ≠ o := fun i h =>
    hno_od (h ▸ G_p.toPlaneTri.adj_symm (nbr7_adj_center' G_p.toSimplePlaneTri hedw_v i))
  have hW_exists : ∃ W : V → ℤ,
      W d = 10 ∧ W a = 9 ∧ W (q) = 2 ∧
      (∀ i : Fin 7, W (nbr7 G_p.T e_dw i) = asym7W i) ∧
      (∀ x : V, x ≠ d → x ≠ a → x ≠ q → (¬ G_p.toPlaneTri.adj d x) → W x = 3) := by
    let W : V → ℤ := fun x =>
      if x = d then 10
      else if x = a then 9
      else if x = q then 2
      else if h : ∃ i : Fin 7, nbr7 G_p.T e_dw i = x then asym7W h.choose
      else 3
    refine ⟨W, by dsimp [W]; simp, by dsimp [W]; simp [h_ad], by dsimp [W]; simp [hneg_q.2.2.2, hneg_q.1], ?_, ?_⟩
    · intro i; dsimp [W]
      rw [ite_eq_right (hne_d_nbr i), ite_eq_right (hne_a_nbr i), ite_eq_right (hne_q_nbr i)]
      have hex : ∃ j : Fin 7, nbr7 G_p.T e_dw j = nbr7 G_p.T e_dw i := ⟨i, rfl⟩
      rw [dite_eq_left hex, hinj_d hex.choose_spec]
    · intro x hxd hxa hxq hno
      dsimp [W]; rw [ite_eq_right hxd, ite_eq_right hxa, ite_eq_right hxq]
      have hnex : ¬ ∃ i : Fin 7, nbr7 G_p.T e_dw i = x := fun h =>
        hno ((adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v x).mpr h)
      rw [dite_eq_right hnex]
  obtain ⟨W, hWd, hWa, hWq, hWn, hWdef⟩ := hW_exists
  have hWb : W b = 3 := hWdef b h_bd h_ab.symm hneg_q.2.1.symm (fun h => hno_bd (G_p.toPlaneTri.adj_symm h))
  have hWp : W (p) = 3 := hWdef (p) hneg_p.2.2.2 hneg_p.1 hp_ne_q (fun h => hno_pd (G_p.toPlaneTri.adj_symm h))
  have hWo : W (o) = 3 := hWdef (o) hneg_o.2.2.2 hneg_o.1 ho_ne_q (fun h => hno_od (G_p.toPlaneTri.adj_symm h))
  have hWc : W c = 6 := by
    rcases hc_pos with hc2 | hc5
    · rw [hc2, hWn 2]; decide
    · rw [hc5, hWn 5]; decide
  have hWw : W w = 0 := by
    have hw0 : nbr7 G_p.T e_dw 0 = w := by unfold nbr7; simpa using hedw_h
    rw [← hw0, hWn 0]; decide
  have hW_mem : ∀ x : V, x ≠ d → x ≠ a → 0 ≤ W x ∧ W x ≤ 8 := fun x hxd hxa => by
    by_cases hxq : x = q
    · rw [hxq, hWq]; omega
    · by_cases hadj : G_p.toPlaneTri.adj d x
      · obtain ⟨i, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v x).mp hadj
        rw [hWn i]; exact hasym_b i
      · rw [hWdef x hxd hxa hxq hadj]; omega
  have hW_ge2_of_nonadj_w : ∀ x : V, x ≠ d → x ≠ a → x ≠ nbr7 G_p.T e_dw 0 → 2 ≤ W x := by
    intro x hxd hxa hxw
    by_cases hxq : x = q
    · rw [hxq, hWq]
    · by_cases hadj : G_p.toPlaneTri.adj d x
      · obtain ⟨i, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v x).mp hadj
        have hi0 : i ≠ 0 := fun h => hxw (h ▸ rfl)
        rw [hWn i]; exact hasym_ge2 i hi0
      · rw [hWdef x hxd hxa hxq hadj]; omega
  have hW_le3_of_nonadj_d : ∀ x : V, x ≠ d → x ≠ a → ¬ G_p.toPlaneTri.adj d x → W x ≤ 3 := by
    intro x hxd hxa hno
    by_cases hxq : x = q
    · rw [hxq, hWq]; omega
    · rw [hWdef x hxd hxa hxq hno]
  have hW_eq3_of_adj_a : ∀ x : V, G_p.toPlaneTri.adj a x → W x = 3 := fun x hax =>
    hWdef x (fun h => hno_ad (h ▸ hax))
      (fun h => by subst h; obtain ⟨e, h1, h2⟩ := hax; exact G_p.no_loop e (h1.trans h2.symm))
      (fun h => hno_aq (h ▸ hax))
      (fun h => hdisj_ad x hax h)
  -- `faceExpr W e ≤ 12` for every dart `e`.
  have hface_d_star : ∀ {x y z : V}, (x = d ∧ G_p.toPlaneTri.adj d y ∧ G_p.toPlaneTri.adj d z ∧ G_p.toPlaneTri.adj y z) →
      W x + W y - 2 * W z ≤ 12 ∧ W y + W z - 2 * W x ≤ 12 ∧ W x + W z - 2 * W y ≤ 12 := by
    rintro x y z ⟨rfl, hdy, hdz, hyz⟩
    obtain ⟨iy, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v y).mp hdy
    obtain ⟨iz, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v z).mp hdz
    have hiyz := (nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v iy iz).mp hyz
    rw [hWd, hWn iy, hWn iz]
    rcases hiyz with rfl | rfl
    · exact hasym_face1 iy
    · exact hasym_face6 iy
  have hface : ∀ e : D, G_p.toPlaneTri.faceExpr (fun x => (W x : ℝ)) e ≤ 12 := by
    intro e; unfold PlaneTri.faceExpr
    set x := G_p.T.vert e; set y := G_p.T.head e; set z := G_p.toPlaneTri.oppLeft e
    have hxy : G_p.toPlaneTri.adj x y := ⟨e, rfl, rfl⟩
    have hxz : G_p.toPlaneTri.adj x z := G_p.toPlaneTri.adj_vert_oppLeft e
    have hyz : G_p.toPlaneTri.adj y z := G_p.toPlaneTri.adj_head_oppLeft e
    suffices hint : W x + W y - 2 * W z ≤ 12 by
      have hr : ((W x + W y - 2 * W z : ℤ) : ℝ) ≤ 12 := by exact_mod_cast hint
      push_cast at hr; exact hr
    by_cases hxd : x = d
    · exact hxd ▸ (hface_d_star ⟨hxd, hxd ▸ hxy, hxd ▸ hxz, hyz⟩).1
    by_cases hyd : y = d
    · rw [add_comm (W x) (W y)]
      exact (hface_d_star (x := y) (y := x) (z := z) ⟨hyd, hyd ▸ G_p.toPlaneTri.adj_symm hxy, hyd ▸ hyz, hxz⟩).1
    by_cases hzd : z = d
    · exact (hface_d_star ⟨hzd, hzd ▸ G_p.toPlaneTri.adj_symm hxz, hzd ▸ G_p.toPlaneTri.adj_symm hyz, hxy⟩).2.1
    by_cases hxa : x = a
    · rw [hxa, hWa, hW_eq3_of_adj_a y (hxa ▸ hxy), hW_eq3_of_adj_a z (hxa ▸ hxz)]; omega
    by_cases hya : y = a
    · rw [hya, hWa, hW_eq3_of_adj_a x (hya ▸ G_p.toPlaneTri.adj_symm hxy), hW_eq3_of_adj_a z (hya ▸ hyz)]; omega
    by_cases hza : z = a
    · rw [hza, hWa, hW_eq3_of_adj_a x (hza ▸ G_p.toPlaneTri.adj_symm hxz), hW_eq3_of_adj_a y (hza ▸ G_p.toPlaneTri.adj_symm hyz)]; omega
    have hxb := hW_mem x hxd hxa; have hyb := hW_mem y hyd hya; have hzb := hW_mem z hzd hza
    by_cases hzw : z = nbr7 G_p.T e_dw 0
    · have hle3_adj : ∀ u : V, u ≠ d → u ≠ a → G_p.toPlaneTri.adj u (nbr7 G_p.T e_dw 0) → W u ≤ 3 := by
        intro u hud hua huw
        by_cases hdu : G_p.toPlaneTri.adj d u
        · obtain ⟨iu, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v u).mp hdu
          have h0 := (nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v iu 0).mp huw
          rw [hWn iu]; exact hasym_adj0 iu h0
        · exact hW_le3_of_nonadj_d u hud hua hdu
      have hx3 := hle3_adj x hxd hxa (hzw ▸ hxz)
      have hy3 := hle3_adj y hyd hya (hzw ▸ hyz)
      omega
    · have hz2 := hW_ge2_of_nonadj_w z hzd hza hzw; omega
  -- `edgeExpr W e ≤ 6` for every dart `e`.
  have hedge : ∀ e : D, G_p.toPlaneTri.edgeExpr (fun x => (W x : ℝ)) e ≤ 6 := by
    intro e; unfold PlaneTri.edgeExpr
    set x := G_p.T.vert e; set y := G_p.T.head e
    set L := G_p.toPlaneTri.oppLeft e; set R := G_p.toPlaneTri.oppRight e
    have hxy : G_p.toPlaneTri.adj x y := ⟨e, rfl, rfl⟩
    have hxL : G_p.toPlaneTri.adj x L := G_p.toPlaneTri.adj_vert_oppLeft e
    have hyL : G_p.toPlaneTri.adj y L := G_p.toPlaneTri.adj_head_oppLeft e
    have hxR : G_p.toPlaneTri.adj x R := G_p.toPlaneTri.adj_vert_oppRight e
    have hyR : G_p.toPlaneTri.adj y R := G_p.toPlaneTri.adj_head_oppRight e
    have hLR : L ≠ R := G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 e
    suffices hint : W x + W y - W L - W R ≤ 6 by
      have hr : ((W x + W y - W L - W R : ℤ) : ℝ) ≤ 6 := by exact_mod_cast hint
      push_cast at hr; exact hr
    -- Cases touching `d` as an endpoint:
    have hend_d : ∀ (u : V), G_p.toPlaneTri.adj d u → G_p.toPlaneTri.adj d L → G_p.toPlaneTri.adj d R →
        G_p.toPlaneTri.adj u L → G_p.toPlaneTri.adj u R → L ≠ R →
        W d + W u - W L - W R ≤ 6 := by
      intro u hdu hdL hdR huL huR hne
      obtain ⟨iu, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v u).mp hdu
      obtain ⟨iL, hiL⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v L).mp hdL
      obtain ⟨iR, hiR⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v R).mp hdR
      have h1 := (nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v iu iL).mp (hiL.symm ▸ huL)
      have h2 := (nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v iu iR).mp (hiR.symm ▸ huR)
      have hne' : iL ≠ iR := fun h => hne (hiL.symm.trans ((congrArg (nbr7 G_p.T e_dw) h).trans hiR))
      rw [← hiL, ← hiR, hWd, hWn iu, hWn iL, hWn iR]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hne' rfl).elim
      · have := (asym7_ineqs iu).1; omega
      · have := (asym7_ineqs iu).1; omega
      · exact (hne' rfl).elim
    by_cases hxd : x = d
    · exact hxd ▸ hend_d y (hxd ▸ hxy) (hxd ▸ hxL) (hxd ▸ hxR) hyL hyR hLR
    by_cases hyd : y = d
    · rw [add_comm (W x) (W y)]
      exact hyd ▸ hend_d x (hyd ▸ G_p.toPlaneTri.adj_symm hxy) (hyd ▸ hyL) (hyd ▸ hyR) hxL hxR hLR
    by_cases hLd : L = d
    · have hxa : x ≠ a := fun h => hno_ad (h ▸ hLd ▸ hxL)
      have hya : y ≠ a := fun h => hno_ad (h ▸ hLd ▸ hyL)
      have hRa : R ≠ a := fun h => hdisj_ad x (G_p.toPlaneTri.adj_symm (h ▸ hxR)) (G_p.toPlaneTri.adj_symm (hLd ▸ hxL))
      have := hW_mem x hxd hxa; have := hW_mem y hyd hya
      have hRd : R ≠ d := fun h => hLR (hLd.trans h.symm)
      have := hW_mem R hRd (fun h => by subst h; exact hdisj_ad x (G_p.toPlaneTri.adj_symm hxR) (G_p.toPlaneTri.adj_symm (hLd ▸ hxL)))
      rw [hLd, hWd]; omega
    by_cases hRd : R = d
    · have hxa : x ≠ a := fun h => hno_ad (h ▸ hRd ▸ hxR)
      have hya : y ≠ a := fun h => hno_ad (h ▸ hRd ▸ hyR)
      have := hW_mem x hxd hxa; have := hW_mem y hyd hya
      have := hW_mem L hLd (fun h => by subst h; exact hdisj_ad x (G_p.toPlaneTri.adj_symm hxL) (G_p.toPlaneTri.adj_symm (hRd ▸ hxR)))
      rw [hRd, hWd]; omega
    by_cases hxa : x = a
    · rw [hxa, hWa, hW_eq3_of_adj_a y (hxa ▸ hxy), hW_eq3_of_adj_a L (hxa ▸ hxL), hW_eq3_of_adj_a R (hxa ▸ hxR)]; omega
    by_cases hya : y = a
    · rw [hya, hWa, hW_eq3_of_adj_a x (hya ▸ G_p.toPlaneTri.adj_symm hxy), hW_eq3_of_adj_a L (hya ▸ hyL), hW_eq3_of_adj_a R (hya ▸ hyR)]; omega
    by_cases hLa : L = a
    · have hx3 := hW_eq3_of_adj_a x (G_p.toPlaneTri.adj_symm (hLa ▸ hxL))
      have hy3 := hW_eq3_of_adj_a y (G_p.toPlaneTri.adj_symm (hLa ▸ hyL))
      have hRa : R ≠ a := fun h => hLR (hLa.trans h.symm)
      have := hW_mem R hRd hRa; rw [hLa, hWa, hx3, hy3]; omega
    by_cases hRa : R = a
    · have hx3 := hW_eq3_of_adj_a x (G_p.toPlaneTri.adj_symm (hRa ▸ hxR))
      have hy3 := hW_eq3_of_adj_a y (G_p.toPlaneTri.adj_symm (hRa ▸ hyR))
      have := hW_mem L hLd hLa; rw [hRa, hWa, hx3, hy3]; omega
    -- Now `x, y, L, R ∉ {d, a}`.
    have hLb := hW_mem L hLd hLa; have hRb := hW_mem R hRd hRa
    have hmixed : ∀ (i : Fin 7) (u : V), u ≠ d → u ≠ a → ¬ G_p.toPlaneTri.adj d u →
        G_p.toPlaneTri.adj (nbr7 G_p.T e_dw i) L → G_p.toPlaneTri.adj (nbr7 G_p.T e_dw i) R →
        W (nbr7 G_p.T e_dw i) + W u - W L - W R ≤ 6 := by
      intro i u hud hua hno_du hiL hiR
      have hu3 := hW_le3_of_nonadj_d u hud hua hno_du
      rw [hWn i]
      by_cases hsmall : i = 0 ∨ i = 1 ∨ i = 6
      · rcases hsmall with rfl | rfl | rfl
        · have : asym7W 0 ≤ 2 := by decide
          omega
        · have : asym7W 1 ≤ 2 := by decide
          omega
        · have : asym7W 6 ≤ 2 := by decide
          omega
      · have hnot0 : ∀ z : V, z ≠ d → z ≠ a → G_p.toPlaneTri.adj (nbr7 G_p.T e_dw i) z → 2 ≤ W z := by
          intro z hzd hza hiz
          refine hW_ge2_of_nonadj_w z hzd hza fun h0 => ?_
          rw [h0] at hiz
          exact hasym_mid i hsmall ((nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v i 0).mp hiz)
        have hL2 := hnot0 L hLd hLa hiL; have hR2 := hnot0 R hRd hRa hiR
        by_cases hmid : i = 2 ∨ i = 5
        · rcases hmid with rfl | rfl
          · have : asym7W 2 = 6 := by decide
            omega
          · have : asym7W 5 = 6 := by decide
            omega
        · have hge3_of_ne_q : ∀ z : V, z ≠ d → z ≠ a → z ≠ q →
              G_p.toPlaneTri.adj (nbr7 G_p.T e_dw i) z → 3 ≤ W z := by
            intro z hzd hza hzq hiz
            by_cases hdz : G_p.toPlaneTri.adj d z
            · obtain ⟨iz, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v z).mp hdz
              have hiz' := (nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v i iz).mp hiz
              rw [hWn iz]; exact hasym_ge3_hi i iz hsmall hmid hiz'
            · rw [hWdef z hzd hza hzq hdz]
          have hLR5 : 5 ≤ W L + W R := by
            by_cases hLq : L = q
            · have := hge3_of_ne_q R hRd hRa (fun h => hLR (hLq.trans h.symm)) hiR; omega
            · have := hge3_of_ne_q L hLd hLa hLq hiL; omega
          have hi34 : i = 3 ∨ i = 4 := hasym_hi34 i hsmall hmid
          rcases hi34 with rfl | rfl
          · have : asym7W 3 = 8 := by decide
            omega
          · have : asym7W 4 = 8 := by decide
            omega
    by_cases hdx : G_p.toPlaneTri.adj d x
    · by_cases hdy : G_p.toPlaneTri.adj d y
      · have hor := G_p.toSimplePlaneTri.common_nbr_of_adj_eq_opp rfl rfl (G_p.toPlaneTri.adj_symm hdx) (G_p.toPlaneTri.adj_symm hdy)
        rcases hor with h | h
        · exact (hLd h.symm).elim
        · exact (hRd h.symm).elim
      · obtain ⟨ix, hix⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v x).mp hdx
        rw [← hix] at hxL hxR ⊢
        exact hmixed ix y hyd hya hdy hxL hxR
    · by_cases hdy : G_p.toPlaneTri.adj d y
      · obtain ⟨iy, hiy⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v y).mp hdy
        rw [← hiy] at hyL hyR ⊢
        rw [add_comm (W x) (W (nbr7 G_p.T e_dw iy))]
        exact hmixed iy x hxd hxa hdx hyL hyR
      · have := hW_le3_of_nonadj_d x hxd hxa hdx
        have := hW_le3_of_nonadj_d y hyd hya hdy
        omega
  -- Wall check: `max 0 (W u - W (wNext u)) + max 0 (W u - W (wPrev u)) ≤ 14 ≤ 72/5`.
  have hwall : ∀ u ∈ G_p.wallV,
      max 0 ((W u : ℝ) - (W (G_p.wNext u) : ℝ)) +
      max 0 ((W u : ℝ) - (W (G_p.wPrev u) : ℝ)) ≤ 12 * 6 / 5 := by
    intro u hu_w
    suffices hint : max 0 (W u - W (G_p.wNext u)) + max 0 (W u - W (G_p.wPrev u)) ≤ 14 by
      have hcast : (max 0 ((W u : ℝ) - (W (G_p.wNext u) : ℝ)) +
          max 0 ((W u : ℝ) - (W (G_p.wPrev u) : ℝ))) =
          ((max 0 (W u - W (G_p.wNext u)) + max 0 (W u - W (G_p.wPrev u)) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast]
      have h14 : ((max 0 (W u - W (G_p.wNext u)) + max 0 (W u - W (G_p.wPrev u)) : ℤ) : ℝ) ≤ 14 := by exact_mod_cast hint
      linarith
    obtain ⟨dw, hdwv, hdwp, hdwn, _, _⟩ := G_p.wall_three_sectors u hu_w
    have hup : G_p.toPlaneTri.adj u (G_p.wPrev u) := ⟨dw, hdwv, hdwp⟩
    have hun : G_p.toPlaneTri.adj u (G_p.wNext u) := ⟨G_p.T.rotV^[3] dw, by
      have : ∀ n : ℕ, G_p.T.vert (G_p.T.rotV^[n] dw) = u := fun n => by
        induction n with | zero => exact hdwv | succ n ih => rw [Function.iterate_succ_apply', G_p.T.vert_rotV, ih]
      exact this 3, hdwn⟩
    by_cases hud : u = d
    · subst hud
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G_p.toPlaneTri e_dw dw (hedw_v.trans hdwv.symm)
      rw [hedw_v, hd_d7] at hk
      set i : Fin 7 := ⟨k, hk⟩
      have hp : G_p.wPrev u = nbr7 G_p.T e_dw i := by rw [← hdwp, ← hkeq]; rfl
      have hrot3_eq : G_p.T.rotV^[3] (G_p.T.rotVInv^[i.val] e_dw) = G_p.T.rotVInv^[(i + 4).val] e_dw := by
        have h1 : G_p.T.rotVInv^[3] (G_p.T.rotVInv^[(i + 4).val] e_dw) = G_p.T.rotVInv^[i.val] e_dw := by
          have := rotVInv_add_fin7' G_p.toPlaneTri hd_d7 hedw_v 3 (i + 4)
          rwa [hfin7_34 i] at this
        have hc : ∀ n : ℕ, ∀ x : D, G_p.T.rotV^[n] (G_p.T.rotVInv^[n] x) = x := fun n => by
          induction n with | zero => intro _; rfl | succ m ihm =>
            intro x; rw [Function.iterate_succ_apply' G_p.T.rotVInv, Function.iterate_succ_apply G_p.T.rotV, G_p.T.rotV_rotVInv, ihm]
        rw [← h1, hc 3]
      have hn : G_p.wNext u = nbr7 G_p.T e_dw (i + 4) := by rw [← hdwn, ← hkeq, hrot3_eq]; rfl
      rw [hWd, hp, hn, hWn, hWn]
      have hq := (asym7_ineqs (i + 4)).2.2.2
      rw [hfin7_43 i] at hq
      unfold posDrop at hq; omega
    by_cases hua : u = a
    · rw [hua, hWa, hW_eq3_of_adj_a _ (hua ▸ hun), hW_eq3_of_adj_a _ (hua ▸ hup)]; omega
    have hub := hW_mem u hud hua
    by_cases hhi : 6 < W u
    · have hadj_du : G_p.toPlaneTri.adj d u := by
        by_contra hno; have := hW_le3_of_nonadj_d u hud hua hno; omega
      obtain ⟨iu, rfl⟩ := (adj_center_iff_nbr7' G_p.toSimplePlaneTri hd_d7 hedw_v u).mp hadj_du
      have hi_hi : iu = 3 ∨ iu = 4 := hasym_hi_gt6 iu (by rwa [hWn iu] at hhi)
      have hge2_adj : ∀ z : V, G_p.toPlaneTri.adj (nbr7 G_p.T e_dw iu) z → 2 ≤ W z := by
        intro z hz
        by_cases hzd : z = d; · rw [hzd, hWd]; omega
        by_cases hza : z = a; · rw [hza, hWa]; omega
        refine hW_ge2_of_nonadj_w z hzd hza fun h0 => ?_
        rw [h0] at hz
        exact hasym_hi_no0 iu hi_hi ((nbr7_adj_iff G_p.toSimplePlaneTri hd_d7 hedw_v iu 0).mp hz)
      have := hge2_adj _ hun; have := hge2_adj _ hup; omega
    · have hge0 : ∀ z : V, 0 ≤ W z := fun z => by
        by_cases hzd : z = d; · rw [hzd, hWd]; omega
        by_cases hza : z = a; · rw [hza, hWa]; omega
        exact (hW_mem z hzd hza).1
      have := hge0 (G_p.wNext u); have := hge0 (G_p.wPrev u); omega
  -- Compute `sigma W = 20`, contradicting `weight_lt_scaled (m := 6)` (`sigma < 20`).
  have hlt := G_p.weight_lt_scaled (m := 6) (by norm_num) (fun x => (W x : ℝ))
    (fun e => by linarith [hface e]) hedge hwall
  have hsupp_sub : ({a, b, c, d, p, o, q, w} : Finset V) = G_p.suppV.filter (fun x => G_p.deg x ≠ 6) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨mem_suppV_of_ne6 G_p.toPlaneTri (by omega), by omega⟩
    · rintro ⟨_, hne⟩
      by_cases hlt : G_p.deg x < 6
      · rcases hneg_only x hlt with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · rcases hne_pos_only x (by omega) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hsig : G_p.toPlaneTri.sigma (fun x => (W x : ℝ)) = 20 := by
    unfold PlaneTri.sigma
    have hfilt : ∑ x ∈ G_p.suppV, (W x : ℝ) * (G_p.toPlaneTri.defc x : ℝ) =
        ∑ x ∈ G_p.suppV.filter (fun x => G_p.deg x ≠ 6), (W x : ℝ) * (G_p.toPlaneTri.defc x : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not G_p.suppV (fun x => G_p.deg x ≠ 6)
        (fun x => (W x : ℝ) * (G_p.toPlaneTri.defc x : ℝ))
      have h0 : ∑ x ∈ G_p.suppV.filter (fun x => ¬ G_p.deg x ≠ 6), (W x : ℝ) * (G_p.toPlaneTri.defc x : ℝ) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := (Finset.mem_filter.mp hx).2; push Not at this
          unfold PlaneTri.defc; simp [this]
      linarith
    rw [hfilt, ← hsupp_sub]
    rw [Finset.sum_insert (by simp [h_ab, h_ac, h_ad, hneg_p.1.symm, hneg_o.1.symm, hneg_q.1.symm, hneg_w.1.symm]),
        Finset.sum_insert (by simp [h_bc, h_bd, hneg_p.2.1.symm, hneg_o.2.1.symm, hneg_q.2.1.symm, hneg_w.2.1.symm]),
        Finset.sum_insert (by simp [h_cd, hneg_p.2.2.1.symm, hneg_o.2.2.1.symm, hneg_q.2.2.1.symm, hneg_w.2.2.1.symm]),
        Finset.sum_insert (by simp [hneg_p.2.2.2.symm, hneg_o.2.2.2.symm, hneg_q.2.2.2.symm, hneg_w.2.2.2.symm]),
        Finset.sum_insert (by simp [hp_ne_o, hp_ne_q, hw_ne_poq.1.symm]),
        Finset.sum_insert (by simp [ho_ne_q, hw_ne_poq.2.1.symm]),
        Finset.sum_pair hw_ne_poq.2.2.symm]
    unfold PlaneTri.defc
    rw [hWa, hWb, hWc, hWd, hWp, hWo, hWq, hWw]
    norm_num [hdeg7.1, hdeg7.2.1, hdeg7.2.2.1, hdeg7.2.2.2, hp5, ho5, hq5, hw5]
  linarith

/-! ### Part 1: Weight contradiction for `k = 2` (and symmetric `k = 5`) -/

set_option maxHeartbeats 800000 in
private lemma p4_k2_disj_ad (G_p : PhysPlane D V) (G2 : HomotopyDiskPlane D V)
    {a b c d p o q w : V} {d_bc e_dw : D}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_ad : a ≠ d)
    (h_bc : b ≠ c) (h_bd : b ≠ d) (h_cd : c ≠ d)
    (hw_ne_poq : w ≠ p ∧ w ≠ o ∧ w ≠ q)
    (hneg_p : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d)
    (hneg_o : o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ o ≠ d)
    (hneg_q : q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d)
    (hneg_w : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hdeg5_all : ∀ x : V, 5 ≤ G_p.deg x)
    (hneg_only : ∀ x : V, G_p.deg x < 6 → x = p ∨ x = o ∨ x = q ∨ x = w)
    (hG2_a : G2.deg a = 7) (hG2_d : G2.deg d = 7) (hG2_p5 : G2.deg p = 5) (hG2_w5 : G2.deg w = 5)
    (hG2_only : ∀ x : V, G2.deg x ≠ 6 → x = a ∨ x = d ∨ x = p ∨ x = w)
    (hG2_tw : ∀ e : D, G2.T.twin e = G_p.T.twin e)
    (hG2_v : ∀ e : D, G2.T.vert e = if e = d_bc then G_p.toPlaneTri.oppRight d_bc else if e = G_p.T.twin d_bc then G_p.toPlaneTri.oppLeft d_bc else G_p.T.vert e)
    (hG2_nadj_ad : ¬ G2.toPlaneTri.adj a d)
    (hrot_iter_G2 : ∀ (n : ℕ) (e : D), G_p.T.vert e ≠ b → G_p.T.vert e ≠ c → G_p.T.vert e ≠ o → G_p.T.vert e ≠ q → G2.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e)
    (hdbc_v : G_p.T.vert d_bc = b) (hdbc_h : G_p.T.head d_bc = c)
    (hedw_v : G_p.T.vert e_dw = d) (hedw_h : G_p.T.head e_dw = w)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (ha_p : G_p.toPlaneTri.adj a p)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d) (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hno_wa : ¬ G_p.toPlaneTri.adj w a) (hno_pd : ¬ G_p.toPlaneTri.adj p d)
    (hno_od : ¬ G_p.toPlaneTri.adj o d) (hno_qd : ¬ G_p.toPlaneTri.adj q d)
    (hc_pos : c = nbr7 G_p.T e_dw 2 ∨ c = nbr7 G_p.T e_dw 5) :
    ∀ z : V, G_p.toPlaneTri.adj a z → G_p.toPlaneTri.adj d z → False := by
  intro z haz hdz
  have hz_ne_a : z ≠ a := fun h => by subst h; obtain ⟨e, h1, h2⟩ := haz; exact G_p.no_loop e (h1.trans h2.symm)
  have hz_ne_d : z ≠ d := fun h => by subst h; obtain ⟨e, h1, h2⟩ := hdz; exact G_p.no_loop e (h1.trans h2.symm)
  have hz_ne_b : z ≠ b := fun h => hno_bd (h ▸ G_p.toPlaneTri.adj_symm hdz)
  have hz_ne_c : z ≠ c := fun h => hno_ac (h ▸ haz)
  have hz_ne_p : z ≠ p := fun h => hno_pd (h ▸ G_p.toPlaneTri.adj_symm hdz)
  have hz_ne_o : z ≠ o := fun h => hno_od (h ▸ G_p.toPlaneTri.adj_symm hdz)
  have hz_ne_q : z ≠ q := fun h => hno_qd (h ▸ G_p.toPlaneTri.adj_symm hdz)
  have hz_ne_w : z ≠ w := fun h => hno_wa (h ▸ G_p.toPlaneTri.adj_symm haz)
  obtain ⟨e_az, heaz_v, heaz_h⟩ := haz
  obtain ⟨e_zd, hezd_v, hezd_h⟩ := G_p.toPlaneTri.adj_symm hdz
  obtain ⟨e_ap, heap_v, heap_h⟩ := ha_p
  have hhead_G2 : ∀ e : D, G_p.T.vert e ≠ b → G_p.T.vert e ≠ c →
      G_p.T.vert e ≠ o → G_p.T.vert e ≠ q → G2.T.head e = G_p.T.head e := fun e h1 h2 h3 h4 => by
    unfold DartTri.head; rw [hG2_tw e, hG2_v (G_p.T.twin e)]
    have ht1 : G_p.T.twin e ≠ d_bc := fun h => h2 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol] at this; exact this.trans hdbc_h)
    have ht2 : G_p.T.twin e ≠ G_p.T.twin d_bc := fun h => h1 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this; exact this.trans hdbc_v)
    simp [ht1, ht2]
  have hG2_eaz_v : G2.T.vert e_az = a := by
    rw [hG2_v e_az]; simp [show e_az ≠ d_bc from fun h => h_ab (heaz_v.symm.trans (h ▸ hdbc_v)),
      show e_az ≠ G_p.T.twin d_bc from fun h => h_ac (heaz_v.symm.trans (h ▸ hdbc_h)), heaz_v]
  have hG2_eaz_h : G2.T.head e_az = z := by
    rw [hhead_G2 e_az (heaz_v ▸ h_ab) (heaz_v ▸ h_ac) (heaz_v ▸ hneg_o.1.symm) (heaz_v ▸ hneg_q.1.symm), heaz_h]
  have hG2_ezd_v : G2.T.vert e_zd = z := by
    rw [hG2_v e_zd]; simp [show e_zd ≠ d_bc from fun h => hz_ne_b (hezd_v.symm.trans (h ▸ hdbc_v)),
      show e_zd ≠ G_p.T.twin d_bc from fun h => hz_ne_c (hezd_v.symm.trans (h ▸ hdbc_h)), hezd_v]
  have hG2_ezd_h : G2.T.head e_zd = d := by
    rw [hhead_G2 e_zd (hezd_v ▸ hz_ne_b) (hezd_v ▸ hz_ne_c) (hezd_v ▸ hz_ne_o) (hezd_v ▸ hz_ne_q), hezd_h]
  have hG2_eap_v : G2.T.vert e_ap = a := by
    rw [hG2_v e_ap]; simp [show e_ap ≠ d_bc from fun h => h_ab (heap_v.symm.trans (h ▸ hdbc_v)),
      show e_ap ≠ G_p.T.twin d_bc from fun h => h_ac (heap_v.symm.trans (h ▸ hdbc_h)), heap_v]
  have hG2_eap_h : G2.T.head e_ap = p := by
    rw [hhead_G2 e_ap (heap_v ▸ h_ab) (heap_v ▸ h_ac) (heap_v ▸ hneg_o.1.symm) (heap_v ▸ hneg_q.1.symm), heap_h]
  have hG2_edw_v : G2.T.vert e_dw = d := by
    rw [hG2_v e_dw]; simp [show e_dw ≠ d_bc from fun h => h_bd.symm (hedw_v.symm.trans (h ▸ hdbc_v)),
      show e_dw ≠ G_p.T.twin d_bc from fun h => h_cd.symm (hedw_v.symm.trans (h ▸ hdbc_h)), hedw_v]
  have hG2_edw_h : G2.T.head e_dw = w := by
    rw [hhead_G2 e_dw (hedw_v ▸ h_bd.symm) (hedw_v ▸ h_cd.symm) (hedw_v ▸ hneg_o.2.2.2.symm) (hedw_v ▸ hneg_q.2.2.2.symm), hedw_h]
  have hP_azd : IsShortestDartPath G2.T a d [e_az, e_zd] := by
    refine ⟨⟨by simp, fun ⟨i, hi⟩ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [hG2_eaz_h, hG2_ezd_v]⟩, hG2_eaz_v, hG2_ezd_h, fun Q hQ hQs hQe => ?_⟩
    by_contra hlt; push Not at hlt
    have hlen1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQ.1; simp at hlt; omega
    match Q, hlen1 with
    | [q0], _ => exact hG2_nadj_ad ⟨q0, hQs, hQe⟩
  have hstrip_ad := (lemma_strip G2 a d p w h_ad hneg_p.1.symm hneg_w.1.symm
    hneg_p.2.2.2.symm hneg_w.2.2.2.symm hw_ne_poq.1.symm
    hG2_a hG2_d hG2_p5 hG2_w5 hG2_only e_ap e_dw hG2_eap_v hG2_eap_h hG2_edw_v hG2_edw_h
    [e_az, e_zd] hP_azd).2.2.2
  have hz_pos : z = nbr7 G_p.T e_dw 2 ∨ z = nbr7 G_p.T e_dw 5 := by
    have htw_dz_v : G_p.T.vert (G_p.T.twin e_zd) = d := hezd_h
    have htw_dz_h : G_p.T.head (G_p.T.twin e_zd) = z := by
      unfold DartTri.head; rw [G_p.T.twin_invol]; exact hezd_v
    have hinv_back : ∀ (r s : Fin 7), r + s = 0 →
        G_p.T.rotVInv^[r.val] (G_p.T.twin e_zd) = e_dw →
        nbr7 G_p.T e_dw s = z := by
      intro r s hrs hreq
      have h2 : G_p.T.rotVInv^[s.val] e_dw = G_p.T.twin e_zd := by
        rw [← hreq]; exact rotVInv_add_fin7' G_p.toPlaneTri hdeg7.2.2.2 htw_dz_v s r |>.trans (by
          rw [show s + r = 0 by rw [add_comm]; exact hrs]; rfl)
      unfold nbr7; rw [h2]; exact htw_dz_h
    rcases hstrip_ad with ⟨_, h2⟩ | ⟨_, h2⟩
    · right; simp only [List.getLast_cons_cons, List.getLast_singleton] at h2
      change G2.T.rotVInv^[2] (G2.T.twin e_zd) = e_dw at h2
      rw [hG2_tw e_zd, hrot_iter_G2 2 _ (htw_dz_v ▸ h_bd.symm) (htw_dz_v ▸ h_cd.symm)
          (htw_dz_v ▸ hneg_o.2.2.2.symm) (htw_dz_v ▸ hneg_q.2.2.2.symm)] at h2
      exact (hinv_back 2 5 (by decide) h2).symm
    · left; simp only [List.getLast_cons_cons, List.getLast_singleton] at h2
      change G2.T.rotVInv^[5] (G2.T.twin e_zd) = e_dw at h2
      rw [hG2_tw e_zd, hrot_iter_G2 5 _ (htw_dz_v ▸ h_bd.symm) (htw_dz_v ▸ h_cd.symm)
          (htw_dz_v ▸ hneg_o.2.2.2.symm) (htw_dz_v ▸ hneg_q.2.2.2.symm)] at h2
      exact (hinv_back 5 2 (by decide) h2).symm
  have hno_cz : ¬ G_p.toPlaneTri.adj c z := fun hcz => by
    rcases hc_pos with hc2 | hc5 <;> rcases hz_pos with hz2 | hz5
    · exact hz_ne_c (hz2.trans hc2.symm)
    · rw [hc2, hz5] at hcz; exact (by decide : ¬((5 : Fin 7) = 2 + 1 ∨ (5 : Fin 7) = 2 + 6)) ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.2 hedw_v 2 5).mp hcz)
    · rw [hc5, hz2] at hcz; exact (by decide : ¬((2 : Fin 7) = 5 + 1 ∨ (2 : Fin 7) = 5 + 6)) ((nbr7_adj_iff G_p.toSimplePlaneTri hdeg7.2.2.2 hedw_v 5 2).mp hcz)
    · exact hz_ne_c (hz5.trans hc5.symm)
  have hno_bz : ¬ G_p.toPlaneTri.adj b z := fun hbz => by
    obtain ⟨Sbd, hSbd⟩ := exists_nbr_finset' G_p b
    let S := Sbd.filter (G_p.toPlaneTri.adj d)
    have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj b x ∧ G_p.toPlaneTri.adj d x := fun x => by
      simp only [S, Finset.mem_filter, hSbd]
    have hsub : ({c, z} : Finset V) ⊆ S := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hS_iff]; rcases hx with h | h <;> rw [h]
      · exact ⟨hbc, G_p.toPlaneTri.adj_symm hcd⟩
      · exact ⟨hbz, hdz⟩
    obtain ⟨hle3, h2, h3⟩ := G_p.lemma_common_neighbors h_bd hno_bd S hS_iff
    have hge2 : 2 ≤ S.card := by have := Finset.card_le_card hsub; rwa [Finset.card_pair hz_ne_c.symm] at this
    by_cases hc2 : S.card = 2
    · have hSeq : S = {c, z} := (Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair hz_ne_c.symm])).symm
      obtain ⟨u1, hu1, u2, hu2, hne12, hadj12⟩ := h2 hc2
      rw [hSeq] at hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
      · exact hne12 rfl
      · exact hno_cz hadj12
      · exact hno_cz (G_p.toPlaneTri.adj_symm hadj12)
      · exact hne12 rfl
    · have hc3 : S.card = 3 := by omega
      obtain ⟨_, m, _, _, _, _, _, hm4, _, _, _⟩ := h3 hc3
      have := hdeg5_all m; omega
  -- Chordless 5-cycle `C = [a, z, d, c, b]`.
  let C : List V := [a, z, d, c, b]
  have hC_len : C.length = 5 := rfl
  have hC_nod : C.Nodup := by
    simp [C, hz_ne_a.symm, h_ad, h_ac, h_ab, hz_ne_d, hz_ne_c, hz_ne_b, h_cd.symm, h_bd.symm, h_bc.symm]
  have hC_cyc : ∀ i : Fin C.length, G_p.toPlaneTri.adj (C[i.val]) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by simp [C]))) := fun ⟨i, hi⟩ => by
    have hi5 : i < 5 := hi
    interval_cases i
    · exact ⟨e_az, heaz_v, heaz_h⟩
    · exact G_p.toPlaneTri.adj_symm hdz
    · exact G_p.toPlaneTri.adj_symm hcd
    · exact G_p.toPlaneTri.adj_symm hbc
    · simpa [C] using G_p.toPlaneTri.adj_symm hab
  have hC_chord : ∀ i j : Fin C.length, (i.val + 1) % C.length ≠ j.val → (j.val + 1) % C.length ≠ i.val →
      ¬ G_p.toPlaneTri.adj (C[i.val]) (C[j.val]) := fun ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 hij => by
    have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
    simp only [hC_len] at h1 h2
    interval_cases i <;> interval_cases j <;> simp only [C, List.getElem_cons_zero, List.getElem_cons_succ] at hij h1 h2
    · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
    · exact h1 (by omega)
    · exact hno_ad hij
    · exact hno_ac hij
    · exact h2 (by omega)
    · exact h2 (by omega)
    · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
    · exact h1 (by omega)
    · exact hno_cz (G_p.toPlaneTri.adj_symm hij)
    · exact hno_bz (G_p.toPlaneTri.adj_symm hij)
    · exact hno_ad (G_p.toPlaneTri.adj_symm hij)
    · exact h2 (by omega)
    · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
    · exact h1 (by omega)
    · exact hno_bd (G_p.toPlaneTri.adj_symm hij)
    · exact hno_ac (G_p.toPlaneTri.adj_symm hij)
    · exact hno_cz hij
    · exact h2 (by omega)
    · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
    · exact h1 (by omega)
    · exact h1 (by omega)
    · exact hno_bz hij
    · exact hno_bd hij
    · exact h2 (by omega)
    · obtain ⟨e, e1, e2⟩ := hij; exact G_p.no_loop e (e1.trans e2.symm)
  have hC_is : G_p.toPlaneTri.isChordless C := ⟨by simp [C], hC_nod, hC_cyc, hC_chord⟩
  rcases (G_p.lemma_cycles_4_5 hC_is).2 hC_len with ⟨u, _, hdu5, hall⟩ | ⟨u, _, _, _, _, _, hdu4, _⟩
  · have hua := hall a (by simp [C])
    have hub := hall b (by simp [C])
    have huc := hall c (by simp [C])
    have hud := hall d (by simp [C])
    rcases hneg_only u (by omega) with rfl | rfl | rfl | rfl
    · exact hno_pd hud
    · exact hno_od hud
    · exact hno_qd hud
    · exact hno_wa hua
  · have := hdeg5_all u; omega

lemma flip_rotVInv_iter_eq (G_p : PhysPlane D V) (G' : HomotopyDiskPlane D V) {d0 : D}
    (hout : ∀ e : D, e ∉ dartDia G_p.T d0 →
      G'.T.twin e = G_p.T.twin e ∧ G'.T.nextF e = G_p.T.nextF e ∧
      G'.T.prevF e = G_p.T.prevF e ∧ G'.T.vert e = G_p.T.vert e ∧ G'.T.head e = G_p.T.head e)
    (htw : ∀ e : D, G'.T.twin e = G_p.T.twin e)
    (n : ℕ) (e : D)
    (h1 : G_p.T.vert e ≠ G_p.T.vert d0) (h2 : G_p.T.vert e ≠ G_p.T.head d0)
    (h3 : G_p.T.vert e ≠ G_p.toPlaneTri.oppLeft d0)
    (h4 : G_p.T.vert e ≠ G_p.toPlaneTri.oppRight d0) :
    G'.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e := by
  have hstep : ∀ e' : D,
      G_p.T.vert e' ≠ G_p.T.vert d0 → G_p.T.vert e' ≠ G_p.T.head d0 →
      G_p.T.vert e' ≠ G_p.toPlaneTri.oppLeft d0 → G_p.T.vert e' ≠ G_p.toPlaneTri.oppRight d0 →
      G'.T.rotVInv e' = G_p.T.rotVInv e' := by
    intro e' ha hb hL hR
    have htw_nd : G_p.T.twin e' ∉ dartDia G_p.T d0 := by
      intro hm; simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm
      · have he' : e' = G_p.T.twin d0 := by rw [← G_p.T.twin_invol e', hm]
        rw [he'] at hb; exact hb rfl
      · have he' : e' = G_p.T.twin (G_p.T.nextF d0) := by rw [← G_p.T.twin_invol e', hm]
        rw [he'] at hL
        have hv : G_p.T.vert (G_p.T.twin (G_p.T.nextF d0)) = G_p.toPlaneTri.oppLeft d0 := by
          change G_p.T.head (G_p.T.nextF d0) = _
          unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
        exact hL hv
      · have he' : e' = G_p.T.twin (G_p.T.prevF d0) := by rw [← G_p.T.twin_invol e', hm]
        rw [he'] at ha
        have hv : G_p.T.vert (G_p.T.twin (G_p.T.prevF d0)) = G_p.T.vert d0 := by
          change G_p.T.head (G_p.T.prevF d0) = _
          unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]
        exact ha hv
      · have he' : e' = d0 := by rw [← G_p.T.twin_invol e', hm, G_p.T.twin_invol]
        rw [he'] at ha; exact ha rfl
      · have he' : e' = G_p.T.twin (G_p.T.nextF (G_p.T.twin d0)) := by rw [← G_p.T.twin_invol e', hm]
        rw [he'] at hR
        have hv : G_p.T.vert (G_p.T.twin (G_p.T.nextF (G_p.T.twin d0))) = G_p.toPlaneTri.oppRight d0 := by
          change G_p.T.head (G_p.T.nextF (G_p.T.twin d0)) = _
          unfold DartTri.head PlaneTri.oppRight; rw [← G_p.T.vert_nextF]; rfl
        exact hR hv
      · have he' : e' = G_p.T.twin (G_p.T.prevF (G_p.T.twin d0)) := by rw [← G_p.T.twin_invol e', hm]
        rw [he'] at hb
        have hv : G_p.T.vert (G_p.T.twin (G_p.T.prevF (G_p.T.twin d0))) = G_p.T.head d0 := by
          change G_p.T.head (G_p.T.prevF (G_p.T.twin d0)) = _
          unfold DartTri.head; rw [← G_p.T.vert_nextF, G_p.T.nextF_prevF]
        exact hb hv
    unfold DartTri.rotVInv; rw [htw e', (hout _ htw_nd).2.1]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hstep _ (by rw [vert_rotVInv_iter]; exact h1) (by rw [vert_rotVInv_iter]; exact h2)
                (by rw [vert_rotVInv_iter]; exact h3) (by rw [vert_rotVInv_iter]; exact h4)]

set_option maxHeartbeats 800000 in
lemma p4_end_k2_contra (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a, b, c, d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c) (hcd : G_p.toPlaneTri.adj c d)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d)
    (hU16 : ∀ U : V, G_p.toPlaneTri.boundsFace c d U → G_p.deg U = 6)
    (v : Fin 7 → V) (hv_inj : Function.Injective v)
    (hv0 : v 0 = a) (hv2 : v 2 = c)
    (hv_adj_b : ∀ i : Fin 7, G_p.toPlaneTri.adj b (v i))
    (hv_adj_iff : ∀ i j : Fin 7, G_p.toPlaneTri.adj (v i) (v j) ↔ j = i + 1 ∨ j = i + 6)
    (hv_bf : ∀ i : Fin 7, G_p.toPlaneTri.boundsFace b (v i) (v (i + 1)))
    (d_ab d_bc : D)
    (hdab_v : G_p.T.vert d_ab = a) (hdab_h : G_p.T.head d_ab = b)
    (hdab_opp : (G_p.toPlaneTri.oppLeft d_ab = v 6 ∧ G_p.toPlaneTri.oppRight d_ab = v 1) ∨
                (G_p.toPlaneTri.oppLeft d_ab = v 1 ∧ G_p.toPlaneTri.oppRight d_ab = v 6))
    (hdbc_v : G_p.T.vert d_bc = b) (hdbc_h : G_p.T.head d_bc = c)
    (hdbc_opp : (G_p.toPlaneTri.oppLeft d_bc = v 1 ∧ G_p.toPlaneTri.oppRight d_bc = v 3) ∨
                (G_p.toPlaneTri.oppLeft d_bc = v 3 ∧ G_p.toPlaneTri.oppRight d_bc = v 1))
    (hdv6_lt : G_p.deg (v 6) < 6) (hdv1_lt : G_p.deg (v 1) < 6) (hdv3_lt : G_p.deg (v 3) < 6) :
    False := by
  have hdeg4 : ∀ x : V, 4 ≤ G_p.deg x := G_p.deg_ge_four
  have hN4 : G_p.toPlaneTri.totalN = 4 := G_p.toPlaneTri.totalP_eq_totalN.symm.trans hP4
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  have hp_ne_o : v 6 ≠ v 1 := fun h => (by decide : (6 : Fin 7) ≠ 1) (hv_inj h)
  have hp_ne_q : v 6 ≠ v 3 := fun h => (by decide : (6 : Fin 7) ≠ 3) (hv_inj h)
  have ho_ne_q : v 1 ≠ v 3 := fun h => (by decide : (1 : Fin 7) ≠ 3) (hv_inj h)
  have hne_b : ∀ i : Fin 7, v i ≠ b := fun i h => by
    obtain ⟨e, h1, h2⟩ := hv_adj_b i; exact G_p.no_loop e (h1.trans (h.symm.trans h2.symm))
  have hne_abcd_neg : ∀ x : V, G_p.deg x < 6 → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := fun x hx =>
    ⟨fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega,
     fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega⟩
  have hne_pos_only : ∀ x : V, 6 < G_p.deg x → x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx => by
    by_contra hno; push Not at hno
    have hsub : ({x, a, b, c, d} : Finset V) ⊆ G_p.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h | h <;> rw [h] <;> exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.posExc) hsub
    rw [Finset.sum_insert (by simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]),
        Finset.sum_insert (by simp [h_ab, h_ac, h_ad]),
        Finset.sum_insert (by simp [h_bc, h_bd]),
        Finset.sum_pair h_cd] at hs
    change _ ≤ G_p.toPlaneTri.totalP at hs; rw [hP4] at hs; unfold PlaneTri.posExc at hs; omega
  -- Flip `a-b` -> `G'` and `b-c` -> `G2`.
  have hL_ab_lt : G_p.deg (G_p.toPlaneTri.oppLeft d_ab) < 6 := by
    rcases hdab_opp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hR_ab_lt : G_p.deg (G_p.toPlaneTri.oppRight d_ab) < 6 := by
    rcases hdab_opp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
  have hL_bc_lt : G_p.deg (G_p.toPlaneTri.oppLeft d_bc) < 6 := by
    rcases hdbc_opp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hR_bc_lt : G_p.deg (G_p.toPlaneTri.oppRight d_bc) < 6 := by
    rcases hdbc_opp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
  have h_in_ab : ∀ x : V, (x = G_p.toPlaneTri.oppLeft d_ab ∨ x = G_p.toPlaneTri.oppRight d_ab) ↔
      (x = v 6 ∨ x = v 1) := fun x => by
    rcases hdab_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  have h_in_bc : ∀ x : V, (x = G_p.toPlaneTri.oppLeft d_bc ∨ x = G_p.toPlaneTri.oppRight d_bc) ↔
      (x = v 1 ∨ x = v 3) := fun x => by
    rcases hdbc_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  obtain ⟨G', hG'_P2, hG'_deg4, hG'_deg, hG'_out, hG'_adj, hG'_nadj, hG'_tw, hG'_v⟩ :=
    flip_one_crit_ext G G_p hG hP4 (d := d_ab)
      ⟨by rw [hdab_v]; omega, by rw [hdab_h]; omega, hL_ab_lt, hR_ab_lt⟩
  obtain ⟨G2, hG2_P2, hG2_deg4, hG2_deg, hG2_out, hG2_adj, hG2_nadj, hG2_tw, hG2_v⟩ :=
    flip_one_crit_ext G G_p hG hP4 (d := d_bc)
      ⟨by rw [hdbc_v]; omega, by rw [hdbc_h]; omega, hL_bc_lt, hR_bc_lt⟩
  rw [hdab_v, hdab_h] at hG'_adj hG'_deg
  rw [hdbc_v, hdbc_h] at hG2_adj hG2_deg
  have hG'_d_eq : ∀ x : V, (G'.deg x : ℤ) = (G_p.deg x : ℤ) -
      (if x = a ∨ x = b then 1 else 0) + (if x = v 6 ∨ x = v 1 then 1 else 0) := fun x => by
    have h := hG'_deg x; simp only [h_in_ab x] at h; exact h
  have hG2_d_eq : ∀ x : V, (G2.deg x : ℤ) = (G_p.deg x : ℤ) -
      (if x = b ∨ x = c then 1 else 0) + (if x = v 1 ∨ x = v 3 then 1 else 0) := fun x => by
    have h := hG2_deg x; simp only [h_in_bc x] at h; exact h
  have hneg_p := hne_abcd_neg (v 6) hdv6_lt
  have hneg_o := hne_abcd_neg (v 1) hdv1_lt
  have hneg_q := hne_abcd_neg (v 3) hdv3_lt
  have hG'_c : G'.deg c = 7 := by
    have := hG'_d_eq c; simp [h_ac.symm, h_bc.symm, hneg_p.2.2.1.symm, hneg_o.2.2.1.symm] at this; omega
  have hG'_d : G'.deg d = 7 := by
    have := hG'_d_eq d; simp [h_ad.symm, h_bd.symm, hneg_p.2.2.2.symm, hneg_o.2.2.2.symm] at this; omega
  have hG2_a : G2.deg a = 7 := by
    have := hG2_d_eq a; simp [h_ab, h_ac, hneg_o.1.symm, hneg_q.1.symm] at this; omega
  have hG2_d : G2.deg d = 7 := by
    have := hG2_d_eq d; simp [h_bd.symm, h_cd.symm, hneg_o.2.2.2.symm, hneg_q.2.2.2.symm] at this; omega
  have hG'_deg5 := no_deg4_after_flip G' hG'_P2 hG'_deg4 h_cd hG'_c hG'_d
  have hG2_deg5 := no_deg4_after_flip G2 hG2_P2 hG2_deg4 h_ad hG2_a hG2_d
  have hq5 : G_p.deg (v 3) = 5 := by
    have h1 := hG'_d_eq (v 3)
    simp [hneg_q.1, hneg_q.2.1, hp_ne_q.symm, ho_ne_q.symm] at h1
    have h2 := hG'_deg5 (v 3); omega
  have hp5 : G_p.deg (v 6) = 5 := by
    have h1 := hG2_d_eq (v 6)
    simp [hneg_p.2.1, hneg_p.2.2.1, hp_ne_o, hp_ne_q] at h1
    have h2 := hG2_deg5 (v 6); omega
  have hG'_q5 : G'.deg (v 3) = 5 := by
    have h1 := hG'_d_eq (v 3)
    simp [hneg_q.1, hneg_q.2.1, hp_ne_q.symm, ho_ne_q.symm] at h1; omega
  have hG2_p5 : G2.deg (v 6) = 5 := by
    have h1 := hG2_d_eq (v 6)
    simp [hneg_p.2.1, hneg_p.2.2.1, hp_ne_o, hp_ne_q] at h1; omega
  have hc_q : G_p.toPlaneTri.adj c (v 3) := by
    have h := (hv_adj_iff 2 3).mpr (Or.inl (by decide)); rwa [hv2] at h
  have hc_o : G_p.toPlaneTri.adj c (v 1) := by
    have h := (hv_adj_iff 2 1).mpr (Or.inr (by decide)); rwa [hv2] at h
  have ha_p : G_p.toPlaneTri.adj a (v 6) := by
    have h := (hv_adj_iff 0 6).mpr (Or.inr (by decide)); rwa [hv0] at h
  have hG'_c_q : G'.toPlaneTri.adj c (v 3) := hG'_adj c (v 3) (Or.inl h_ac.symm) (Or.inl h_bc.symm) hc_q
  have hG2_a_p : G2.toPlaneTri.adj a (v 6) := hG2_adj a (v 6) (Or.inl h_ab) (Or.inl h_ac) ha_p
  -- Rule out `deg (v 1) = 4` via `no_homotopy_7755_star_7_55_7 G'`.
  have ho5 : G_p.deg (v 1) = 5 := by
    by_contra hne
    have ho4 : G_p.deg (v 1) = 4 := by have := hdeg4 (v 1); omega
    have hG'_o5 : G'.deg (v 1) = 5 := by
      have h1 := hG'_d_eq (v 1); simp [hneg_o.1, hneg_o.2.1] at h1; omega
    have honly' : ∀ x : V, G'.deg x ≠ 6 → x = c ∨ x = v 1 ∨ x = v 3 ∨ x = d := by
      intro x hx
      obtain ⟨v2, h1, h2, h3, h4, ho⟩ := second_deg5_of_flip G' hG'_P2 hG'_deg5 h_cd hG'_c hG'_d hG'_q5
      have hv2_eq : v2 = v 1 := by
        rcases ho (v 1) (by omega) with h | h | h | h
        · exact absurd h hneg_o.2.2.1
        · exact absurd h hneg_o.2.2.2
        · exact absurd h ho_ne_q
        · exact h.symm
      rw [hv2_eq] at ho
      rcases ho x hx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    have hG'_c_o : G'.toPlaneTri.adj c (v 1) := hG'_adj c (v 1) (Or.inl h_ac.symm) (Or.inl h_bc.symm) hc_o
    exact no_homotopy_7755_star_7_55_7 G' hneg_o.2.2.1.symm hneg_q.2.2.1.symm h_cd
      ho_ne_q hneg_o.2.2.2 hneg_q.2.2.2 hG'_c hG'_o5 hG'_q5 hG'_d honly' hG'_c_o hG'_c_q
  -- Find the unique 4th `deg 5` vertex `w`, and note `∀ x, 5 ≤ G_p.deg x`.
  have hsub3 : ({v 6, v 1, v 3} : Finset V) ⊆ G_p.suppV := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> rw [h] <;> exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
  have hrem := Finset.sum_sdiff hsub3 (f := G_p.toPlaneTri.negExc)
  have hs3 : ∑ x ∈ ({v 6, v 1, v 3} : Finset V), G_p.toPlaneTri.negExc x = 3 := by
    rw [Finset.sum_insert (by simp [hp_ne_o, hp_ne_q]), Finset.sum_pair ho_ne_q]
    unfold PlaneTri.negExc; omega
  change _ + _ = G_p.toPlaneTri.totalN at hrem; rw [hs3, hN4] at hrem
  obtain ⟨w, hw_mem, hw_pos⟩ : ∃ w ∈ G_p.suppV \ {v 6, v 1, v 3}, 0 < G_p.toPlaneTri.negExc w := by
    by_contra hno; push Not at hno
    have h0 : ∑ x ∈ G_p.suppV \ {v 6, v 1, v 3}, G_p.toPlaneTri.negExc x = 0 :=
      Finset.sum_eq_zero fun x hx => by have := hno x hx; omega
    omega
  have hw_ne_poq : w ≠ v 6 ∧ w ≠ v 1 ∧ w ≠ v 3 := by
    have h := (Finset.mem_sdiff.mp hw_mem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hw5 : G_p.deg w = 5 := by
    have hsub4 : ({v 6, v 1, v 3, w} : Finset V) ⊆ G_p.suppV := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
      · exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
      · exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
      · exact (Finset.mem_sdiff.mp hw_mem).1
    have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub4
    rw [Finset.sum_insert (by simp [hp_ne_o, hp_ne_q, hw_ne_poq.1.symm]),
        Finset.sum_insert (by simp [ho_ne_q, hw_ne_poq.2.1.symm]),
        Finset.sum_pair hw_ne_poq.2.2.symm] at hs
    change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hN4] at hs
    have := hdeg4 w; unfold PlaneTri.negExc at hs hw_pos; omega
  have hneg_w := hne_abcd_neg w (by omega)
  have hneg_only : ∀ x : V, G_p.deg x < 6 → x = v 6 ∨ x = v 1 ∨ x = v 3 ∨ x = w := fun x hx => by
    by_contra hno; push Not at hno
    have hsub5 : ({v 6, v 1, v 3, w, x} : Finset V) ⊆ G_p.suppV := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h | h <;> rw [h] <;> exact mem_suppV_of_ne6 G_p.toPlaneTri (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := G_p.toPlaneTri.negExc) hsub5
    rw [Finset.sum_insert (by simp [hp_ne_o, hp_ne_q, hw_ne_poq.1.symm, Ne.symm hno.1]),
        Finset.sum_insert (by simp [ho_ne_q, hw_ne_poq.2.1.symm, Ne.symm hno.2.1]),
        Finset.sum_insert (by simp [hw_ne_poq.2.2.symm, Ne.symm hno.2.2.1]),
        Finset.sum_pair (Ne.symm hno.2.2.2)] at hs
    change _ ≤ G_p.toPlaneTri.totalN at hs; rw [hN4] at hs; unfold PlaneTri.negExc at hs; omega
  have hdeg5_all : ∀ x : V, 5 ≤ G_p.deg x := fun x => by
    by_cases hlt : G_p.deg x < 6
    · rcases hneg_only x hlt with rfl | rfl | rfl | rfl <;> omega
    · omega
  have hG'_w5 : G'.deg w = 5 := by
    have h1 := hG'_d_eq w; simp [hneg_w.1, hneg_w.2.1, hw_ne_poq.1, hw_ne_poq.2.1] at h1; omega
  have hG2_w5 : G2.deg w = 5 := by
    have h1 := hG2_d_eq w; simp [hneg_w.2.1, hneg_w.2.2.1, hw_ne_poq.2.1, hw_ne_poq.2.2] at h1; omega
  have hG'_only : ∀ x : V, G'.deg x ≠ 6 → x = c ∨ x = d ∨ x = v 3 ∨ x = w := fun x hx => by
    have h1 := hG'_d_eq x
    by_cases hlt : G_p.deg x < 6
    · rcases hneg_only x hlt with rfl | rfl | rfl | rfl
      · simp [hneg_p.1, hneg_p.2.1] at h1; omega
      · simp [hneg_o.1, hneg_o.2.1] at h1; omega
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · by_cases hgt : 6 < G_p.deg x
      · rcases hne_pos_only x hgt with rfl | rfl | rfl | rfl
        · simp [hneg_p.1.symm, hneg_o.1.symm] at h1; omega
        · simp [hneg_p.2.1.symm, hneg_o.2.1.symm] at h1; omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have h6 : G_p.deg x = 6 := by omega
        have hnx : x ≠ a ∧ x ≠ b ∧ x ≠ v 6 ∧ x ≠ v 1 :=
          ⟨fun h => by rw [h] at h6; omega, fun h => by rw [h] at h6; omega,
           fun h => by rw [h] at h6; omega, fun h => by rw [h] at h6; omega⟩
        simp [hnx.1, hnx.2.1, hnx.2.2.1, hnx.2.2.2] at h1; omega
  have hG2_only : ∀ x : V, G2.deg x ≠ 6 → x = a ∨ x = d ∨ x = v 6 ∨ x = w := fun x hx => by
    have h1 := hG2_d_eq x
    by_cases hlt : G_p.deg x < 6
    · rcases hneg_only x hlt with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp [hneg_o.2.1, hneg_o.2.2.1] at h1; omega
      · simp [hneg_q.2.1, hneg_q.2.2.1] at h1; omega
      · exact Or.inr (Or.inr (Or.inr rfl))
    · by_cases hgt : 6 < G_p.deg x
      · rcases hne_pos_only x hgt with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · simp [hneg_o.2.1.symm, hneg_q.2.1.symm] at h1; omega
        · simp [hneg_o.2.2.1.symm, hneg_q.2.2.1.symm] at h1; omega
        · exact Or.inr (Or.inl rfl)
      · have h6 : G_p.deg x = 6 := by omega
        simp [show x ≠ b from fun h => by rw [h] at h6; omega,
              show x ≠ c from fun h => by rw [h] at h6; omega,
              show x ≠ v 1 from fun h => by rw [h] at h6; omega,
              show x ≠ v 3 from fun h => by rw [h] at h6; omega] at h1; omega
  -- `d ~ w` via `lemma_pairs G'`; then rule out all forbidden edges among `{a,b,c,d,p,o,q,w}`.
  have hG'_dw : G'.toPlaneTri.adj d w :=
    lemma_pairs G' c d (v 3) w h_cd hneg_q.2.2.1.symm hneg_w.2.2.1.symm
      hneg_q.2.2.2.symm hneg_w.2.2.2.symm hw_ne_poq.2.2.symm
      hG'_c hG'_d hG'_q5 hG'_w5 hG'_only hG'_c_q
  have hdw : G_p.toPlaneTri.adj d w := by
    by_contra hno
    rcases hdab_opp with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact hG'_nadj d w (Or.inl (by rw [hL]; exact hneg_p.2.2.2.symm))
        (Or.inr (by rw [hL]; exact hw_ne_poq.1)) hno hG'_dw
    · exact hG'_nadj d w (Or.inl (by rw [hL]; exact hneg_o.2.2.2.symm))
        (Or.inr (by rw [hL]; exact hw_ne_poq.2.1)) hno hG'_dw
  have hG2_only_ord1 : ∀ x : V, G2.deg x ≠ 6 → x = a ∨ x = v 6 ∨ x = w ∨ x = d := fun x hx => by
    rcases hG2_only x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hG2_only_ord2 : ∀ x : V, G2.deg x ≠ 6 → x = d ∨ x = v 6 ∨ x = w ∨ x = a := fun x hx => by
    rcases hG2_only x hx with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hG'_only_ord1 : ∀ x : V, G'.deg x ≠ 6 → x = c ∨ x = v 3 ∨ x = w ∨ x = d := fun x hx => by
    rcases hG'_only x hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hG'_only_ord2 : ∀ x : V, G'.deg x ≠ 6 → x = d ∨ x = v 3 ∨ x = w ∨ x = c := fun x hx => by
    rcases hG'_only x hx with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hno_wa : ¬ G_p.toPlaneTri.adj w a := fun h =>
    no_homotopy_7755_star_7_55_7 G2 hneg_p.1.symm hneg_w.1.symm h_ad hw_ne_poq.1.symm hneg_p.2.2.2 hneg_w.2.2.2
      hG2_a hG2_p5 hG2_w5 hG2_d hG2_only_ord1
      hG2_a_p (hG2_adj a w (Or.inr hneg_w.2.2.1) (Or.inl h_ac) (G_p.toPlaneTri.adj_symm h))
  have hno_wc : ¬ G_p.toPlaneTri.adj w c := fun h =>
    no_homotopy_7755_star_7_55_7 G' hneg_q.2.2.1.symm hneg_w.2.2.1.symm h_cd hw_ne_poq.2.2.symm hneg_q.2.2.2 hneg_w.2.2.2
      hG'_c hG'_q5 hG'_w5 hG'_d hG'_only_ord1
      hG'_c_q (hG'_adj c w (Or.inl h_ac.symm) (Or.inl h_bc.symm) (G_p.toPlaneTri.adj_symm h))
  have hno_pd : ¬ G_p.toPlaneTri.adj (v 6) d := fun h =>
    no_homotopy_7755_path5757 G2 hneg_p.2.2.2.symm hneg_w.2.2.2.symm h_ad.symm hw_ne_poq.1.symm hneg_p.1 hneg_w.1
      hG2_d hG2_p5 hG2_w5 hG2_a hG2_only_ord2
      (hG2_adj d w (Or.inl h_bd.symm) (Or.inl h_cd.symm) hdw)
      (hG2_adj d (v 6) (Or.inl h_bd.symm) (Or.inl h_cd.symm) (G_p.toPlaneTri.adj_symm h))
      (G2.toPlaneTri.adj_symm hG2_a_p)
  have hno_qd : ¬ G_p.toPlaneTri.adj (v 3) d := fun h =>
    no_homotopy_7755_path5757 G' hneg_q.2.2.2.symm hneg_w.2.2.2.symm h_cd.symm hw_ne_poq.2.2.symm hneg_q.2.2.1 hneg_w.2.2.1
      hG'_d hG'_q5 hG'_w5 hG'_c hG'_only_ord2
      hG'_dw (hG'_adj d (v 3) (Or.inl h_ad.symm) (Or.inl h_bd.symm) (G_p.toPlaneTri.adj_symm h))
      (G'.toPlaneTri.adj_symm hG'_c_q)
  have hno_od : ¬ G_p.toPlaneTri.adj (v 1) d := fun h => by
    have hbf1 := hv_bf 0; rw [hv0] at hbf1
    have hbf2 := hv_bf 1; change G_p.toPlaneTri.boundsFace b (v 1) (v 2) at hbf2; rw [hv2] at hbf2
    obtain ⟨u5, hu5_inj, hu5_0, hu5_1, hu5_bf, hu5_iff, hu5_adj⟩ :=
      link5_unord_of_deg5 G_p ho5 (boundsFace_rot2 G_p.toPlaneTri (boundsFace_symm G_p.toPlaneTri hbf1))
    obtain ⟨kc, hkc⟩ := (hu5_iff c).mp (G_p.toPlaneTri.adj_symm hc_o)
    have hkc_adj : kc = 2 ∨ kc = 0 := by
      have h' := (hu5_adj 1 kc).mp (by rw [hu5_1, hkc]; exact hbc)
      exact (by decide : ∀ k : Fin 5, (k = 1 + 1 ∨ k = 1 + 4) → k = 2 ∨ k = 0) kc h'
    have hu5_2 : u5 2 = c := by
      rcases hkc_adj with rfl | rfl
      · exact hkc
      · exact absurd (hu5_0.symm.trans hkc) h_ac
    obtain ⟨kd, hkd⟩ := (hu5_iff d).mp h
    have hkd_ne : kd ≠ 0 ∧ kd ≠ 1 ∧ kd ≠ 2 :=
      ⟨fun h0 => h_ad (hu5_0.symm.trans (h0 ▸ hkd)),
       fun h1 => h_bd (hu5_1.symm.trans (h1 ▸ hkd)),
       fun h2 => h_cd (hu5_2.symm.trans (h2 ▸ hkd))⟩
    have hkd_34 : kd = 3 ∨ kd = 4 :=
      (by decide : ∀ k : Fin 5, (k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2) → k = 3 ∨ k = 4) kd hkd_ne
    rcases hkd_34 with rfl | rfl
    · have hbf_cd : G_p.toPlaneTri.boundsFace c d (v 1) := by
        have h' := hu5_bf 2; change G_p.toPlaneTri.boundsFace (v 1) (u5 2) (u5 3) at h'
        rw [hu5_2, hkd] at h'; exact boundsFace_rot G_p.toPlaneTri h'
      have := hU16 (v 1) hbf_cd; omega
    · have hadj : G_p.toPlaneTri.adj a d := by
        rw [← hu5_0, ← hkd]; exact (hu5_adj 0 4).mpr (Or.inr (by decide))
      exact hno_ad hadj
  have hno_aq : ¬ G_p.toPlaneTri.adj a (v 3) := fun haq => by
    obtain ⟨Sac, hSac⟩ := exists_nbr_finset' G_p a
    let S := Sac.filter (G_p.toPlaneTri.adj c)
    have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj c x := fun x => by
      simp only [S, Finset.mem_filter, hSac]
    have hsub : ({b, v 1, v 3} : Finset V) ⊆ S := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
      · exact ⟨hab, G_p.toPlaneTri.adj_symm hbc⟩
      · exact ⟨by have := (hv_adj_iff 0 1).mpr (Or.inl (by decide)); rwa [hv0] at this, hc_o⟩
      · exact ⟨haq, hc_q⟩
    obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ac hno_ac S hS_iff
    have hcard3 : S.card = 3 := le_antisymm hle3 (by
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [hneg_o.2.1.symm, hneg_q.2.1.symm]),
           Finset.card_pair ho_ne_q] at this)
    have hSeq : S = {b, v 1, v 3} := (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard3, Finset.card_insert_of_notMem (by simp [hneg_o.2.1.symm, hneg_q.2.1.symm]),
          Finset.card_pair ho_ne_q])).symm
    obtain ⟨_, m, _, hS_eq, _, _, _, hm4, _, _, _⟩ := h3 hcard3
    have hm_in : m ∈ ({b, v 1, v 3} : Finset V) := by rw [← hSeq, hS_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with rfl | rfl | rfl <;> omega
  have hno_cp : ¬ G_p.toPlaneTri.adj c (v 6) := fun hcp => by
    obtain ⟨Sac, hSac⟩ := exists_nbr_finset' G_p a
    let S := Sac.filter (G_p.toPlaneTri.adj c)
    have hS_iff : ∀ x : V, x ∈ S ↔ G_p.toPlaneTri.adj a x ∧ G_p.toPlaneTri.adj c x := fun x => by
      simp only [S, Finset.mem_filter, hSac]
    have hsub : ({b, v 1, v 6} : Finset V) ⊆ S := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hS_iff]; rcases hx with h | h | h <;> rw [h]
      · exact ⟨hab, G_p.toPlaneTri.adj_symm hbc⟩
      · exact ⟨by have := (hv_adj_iff 0 1).mpr (Or.inl (by decide)); rwa [hv0] at this, hc_o⟩
      · exact ⟨ha_p, hcp⟩
    obtain ⟨hle3, _, h3⟩ := G_p.lemma_common_neighbors h_ac hno_ac S hS_iff
    have hcard3 : S.card = 3 := le_antisymm hle3 (by
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [hneg_o.2.1.symm, hneg_p.2.1.symm]),
           Finset.card_pair hp_ne_o.symm] at this)
    have hSeq : S = {b, v 1, v 6} := (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard3, Finset.card_insert_of_notMem (by simp [hneg_o.2.1.symm, hneg_p.2.1.symm]),
          Finset.card_pair hp_ne_o.symm])).symm
    obtain ⟨_, m, _, hS_eq, _, _, _, hm4, _, _, _⟩ := h3 hcard3
    have hm_in : m ∈ ({b, v 1, v 6} : Finset V) := by rw [← hSeq, hS_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with rfl | rfl | rfl <;> omega
  -- Helper: `rotVInv^[n]` around `x` outside the flipped diamond agrees in `G_p` and `G'`/`G2`.
  have hrot_iter_G' : ∀ (n : ℕ) (e : D), G_p.T.vert e ≠ a → G_p.T.vert e ≠ b →
      G_p.T.vert e ≠ v 6 → G_p.T.vert e ≠ v 1 → G'.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e :=
    fun n e h1 h2 h3 h4 => flip_rotVInv_iter_eq G_p G' hG'_out hG'_tw n e
      (by rwa [hdab_v]) (by rwa [hdab_h])
      (by rcases hdab_opp with ⟨hL, _⟩ | ⟨hL, _⟩ <;> [rwa [hL]; rwa [hL]])
      (by rcases hdab_opp with ⟨_, hR⟩ | ⟨_, hR⟩ <;> [rwa [hR]; rwa [hR]])
  have hrot_iter_G2 : ∀ (n : ℕ) (e : D), G_p.T.vert e ≠ b → G_p.T.vert e ≠ c →
      G_p.T.vert e ≠ v 1 → G_p.T.vert e ≠ v 3 → G2.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e :=
    fun n e h1 h2 h3 h4 => flip_rotVInv_iter_eq G_p G2 hG2_out hG2_tw n e
      (by rwa [hdbc_v]) (by rwa [hdbc_h])
      (by rcases hdbc_opp with ⟨hL, _⟩ | ⟨hL, _⟩ <;> [rwa [hL]; rwa [hL]])
      (by rcases hdbc_opp with ⟨_, hR⟩ | ⟨_, hR⟩ <;> [rwa [hR]; rwa [hR]])
  have hhead_G' : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b →
      G_p.T.vert e ≠ v 6 → G_p.T.vert e ≠ v 1 → G'.T.head e = G_p.T.head e := fun e h1 h2 h3 h4 => by
    unfold DartTri.head; rw [hG'_tw e, hG'_v (G_p.T.twin e)]
    have ht1 : G_p.T.twin e ≠ d_ab := fun h => h2 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol] at this; exact this.trans hdab_h)
    have ht2 : G_p.T.twin e ≠ G_p.T.twin d_ab := fun h => h1 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this; exact this.trans hdab_v)
    simp [ht1, ht2]
  -- Apply `lemma_strip G'` on `[dcd]` to get `c = nbr7 e_dw 2 ∨ c = nbr7 e_dw 5`.
  obtain ⟨e_dw, hedw_v, hedw_h⟩ := hdw
  obtain ⟨e_cd, hecd_v, hecd_h⟩ := hcd
  obtain ⟨e_cq, hecq_v, hecq_h⟩ := hc_q
  have hG'_ecq_v : G'.T.vert e_cq = c := by
    rw [hG'_v e_cq]
    have ht1 : e_cq ≠ d_ab := fun h => h_ac.symm (hecq_v.symm.trans (h ▸ hdab_v))
    have ht2 : e_cq ≠ G_p.T.twin d_ab := fun h => h_bc.symm (hecq_v.symm.trans (h ▸ (by change G_p.T.head d_ab = b at hdab_h; exact hdab_h)))
    simp [ht1, ht2, hecq_v]
  have hG'_ecq_h : G'.T.head e_cq = v 3 := by
    rw [hhead_G' e_cq (hecq_v ▸ h_ac.symm) (hecq_v ▸ h_bc.symm) (hecq_v ▸ hneg_p.2.2.1.symm) (hecq_v ▸ hneg_o.2.2.1.symm), hecq_h]
  have hG'_edw_v : G'.T.vert e_dw = d := by
    rw [hG'_v e_dw]
    have ht1 : e_dw ≠ d_ab := fun h => h_ad.symm (hedw_v.symm.trans (h ▸ hdab_v))
    have ht2 : e_dw ≠ G_p.T.twin d_ab := fun h => h_bd.symm (hedw_v.symm.trans (h ▸ hdab_h))
    simp [ht1, ht2, hedw_v]
  have hG'_edw_h : G'.T.head e_dw = w := by
    rw [hhead_G' e_dw (hedw_v ▸ h_ad.symm) (hedw_v ▸ h_bd.symm) (hedw_v ▸ hneg_p.2.2.2.symm) (hedw_v ▸ hneg_o.2.2.2.symm), hedw_h]
  have hG'_ecd_v : G'.T.vert e_cd = c := by
    rw [hG'_v e_cd]
    have ht1 : e_cd ≠ d_ab := fun h => h_ac.symm (hecd_v.symm.trans (h ▸ hdab_v))
    have ht2 : e_cd ≠ G_p.T.twin d_ab := fun h => h_bc.symm (hecd_v.symm.trans (h ▸ hdab_h))
    simp [ht1, ht2, hecd_v]
  have hG'_ecd_h : G'.T.head e_cd = d := by
    rw [hhead_G' e_cd (hecd_v ▸ h_ac.symm) (hecd_v ▸ h_bc.symm) (hecd_v ▸ hneg_p.2.2.1.symm) (hecd_v ▸ hneg_o.2.2.1.symm), hecd_h]
  have hP_cd : IsShortestDartPath G'.T c d [e_cd] :=
    ⟨⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩, hG'_ecd_v, hG'_ecd_h,
     fun Q hQ _ _ => by have := List.length_pos_of_ne_nil hQ.1; simp; omega⟩
  have hstrip_cd := (lemma_strip G' c d (v 3) w h_cd hneg_q.2.2.1.symm hneg_w.2.2.1.symm
    hneg_q.2.2.2.symm hneg_w.2.2.2.symm hw_ne_poq.2.2.symm
    hG'_c hG'_d hG'_q5 hG'_w5 hG'_only e_cq e_dw hG'_ecq_v hG'_ecq_h hG'_edw_v hG'_edw_h
    [e_cd] hP_cd).2.2.2
  have hc_pos : c = nbr7 G_p.T e_dw 2 ∨ c = nbr7 G_p.T e_dw 5 := by
    have htw_dc_v : G_p.T.vert (G_p.T.twin e_cd) = d := hecd_h
    have htw_dc_h : G_p.T.head (G_p.T.twin e_cd) = c := by
      unfold DartTri.head; rw [G_p.T.twin_invol]; exact hecd_v
    have hinv_back : ∀ (r s : Fin 7), r + s = 0 →
        G_p.T.rotVInv^[r.val] (G_p.T.twin e_cd) = e_dw →
        nbr7 G_p.T e_dw s = c := by
      intro r s hrs hreq
      have h2 : G_p.T.rotVInv^[s.val] e_dw = G_p.T.twin e_cd := by
        rw [← hreq]; exact rotVInv_add_fin7' G_p.toPlaneTri hdeg7.2.2.2 htw_dc_v s r |>.trans (by
          rw [show s + r = 0 by rw [add_comm]; exact hrs]; rfl)
      unfold nbr7; rw [h2]; exact htw_dc_h
    rcases hstrip_cd with ⟨_, h2⟩ | ⟨_, h2⟩
    · right; simp only [List.getLast_singleton] at h2
      rw [hG'_tw e_cd, hrot_iter_G' 2 _ (htw_dc_v ▸ h_ad.symm) (htw_dc_v ▸ h_bd.symm)
          (htw_dc_v ▸ hneg_p.2.2.2.symm) (htw_dc_v ▸ hneg_o.2.2.2.symm)] at h2
      exact (hinv_back 2 5 (by decide) h2).symm
    · left; simp only [List.getLast_singleton] at h2
      rw [hG'_tw e_cd, hrot_iter_G' 5 _ (htw_dc_v ▸ h_ad.symm) (htw_dc_v ▸ h_bd.symm)
          (htw_dc_v ▸ hneg_p.2.2.2.symm) (htw_dc_v ▸ hneg_o.2.2.2.symm)] at h2
      exact (hinv_back 5 2 (by decide) h2).symm
  have hG2_nadj_ad : ¬ G2.toPlaneTri.adj a d := by
    rcases hdbc_opp with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact hG2_nadj a d (Or.inl (by rw [hL]; exact hneg_o.1.symm)) (Or.inr (by rw [hL]; exact hneg_o.2.2.2.symm)) hno_ad
    · exact hG2_nadj a d (Or.inl (by rw [hL]; exact hneg_q.1.symm)) (Or.inr (by rw [hL]; exact hneg_q.2.2.2.symm)) hno_ad
  have hcd_adj : G_p.toPlaneTri.adj c d := ⟨e_cd, hecd_v, hecd_h⟩
  have hdisj_ad := p4_k2_disj_ad G_p G2 h_ab h_ac h_ad h_bc h_bd h_cd hw_ne_poq
    hneg_p hneg_o hneg_q hneg_w hdeg7 hdeg5_all hneg_only hG2_a hG2_d hG2_p5 hG2_w5 hG2_only
    hG2_tw hG2_v hG2_nadj_ad hrot_iter_G2 hdbc_v hdbc_h hedw_v hedw_h hab hbc hcd_adj ha_p
    hno_ac hno_ad hno_bd hno_wa hno_pd hno_od hno_qd hc_pos
  exact p4_k2_weight_contra G_p h_ab h_ac h_ad h_bc h_bd h_cd hp_ne_o hp_ne_q ho_ne_q
    hw_ne_poq hneg_p hneg_o hneg_q hneg_w hdeg7 hp5 ho5 hq5 hw5 hneg_only hne_pos_only
    hedw_v hedw_h hno_ad hno_bd hno_pd hno_od hno_qd hno_aq hdisj_ad hc_pos

end ExcessLarge4P4EndK2

end Conjectures.ArxivProblems.TriangularMinusOneAux
