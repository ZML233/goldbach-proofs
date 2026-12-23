import Conjectures.Erdos.P931.Krylov03
import Conjectures.Erdos.P931.Slopes01

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- DUni42 -/
section
noncomputable section

namespace JSP773.DSec1

open Finset

variable {α : Type*} [DecidableEq α]

def topRk (X : Finset α) (key : α → ℤ) (x : α) : ℕ := (X.filter fun z => key x < key z).card

lemma topRk_lt_card {X : Finset α} {key : α → ℤ} {x : α} (hx : x ∈ X) :
    topRk X key x < X.card := by
  have hsub : (X.filter fun z => key x < key z) ⊆ X.erase x := by
    intro z hz
    rw [mem_filter] at hz
    exact mem_erase.2 ⟨by rintro rfl; exact absurd hz.2 (lt_irrefl _), hz.1⟩
  calc topRk X key x ≤ (X.erase x).card := card_le_card hsub
    _ < X.card := by rw [card_erase_of_mem hx]; exact Nat.sub_lt (card_pos.2 ⟨x, hx⟩) one_pos

lemma topRk_lt_of_key_lt {X : Finset α} {key : α → ℤ} {x z : α} (hz : z ∈ X)
    (h : key x < key z) : topRk X key z < topRk X key x := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, h.trans hy.2⟩
  · intro hsub
    have : z ∈ X.filter fun y => key z < key y := hsub (mem_filter.2 ⟨hz, h⟩)
    exact absurd (mem_filter.1 this).2 (lt_irrefl _)

lemma topRk_injOn {X : Finset α} {key : α → ℤ}
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) :
    ∀ x ∈ X, ∀ z ∈ X, topRk X key x = topRk X key z → x = z := by
  intro x hx z hz h
  rcases lt_trichotomy (key x) (key z) with hk | hk | hk
  · exact absurd h (Nat.ne_of_gt (topRk_lt_of_key_lt hz hk))
  · exact hinj x hx z hz hk
  · exact absurd h (Ne.symm (Nat.ne_of_gt (topRk_lt_of_key_lt (x := z) (z := x) hx hk)))

lemma topRk_surj {X : Finset α} {key : α → ℤ}
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) {j : ℕ} (hj : j < X.card) :
    ∃ x ∈ X, topRk X key x = j := by
  have hmaps : ∀ x ∈ X, topRk X key x ∈ range X.card := fun x hx =>
    mem_range.2 (topRk_lt_card hx)
  have := surj_on_of_inj_on_of_card_le (s := X) (t := range X.card)
    (fun x hx => topRk X key x) hmaps
    (fun a₁ a₂ h₁ h₂ h => topRk_injOn hinj a₁ h₁ a₂ h₂ h) (by simp)
  obtain ⟨x, hx, hxj⟩ := this j (mem_range.2 hj)
  exact ⟨x, hx, hxj.symm⟩

lemma sum_topRk (X : Finset α) (key : α → ℤ)
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) :
    ∑ x ∈ X, topRk X key x = X.card.choose 2 := by
  have himg : X.image (topRk X key) = range X.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (topRk_lt_card hx)
    · rw [card_range, card_image_of_injOn (fun x hx z hz h => topRk_injOn hinj x hx z hz h)]
  have : ∑ x ∈ X, topRk X key x = ∑ j ∈ X.image (topRk X key), j := by
    rw [sum_image (fun x hx z hz h => topRk_injOn hinj x hx z hz h)]
  rw [this, himg]
  have h2 := Finset.sum_range_id_mul_two X.card
  rw [Nat.choose_two_right]
  omega

theorem sum_topRk_ge {X Y : Finset α} (key f : α → ℤ) (c : ℤ)
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z)
    (hmono : ∀ x ∈ X, ∀ z ∈ X, key x ≤ key z → f x ≤ f z)
    (hY : Y ⊆ X) :
    (∑ y ∈ Y, f y) - c * (Y.card.choose 2 : ℤ)
      ≤ ∑ x ∈ X, max 0 (f x - c * (topRk X key x : ℤ)) := by
  classical
  have hYinj : ∀ x ∈ Y, ∀ z ∈ Y, key x = key z → x = z := fun x hx z hz h =>
    hinj x (hY hx) z (hY hz) h
  have hrk : ∀ y ∈ Y, topRk Y key y ≤ topRk X key y := fun _ _ =>
    card_le_card (filter_subset_filter _ hY)
  have hex : ∀ y ∈ Y, ∃ x ∈ X, topRk X key x = topRk Y key y := fun y hy =>
    topRk_surj hinj (lt_of_lt_of_le (topRk_lt_card hy) (card_le_card hY))
  choose φ hφ hφr using hex
  have hkey : ∀ y (hy : y ∈ Y), key y ≤ key (φ y hy) := by
    intro y hy
    by_contra hlt
    push_neg at hlt
    have h1 : topRk X key y < topRk X key (φ y hy) := topRk_lt_of_key_lt (hY hy) hlt
    rw [hφr y hy] at h1
    exact absurd (hrk y hy) (not_le.2 h1)
  have hφinj : ∀ y ∈ Y.attach, ∀ z ∈ Y.attach, φ y.1 y.2 = φ z.1 z.2 → y = z := by
    intro y _ z _ h
    have hr : topRk Y key y.1 = topRk Y key z.1 := by
      rw [← hφr y.1 y.2, ← hφr z.1 z.2, h]
    exact Subtype.ext (topRk_injOn hYinj y.1 y.2 z.1 z.2 hr)
  have hstep : ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ))
      ≤ ∑ x ∈ X, max 0 (f x - c * (topRk X key x : ℤ)) := by
    have himg : ∑ x ∈ Y.attach.image (fun y => φ y.1 y.2),
          max 0 (f x - c * (topRk X key x : ℤ))
        = ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) :=
      Finset.sum_image hφinj
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => le_max_left _ _)
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    exact hφ y.1 y.2
  have hterm : ∀ y ∈ Y.attach, f y.1 - c * (topRk Y key y.1 : ℤ)
      ≤ max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) := by
    intro y _
    refine le_trans ?_ (le_max_right _ _)
    rw [hφr y.1 y.2]
    have := hmono y.1 (hY y.2) (φ y.1 y.2) (hφ y.1 y.2) (hkey y.1 y.2)
    linarith
  have hsum : ∑ y ∈ Y, ((topRk Y key y : ℤ)) = (Y.card.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, sum_topRk Y key hYinj]
  calc (∑ y ∈ Y, f y) - c * (Y.card.choose 2 : ℤ)
      = ∑ y ∈ Y, (f y - c * (topRk Y key y : ℤ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    _ = ∑ y ∈ Y.attach, (f y.1 - c * (topRk Y key y.1 : ℤ)) := (Finset.sum_attach _ _).symm
    _ ≤ ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) :=
        Finset.sum_le_sum hterm
    _ ≤ _ := hstep

lemma Nraw_311 : Nraw 3 1 1 0 0 = 1 := by decide

lemma ijSet_311 : ijSet 3 1 1 = {((0 : ℕ), (0 : ℕ))} := by decide

lemma Erows_311 (K L u v : ℕ) : Erows K L u v 3 1 1 = Hc K u * Hc L v := by
  rw [Erows, ijSet_311, Finset.sum_singleton, Nraw_311]
  simp

lemma Hc_sum_parity (K : ℕ) : Hc K 0 + Hc K 1 = K + 1 := by unfold Hc; omega

theorem exists_row_overflow {K L : ℕ} (C : ℕ → ℕ → ℕ)
    (h : (K + 1) * (L + 1) < C 0 0 + C 0 1 + C 1 0 + C 1 1) :
    ∃ u v, Erows K L u v 3 1 1 < C u v := by
  by_contra hcon
  push_neg at hcon
  have h00 := hcon 0 0
  have h01 := hcon 0 1
  have h10 := hcon 1 0
  have h11 := hcon 1 1
  rw [Erows_311] at h00 h01 h10 h11
  have hb : C 0 0 + C 0 1 + C 1 0 + C 1 1
      ≤ Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h00 h01) h10) h11
  have he : Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1
      = (K + 1) * (L + 1) := by
    rw [show Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1
        = (Hc K 0 + Hc K 1) * (Hc L 0 + Hc L 1) from by ring, Hc_sum_parity, Hc_sum_parity]
  omega

lemma parCount_add (M : ℕ) : parCount M 0 + parCount M 1 = M + 1 := by
  unfold parCount
  split_ifs <;> omega

lemma parCount_pair (M t : ℕ) :
    parCount M ((0 + t) % 2) + parCount M ((1 + t) % 2) = M + 1 := by
  have h : ((0 + t) % 2 = 0 ∧ (1 + t) % 2 = 1) ∨ ((0 + t) % 2 = 1 ∧ (1 + t) % 2 = 0) := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact parCount_add M
  · rw [h1, h2, Nat.add_comm]; exact parCount_add M

def layTot (K L m n w x y v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w,
    if 0 < shTz K L m n w x y v q z then shAmax m (shTz K L m n w x y v q z) + 1 else 0

lemma scount_pair (K L m n w x y v q : ℕ) :
    scount K L m n w x y 0 v q + scount K L m n w x y 1 v q = layTot K L m n w x y v q := by
  rw [scount, scount, layTot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, if_pos h, if_pos h]
    exact parCount_pair _ _
  · simp [h]

theorem exists_row_overflow_of_layTot {K L m n w x y q : ℕ}
    (h : (K + 1) * (L + 1) < layTot K L m n w x y 0 q + layTot K L m n w x y 1 q) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n w x y u v q := by
  refine exists_row_overflow (fun u v => scount K L m n w x y u v q) ?_
  have h0 := scount_pair K L m n w x y 0 q
  have h1 := scount_pair K L m n w x y 1 q
  omega

lemma shAmax_ge {m : ℕ} (hm : 0 < m) {T : ℤ} (hT : 0 < T) :
    T ≤ (m : ℤ) * ((shAmax m T : ℤ) + 1) := by
  have h1 : (0:ℤ) < m := by exact_mod_cast hm
  have h2 : (0:ℤ) ≤ T - 1 := by omega
  have h3 : ((shAmax m T : ℕ) : ℤ) = (T - 1) / m := by
    rw [shAmax]; exact Int.toNat_of_nonneg (Int.ediv_nonneg h2 h1.le)
  rw [h3, mul_add, mul_one]
  have h4 := Int.emod_def (T - 1) (m : ℤ)
  have h5 := Int.emod_lt_of_pos (T - 1) h1
  omega

def layA (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  if 0 < shTz K L m n w x y v q z then (shAmax m (shTz K L m n w x y v q z) : ℤ) + 1 else 0

lemma layTot_cast (K L m n w x y v q : ℕ) :
    ((layTot K L m n w x y v q : ℕ) : ℤ) = ∑ z ∈ shLay L v w, layA K L m n w x y v q z := by
  rw [layTot, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [layA]
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, if_pos h, Nat.cast_add, Nat.cast_one]
  · rw [if_neg h, if_neg h, Nat.cast_zero]

lemma mul_layA_ge {K L m n w x y v q : ℕ} (hm : 0 < m) (z : ℕ × ℕ) :
    max 0 (shTz K L m n w x y v q z) ≤ (m : ℤ) * layA K L m n w x y v q z := by
  rw [layA]
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, max_eq_right h.le]
    exact shAmax_ge hm h
  · rw [if_neg h, mul_zero, max_eq_left (by omega)]

def shFib (L w y q v : ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (shLay L v w).filter fun z' => shBin L w y q z' = c

lemma shIdx_eq_topRk (K L m n w x y v q : ℕ) (z : ℕ × ℕ) :
    shIdx K L m n w x y v q z
      = topRk (shFib L w y q v (shBin L w y q z)) (shW K L m n w x y) z := by
  rw [shIdx, topRk, shFib, Finset.filter_filter]

lemma shV_mono_of_shW_le {K L m n w x y v : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w)
    (h : shW K L m n w x y z ≤ shW K L m n w x y z') :
    shV K L m n w x y z.1 z.2 ≤ shV K L m n w x y z'.1 z'.2 := by
  by_contra hcon
  push_neg at hcon
  simp only [shLay, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz hz'
  simp only [shW] at h
  have hr : (z.1 : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp hz.1.1
  have hb : (z.2 : ℤ) < L := by exact_mod_cast hz.1.2
  have hrnn : (0:ℤ) ≤ (z.1 : ℤ) := Int.natCast_nonneg _
  have hLnn : (0:ℤ) ≤ (L : ℤ) := Int.natCast_nonneg _
  have hS : (0:ℤ) < ((w : ℤ) + 1) * L + 1 := by nlinarith
  have hk : (z.1 : ℤ) * L + z.2 < ((w : ℤ) + 1) * L + 1 := by nlinarith
  have hk' : (0:ℤ) ≤ (z'.1 : ℤ) * L + z'.2 := by positivity
  have hd : (1:ℤ) ≤ shV K L m n w x y z.1 z.2 - shV K L m n w x y z'.1 z'.2 := by omega
  have key : (shV K L m n w x y z.1 z.2 - shV K L m n w x y z'.1 z'.2) * (((w:ℤ) + 1) * L + 1)
      ≤ ((z.1 : ℤ) * L + z.2) - ((z'.1 : ℤ) * L + z'.2) := by
    rw [sub_mul]; linarith
  have hmul := le_mul_of_one_le_left hS.le hd
  linarith

theorem bin_bound {K L m n w x y v q : ℕ} {c : ℤ} {Y : Finset (ℕ × ℕ)}
    (hY : Y ⊆ shFib L w y q v c) :
    (∑ z ∈ Y, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * (Y.card.choose 2 : ℤ)
      ≤ ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z) := by
  have hsub : shFib L w y q v c ⊆ shLay L v w := Finset.filter_subset _ _
  have hinj : ∀ z ∈ shFib L w y q v c, ∀ z' ∈ shFib L w y q v c,
      shW K L m n w x y z = shW K L m n w x y z' → z = z' :=
    fun z hz z' hz' h => shW_inj (hsub hz) (hsub hz') h
  have hmono : ∀ z ∈ shFib L w y q v c, ∀ z' ∈ shFib L w y q v c,
      shW K L m n w x y z ≤ shW K L m n w x y z' →
      shV K L m n w x y z.1 z.2 ≤ shV K L m n w x y z'.1 z'.2 :=
    fun z hz z' hz' h => shV_mono_of_shW_le (hsub hz) (hsub hz') h
  have hstep := sum_topRk_ge (X := shFib L w y q v c) (Y := Y) (shW K L m n w x y)
    (fun z => shV K L m n w x y z.1 z.2) ((shC w x y : ℤ) * m) hinj hmono hY
  refine hstep.trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_))
  have hc : shBin L w y q z = c := (Finset.mem_filter.1 hz).2
  rw [shTz, shIdx_eq_topRk, hc]
  ring_nf

theorem layTot_ge {K L m n w x y v q : ℕ} (hm : 0 < m) {Bins : Finset ℤ}
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) (Y : ℤ → Finset (ℕ × ℕ))
    (hY : ∀ c ∈ Bins, Y c ⊆ shFib L w y q v c) :
    (∑ c ∈ Bins, ((∑ z ∈ Y c, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * ((Y c).card.choose 2 : ℤ)))
      ≤ (m : ℤ) * (layTot K L m n w x y v q : ℕ) := by
  have h1 : (∑ c ∈ Bins, ((∑ z ∈ Y c, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * ((Y c).card.choose 2 : ℤ)))
      ≤ ∑ c ∈ Bins, ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z) :=
    Finset.sum_le_sum fun c hc => bin_bound (hY c hc)
  have h2 : ∑ c ∈ Bins, ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z)
      = ∑ z ∈ shLay L v w, max 0 (shTz K L m n w x y v q z) :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have h3 : ∑ z ∈ shLay L v w, max 0 (shTz K L m n w x y v q z)
      ≤ ∑ z ∈ shLay L v w, (m : ℤ) * layA K L m n w x y v q z :=
    Finset.sum_le_sum fun z _ => mul_layA_ge hm z
  have h4 : ∑ z ∈ shLay L v w, (m : ℤ) * layA K L m n w x y v q z
      = (m : ℤ) * (layTot K L m n w x y v q : ℕ) := by
    rw [← Finset.mul_sum, layTot_cast]
  omega

lemma two_mul_sum_range_cast (M : ℕ) :
    2 * (∑ b ∈ range M, (b : ℤ)) = (M : ℤ) * ((M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    push_cast
    push_cast at ih
    linarith

lemma sum_row_rect (K L m n M r : ℕ) :
    (∑ b ∈ range M, shV K L m n 3 1 1 r b)
      = (M : ℤ) * ((m : ℤ) * (((r : ℤ) - 1) * (K : ℤ) - 1)
          + (n : ℤ) * ((2 - (r : ℤ)) * (L : ℤ) - 1))
        - (n : ℤ) * (∑ b ∈ range M, (b : ℤ)) := by
  have hterm : ∀ b ∈ range M, shV K L m n 3 1 1 r b
      = ((m : ℤ) * (((r : ℤ) - 1) * (K : ℤ) - 1)
          + (n : ℤ) * ((2 - (r : ℤ)) * (L : ℤ) - 1)) - (n : ℤ) * (b : ℤ) := by
    intro b _
    simp only [shV, shJ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

theorem sum_rect (K L m n M : ℕ) :
    (∑ r ∈ range 4, ∑ b ∈ range M, shV K L m n 3 1 1 r b)
      = 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ))) := by
  have hb := two_mul_sum_range_cast M
  simp only [sum_row_rect]
  rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_range_succ,
    show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
    show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  linear_combination (-2 * (n : ℤ)) * hb

def rectY (L w y q v M : ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (shFib L w y q v c).filter fun z => z.2 < M

lemma rectY_subset (L w y q v M : ℕ) (c : ℤ) : rectY L w y q v M c ⊆ shFib L w y q v c :=
  Finset.filter_subset _ _

lemma sum_fiber_rect {L w y q v M : ℕ} {Bins : Finset ℤ} (f : ℕ × ℕ → ℤ)
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) :
    ∑ c ∈ Bins, ∑ z ∈ rectY L w y q v M c, f z
      = ∑ z ∈ (shLay L v w).filter (fun z => z.2 < M), f z := by
  have e : ∀ c : ℤ, rectY L w y q v M c
      = ((shLay L v w).filter (fun z => z.2 < M)).filter
          (fun z => shBin L w y q z = c) := by
    intro c
    ext z
    simp only [rectY, shFib, Finset.mem_filter]
    tauto
  simp only [e]
  exact Finset.sum_fiberwise_of_maps_to (fun z hz => hmaps z (Finset.mem_of_mem_filter z hz)) f

lemma shLay_filter_pair {β : Type*} [AddCommMonoid β] (f : ℕ × ℕ → β) (L w : ℕ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (∑ z ∈ (shLay L 0 w).filter P, f z) + (∑ z ∈ (shLay L 1 w).filter P, f z)
      = ∑ z ∈ ((range (w + 1)) ×ˢ range L).filter P, f z := by
  have e0 : (shLay L 0 w).filter P
      = (((range (w + 1)) ×ˢ range L).filter P).filter
          (fun z => (z.2 + L * (w - z.1)) % 2 = 0 % 2) := by
    ext z
    simp only [shLay, Finset.mem_filter]
    tauto
  have e1 : (shLay L 1 w).filter P
      = (((range (w + 1)) ×ˢ range L).filter P).filter
          (fun z => ¬ ((z.2 + L * (w - z.1)) % 2 = 0 % 2)) := by
    ext z
    simp only [shLay, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [e0, e1, Finset.sum_filter_add_sum_filter_not]

lemma filter_snd_lt {L w M : ℕ} (hM : M ≤ L) :
    ((range (w + 1)) ×ˢ range L).filter (fun z => z.2 < M) = (range (w + 1)) ×ˢ range M := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem rect_weight (K L m n M : ℕ) (hM : M ≤ L) :
    (∑ z ∈ (shLay L 0 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
      + (∑ z ∈ (shLay L 1 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
      = 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ))) := by
  rw [shLay_filter_pair, filter_snd_lt hM, Finset.sum_product]
  exact sum_rect K L m n M

lemma mem_rectY {L w y q v M : ℕ} {c : ℤ} {z : ℕ × ℕ} :
    z ∈ rectY L w y q v M c ↔ z ∈ shLay L v w ∧ shBin L w y q z = c ∧ z.2 < M := by
  simp only [rectY, shFib, Finset.mem_filter]
  tauto

lemma mem_shLay' {L v w : ℕ} {z : ℕ × ℕ} :
    z ∈ shLay L v w ↔ (z.1 < w + 1 ∧ z.2 < L) ∧ (z.2 + L * (w - z.1)) % 2 = v % 2 := by
  simp only [shLay, Finset.mem_filter, Finset.mem_product, Finset.mem_range]

lemma rectY_eq_filter (L w y q v M : ℕ) (c : ℤ) :
    rectY L w y q v M c
      = ((shLay L v w).filter (fun z => z.2 < M)).filter (fun z => shBin L w y q z = c) := by
  ext z
  simp only [rectY, shFib, Finset.mem_filter]
  tauto

lemma shBin_eq_dvd {L w y q r b b' : ℕ}
    (h : shBin L w y q (r, b) = shBin L w y q (r, b')) :
    ((2 * q : ℕ) : ℤ) ∣ ((b : ℤ) - (b' : ℤ)) := by
  have h' : Int.ModEq ((shMod q : ℕ) : ℤ) (shJ L w y r b) (shJ L w y r b') := h
  have hd := h'.dvd
  have e : shJ L w y r b' - shJ L w y r b = (b : ℤ) - (b' : ℤ) := by
    simp only [shJ]; ring
  rw [e] at hd
  simpa [shMod] using hd

theorem rectY_card_le {L q v M t : ℕ} (hq : 10 ≤ q) (hM : M ≤ 20 * t) (c : ℤ) :
    (rectY L 3 1 q v M c).card ≤ 4 * t := by
  have h2q : 0 < 2 * q := by omega
  have hmaps : ∀ z ∈ rectY L 3 1 q v M c, (z.1, z.2 / (2 * q)) ∈ (range 4) ×ˢ (range t) := by
    intro z hz
    rw [mem_rectY, mem_shLay'] at hz
    obtain ⟨⟨⟨hr4, _⟩, _⟩, _, hbM⟩ := hz
    have h20 : t * 20 ≤ t * (2 * q) := Nat.mul_le_mul_left t (by omega)
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.div_lt_iff_lt_mul h2q]
    omega
  have hinj : Set.InjOn (fun z : ℕ × ℕ => (z.1, z.2 / (2 * q)))
      (rectY L 3 1 q v M c : Set (ℕ × ℕ)) := by
    intro z hz z' hz' he
    rw [Finset.mem_coe, mem_rectY] at hz hz'
    obtain ⟨_, hc1, _⟩ := hz
    obtain ⟨_, hc2, _⟩ := hz'
    simp only [Prod.mk.injEq] at he
    obtain ⟨hr, hdiv⟩ := he
    have hbin : shBin L 3 1 q (z.1, z.2) = shBin L 3 1 q (z.1, z'.2) := by
      rw [show (z.1, z.2) = z from rfl, hc1, hr, show (z'.1, z'.2) = z' from rfl, hc2]
    have hdvd := shBin_eq_dvd hbin
    have hmod : (z.2 : ℤ) % ((2 * q : ℕ) : ℤ) = (z'.2 : ℤ) % ((2 * q : ℕ) : ℤ) :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    have hmodn : z.2 % (2 * q) = z'.2 % (2 * q) := by
      have h1 : ((z.2 % (2 * q) : ℕ) : ℤ) = ((z'.2 % (2 * q) : ℕ) : ℤ) := by
        push_cast
        push_cast at hmod
        exact hmod
      exact_mod_cast h1
    have hsnd : z.2 = z'.2 := by
      calc z.2 = 2 * q * (z.2 / (2 * q)) + z.2 % (2 * q) := (Nat.div_add_mod _ _).symm
      _ = 2 * q * (z'.2 / (2 * q)) + z'.2 % (2 * q) := by rw [hdiv, hmodn]
      _ = z'.2 := Nat.div_add_mod _ _
    exact Prod.ext hr hsnd
  calc (rectY L 3 1 q v M c).card
      ≤ ((range 4) ×ˢ (range t)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 4 * t := by simp

lemma sum_rectY_card {L w y q v M : ℕ} {Bins : Finset ℤ}
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) :
    ∑ c ∈ Bins, (rectY L w y q v M c).card
      = ((shLay L v w).filter (fun z => z.2 < M)).card := by
  simp only [rectY_eq_filter]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun z hz => hmaps z (Finset.mem_of_mem_filter z hz))).symm

lemma shLay_filter_card_pair (L w : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((shLay L 0 w).filter P).card + ((shLay L 1 w).filter P).card
      = (((range (w + 1)) ×ˢ range L).filter P).card := by
  simpa only [Finset.card_eq_sum_ones] using shLay_filter_pair (fun _ => (1 : ℕ)) L w P

lemma rect_card (L w M : ℕ) (hM : M ≤ L) :
    ((shLay L 0 w).filter (fun z => z.2 < M)).card
      + ((shLay L 1 w).filter (fun z => z.2 < M)).card = (w + 1) * M := by
  rw [shLay_filter_card_pair, filter_snd_lt hM]
  simp

lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    rw [Nat.add_sub_cancel, mul_comm]
    exact (Nat.even_mul_succ_self k).two_dvd

lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.div_mul_cancel (two_dvd_mul_pred n)]

lemma sum_choose_two_le {ι : Type*} {Bins : Finset ι} (N : ι → ℕ) (B : ℕ)
    (hB : ∀ c ∈ Bins, N c ≤ B) :
    (∑ c ∈ Bins, (N c).choose 2) * 2 ≤ (B - 1) * (∑ c ∈ Bins, N c) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [choose_two_mul_two]
  calc N c * (N c - 1) = (N c - 1) * N c := by ring
  _ ≤ (B - 1) * N c := Nat.mul_le_mul_right _ (by have := hB c hc; omega)

theorem layTot_rect_bound {K L m n q M t v : ℕ} (hm : 0 < m) (hq : 10 ≤ q) (hM : M ≤ 20 * t) :
    2 * (∑ z ∈ (shLay L v 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
        - 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
            * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      ≤ 2 * (m : ℤ) * ((layTot K L m n 3 1 1 v q : ℕ) : ℤ) := by
  have hmaps : ∀ z ∈ shLay L v 3, shBin L 3 1 q z ∈ (shLay L v 3).image (shBin L 3 1 q) :=
    fun z hz => Finset.mem_image_of_mem _ hz
  have h1 := layTot_ge (K := K) (L := L) (m := m) (n := n) (w := 3) (x := 1) (y := 1)
    (v := v) (q := q) hm hmaps (rectY L 3 1 q v M) (fun c _ => rectY_subset L 3 1 q v M c)
  rw [Finset.sum_sub_distrib, sum_fiber_rect _ hmaps, ← Finset.mul_sum] at h1
  have hP : (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
      (rectY L 3 1 q v M c).card.choose 2) * 2
      ≤ (4 * t - 1) * (((shLay L v 3).filter (fun z => z.2 < M)).card) := by
    have h := sum_choose_two_le (Bins := (shLay L v 3).image (shBin L 3 1 q))
      (fun c => (rectY L 3 1 q v M c).card) (4 * t) (fun c _ => rectY_card_le hq hM c)
    rwa [sum_rectY_card hmaps] at h
  have hPz : 2 * (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
      ((rectY L 3 1 q v M c).card.choose 2 : ℤ))
      ≤ ((4 * t - 1 : ℕ) : ℤ) * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) := by
    calc 2 * (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
            ((rectY L 3 1 q v M c).card.choose 2 : ℤ))
        = (((∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
            (rectY L 3 1 q v M c).card.choose 2) * 2 : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((4 * t - 1) * (((shLay L v 3).filter (fun z => z.2 < M)).card) : ℕ) : ℤ) := by
          exact_mod_cast hP
      _ = ((4 * t - 1 : ℕ) : ℤ)
            * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) := Nat.cast_mul _ _
  have hc3 : (shC 3 1 1 : ℤ) = 3 := by norm_num [shC]
  rw [hc3] at h1
  have hm0 : (0 : ℤ) ≤ 3 * (m : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hPz hm0
  linarith

theorem rect_layTot_bound {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q) (hM : M ≤ 20 * t)
    (hML : M ≤ L) :
    4 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
        - 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ)
      ≤ 2 * (m : ℤ) * (((layTot K L m n 3 1 1 0 q : ℕ) : ℤ)
          + ((layTot K L m n 3 1 1 1 q : ℕ) : ℤ)) := by
  have h0 := layTot_rect_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) (v := 0) hm hq hM
  have h1 := layTot_rect_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) (v := 1) hm hq hM
  have hw := rect_weight K L m n M hML
  have hcard : ((((shLay L 0 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      + ((((shLay L 1 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) = 4 * (M : ℤ) := by
    have h : (((shLay L 0 3).filter (fun z => z.2 < M)).card)
        + (((shLay L 1 3).filter (fun z => z.2 < M)).card) = 4 * M := by
      simpa using rect_card L 3 M hML
    exact_mod_cast h
  have hA : 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
        * ((((shLay L 0 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      + 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
        * ((((shLay L 1 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      = 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ) := by
    linear_combination (3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)) * hcard
  linarith

theorem exists_row_overflow_uniform {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (hM : M ≤ 20 * t) (hML : M ≤ L)
    (hkey : 2 * (m : ℤ) * (((K + 1) * (L + 1) : ℕ) : ℤ)
      < 4 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
          - 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ)) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  refine exists_row_overflow_of_layTot ?_
  have hb := rect_layTot_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) hm hq hM hML
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h2m : (0 : ℤ) < 2 * (m : ℤ) := by linarith
  have hlt : 2 * (m : ℤ) * (((K + 1) * (L + 1) : ℕ) : ℤ)
      < 2 * (m : ℤ) * (((layTot K L m n 3 1 1 0 q : ℕ) : ℤ)
          + ((layTot K L m n 3 1 1 1 q : ℕ) : ℤ)) := by linarith
  have hfin := lt_of_mul_lt_mul_left hlt (le_of_lt h2m)
  exact_mod_cast hfin

def Dstar (L M : ℕ) : ℤ := 2 * (M : ℤ) * (2 * (L : ℤ) - (M : ℤ)) - ((L : ℤ) + 1) * ((L : ℤ) + 2)

def Fstar (L M t : ℕ) : ℤ :=
  2 * (M : ℤ) * (2 * (L : ℤ) - 2 - (M : ℤ)) - 6 * (M : ℤ) * (4 * (t : ℤ) - 1)
    - ((L : ℤ) + 3) * ((L : ℤ) + 2)

theorem exists_row_overflow_window {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (ht : 1 ≤ t) (hM : M ≤ 20 * t) (hML : M ≤ L) (hMl : (M : ℤ) ≤ (L : ℤ) - 1)
    (hpq : (K : ℤ) * (m : ℤ) ≤ ((L : ℤ) + 1) * (n : ℤ))
    (hDF : 0 < ((L : ℤ) + 1) * Fstar L M t + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  refine exists_row_overflow_uniform hm hq hM hML ?_
  have hc : ((4 * t - 1 : ℕ) : ℤ) = 4 * (t : ℤ) - 1 := by omega
  have hcast : (((K + 1) * (L + 1) : ℕ) : ℤ) = ((K : ℤ) + 1) * ((L : ℤ) + 1) := by
    push_cast; ring
  rw [hc, hcast]
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hEpos : (0 : ℤ)
      < 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
        - 6 * (m : ℤ) * (4 * (t : ℤ) - 1) * (M : ℤ)
        - (m : ℤ) * (((K : ℤ) + 1) * ((L : ℤ) + 1)) := by
    have hdiff : ((L : ℤ) + 1)
        * (2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
            - 6 * (m : ℤ) * (4 * (t : ℤ) - 1) * (M : ℤ)
            - (m : ℤ) * (((K : ℤ) + 1) * ((L : ℤ) + 1)))
        - (m : ℤ) * (((L : ℤ) + 1) * Fstar L M t + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M)
        = 2 * (M : ℤ) * ((L : ℤ) - 1 - (M : ℤ)) * (((L : ℤ) + 1) * (n : ℤ) - (K : ℤ) * (m : ℤ))
          + (m : ℤ) * ((L : ℤ) + 1) * ((K : ℤ) + (L : ℤ) + 3) := by
      simp only [Dstar, Fstar]; ring
    have h1 : (0 : ℤ)
        ≤ 2 * (M : ℤ) * ((L : ℤ) - 1 - (M : ℤ))
            * (((L : ℤ) + 1) * (n : ℤ) - (K : ℤ) * (m : ℤ)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have h2 : (0 : ℤ) ≤ (m : ℤ) * ((L : ℤ) + 1) * ((K : ℤ) + (L : ℤ) + 3) := by positivity
    have h3 : (0 : ℤ) < (m : ℤ) * (((L : ℤ) + 1) * Fstar L M t
        + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M) := mul_pos hmz hDF
    by_contra hcon
    push_neg at hcon
    nlinarith [hdiff, h1, h2, h3, hcon, (by positivity : (0 : ℤ) ≤ (L : ℤ) + 1)]
  linarith

lemma concave_interp (a b Lx α β : ℤ) :
    (b - a) * (-(Lx ^ 2) + α * Lx + β)
      = (b - Lx) * (-(a ^ 2) + α * a + β) + (Lx - a) * (-(b ^ 2) + α * b + β)
        + (b - a) * (Lx - a) * (b - Lx) := by
  ring

lemma pos_of_endpoints {a b Lx α β : ℤ} (hab : a < b) (ha : a ≤ Lx) (hb : Lx ≤ b)
    (hGa : 0 < -(a ^ 2) + α * a + β) (hGb : 0 < -(b ^ 2) + α * b + β) :
    0 < -(Lx ^ 2) + α * Lx + β := by
  have h := concave_interp a b Lx α β
  have h1 : (0 : ℤ) ≤ (b - Lx) * (-(a ^ 2) + α * a + β) :=
    mul_nonneg (by linarith) (le_of_lt hGa)
  have h2 : (0 : ℤ) ≤ (Lx - a) * (-(b ^ 2) + α * b + β) :=
    mul_nonneg (by linarith) (le_of_lt hGb)
  have h3 : (0 : ℤ) ≤ (b - a) * (Lx - a) * (b - Lx) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rcases eq_or_lt_of_le ha with he | hlt
  · rw [← he]; exact hGa
  · have h4 : (0 : ℤ) < (b - Lx) * (-(a ^ 2) + α * a + β)
        + (Lx - a) * (-(b ^ 2) + α * b + β) := by
      have : (0 : ℤ) < (Lx - a) * (-(b ^ 2) + α * b + β) :=
        mul_pos (by linarith) hGb
      linarith
    nlinarith [h, h4, h3, hab]

lemma dstar_eq (L M : ℕ) :
    Dstar L M = -((L : ℤ) ^ 2) + (4 * (M : ℤ) - 3) * (L : ℤ) + (-(2 * (M : ℤ) ^ 2) - 2) := by
  simp only [Dstar]; ring

lemma fstar_eq (L M t : ℕ) :
    Fstar L M t = -((L : ℤ) ^ 2) + (4 * (M : ℤ) - 5) * (L : ℤ)
      + (2 * (M : ℤ) - 2 * (M : ℤ) ^ 2 - 24 * (M : ℤ) * (t : ℤ) - 6) := by
  simp only [Fstar]; ring

lemma dstar_pos_of_endpoints {L M a b : ℕ} (hab : a < b) (ha : a ≤ L) (hb : L ≤ b)
    (hGa : 0 < Dstar a M) (hGb : 0 < Dstar b M) : 0 < Dstar L M := by
  rw [dstar_eq L M]
  rw [dstar_eq a M] at hGa
  rw [dstar_eq b M] at hGb
  exact pos_of_endpoints (by exact_mod_cast hab) (by exact_mod_cast ha)
    (by exact_mod_cast hb) hGa hGb

lemma fstar_pos_of_endpoints {L M t a b : ℕ} (hab : a < b) (ha : a ≤ L) (hb : L ≤ b)
    (hGa : 0 < Fstar a M t) (hGb : 0 < Fstar b M t) : 0 < Fstar L M t := by
  rw [fstar_eq L M t]
  rw [fstar_eq a M t] at hGa
  rw [fstar_eq b M t] at hGb
  exact pos_of_endpoints (by exact_mod_cast hab) (by exact_mod_cast ha)
    (by exact_mod_cast hb) hGa hGb

theorem exists_row_overflow_large {K L m n q : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (hL : 25 ≤ L) (hL' : L ≤ 231) (hK : L < K)
    (hpq : (K : ℤ) * (m : ℤ) ≤ ((L : ℤ) + 1) * (n : ℤ)) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  have hKL : (0 : ℤ) ≤ (K : ℤ) - (L : ℤ) - 1 := by
    have : (L : ℤ) < (K : ℤ) := by exact_mod_cast hK
    linarith
  have hL1 : (0 : ℤ) < (L : ℤ) + 1 := by positivity
  have main : ∀ M t a b : ℕ, 1 ≤ t → M ≤ 20 * t → a < b → a ≤ L → L ≤ b →
      (M : ℤ) ≤ (a : ℤ) - 1 → 0 < Dstar a M → 0 < Dstar b M → 0 < Fstar a M t →
      0 < Fstar b M t → ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
    intro M t a b ht hM hab ha hb hMa hDa hDb hFa hFb
    have hD : 0 < Dstar L M := dstar_pos_of_endpoints hab ha hb hDa hDb
    have hF : 0 < Fstar L M t := fstar_pos_of_endpoints hab ha hb hFa hFb
    have haL : (a : ℤ) ≤ (L : ℤ) := by exact_mod_cast ha
    have hMl : (M : ℤ) ≤ (L : ℤ) - 1 := by linarith
    have hML : M ≤ L := by
      have : (M : ℤ) ≤ (L : ℤ) := by linarith
      exact_mod_cast this
    refine exists_row_overflow_window hm hq ht hM hML hMl hpq ?_
    have h1 : 0 < ((L : ℤ) + 1) * Fstar L M t := mul_pos hL1 hF
    have h2 : (0 : ℤ) ≤ ((K : ℤ) - (L : ℤ) - 1) * Dstar L M := mul_nonneg hKL (le_of_lt hD)
    linarith
  rcases Nat.lt_or_ge L 49 with h1 | h1
  · exact main 20 1 25 48 (by norm_num) (by norm_num) (by norm_num) hL (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  rcases Nat.lt_or_ge L 100 with h2 | h2
  · exact main 40 2 49 99 (by norm_num) (by norm_num) (by norm_num) h1 (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  rcases Nat.lt_or_ge L 150 with h3 | h3
  · exact main 60 3 100 149 (by norm_num) (by norm_num) (by norm_num) h2 (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  · exact main 100 5 150 231 (by norm_num) (by norm_num) (by norm_num) h3 hL'
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])

end JSP773.DSec1
end
end

/- SymCount -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable {T : Setting} {S : Finset Col} {w : Weight 𝕜} {u v : ℕ}

structure Window (T : Setting) : Prop where
  hm : 0<T.m
  hmn : T.m<T.n
  lo : T.K*T.m ≤ (T.L+1)*T.n
  hi : T.L*T.n < (T.K+1)*T.m

lemma Window.hn (h : Window T) : 0<T.n := h.hm.trans h.hmn

lemma Window.short (h : Window T) {p : Col} (hr : p.1 ≤ 3) (hp : 0 < cost T p) : p.2.1 ≤ T.K := by
  have hl : (T.K:ℤ)*T.m ≤ (T.L+1:ℤ)*T.n := by exact_mod_cast h.lo
  have hu : (T.L:ℤ)*T.n < (T.K+1:ℤ)*T.m := by exact_mod_cast h.hi
  have hm : (0:ℤ) < T.m := by exact_mod_cast h.hm
  have hn : (0:ℤ) < T.n := by exact_mod_cast h.hn
  by_contra! ha
  have h1 : (T.K+1:ℤ)*T.m ≤ (p.2.1:ℤ)*T.m := by exact_mod_cast Nat.mul_le_mul_right T.m ha
  have h2 : (0:ℤ) ≤ (p.2.2:ℤ)*T.n := by positivity
  unfold cost slackT at hp
  generalize p.1 = r at hr hp
  interval_cases r <;> push_cast at hp <;> linarith

structure Sample (T : Setting) (S : Finset Col) (u v : ℕ) : Prop where
  hr : ∀ p∈S, p.1 ≤ 3
  hx : ∀ p∈S, (p.2.1+T.K*p.1) % 2=u % 2
  hy : ∀ p∈S, (p.2.2+T.L*(3-p.1)) % 2=v % 2
  pos : ∀ p∈S, 0 < cost T p
  card : Hc T.K u * Hc T.L v < S.card

lemma rowzero {c : Col → 𝕜} (hr : ∀ p∈S, p.1 ≤ 3) {i : Fin (T.K+1)} {j : Fin (T.L+1)}
    (he : rowsOK S c 3 1 1 (Wg T.K i) (pg T.K i) (Wg T.L j) (pg T.L j) 0 0) :
    ∑ p ∈ S, c p * basis T p i j = 0 := by
  rcases he with he | he
  · specialize he 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) 0 (by decide)
    simpa only [entryG,consK,Nat.cast_one,Nat.sub_zero,Nat.choose_zero_right,one_pow,
      mul_one,basis,side] using he
  · have hz : ∑ r ∈ range 4, ∑ p ∈ S, c p *
        entryG (Wg T.K i) (pg T.K i) (Wg T.L j) (pg T.L j) 3 0 0 (capK r) p = 0 :=
      sum_eq_zero fun r hr => he r (mem_range.mp hr)
    rw [sum_comm] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro p hp
    have hh := hr p hp
    rw [sum_eq_single p.1]
    · simp [entryG,basis,side,capK]
    · intro r _ hn; simp [entryG,capK,Ne.symm hn]
    · intro h; exact False.elim (h (mem_range.mpr (by omega)))

lemma relation (hs : Sample T S u v) :
    ∃ c : Col → 𝕜, (∃ p∈S, c p≠0) ∧ ∑ p∈S, c p • basis T p = (0 : Box 𝕜 T) := by
  have hh := card_rowSet_le T.K T.L u v 3 1 1
  rw [Erows_311] at hh
  obtain ⟨c,hc,_,he⟩ := exists_relation (𝕜:=𝕜) (hh.trans_lt hs.card)
  refine ⟨c,hc,?_⟩
  funext i j
  simp only [Box,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  exact rowzero (i:=i) (j:=j) hs.hr (rowsOK_all (x:=1) (y:=1) hs.hx hs.hy (he 0 0 (by decide)) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

structure Tie (T : Setting) (w : Weight 𝕜) (S G : Finset Col) (δ : ℤ) (d : Col → 𝕜) : Prop where
  sub : G ⊆ S
  ne : G.Nonempty
  cost_eq : ∀ p∈G, cost T p = δ
  nonzero : ∀ p∈G, d p ≠ 0
  sum : ∀ f, Detect T w δ f → ∑ p ∈ G, d p * f p = 0

lemma tie_exists (w : Weight 𝕜) (hs : Sample T S u v) :
    ∃ (G : Finset Col) (δ : ℤ) (d : Col → 𝕜), Tie T w S G δ d := by
  classical
  obtain ⟨c,⟨p,hp,hc⟩,he⟩ := relation (𝕜:=𝕜) hs
  let U := S.filter fun p => c p ≠ 0
  have hu : U.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hc⟩⟩
  obtain ⟨p₀,h₀,hle⟩ := exists_min_image U (cost T) hu
  let G := U.filter fun p => cost T p = cost T p₀
  have hz : ∑ p∈U, c p • basis T p = (0 : Box 𝕜 T) := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) he
    intro q hq hq'
    have : c q = 0 := Classical.byContradiction fun h => hq' (mem_filter.mpr ⟨hq,h⟩)
    rw [this,zero_smul]
  refine ⟨G,cost T p₀,fun p => c p*lc w p,⟨?_,⟨p₀,mem_filter.mpr ⟨h₀,rfl⟩⟩,?_,?_,?_⟩⟩
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun p h => mul_ne_zero (mem_filter.mp (mem_filter.mp h).1).2 (lc_ne _ _)
  · exact fun _ hd => detect_rel hd (fun p h => ⟨hs.hr _ (mem_filter.mp h).1,hle p h⟩) hz

end JSP773.Sym
end
end

/- SymTie -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable {T : Setting} {S G : Finset Col} {w : Weight 𝕜} {u v : ℕ} {δ : ℤ}
variable {p q : Col} {d : Col → 𝕜}

lemma fixed_ra (T : Setting) (r a : ℕ) (hn : 0<T.n) {b b' : ℕ}
    (he : cost T (r,a,b) = cost T (r,a,b')) : b = b' := by
  simp only [cost,slackT] at he
  have hn' : (T.n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have := mul_left_cancel₀ hn' (add_left_cancel he)
  omega

lemma fixed_rb (T : Setting) (r b : ℕ) (hm : 0<T.m) {a a' : ℕ}
    (he : cost T (r,a,b) = cost T (r,a',b)) : a = a' := by
  simp only [cost,slackT] at he
  have hm' : (T.m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have := mul_left_cancel₀ hm' (add_right_cancel he)
  omega

lemma alpha_inj (hw : Window T) (hs : Sample T S u v)
    (hp : p∈S) (hq : q∈S) (he : cost T p = cost T q)
    (ha : alpha (𝕜:=𝕜) T p = alpha T q) : p=q := by
  have heq : (p.2.1:ℤ)-((T.K:ℤ)+1)*p.1 = (q.2.1:ℤ)-((T.K:ℤ)+1)*q.1 := by
    apply Int.cast_injective (α:=𝕜)
    push_cast;exact ha
  have h1 := hw.short (hs.hr _ hp) (hs.pos _ hp)
  have h2 := hw.short (hs.hr _ hq) (hs.pos _ hq)
  have h3 : p.1=q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · have := Nat.mul_le_mul_left (T.K+1) (show p.1+1 ≤ q.1 from h)
      rw [Nat.mul_add,Nat.mul_one] at this
      have h' : ((T.K:ℤ)+1)*p.1 + ((T.K:ℤ)+1) ≤ ((T.K:ℤ)+1)*q.1 := by exact_mod_cast this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (T.K+1) (show q.1+1 ≤ p.1 from h)
      rw [Nat.mul_add,Nat.mul_one] at this
      have h' : ((T.K:ℤ)+1)*q.1 + ((T.K:ℤ)+1) ≤ ((T.K:ℤ)+1)*p.1 := by exact_mod_cast this
      omega
  rw [h3] at heq
  have h4 : p.2.1=q.2.1 := by omega
  obtain ⟨r,a,b⟩ := p
  obtain ⟨r',a',b'⟩ := q
  dsimp only at h3 h4
  subst r' a'
  rw [fixed_ra T r a hw.hn he]

def Spread (T : Setting) (S : Finset Col) : Prop :=
  ∃ f : Col → ℕ, (∀ p∈S, (price (f p):ℤ)*T.m < cost T p) ∧
    ∀ p∈S, ∀ q∈S, cost T p = cost T q → f p = f q → p=q

lemma bound_card {S : Finset Col} (hs : S.Nonempty) (f : Col → ℕ)
    (hinj : ∀ p∈S, ∀ q∈S, f p = f q → p=q) :
    ∃ p∈S, S.card ≤ f p+1 := by
  obtain ⟨p,hp,hh⟩ := exists_max_image S f hs
  refine ⟨p,hp,card_le_card_of_injOn f ?_ ?_ |>.trans (card_range (f p+1)).le⟩
  · exact fun q hq => mem_range.mpr (Nat.lt_succ_of_le (hh q hq))
  · exact fun p hp q hq => hinj p hp q hq

theorem exclude_x (hw : Window T) (h : Works T w) (hs : Sample T S u v)
    (hc : Spread T S) : False := by
  obtain ⟨G,δ,d,hg⟩ := tie_exists w hs
  obtain ⟨f,hf,hfi⟩ := hc
  obtain ⟨p,hp,hp'⟩ := bound_card hg.ne f (fun p hp q hq =>
    hfi p (hg.sub hp) q (hg.sub hq) ((hg.cost_eq p hp).trans (hg.cost_eq q hq).symm))
  have hi : ∀ p∈G, ∀ q∈G, alpha (𝕜:=𝕜) T p = alpha T q → p=q :=
    fun p hp q hq => alpha_inj hw hs (hg.sub hp) (hg.sub hq)
      ((hg.cost_eq p hp).trans (hg.cost_eq q hq).symm)
  have hle : ∀ i < f p+1, ∑ q∈G, d q * (alpha T q)^i = 0 := by
    intro i hi
    apply hg.sum _ (detect_x hw.hm h i ?_)
    rw [←hg.cost_eq p hp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast price_mono (Nat.le_of_lt_succ hi)) (by positivity)) (hf p (hg.sub hp))
  exact hg.nonzero p hp (eq_zero_of_moments hp' hi hle p hp)

end JSP773.Sym
end
end

/- SymBin -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma lay_parY_int {L w v : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : (c.1, c.2.2) ∈ shLay L v w) :
    ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L)) % 2 = (v : ℤ) % 2 := by
  rw [shLay,mem_filter,mem_product,mem_range] at hc
  have h0 : (c.2.2 + L * (w - c.1)) % 2 = v % 2 := hc.2
  have hr : c.1 ≤ w := Nat.lt_succ_iff.mp hc.1.1
  have h : (((c.2.2 + L * (w - c.1) : ℕ)) : ℤ) % 2 = ((v : ℕ) : ℤ) % 2 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h0
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr] at h
  have he : ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L))
      = ((c.2.2 : ℤ) + (L : ℤ) * ((w : ℤ) - c.1)) := by ring
  rw [he]; exact h

theorem bin_eq {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {c c' : ℕ × ℕ × ℕ}
    (hc : (c.1, c.2.2) ∈ shLay L v w) (hc' : (c'.1, c'.2.2) ∈ shLay L v w)
    (hx : (c.2.1 + K * c.1) % 2 = u % 2) (hx' : (c'.2.1 + K * c'.1) % 2 = u % 2)
    (h : slackT K L m n w x y c = slackT K L m n w x y c') :
    shBin L w y q (c.1, c.2.2) = shBin L w y q (c'.1, c'.2.2) := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  set d : ℤ := shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2 with hd
  set e : ℤ := ((c'.1 : ℤ) - c.1) * K + c.2.1 - c'.2.1 with he
  have key : (n : ℤ) * d = (m : ℤ) * e := by
    rw [slackT_eq_shV, slackT_eq_shV] at h
    simp only [shV] at h
    rw [hd, he]
    linear_combination h
  have hmnZ : (n : ℤ) * q = (m : ℤ) * p := by exact_mod_cast hmn
  have h2 : (m : ℤ) * ((p : ℤ) * d) = (m : ℤ) * (e * q) := by
    calc (m : ℤ) * ((p : ℤ) * d) = ((m : ℤ) * p) * d := by ring
      _ = ((n : ℤ) * q) * d := by rw [hmnZ]
      _ = ((n : ℤ) * d) * q := by ring
      _ = ((m : ℤ) * e) * q := by rw [key]
      _ = (m : ℤ) * (e * q) := by ring
  have h3 : (p : ℤ) * d = e * q := mul_left_cancel₀ (ne_of_gt hm') h2
  have hcop : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq.symm
  have h4 : (q : ℤ) ∣ d := hcop.dvd_of_dvd_mul_right ⟨e, by linear_combination h3⟩
  have hd2 : (2 : ℤ) ∣ d := by
    have hp1 := lay_parY_int (c:=c) hc
    have hp2 := lay_parY_int (c:=c') hc'
    rw [hd, shJ_expand, shJ_expand]
    omega

  have he2 : (2 : ℤ) ∣ e := by
    have h1 : (c.2.1 + K * c.1) % 2 = (c'.2.1 + K * c'.1) % 2 := by
      rw [hx, hx']
    have h2 : Int.ModEq 2 ((c.2.1 : ℤ) + (K : ℤ) * c.1) ((c'.2.1 : ℤ) + (K : ℤ) * c'.1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) h1
      simpa only [Int.ModEq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_mod]
        using this
    obtain ⟨t, ht⟩ := Int.ModEq.dvd h2
    exact ⟨t - ((c'.2.1 : ℤ) - c.2.1), by rw [he]; linarith⟩
  obtain ⟨d', hd'⟩ := hd2
  obtain ⟨e', he'⟩ := he2
  have h5 : (p : ℤ) * d' = e' * q := by
    have : (2 : ℤ) * ((p : ℤ) * d') = 2 * (e' * q) := by
      rw [hd', he'] at h3; linarith
    linarith
  have h6 : (q : ℤ) ∣ d' := hcop.dvd_of_dvd_mul_right ⟨e', by linear_combination h5⟩
  obtain ⟨t, ht⟩ := h6
  have hdvd : ((shMod q : ℕ) : ℤ) ∣ d := by
    refine ⟨t, ?_⟩
    rw [shMod, hd', ht]
    push_cast
    ring
  have hneg : shJ L w y c'.1 c'.2.2 - shJ L w y c.1 c.2.2 = -d := by rw [hd]; ring
  have hmod : Int.ModEq ((shMod q : ℕ) : ℤ) (shJ L w y c.1 c.2.2) (shJ L w y c'.1 c'.2.2) :=
    Int.modEq_iff_dvd.mpr (by rw [hneg]; exact dvd_neg.mpr hdvd)
  simp only [Int.ModEq] at hmod
  simpa only [shBin] using hmod

end JSP773.Sym
end
end

/- SymLayers -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

abbrev Rb := ℕ × ℕ

def height (K L q p : ℕ) (f : Rb → ℕ) (z : Rb) : ℤ :=
  shV K L q p 3 1 1 z.1 z.2 - (price (f z):ℤ)*q

def numA (K q u r : ℕ) (t : ℤ) : ℕ :=
  if 0<t then parCount (shAmax q t) ((u+K*r) % 2) else 0

def ncols (K L q p u v : ℕ) (f : Rb → ℕ) : ℕ :=
  ∑ z∈shLay L v 3, numA K q u z.1 (height K L q p f z)

def stripe (K q u : ℕ) (t : ℤ) (z : Rb) : Finset Col :=
  if 0<t then
    ((range (shAmax q t+1)).filter fun a => a % 2=(u+K*z.1) % 2).image fun a => (z.1,a,z.2)
  else ∅

def cols (K L q p u v : ℕ) (f : Rb → ℕ) : Finset Col :=
  (shLay L v 3).biUnion fun z => stripe K q u (height K L q p f z) z

variable {T : Setting} {w : Weight 𝕜} {K L q p u v : ℕ} {t : ℤ} {z : Rb}
variable {f : Rb → ℕ} {c : Col}

lemma stripe_mem (hc : c∈stripe K q u t z) :
    (c.1,c.2.2)=z ∧ 0<t ∧ c.2.1 ≤ shAmax q t ∧ (c.2.1+K*c.1) % 2=u % 2 := by
  unfold stripe at hc
  split_ifs at hc with ht
  · obtain ⟨a,h₁,rfl⟩ := mem_image.mp hc
    rw [mem_filter,mem_range] at h₁
    exact ⟨rfl,ht,Nat.le_of_lt_succ h₁.1,by dsimp;omega⟩
  · exact False.elim (notMem_empty _ hc)

lemma stripe_card (K q u : ℕ) (t : ℤ) (z : Rb) :
    (stripe K q u t z).card = numA K q u z.1 t := by
  unfold stripe numA
  split_ifs
  · rw [card_image_of_injective _ (by intro a b h;simpa using h),
      card_filter_parity _ _ (Nat.mod_lt _ (by decide))]
  · rfl

lemma cols_card (K L q p u v : ℕ) (f : Rb → ℕ) :
    (cols K L q p u v f).card = ncols K L q p u v f := by
  rw [cols,ncols,card_biUnion]
  · exact sum_congr rfl fun z _ => stripe_card _ _ _ _ _
  · intro i _ j _ hij
    exact disjoint_left.mpr fun c hi hj =>
      hij ((stripe_mem hi).1.symm.trans (stripe_mem hj).1)

lemma scale (he : T.n*q = T.m*p) (c : Col) :
    slackT T.K T.L q p 3 1 1 c * (T.m:ℤ) = cost T c * (q:ℤ) := by
  have he' : (T.n:ℤ)*q=(T.m:ℤ)*p := by exact_mod_cast he
  rw [cost,slackT_eq_shV,slackT_eq_shV]
  simp only [shV]
  linear_combination -(shJ T.L 3 1 c.1 c.2.2) * he'

lemma cols_mem (hm : 0<T.m) (hq : 0<q) (he : T.n*q=T.m*p)
    (hc : c ∈ cols T.K T.L q p u v f) :
    (c.1,c.2.2)∈shLay T.L v 3 ∧ (c.2.1+T.K*c.1) % 2=u % 2 ∧
    (price (f (c.1,c.2.2)):ℤ)*T.m < cost T c := by
  obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hc
  obtain ⟨rfl,ht,ha,hx⟩ := stripe_mem hc
  refine ⟨hz,hx,?_⟩
  have h1 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ha) (Int.natCast_nonneg q)
  have h2 := h1.trans_lt (shAmax_spec hq ht)
  have h3 : (price (f (c.1,c.2.2)):ℤ)*q < slackT T.K T.L q p 3 1 1 c := by
    rw [slackT_eq_shV]
    dsimp only [height] at h2
    omega
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ) ≤ q)
  rw [←scale he, mul_right_comm]
  exact mul_lt_mul_of_pos_right h3 (by positivity)

def Proper (L v q : ℕ) (f : Rb → ℕ) : Prop :=
  ∀ z∈shLay L v 3, ∀ z'∈shLay L v 3,
    shBin L 3 1 q z = shBin L 3 1 q z' → f z = f z' → z=z'

theorem capacity (hw : Window T) (h : Works T w) (hq : 0<q) (hp : Nat.Coprime p q)
    (he : T.n*q=T.m*p) (hf : Proper T.L v q f) (u : ℕ) :
    ncols T.K T.L q p u v f ≤ Hc T.K u * Hc T.L v := by
  by_contra! hcard
  rw [←cols_card] at hcard
  have hh := fun c (hc : c∈cols T.K T.L q p u v f) => cols_mem hw.hm hq he hc
  apply exclude_x hw h (S:=cols T.K T.L q p u v f) (u:=u) (v:=v)
  · refine ⟨?_,fun c hc => (hh c hc).2.1,?_,?_,hcard⟩
    · intro c hc
      have hr := (hh c hc).1
      rw [shLay,mem_filter,mem_product,mem_range] at hr
      exact Nat.le_of_lt_succ hr.1.1
    · exact fun c hc => (mem_filter.mp (hh c hc).1).2
    · exact fun c hc => lt_of_le_of_lt (by positivity) (hh c hc).2.2
  · refine ⟨fun c => f (c.1,c.2.2), fun c hc => (hh c hc).2.2, ?_⟩
    intro c hc d hd heq hfd
    obtain ⟨h1,h2,_⟩ := hh c hc
    obtain ⟨h3,h4,_⟩ := hh d hd
    have hb := bin_eq (x:=1) (y:=1) (c:=c) (c':=d) hw.hm hq hp he h1 h3 h2 h4 heq
    have hz := hf _ h1 _ h3 hb hfd
    exact col_eq_of_slackT_eq hw.hm (Prod.mk.inj hz).1 (Prod.mk.inj hz).2 heq

end JSP773.Sym
end
end

/- SymLayout -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def num (L : ℕ) (z : Rb) := (z.1*L+z.2)/2
abbrev Y (L : ℕ) := shLay L L 3

variable {L q : ℕ} {z z' : Rb}

lemma parity_iff (hr : z.1≤3) :
    (z.2+L*(3-z.1)) % 2=L % 2 ↔ (z.1*L+z.2) % 2=0 := by
  have he : L*(3-z.1)+z.1*L=3*L := by
    rw [Nat.mul_comm _ L, ← Nat.mul_add, Nat.sub_add_cancel hr, Nat.mul_comm]
  omega

lemma num_eq (hz : z∈Y L) : z.1*L+z.2=2*num L z := by
  have hp := (parity_iff (shLay_r_le hz)).mp (mem_filter.mp hz).2
  unfold num
  omega

lemma index_eq (hz : z∈Y L) : 2*num L z / L = z.1 := by
  rw [←num_eq hz]
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,one_mul];have := shLay_b_lt hz; omega)

lemma numbering (L : ℕ) : Set.InjOn (num L) (Y L) := by
  intro a ha b hb h
  have hr : a.1=b.1 := by rw [←index_eq ha,←index_eq hb,h]
  have h1 := num_eq ha
  rw [h,hr,←num_eq hb] at h1
  exact Prod.ext hr (Nat.add_left_cancel h1)

lemma numbered (hL : 0<L) : (Y L).image (num L)=range (2*L) := by
  ext i
  rw [mem_image,mem_range]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have := Nat.mul_le_mul_right L (shLay_r_le hz)
    have := shLay_b_lt hz
    have := num_eq hz
    omega
  · intro hi
    let z : Rb := (2*i/L,2*i % L)
    have hr : z.1<4 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
    have he : z.1*L+z.2=2*i := Nat.div_add_mod' (2*i) L
    refine ⟨z,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hr,
      mem_range.mpr (Nat.mod_lt _ hL)⟩,(parity_iff (by omega)).mpr ?_⟩,?_⟩
    · rw [he]; omega
    · rw [num,he]; omega

lemma Ycard (hL : 0<L) : (Y L).card = 2*L := by
  rw [←card_image_iff.mpr (numbering L),numbered hL,card_range]

lemma num_j (hz : z∈Y L) : shJ L 3 1 z.1 z.2 = 2*(L:ℤ)-1-2*num L z := by
  have h : (z.1:ℤ)*L+z.2=2*num L z := by exact_mod_cast num_eq hz
  simp only [shJ]
  push_cast
  linear_combination -h

lemma sum_j (hL : 0<L) : (∑ z∈Y L, shJ L 3 1 z.1 z.2)=0 := by
  let F (i : ℕ) : ℤ := 2*(L:ℤ)-1-2*i
  have he : (∑ z∈Y L, shJ L 3 1 z.1 z.2)=∑ i∈range (2*L), F i := by
    rw [←numbered hL,sum_image (numbering L)]
    exact sum_congr rfl fun _ hz => num_j hz
  have hsum : (∑ i∈range (2*L), F (2*L-1-i))=∑ i∈range (2*L), -F i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold F
    omega
  rw [sum_range_reflect,sum_neg_distrib] at hsum
  omega

lemma sum_div (hL : 0<L) :
    ∑ i∈range L, ((2*i/L:ℕ):ℤ) = (L:ℤ)/2 := by
  have he : L=(L+1)/2+L/2 := by omega
  conv_lhs => arg 1; rw [he]
  rw [sum_range_add]
  have h1 : (∑ i∈range ((L+1)/2), ((2*i/L:ℕ):ℤ))=0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [Nat.div_eq_of_lt (by omega),Nat.cast_zero]
  have h2 : (∑ i∈range (L/2), ((2*((L+1)/2+i)/L:ℕ):ℤ))=∑ _i∈range (L/2), (1:ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show 2*((L+1)/2+i)/L=1 from Nat.div_eq_of_lt_le (by omega) (by omega),Nat.cast_one]
  rw [h1,h2,sum_const,card_range,nsmul_eq_mul]
  omega

lemma sum_r (hL : 0<L) : (∑ z∈Y L, (z.1:ℤ))=(L:ℤ)-L % 2+2*L := by
  have he : (∑ z∈Y L, (z.1:ℤ))=∑ i∈range (2*L), ((2*i/L:ℕ):ℤ) := by
    rw [←numbered hL,sum_image (numbering L)]
    exact sum_congr rfl fun z hz => by rw [index_eq hz]
  rw [he, two_mul L, sum_range_add]
  have hn (i : ℕ) : ((2*(L+i)/L:ℕ):ℤ)=((2*i/L:ℕ):ℤ)+2 := by
    rw [show 2*(L+i)=2*i+2*L by ring,Nat.add_mul_div_right _ _ hL]
    push_cast; rfl
  simp only [hn,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_div hL]
  omega

lemma num_mod (hz : z∈Y L) (hz' : z'∈Y L)
    (e : shBin L 3 1 q z=shBin L 3 1 q z') : num L z % q=num L z' % q := by
  unfold shBin shMod at e
  rw [num_j hz,num_j hz'] at e
  push_cast at e
  have e' : (2*(L:ℤ)-1-2*num L z) ≡ (2*(L:ℤ)-1-2*num L z') [ZMOD 2*(q:ℤ)] := e
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp e'
  have hh : (num L z:ℤ) ≡ (num L z':ℤ) [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-d, by linarith only [hd]⟩
  have hk : (num L z:ℤ) % q = (num L z':ℤ) % q := hh
  exact_mod_cast hk

lemma proper_num (L q : ℕ) : Proper L L q (fun z => num L z/q) := by
  intro a ha b hb h e
  apply numbering L ha hb
  dsimp only at e
  rw [←Nat.div_add_mod (num L a) q,e,num_mod ha hb h,Nat.div_add_mod]

end JSP773.Sym
end
end

/- SymDelta -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i t => t+f i) n

lemma tally_eq (n : ℕ) (f : ℕ → ℕ) : tally n f = ∑ i∈range n, f i := by
  induction n with
  | zero => rw [sum_range_zero];rfl
  | succ n ih => rw [sum_range_succ,←ih];rfl

def charges (L q : ℕ) : ℕ := tally (2*L) fun i => price (i/q)

def delta (k L : ℕ) : ℤ := ((L:ℤ)/2-1)*k - 3*L + L % 2

variable {T : Setting} {w : Weight 𝕜} {K L q p : ℕ}

lemma charge_mono (L : ℕ) {q' : ℕ} (hq : 0<q) (he : q≤q') :
    charges L q' ≤ charges L q := by
  rw [charges,charges,tally_eq,tally_eq]
  exact sum_le_sum fun i _ => price_mono (Nat.div_le_div_left he hq)

lemma charge_zero (h : 2*L ≤ q) : charges L q = 0 := by
  rw [charges,tally_eq]
  exact sum_eq_zero fun i hi => by rw [Nat.div_eq_of_lt ((mem_range.mp hi).trans_le h)];rfl

lemma height_sum (hL : 0<L) (K p q : ℕ) :
    ∑ z∈Y L, height K L q p (fun x => num L x/q) z =
    (q:ℤ)*(((L:ℤ)-L % 2)*K-2*L-charges L q) := by
  have su : ∑ z∈Y L, (price (num L z/q):ℤ)=(charges L q:ℤ) := by
    rw [charges,tally_eq,←numbered hL,sum_image (numbering L)]
    push_cast
    rfl
  simp only [height,shV,sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul,sum_const,
    nsmul_eq_mul,sum_j hL,Ycard hL,su,sum_r hL]
  push_cast
  ring

lemma total_bound (hq : 0<q) (K L p v : ℕ) (f : Rb → ℕ) :
    ∑ z∈shLay L v 3, height K L q p f z ≤
    (q:ℤ)*((ncols K L q p 0 v f + ncols K L q p 1 v f : ℕ):ℤ) := by
  rw [ncols,ncols,←sum_add_distrib,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  unfold numA
  by_cases h : 0<height K L q p f z
  · rw [if_pos h,if_pos h,parCount_pair,Nat.cast_add,Nat.cast_one]
    exact shAmax_ge hq h
  · rw [if_neg h,if_neg h,Nat.zero_add,Nat.cast_zero,mul_zero]
    exact le_of_not_gt h

theorem delta_bound (hw : Window T) (h : Works T w) (hL : 0<T.L)
    (hq : 0<q) (hp : Nat.Coprime p q) (he : T.n*q=T.m*p) :
    delta (T.K+1) T.L ≤ (charges T.L q:ℤ) := by
  have hb := Nat.add_le_add (capacity hw h hq hp he (proper_num T.L q) 0)
    (capacity hw h hq hp he (proper_num T.L q) 1)
  rw [←add_mul,Hc_sum_parity] at hb
  have hc := (total_bound hq T.K T.L p T.L (fun z => num T.L z / q)).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hb) (Int.natCast_nonneg q))
  rw [height_sum hL] at hc
  have hd := le_of_mul_le_mul_left hc (by positivity : 0 < (q:ℤ))
  have hh : (Hc T.L T.L:ℤ)=(T.L:ℤ)/2+1 := by unfold Hc;omega
  have hf : ((T.L:ℤ)-T.L % 2)*T.K-2*T.L =
      ((T.K:ℤ)+1)*Hc T.L T.L + delta (T.K+1) T.L := by
    rw [hh,delta]
    push_cast
    have hp' : (T.L:ℤ) % 2 = T.L - 2*((T.L:ℤ)/2) := by omega
    rw [hp']; ring
  rw [hf] at hd
  push_cast at hd
  omega

end JSP773.Sym
end
end

/- SymOrder -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

abbrev orderKey (z : Rb) : ℤ := (z.1:ℤ)-4*z.2

def earlier (L q : ℕ) (z : Rb) : ℕ :=
  tally 4 fun s => modCountN (z.2 + if z.1<s then 1 else 0) (shB0 L 3 1 q s z) (2*q)

def part (L v q : ℕ) (z : Rb) : Finset Rb :=
  (shLay L v 3).filter fun a => shBin L 3 1 q a = shBin L 3 1 q z

variable {T : Setting} {w : Weight 𝕜} {L v q p : ℕ} {z : Rb}

lemma earlier_eq (hq : 0<q) (hz : z∈shLay L v 3) :
    earlier L q z = topRk (part L v q z) orderKey z := by
  have hr := shLay_r_le hz
  have hb := shLay_b_lt hz
  rw [earlier,tally_eq,topRk,part,shLay,filter_filter,filter_filter,card_filter_product]
  apply sum_congr rfl
  intro s hs
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [←card_filter_mod _ _ _ (by omega) (shB0_lt hq s z)]
  apply congrArg Finset.card
  apply Finset.ext;intro b
  simp only [mem_filter,mem_range]
  simp only [orderKey]
  have ho : b<z.2+(if z.1<s then 1 else 0) ↔ (z.1:ℤ)-4*z.2<(s:ℤ)-4*b := by
    split_ifs <;> omega
  rw [ho,←bin_iff hq]

  constructor
  · rintro ⟨hk,hb'⟩
    exact ⟨by omega,parity_of_bin hq hz hs' hb',hb',hk⟩
  · rintro ⟨_,_,hb',hk⟩
    exact ⟨hk,hb'⟩

lemma proper_earlier (L v : ℕ) (hq : 0<q) : Proper L v q (earlier L q) := by
  intro a ha b hb he hf
  rw [earlier_eq hq ha,earlier_eq hq hb] at hf
  have hpart : part L v q a = part L v q b := by rw [part,part,he]
  rw [hpart] at hf
  refine topRk_injOn (X:=part L v q b) (key:=orderKey) ?_ a (mem_filter.mpr ⟨ha,he⟩)
    b (mem_filter.mpr ⟨hb,rfl⟩) hf
  intro i hi j hj h
  have hi' := shLay_r_le (mem_filter.mp hi).1
  have hj' := shLay_r_le (mem_filter.mp hj).1
  unfold orderKey at h
  exact Prod.ext (by omega) (by omega)

def countRows (K L q p u v : ℕ) : ℕ :=
  tally 4 fun r => tally L fun b =>
    if (b+L*(3-r)) % 2=v % 2 then
      numA K q u r (height K L q p (earlier L q) (r,b))
    else 0

lemma countRows_eq (K L q p u v : ℕ) :
    countRows K L q p u v = ncols K L q p u v (earlier L q) := by
  rw [countRows,ncols,shLay,sum_filter,sum_product]
  simp only [tally_eq]

lemma countRows_le (hw : Window T) (h : Works T w) (hq : 0<q) (hp : Nat.Coprime p q)
    (he : T.n*q=T.m*p) (u v : ℕ) :
    countRows T.K T.L q p u v ≤ Hc T.K u * Hc T.L v := by
  rw [countRows_eq]
  exact capacity hw h hq hp he (proper_earlier T.L v hq) u

end JSP773.Sym
end
end

/- SymTwice -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable {T : Setting} {S G : Finset Col} {w : Weight 𝕜} {u v : ℕ} {δ : ℤ}
variable {p q : Col} {d : Col → 𝕜}

def val2 (T : Setting) (p : Col) : ℤ :=
  ((p.1:ℤ)-1)*T.K-1-p.2.1 + 2*((3-(p.1:ℤ)-1)*T.L-1-p.2.2)

lemma cost_twice (h : T.n = 2*T.m) (p : Col) : cost T p = (T.m:ℤ)*val2 T p := by
  unfold cost slackT val2
  rw [h];push_cast;ring

lemma val2_eq (hw : Window T) (h : T.n=2*T.m) (he : cost T p = cost T q) :
    val2 T p = val2 T q := by
  rw [cost_twice h,cost_twice h] at he
  exact mul_left_cancel₀ (by exact_mod_cast hw.hm.ne' : (T.m:ℤ)≠0) he

lemma lin2 (T : Setting) (hp : p.1 ≤ 3) :
    alpha (𝕜:=𝕜) T p + 2*beta T p =
      (-(val2 T p:𝕜)-2*T.L-T.K-9)+(2-1)*p.1 := by
  unfold alpha beta val2
  rw [Nat.cast_sub hp]
  push_cast
  ring

lemma twice_inj (hw : Window T) (h : T.n=2*T.m) (hs : Sample T S u v)
    (hp : p∈S) (hq : q∈S) (he : cost T p = cost T q) (hr : p.1=q.1)
    (ha : p.2.1/4=q.2.1/4) : p=q := by
  have hh := val2_eq hw h he
  have h1 := hs.hy p hp
  have h2 := hs.hy q hq
  unfold val2 at hh
  rw [hr] at hh h1
  have hx : p.2.1=q.2.1 := by omega
  have hy : p.2.2=q.2.2 := by omega
  exact Prod.ext hr (Prod.ext hx hy)

lemma mixed_price (i j a r : ℕ) (hj : j ≤ r) (hi : i+j+1 ≤ r+(a+1)) :
    price i + 2*price j ≤ price a + 6*r := by
  have hb := price_mono (show i ≤ a+(r-j) by omega)
  have he := price_extra a (r-j)
  have hh := price_le j
  omega

theorem exclude_twice (hw : Window T) (h : Works T w) (he : T.n=2*T.m)
    (hs : Sample T S u v)
    (hc : ∀ p∈S, price (p.2.1/4) + 6*(p.1:ℤ) < val2 T p) : False := by
  obtain ⟨G,δ,d,hg⟩ := tie_exists w hs
  obtain ⟨p₀,h₀,hmax⟩ := exists_max_image G Prod.fst hg.ne
  let H := G.filter fun p => p.1=p₀.1
  have hne : H.Nonempty := ⟨p₀,mem_filter.mpr ⟨h₀,rfl⟩⟩
  have hin (p) (hp : p∈H) : p∈G := (mem_filter.mp hp).1
  have hr (p) (hp : p∈H) : p.1=p₀.1 := (mem_filter.mp hp).2
  obtain ⟨p,hp,hcard⟩ := bound_card hne (fun p => p.2.1/4)
    (fun p hp q hq => twice_inj hw he hs (hg.sub (hin _ hp)) (hg.sub (hin _ hq))
      ((hg.cost_eq p (hin _ hp)).trans (hg.cost_eq q (hin _ hq)).symm)
      ((hr _ hp).trans (hr _ hq).symm))
  have hv : (price (p.2.1/4):ℤ)+6*p₀.1 < val2 T p := by rw [←hr p hp];exact hc p (hg.sub (hin _ hp))
  have hk : ∀ q∈G, alpha (𝕜:=𝕜) T q + 2*beta T q =
      (-(val2 T p:𝕜)-2*T.L-T.K-9)+(2-1)*q.1 := by
    intro q hq
    rw [lin2 T (hs.hr _ (hg.sub hq)),val2_eq hw he
      ((hg.cost_eq _ hq).trans (hg.cost_eq _ (hin _ hp)).symm)]
  have hα : ∀ q∈H, ∀ q'∈H, alpha (𝕜:=𝕜) T q = alpha T q' → q=q' :=
    fun q hq q' hq' => alpha_inj hw hs (hg.sub (hin _ hq)) (hg.sub (hin _ hq'))
      ((hg.cost_eq _ (hin _ hq)).trans (hg.cost_eq _ (hin _ hq')).symm)
  have hh : ∀ i j, j ≤ p₀.1 → i+j+1 ≤ p₀.1+(p.2.1/4+1) →
      ∑ q∈G, d q * (alpha T q ^ i * beta T q ^ j) = 0 := by
    intro i j hj hi
    apply hg.sum _ (detect_xy hw.hm hw.hn h i j ?_)
    have hu : (price i:ℤ)+2*price j ≤ (price (p.2.1/4):ℤ)+6*p₀.1 :=
      by exact_mod_cast mixed_price _ _ _ _ hj hi
    rw [←hg.cost_eq p (hin _ hp),cost_twice he,he];push_cast
    have hm : (0:ℤ) < T.m := by exact_mod_cast hw.hm
    linarith only [mul_lt_mul_of_pos_left (hu.trans_lt hv) hm]
  have hz := consequence_two (S:=G) (d:=d) (rv:=Prod.fst) (ρ:=2)
    (by norm_num) hk hmax hcard hα hh p₀ h₀ rfl
  exact hg.nonzero p₀ h₀ hz

end JSP773.Sym
end
end

/- SymDouble -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def xa (K u r i : ℕ) := (u+K*r) % 2 + 2*i
def yb (L v r : ℕ) := (v+L*(3-r)) % 2

def avail (K L u v r i : ℕ) : ℤ :=
  ((r:ℤ)-1)*K-1-xa K u r i + 2*((3-(r:ℤ)-1)*L-1-yb L v r)
    - price (xa K u r i/4) - 6*r

def numB (K L u v r i : ℕ) := ((avail K L u v r i + 3)/4).toNat

def dStripe (K L u v r i : ℕ) : Finset Col :=
  (range (numB K L u v r i)).image (fun j => (r,xa K u r i,yb L v r+2*j))

def dGrid (K L u v : ℕ) : Finset Col :=
  (range 4).biUnion fun r => (range (K/2+1)).biUnion (dStripe K L u v r)

def countDouble (K L u v : ℕ) := tally 4 fun r => tally (K/2+1) (numB K L u v r)

variable {T : Setting} {w : Weight 𝕜} {K L u v r i : ℕ} {c : Col}

lemma mem_dStripe (hc : c ∈ dStripe K L u v r i) : c.1=r ∧ c.2.1/2=i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  exact ⟨rfl,by dsimp only [xa];omega⟩

lemma card_dGrid (K L u v : ℕ) : (dGrid K L u v).card=countDouble K L u v := by
  simp only [dGrid,countDouble,tally_eq]
  rw [card_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    rw [card_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      rw [dStripe,card_image_of_injective,card_range]
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      omega
    · intro i _ j _ h
      exact disjoint_left.mpr fun c hi hj =>
        h ((mem_dStripe hi).2.symm.trans (mem_dStripe hj).2)
  · intro r _ s _ h
    refine disjoint_left.mpr fun c hr hs => ?_
    obtain ⟨_,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨_,_,hj⟩ := mem_biUnion.mp hs
    exact h ((mem_dStripe hi).1.symm.trans (mem_dStripe hj).1)

lemma mem_dGrid (hc : c∈dGrid T.K T.L u v) :
    c.1 ≤ 3 ∧ (c.2.1+T.K*c.1) % 2=u % 2 ∧ (c.2.2+T.L*(3-c.1)) % 2=v % 2 ∧
    price (c.2.1/4)+6*(c.1:ℤ) < val2 T c := by
  obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hc
  obtain ⟨i,_,hs⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  rw [mem_range,numB,avail] at hj
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hr),?_,?_,?_⟩
  · dsimp only [xa]; omega
  · dsimp only [yb]; omega
  · dsimp only [val2];push_cast;omega

lemma countDouble_le (hw : Window T) (h : Works T w) (he : T.n=2*T.m) (u v : ℕ) :
    countDouble T.K T.L u v ≤ Hc T.K u * Hc T.L v := by
  by_contra! hcard
  rw [←card_dGrid] at hcard
  have hh := fun c (hc : c∈dGrid T.K T.L u v) => mem_dGrid (T:=T) hc
  apply exclude_twice hw h he (S:=dGrid T.K T.L u v) (u:=u) (v:=v)
  · refine ⟨fun _ hc => (hh _ hc).1,fun _ hc => (hh _ hc).2.1,fun _ hc =>
      (hh _ hc).2.2.1,?_,hcard⟩
    intro c hc
    rw [cost_twice he]
    exact mul_pos (by exact_mod_cast hw.hm) (lt_of_le_of_lt (by positivity) (hh c hc).2.2.2)
  · exact fun _ hc => (hh _ hc).2.2.2

end JSP773.Sym
end
end

/- SymPass -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

abbrev Slope := ℕ × ℕ × ℕ
abbrev Ticket := Slope × ℕ × ℕ × Bool

def pass (l : ℕ) (d : Ticket) : Bool :=
  let ((k,p,q),u,v,b) := d
  let K := k-1
  let L := l-1
  let goal := Hc K u * Hc L v
  if b then p==2 && q==1 && decide (goal < countDouble K L u v)
  else decide (goal < countRows K L q p u v)

theorem pass_sound {k l m n p q u v : ℕ} {b : Bool} {w : Weight 𝕜}
    (hw : Window ⟨k-1,l-1,m,n⟩) (h : Works ⟨k-1,l-1,m,n⟩ w)
    (hq : 0<q) (hp : Nat.Coprime p q) (he : n*q=m*p)
    (ht : pass l ((k,p,q),u,v,b) = true) : False := by
  cases b
  · have hh : Hc (k-1) u * Hc (l-1) v < countRows (k-1) (l-1) q p u v := of_decide_eq_true ht
    exact (not_lt.mpr (countRows_le hw h hq hp he u v)) hh
  · simp only [pass,ite_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    obtain ⟨⟨rfl,rfl⟩,ht⟩ := ht
    exact (not_lt.mpr (countDouble_le hw h (show n=2*m by omega) u v)) ht

end JSP773.Sym
end
end

/- SymSheet -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def leastK (l : ℕ) : ℕ :=
  if l=3 then 197 else if l=4 then 128 else if l=5 then 57 else
  if l=6 then 33 else if l=7 then 16 else if l=8 then 13 else
  if l=9 then 11 else l+1

def blocked (k l : ℕ) : Bool := decide (k<leastK l) ||
  (k==60 && l==5) || (k==34 && l==6) || ((k==15 || k==16) && l==8)

def ceiling (L q : ℕ) := (3*L-L % 2+charges L q)/(L/2-1)

structure Sheet where
  l : ℕ
  last : ℕ
  tr : List Ticket
  ranks : List Slope

def Sheet.step (s : Sheet) (q p k : ℕ) : Bool :=
  blocked k s.l || decide (ceiling (s.l-1) q < k) ||
  s.ranks.contains (k,p,q) || s.tr.any fun d => d.1 == (k,p,q)

def Sheet.checkP (s : Sheet) (q p : ℕ) : Bool :=
  let i := (s.l-1)*p/q
  !(p.gcd q == 1) || (List.range' (i+1) (s.l*p/q+1-i)).all (s.step q p)

def Sheet.checkQ (s : Sheet) (q : ℕ) : Bool :=
  (List.range' (q+1) (ceiling (s.l-1) q*q/(s.l-1)-q)).all (s.checkP q)

def Sheet.valid (s : Sheet) : Bool :=
  s.tr.all (pass s.l) && decide (0<s.last) && decide (ceiling (s.l-1) s.last < leastK s.l) &&
  (List.range' 1 (s.last-1)).all s.checkQ

variable {s : Sheet} {k l m n p q : ℕ} {w : Weight 𝕜}

lemma ceiling_bound (hw : Window ⟨k-1,l-1,m,n⟩) (h : Works ⟨k-1,l-1,m,n⟩ w)
    (hl : 5≤l) (hk : l<k)
    (hq : 0<q) (hp : Nat.Coprime p q) (he : n*q=m*p) :
    k ≤ ceiling (l-1) q := by
  have ht : 0<l-1 := by omega
  have hb : delta (k-1+1) (l-1) ≤ (charges (l-1) q:ℤ) := delta_bound hw h ht hq hp he
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at hb
  generalize hL0 : l-1=L at *
  have hL : 4≤L := by omega
  rw [ceiling,Nat.le_div_iff_mul_le (by omega)]
  unfold delta at hb
  have heq : (↑(k * (L/2-1)) : ℤ) = ((L:ℤ)/2-1)*k := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    rw [mul_comm]
  omega

lemma reduce_window (hw : Window ⟨k-1,l-1,m,n⟩) (hl : 1≤l) (hk : 1≤k)
    (hq : 0<q) (he : n*q=m*p) :
    q<p ∧ (k-1)*q≤l*p ∧ (l-1)*p<k*q := by
  obtain ⟨hm,hmn,lo,hi⟩ := hw
  dsimp only at hm hmn lo hi
  rw [Nat.sub_add_cancel hl] at lo
  rw [Nat.sub_add_cancel hk] at hi
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [←he]
    exact Nat.mul_lt_mul_of_pos_right hmn hq
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ = (k-1)*m*q := by ring
      _ ≤ l*n*q := Nat.mul_le_mul_right q lo
      _ = l*(n*q) := by ring
      _ = _ := by rw [he];ring
  · apply Nat.lt_of_mul_lt_mul_right (a:=m)
    calc
      _ = (l-1)*(m*p) := by ring
      _ = (l-1)*n*q := by rw [←he];ring
      _ < k*m*q := Nat.mul_lt_mul_of_pos_right hi hq
      _ = _ := by ring

lemma forced_rank (hs : s.valid=true) (hw : Window ⟨k-1,s.l-1,m,n⟩)
    (h : Works ⟨k-1,s.l-1,m,n⟩ w) (hl : 5 ≤ s.l) (hk : s.l<k)
    (hb : blocked k s.l=false) (hq : 0<q) (hp : Nat.Coprime p q)
    (he : n*q=m*p) : (k,p,q) ∈ s.ranks := by
  simp only [Sheet.valid,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨htr,hlast⟩,hstop⟩,hall⟩ := hs
  have hmin : leastK s.l ≤ k := by
    by_contra! hlk
    simp [blocked,hlk] at hb
  have hmax := ceiling_bound hw h hl hk hq hp he
  have hq' : q<s.last := by
    by_contra! hle
    have hcap : ceiling (s.l-1) q ≤ ceiling (s.l-1) s.last :=
      Nat.div_le_div_right (Nat.add_le_add_left (charge_mono _ hlast hle) _)
    omega
  have hh := List.all_eq_true.mp hall q (List.mem_range'_1.mpr (by omega))
  obtain ⟨hqp,lo,hi⟩ := reduce_window hw (by omega) (by omega) hq he
  have hpc : p ≤ ceiling (s.l-1) q*q/(s.l-1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<s.l-1)).mpr
    rw [Nat.mul_comm p]
    exact hi.le.trans (Nat.mul_le_mul_right q hmax)
  rw [Sheet.checkQ] at hh
  have hc := List.all_eq_true.mp hh p (List.mem_range'_1.mpr (by omega))
  have h1 := (Nat.div_lt_iff_lt_mul hq).mpr hi
  have h2 := (Nat.le_div_iff_mul_le hq).mpr lo
  simp only [Sheet.checkP,Nat.coprime_iff_gcd_eq_one.mp hp,beq_self_eq_true,Bool.not_true,
    Bool.false_or] at hc
  have hc' := List.all_eq_true.mp hc k (List.mem_range'_1.mpr (by omega))
  simp only [Sheet.step,hb,decide_eq_false (not_lt.mpr hmax),Bool.false_or,Bool.or_eq_true,
    List.contains_iff_mem,List.any_eq_true,beq_iff_eq] at hc'
  rcases hc' with hdone | ⟨⟨d,u,v,b⟩,hd,heq⟩
  · exact hdone
  · dsimp only at heq
    subst d
    exact False.elim (pass_sound hw h hq hp he (List.all_eq_true.mp htr _ hd))

end JSP773.Sym
end
end

/- DGroup -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

theorem least_slack_relation {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    {E₀ : ℕ} {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (hE₀ : expo k ℓ f.natDegree g.natDegree w p₀ = E₀)
    (hpos₀ : 0 < slack k ℓ f.natDegree g.natDegree w x y p₀)
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀) :
    (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff E₀ = 0 := by
  by_contra hcoeff
  have hr₀ : p₀.2.2 ≤ w := by
    simp only [mem_product, mem_range] at hp₀; omega
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := ⟨_, rfl⟩
  have hid : ((expo k ℓ f.natDegree g.natDegree w p₀ + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p₀ = (D : ℤ) :=
    hD ▸ slack_identity hf hg hxw hyw hr₀
  have hdegle : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).natDegree ≤ E₀ := by
    rw [phi_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      exact hmax p hp hc
  have hdeg : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).natDegree = E₀ :=
    natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hq : (X - C tstar) ^ (w - 1) *
      Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ
  have hdvd := den_dvd hf hg hxs hys hcB hR hx hy hxw hyw hlone hT
  have hle := natDegree_le_of_dvd hdvd hq
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ, natDegree_pow, natDegree_X_sub_C,
    mul_one, hdeg, natDegree_den hf hg, ← hD] at hle
  rw [hE₀] at hid
  push_cast at hid
  omega

theorem no_unique_least_slack' {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ f.natDegree g.natDegree w x y p₀ < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  have hr : ∀ p ∈ S, p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega
  have hid : ∀ p ∈ S, ((expo k ℓ f.natDegree g.natDegree w p + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p
      = (((w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) : ℕ) : ℤ) :=
    fun p hp => slack_identity hf hg hxw hyw (hr p hp)

  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p < expo k ℓ f.natDegree g.natDegree w p₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    push_cast at h1 h2; omega
  have hmax : ∀ p ∈ S, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ expo k ℓ f.natDegree g.natDegree w p₀ := by
    intro p hp hc
    by_cases hpp : p = p₀
    · rw [hpp]
    · exact (hlt p hp hpp hc).le

  have hcoeff : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff
      (expo k ℓ f.natDegree g.natDegree w p₀) ≠ 0 := by
    rw [phi_eq_sum, finsetSum_coeff, ← hS, sum_eq_single p₀]
    · have hd := natDegree_term (xs := xs) (ys := ys) (k := k) (ℓ := ℓ) hf hg hcA hcB R w p₀ hc₀
      rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
      exact term_ne_zero (xs := xs) (ys := ys) hf hg hcA hcB R w p₀ hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [term_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  exact hcoeff (least_slack_relation hf hg hxs hys hcA hcB hR hx hy hxw hyw hlone hT hp₀ hc₀ rfl
    (hpos p₀ hp₀ hc₀) hmax)

lemma leadingCoeff_term (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) :
    (term R w f g α β p).leadingCoeff
      = f.leadingCoeff ^ p.1 * g.leadingCoeff ^ p.2.1 *
        ((R p.1 p.2.1).coeff p.2.2 * (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
  simp only [term, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C]
  ring

lemma phi_coeff_top {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {E₀ : ℕ}
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀) :
    (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff E₀
      = ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀),
        (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).leadingCoeff := by
  rw [phi_eq_sum, finsetSum_coeff,
    ← sum_filter_add_sum_filter_not (range A ×ˢ (range B ×ˢ range (w + 1)))
      (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀)]
  have h2 : ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => ¬ expo k ℓ f.natDegree g.natDegree w p = E₀),
      (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).coeff E₀ = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [mem_filter] at hp
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      exact lt_of_le_of_ne (hmax p hp.1 hc) hp.2
  rw [h2, add_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [term_eq_zero hc, coeff_zero, leadingCoeff_zero]
  · rw [← hp.2, ← natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc, coeff_natDegree]

end JSP773.DSec1
end
end

/- DTwoPoleGroup -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

lemma leadingCoeff_termH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X])
    (p : ℕ × ℕ × ℕ) :
    (termH R A B w f₀ f₁ g₀ g₁ α β p).leadingCoeff
      = (f₀.leadingCoeff ^ p.1 * f₁.leadingCoeff ^ (A - p.1)) *
        (g₀.leadingCoeff ^ p.2.1 * g₁.leadingCoeff ^ (B - p.2.1)) *
        ((R p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
  simp only [termH, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C]
  ring

lemma natDegree_termH_expoH {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ) p).natDegree = expoH k ℓ m n A B w p := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  rw [natDegree_termH hFne (pow_ne_zero _ X_ne_zero) hGne (pow_ne_zero _ X_ne_zero)
      (alphaL_ne_zero hm hn hF hF0 hG0 hcA) (betaL_ne_zero hm hn hG hF0 hG0 hcB) hc,
    hF, hG, natDegree_X_pow, natDegree_X_pow, natDegree_alphaL hm hn hF hG hF0 hG0 hcA,
    natDegree_betaL hm hn hF hG hF0 hG0 hcB, expoH]

lemma phiH_coeff_top {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {E₀ : ℕ}
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p ≤ E₀) :
    (PhiH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ)).coeff E₀
      = ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expoH k ℓ m n A B w p = E₀),
        (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
          (betaL cB xs F G m n k ℓ) p).leadingCoeff := by
  rw [phiH_eq_sum, finsetSum_coeff,
    ← sum_filter_add_sum_filter_not (range A ×ˢ (range B ×ˢ range (w + 1)))
      (fun p => expoH k ℓ m n A B w p = E₀)]
  have h2 : ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => ¬ expoH k ℓ m n A B w p = E₀),
      (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ) p).coeff E₀ = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [mem_filter] at hp
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc]
      exact lt_of_le_of_ne (hmax p hp.1 hc) hp.2
  rw [h2, add_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [termH_eq_zero hc, coeff_zero, leadingCoeff_zero]
  · rw [← hp.2, ← natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc, coeff_natDegree]

theorem least_slack_relation_two {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')

    (hsl : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 ≤ slack k ℓ m n w x y p)
    {E₀ : ℕ} {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (hE₀ : expoH k ℓ m n A B w p₀ = E₀)
    (hpos₀ : 0 < slack k ℓ m n w x y p₀)
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p ≤ E₀) :
    (PhiH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
      (betaL cB xs F G m n k ℓ)).coeff E₀ = 0 := by
  by_contra hcoeff
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  set α := alphaL cA ys F G m n k ℓ with hαdef
  set β := betaL cB xs F G m n k ℓ with hβdef
  set U := m * A + n * B + m * k * x + n * ℓ * y with hU
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n) α β with hΦdef
  have hrange : ∀ p ∈ S, p.1 < A ∧ p.2.1 < B ∧ p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega
  have hdegt : ∀ p, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      (termH R A B w F (X ^ m) G (X ^ n) α β p).natDegree = expoH k ℓ m n A B w p :=
    fun p hc => natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc

  have hdegle : Φ.natDegree ≤ E₀ := by
    rw [hΦdef, phiH_eq_sum, ← hS]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [hdegt p hc]; exact hmax p hp hc
  have hΦ : Φ ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl

  have hXU : (X : 𝕜[X]) ^ U ∣ Φ := by
    rw [hΦdef, hαdef, hβdef]
    exact X_pow_dvd_PhiH hk hl hU hsl
  have hdvd := denL_dvd hm hn hF hG hF0 hG0 hxs hys hcB hR hxw hyw hmatch hXU hT
  have hDenne : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))
  have hle := natDegree_le_of_dvd hdvd hΦ
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U := ⟨_, rfl⟩
  rw [natDegree_mul hDenne (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_DenL hm hn hF hG hF0 hG0, natDegree_X_pow, ← hD] at hle
  obtain ⟨ha, hb, hr⟩ := hrange p₀ hp₀
  have hid : ((expoH k ℓ m n A B w p₀ : ℕ) : ℤ) + slack k ℓ m n w x y p₀ =
      (((w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U : ℕ) : ℤ) :=
    slack_identityH hk hl hxw hyw hU ha hb hr
  rw [hE₀, ← hD] at hid
  have hdeg : Φ.natDegree = E₀ := natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  rw [hdeg] at hle
  push_cast at hid
  omega

end JSP773.DSec1
end
end

/- SymTaylor -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable [IsAlgClosed 𝕜] [DecidableEq 𝕜]
open JSP773.Strict

def Taylor0 (K L A B : ℕ) (R : ℕ → ℕ → 𝕜[X]) :=
    ∀ i < K + 1, ∀ j < L + 1, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cW K * e * dPg (pg (𝕜 := 𝕜) L) (L + 1) j / (cW L * d * dPg (pg (𝕜 := 𝕜) K) (K + 1) i))) ^
          (3 - (e * (1 + a') + d * (1 + b'))) ∣
        shift R (pg K i) (pg L j) A B a' b'

lemma taylor0 {S : Finset Col} {c : Col → 𝕜} {T : Setting} {A B : ℕ}
    (hw : ∀ p∈S, p.1 ≤ 3) (hA : ∀ p∈S, p.2.1 < A) (hB : ∀ p∈S, p.2.2 < B)
    (he : ∑ p ∈ S, c p • basis T p = (0 : Box 𝕜 T)) : Taylor0 T.K T.L A B (Rof S c) := by
  intro i hi j hj e d he' hd a ha b hb
  by_cases hz : 3 ≤ e * (1+a) + d * (1+b)
  · rw [Nat.sub_eq_zero_of_le hz,pow_zero]; exact one_dvd _
  have h1 := Nat.le_mul_of_pos_left (1+a) he'
  have h2 := Nat.le_mul_of_pos_left (1+b) hd
  have h3 := Nat.le_mul_of_pos_right e (by omega : 0<1+a)
  have h4 := Nat.le_mul_of_pos_right d (by omega : 0<1+b)
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ d=1 ∧ a=0 ∧ b=0 := by omega
  have hR : ∀ a b, (Rof S c a b).natDegree ≤ 3 := Rof_natDegree hw
  have hS := shift_natDegree_le hR (pg T.K i) (pg T.L j) A B 0 0
  have hW : Wg (𝕜 := 𝕜) T.K i ≠ 0 := W_ne_zero (by omega)
  have hZ : Wg (𝕜 := 𝕜) T.L j ≠ 0 := W_ne_zero (by omega)
  have hDk : dPg (pg (𝕜 := 𝕜) T.K) (T.K + 1) i ≠ 0 := by
    intro h0; apply hW; rw [Wg,h0,div_zero]
  have hDl : dPg (pg (𝕜 := 𝕜) T.L) (T.L + 1) j ≠ 0 := by
    intro h0; apply hZ; rw [Wg,h0,div_zero]
  have hcL : cW (𝕜 := 𝕜) T.L ≠ 0 := cW_ne_zero _
  have hlam : cW T.K * (↑(1:ℕ):𝕜) * dPg (pg (𝕜 := 𝕜) T.L) (T.L + 1) j /
      (cW T.L * (↑(1:ℕ):𝕜) * dPg (pg (𝕜 := 𝕜) T.K) (T.K + 1) i) =
      (1:𝕜) * Wg T.K i / (1 * Wg T.L j) := by
    simp only [Wg,Nat.cast_one];field_simp
  rw [hlam]
  refine dvd_of_rowval hS (div_ne_zero (mul_ne_zero one_ne_zero hW)
    (mul_ne_zero one_ne_zero hZ)) fun r hr => ?_
  have hr' : r=0 := by omega
  subst r
  have hE := rowval_entry (c := c) hw hA hB (W := Wg T.K i) (X := pg T.K i)
      (Z := Wg T.L j) (Y := pg T.L j) (e := (1:𝕜)) (d:=(1:𝕜)) one_ne_zero hZ 0 0 0
  have he' := congrFun (congrFun he ⟨i,hi⟩) ⟨j,hj⟩
  simp only [Box,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,basis,side] at he'
  simp only [entryG,consK,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,one_pow] at hE
  exact (mul_eq_zero.mp (hE.trans he')).resolve_left (pow_ne_zero _ (mul_ne_zero one_ne_zero hZ))

def inds (A B : ℕ) := range A ×ˢ (range B ×ˢ range (3+1))
def ix (p : Col) : Col := (p.2.1,p.2.2,p.1)
def undo (p : Col) : Col := (p.2.2,p.1,p.2.1)
def co (R : ℕ → ℕ → 𝕜[X]) (p : Col) := (R p.1 p.2.1).coeff p.2.2

def Top (T : Setting) (w : Weight 𝕜) :=
  ∀ (R : ℕ → ℕ → 𝕜[X]) (A B : ℕ), (∀ a b, (R a b).natDegree ≤ 3) →
    Taylor0 T.K T.L A B R →
    ∀ (p₀ : Col), p₀ ∈ inds A B → co R p₀ ≠ 0 → 0 < cost T (undo p₀) →
      (∀ p∈inds A B, co R p ≠ 0 → cost T (undo p₀) ≤ cost T (undo p)) →
      ∑ p∈(inds A B).filter (fun p => cost T (undo p) = cost T (undo p₀)),
        co R p * lc w (undo p) = 0

lemma co_eq (S : Finset Col) (c : Col → 𝕜) (p : Col) :
    co (Rof S c) p = if undo p ∈ S then c (undo p) else 0 := Rof_coeff_eq _ _ _ _ _

lemma inds_mem {p : Col} {A B : ℕ} :
    p ∈ inds A B ↔ p.1<A ∧ p.2.1<B ∧ p.2.2≤3 := by
  simp only [inds,mem_product,mem_range];omega

lemma law_of_top {T : Setting} {w : Weight 𝕜} (ht : Top T w) : Law T w := by
  intro δ hδ S c hs he
  let A := S.sup (fun p => p.2.1)+1
  let B := S.sup (fun p => p.2.2)+1
  have hA (p) (hp : p∈S) : p.2.1<A := Nat.lt_succ_of_le (le_sup (f:=fun p => p.2.1) hp)
  have hB (p) (hp : p∈S) : p.2.2<B := Nat.lt_succ_of_le (le_sup (f:=fun p => p.2.2) hp)
  have hw (p) (hp : p∈S) : p.1≤3 := (hs p hp).1
  have hb (p) (hp : p∈S) : ix p ∈ inds A B :=
    inds_mem.mpr ⟨hA p hp,hB p hp,hw p hp⟩
  by_cases hn : ∀ p ∈ S.filter (fun p => cost T p = δ), c p = 0
  · exact sum_eq_zero fun p hp => by rw [hn p hp,zero_mul]
  push Not at hn
  obtain ⟨p,hp,hc⟩ := hn
  obtain ⟨hp,hpδ⟩ := mem_filter.mp hp
  change cost T p = δ at hpδ
  have hu : cost T (undo (ix p)) = δ := hpδ
  have hc' : co (Rof S c) (ix p) ≠ 0 := by rw [co_eq,show undo (ix p)=p by rfl,if_pos hp];exact hc
  have hh (q) (hq : q ∈ inds A B) (hneq : co (Rof S c) q ≠ 0) :
      cost T (undo (ix p)) ≤ cost T (undo q) := by
    rw [co_eq] at hneq
    rw [hu]
    by_cases h : undo q ∈ S
    · exact (hs _ h).2
    · rw [if_neg h] at hneq;contradiction
  have hz := ht _ _ _ (Rof_natDegree hw) (taylor0 hw hA hB he) _ (hb p hp) hc'
    (by rwa [hu]) hh
  rw [hu] at hz
  let U := S.filter (fun p => cost T p = δ)
  have hsub : U.image ix ⊆ (inds A B).filter (fun p => cost T (undo p) = δ) := by
    intro q hq
    obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
    have hh' := mem_filter.mp hq'
    exact mem_filter.mpr ⟨hb _ hh'.1,hh'.2⟩
  rw [←sum_subset hsub] at hz
  · rw [sum_image (show Set.InjOn ix U from
      (Function.LeftInverse.injective (show Function.LeftInverse undo ix from fun _ => rfl)).injOn)] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro q hq
    rw [co_eq,show undo (ix q)=q by rfl,if_pos (mem_filter.mp hq).1]
  · intro q hq hnot
    have hq' : undo q ∉ S := fun h => hnot (mem_image.mpr
      ⟨undo q,mem_filter.mpr ⟨h,(mem_filter.mp hq).2⟩,rfl⟩)
    rw [co_eq,if_neg hq',zero_mul]

end JSP773.Sym
end
end

/- DBiv -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

abbrev Biv (𝕜 : Type*) [Field 𝕜] := Polynomial (Polynomial 𝕜)

def Wt (P : Biv 𝕜) (μ : 𝕜) (N : ℕ) : Prop := ∀ s, (X - C μ) ^ (N - s) ∣ P.coeff s

lemma Wt_mono {P : Biv 𝕜} {μ : 𝕜} {M N : ℕ} (h : Wt P μ N) (hMN : M ≤ N) : Wt P μ M := fun s =>
  (pow_dvd_pow _ (by omega)).trans (h s)

lemma Wt_zero (P : Biv 𝕜) (μ : 𝕜) : Wt P μ 0 := fun s => by simp

lemma Wt_of_forall_dvd {P : Biv 𝕜} {μ : 𝕜} {N : ℕ} (h : ∀ s, (X - C μ) ^ N ∣ P.coeff s) :
    Wt P μ N := fun s => (pow_dvd_pow _ (by omega)).trans (h s)

lemma Wt_mul {P Q : Biv 𝕜} {μ : 𝕜} {M N : ℕ} (hP : Wt P μ M) (hQ : Wt Q μ N) :
    Wt (P * Q) μ (M + N) := by
  intro s
  rw [coeff_mul]
  refine dvd_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : (X - C μ) ^ (M + N - s) ∣ (X - C μ) ^ ((M - x.1) + (N - x.2)) :=
    pow_dvd_pow _ (by omega)
  exact h1.trans (by rw [pow_add]; exact mul_dvd_mul (hP x.1) (hQ x.2))

lemma Wt_pow {P : Biv 𝕜} {μ : 𝕜} {M : ℕ} (hP : Wt P μ M) : ∀ n, Wt (P ^ n) μ (n * M)
  | 0 => by simpa using Wt_zero _ _
  | (n + 1) => by
    have := Wt_mul (Wt_pow hP n) hP
    rwa [← pow_succ, show n * M + M = (n + 1) * M by ring] at this

lemma Wt_sum {ι : Type*} {s : Finset ι} {f : ι → Biv 𝕜} {μ : 𝕜} {N : ℕ}
    (h : ∀ i ∈ s, Wt (f i) μ N) : Wt (∑ i ∈ s, f i) μ N := by
  intro t
  rw [finsetSum_coeff]
  exact dvd_sum fun i hi => h i hi t

lemma Wt_X_pow (μ : 𝕜) (n : ℕ) : Wt ((X : Biv 𝕜) ^ n) μ n := by
  intro s
  rw [coeff_X_pow]
  by_cases h : s = n
  · subst h; simp
  · rw [if_neg h]; exact dvd_zero _

lemma coeff_X_pow_mul_eq_zero (P : Biv 𝕜) {n s : ℕ} (h : s < n) :
    ((X : Biv 𝕜) ^ n * P).coeff s = 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  exact if_neg (by omega)

variable {S : Type*} [CommRing S] [Algebra 𝕜 S]

def homA (k : ℕ) (p : 𝕜[X]) (α β : S) : S :=
  MvPolynomial.aeval ![α, β] (p.homogenize k)

lemma homA_mul {p q : 𝕜[X]} {k₁ k₂ : ℕ} (hp : p.natDegree ≤ k₁) (hq : q.natDegree ≤ k₂) (α β : S) :
    homA (k₁ + k₂) (p * q) α β = homA k₁ p α β * homA k₂ q α β := by
  simp [homA, homogenize_mul _ _ hp hq]

lemma homA_add (k : ℕ) (p q : 𝕜[X]) (α β : S) :
    homA k (p + q) α β = homA k p α β + homA k q α β := by
  simp [homA]

lemma homA_C_mul (k : ℕ) (c : 𝕜) (p : 𝕜[X]) (α β : S) :
    homA k (C c * p) α β = algebraMap 𝕜 S c * homA k p α β := by
  simp [homA, homogenize_C_mul]

lemma homA_zero (k : ℕ) (α β : S) : homA k (0 : 𝕜[X]) α β = 0 := by simp [homA]

lemma homA_finsum {ι : Type*} (s : Finset ι) (k : ℕ) (p : ι → 𝕜[X]) (α β : S) :
    homA k (∑ i ∈ s, p i) α β = ∑ i ∈ s, homA k (p i) α β := by
  simp [homA, homogenize_finsetSum]

lemma homA_lin (μ : 𝕜) (α β : S) :
    homA 1 (X - C μ) α β = α - algebraMap 𝕜 S μ * β := by
  simp [homA, homogenize_sub, homogenize_X, homogenize_C]

lemma homA_lin_pow (μ : 𝕜) (α β : S) (N : ℕ) :
    homA N ((X - C μ) ^ N) α β = (α - algebraMap 𝕜 S μ * β) ^ N := by
  induction N with
  | zero => simp [homA]
  | succ N ih =>
    rw [pow_succ, homA_mul (natDegree_pow_le.trans (by simp)) (by simp), ih, homA_lin, pow_succ]

lemma homA_factor (μ : 𝕜) {p : 𝕜[X]} {k : ℕ} (hp : p.natDegree ≤ k) (N : ℕ) (α β : S) :
    homA (N + k) ((X - C μ) ^ N * p) α β
      = (α - algebraMap 𝕜 S μ * β) ^ N * homA k p α β := by
  rw [homA_mul (natDegree_pow_le.trans (by simp)) hp, homA_lin_pow]

lemma homA_eq_sum (k : ℕ) (p : 𝕜[X]) (α β : S) :
    homA k p α β
      = ∑ kl ∈ antidiagonal k, algebraMap 𝕜 S (p.coeff kl.1) * α ^ kl.1 * β ^ kl.2 := by
  simp only [homA, homogenize, map_sum, MvPolynomial.aeval_monomial]
  refine sum_congr rfl fun kl _ => ?_
  rw [Finsupp.prod_pow]
  simp [Fin.prod_univ_two, mul_assoc]

end JSP773.DSec1
end
end

/- DOpX -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def bT : Biv 𝕜 := C X

def bu (c : 𝕜) : Biv 𝕜 := X + C (C c)

def dxFam (R : ℕ → ℕ → 𝕜[X]) (Ag A w h : ℕ) (a' b : ℕ) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ r ∈ range (w + 1), C (kX Ag w h a r a' * (R a b).coeff r) * X ^ r

lemma dxFam_natDegree_le (R : ℕ → ℕ → 𝕜[X]) (Ag A w h a' b : ℕ) :
    (dxFam R Ag A w h a' b).natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  rw [mem_range] at hr
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp hr)

def transl (Sh : ℕ → 𝕜[X]) (A w h : ℕ) (c₁ c₂ : 𝕜) : Biv 𝕜 :=
  ∑ a' ∈ range A, X ^ a' * (bu c₁ ^ h * homA w (Sh a') (bT * bu c₁) (bu c₂))

def subtr (Sh : ℕ → 𝕜[X]) (A w h : ℕ) (t₁ : 𝕜) : Biv 𝕜 :=
  ∑ a' ∈ range A, X ^ a' * (bu t₁ ^ (w + h) * C (Sh a'))

def bexp (R : ℕ → ℕ → 𝕜[X]) (Ag A B w h : ℕ) (t₁ t₂ : 𝕜) (b' : ℕ) : Biv 𝕜 :=
  ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
    C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
      (bu (t₁ - (Ag : 𝕜)) ^ (h + r) * bu (t₁ + 1) ^ (w - r + a) - bu t₁ ^ (w + h + a))

private lemma sum4_comm {M : Type*} [AddCommMonoid M] (N₁ N₂ N₃ N₄ : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → M) :
    (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r)
      = ∑ a ∈ range N₃, ∑ b ∈ range N₂, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r := by
  calc (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r)
      = ∑ b ∈ range N₂, ∑ m ∈ range N₁, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r :=
        Finset.sum_comm
    _ = ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ m ∈ range N₁, ∑ r ∈ range N₄, f m b a r :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r :=
        sum_congr rfl fun b _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ range N₃, ∑ b ∈ range N₂, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r :=
        Finset.sum_comm

private lemma coeff_comp_X_add_C {P : 𝕜[X]} {N : ℕ} (hP : P.natDegree < N) (t : 𝕜) (n : ℕ) :
    (P.comp (X + C t)).coeff n = ∑ m ∈ range N, (m.choose n : 𝕜) * t ^ (m - n) * P.coeff m := by
  have hc : P.comp (X + C t) = ∑ m ∈ range N, C (P.coeff m) * (X + C t) ^ m :=
    eval₂_eq_sum_range' (C : 𝕜 →+* 𝕜[X]) hP _
  rw [hc, finsetSum_coeff]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]
  ring

private lemma bu_eq_map (c : 𝕜) : (bu c : Biv 𝕜) = (X + C c : 𝕜[X]).map (C : 𝕜 →+* 𝕜[X]) := by
  simp [bu]

private lemma coeff_bu_term (c₁ c₂ c₃ : 𝕜) (n₁ n₂ n₃ k : ℕ) :
    ((bu c₁ ^ n₁ * bu c₂ ^ n₂ - bu c₃ ^ n₃ : Biv 𝕜)).coeff k
      = C ((((X + C c₁) ^ n₁ * (X + C c₂) ^ n₂ - (X + C c₃) ^ n₃ : 𝕜[X])).coeff k) := by
  simp only [bu_eq_map, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_sub,
    coeff_map]

private lemma xfacSub_comp (Ag w h a r : ℕ) (t₁ : 𝕜) :
    (xfac (𝕜 := 𝕜) Ag w h a r - X ^ (w + h + a)).comp (X + C t₁)
      = (X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
        - (X + C t₁) ^ (w + h + a) := by
  have e1 : (X : 𝕜[X]) + C t₁ - C ((Ag : 𝕜)) = X + C (t₁ - (Ag : 𝕜)) := by
    rw [map_sub]; ring
  have e2 : (X : 𝕜[X]) + C t₁ + C (1 : 𝕜) = X + C (t₁ + 1) := by
    rw [map_add]; ring
  simp only [xfac, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  rw [e1, e2]

private lemma bu_pow_expand (c : 𝕜) {a A : ℕ} (ha : a < A) :
    bu c ^ a = ∑ a' ∈ range A, C (C ((a.choose a' : 𝕜) * c ^ (a - a'))) * (X : Biv 𝕜) ^ a' := by
  simp only [bu]
  rw [add_pow, Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have hm' : a < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt hm']

private lemma algMap_biv (c : 𝕜) : algebraMap 𝕜 (Biv 𝕜) c = C (C c) := by
  simp [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

private lemma C_as_sum (p : 𝕜[X]) {w : ℕ} (hp : p.natDegree ≤ w) :
    (C p : Biv 𝕜) = ∑ r ∈ range (w + 1), C (C (p.coeff r) * X ^ r) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [map_sum]

private lemma transl_aux (R : ℕ → ℕ → 𝕜[X]) (A B w h : ℕ) (t₂ : 𝕜) (b' : ℕ) (c₁ c₂ : 𝕜) :
    transl (fun a' => shift R c₂ t₂ A B a' b') A w h c₁ c₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
            (bu c₁ ^ (h + r) * bu c₂ ^ (w - r + a)) := by
  have hstep : ∀ a' ∈ range A,
      (X : Biv 𝕜) ^ a' * (bu c₁ ^ h * homA w (shift R c₂ t₂ A B a' b') (bT * bu c₁) (bu c₂))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * c₂ ^ (a - a'))) * (X : Biv 𝕜) ^ a' *
              (C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
                (bu c₁ ^ h * homA w (R a b) (bT * bu c₁) (bu c₂))) := by
    intro a' _
    have e : homA w (shift R c₂ t₂ A B a' b') (bT * bu c₁) (bu c₂)
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * c₂ ^ (a - a'))) * C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
              homA w (R a b) (bT * bu c₁) (bu c₂) := by
      simp only [shift]
      rw [homA_finsum]
      refine sum_congr rfl fun a _ => ?_
      rw [homA_finsum]
      refine sum_congr rfl fun b _ => ?_
      rw [homA_C_mul, algMap_biv, map_mul, map_mul]
    rw [e]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [transl]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand c₂ (mem_range.mp ha), homA_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [algMap_biv, Finset.mul_sum, Nat.succ_eq_add_one]
  refine sum_congr rfl fun r _ => ?_
  simp only [bT, map_mul, map_pow, mul_pow]
  ring

private lemma subtr_aux (R : ℕ → ℕ → 𝕜[X]) {A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (b' : ℕ) :
    subtr (fun a' => shift R t₁ t₂ A B a' b') A w h t₁
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
            bu t₁ ^ (w + h + a) := by
  have hstep : ∀ a' ∈ range A,
      (X : Biv 𝕜) ^ a' * (bu t₁ ^ (w + h) * C (shift R t₁ t₂ A B a' b'))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) * (X : Biv 𝕜) ^ a' *
              (C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
                (bu t₁ ^ (w + h) * C (R a b))) := by
    intro a' _
    simp only [shift, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [subtr]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand t₁ (mem_range.mp ha), C_as_sum (R a b) (hR a b)]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [map_mul, map_pow]
  ring

theorem bexp_coeff (R : ℕ → ℕ → 𝕜[X]) {Ag A B w h A'' : ℕ} (hA'' : A + w + h ≤ A'')
    (t₁ t₂ : 𝕜) (a'' b' : ℕ) :
    (bexp R Ag A B w h t₁ t₂ b').coeff a'' = shift (dxFam R Ag A w h) t₁ t₂ A'' B a'' b' := by
  have key : ∀ a ∈ range A, ∀ r ∈ range (w + 1),
      ((((X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
          - (X + C t₁) ^ (w + h + a) : 𝕜[X])).coeff a'')
        = ∑ m ∈ range A'', (m.choose a'' : 𝕜) * t₁ ^ (m - a'') * kX Ag w h a r m := by
    intro a ha r hr
    rw [mem_range] at ha hr
    have hrw : r ≤ w := Nat.lt_succ_iff.mp hr
    have hdeg : (xfac (𝕜 := 𝕜) Ag w h a r - X ^ (w + h + a)).natDegree < A'' := by
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) (show w + h + a < A'' by omega)
      rw [xfac_natDegree hrw, natDegree_X_pow]
      exact le_of_eq (max_self _)
    rw [← xfacSub_comp, coeff_comp_X_add_C hdeg]
    rfl
  have hL : (bexp R Ag A B w h t₁ t₂ b').coeff a''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r
            * ((((X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
                - (X + C t₁) ^ (w + h + a) : 𝕜[X])).coeff a'')) * X ^ r := by
    unfold bexp
    simp only [finsetSum_coeff]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_bu_term]
    simp only [map_mul, map_pow]
    ring
  have hR : shift (dxFam R Ag A w h) t₁ t₂ A'' B a'' b'
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1), ∑ m ∈ range A'',
          C ((m.choose a'' : 𝕜) * t₁ ^ (m - a'') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
            (C (kX Ag w h a r m * (R a b).coeff r) * X ^ r) := by
    unfold shift dxFam
    simp only [Finset.mul_sum]
    exact sum4_comm _ _ _ _ _
  rw [hL, hR]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun r hr => ?_
  rw [key a ha r hr, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow]
  ring

theorem bexp_eq (R : ℕ → ℕ → 𝕜[X]) {Ag A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (b' : ℕ) :
    bexp R Ag A B w h t₁ t₂ b'
      = transl (fun a' => shift R (t₁ + 1) t₂ A B a' b') A w h (t₁ - (Ag : 𝕜)) (t₁ + 1)
        - subtr (fun a' => shift R t₁ t₂ A B a' b') A w h t₁ := by
  rw [transl_aux, subtr_aux R hR]
  simp only [bexp, mul_sub, Finset.sum_sub_distrib]

def dyFam (R : ℕ → ℕ → 𝕜[X]) (Bg B w h : ℕ) (a b' : ℕ) : 𝕜[X] :=
  ∑ b ∈ range B, ∑ r ∈ range (w + 1), C (kY Bg w h b r b' * (R a b).coeff r) * X ^ r

lemma dyFam_natDegree_le (R : ℕ → ℕ → 𝕜[X]) (Bg B w h a b' : ℕ) :
    (dyFam R Bg B w h a b').natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  rw [mem_range] at hr
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp hr)

def translY (Sh : ℕ → 𝕜[X]) (B w h : ℕ) (d₁ d₂ : 𝕜) : Biv 𝕜 :=
  ∑ b' ∈ range B, X ^ b' * (bu d₁ ^ h * homA w (Sh b') (bT * bu d₂) (bu d₁))

def bexpY (R : ℕ → ℕ → 𝕜[X]) (Bg A B w h : ℕ) (t₁ t₂ : 𝕜) (a' : ℕ) : Biv 𝕜 :=
  ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
    C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
      (bu (t₂ - (Bg : 𝕜)) ^ (w + h - r) * bu (t₂ + 1) ^ (r + b) - bu t₂ ^ (w + h + b))

private lemma sum3_comm {M : Type*} [AddCommMonoid M] (N₁ N₂ N₃ : ℕ) (f : ℕ → ℕ → ℕ → M) :
    (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ r ∈ range N₃, f m b r)
      = ∑ b ∈ range N₂, ∑ r ∈ range N₃, ∑ m ∈ range N₁, f m b r := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => Finset.sum_comm

private lemma yfacSub_comp (Bg w h b r : ℕ) (t₂ : 𝕜) :
    (yfac (𝕜 := 𝕜) Bg w h b r - X ^ (w + h + b)).comp (X + C t₂)
      = (X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
        - (X + C t₂) ^ (w + h + b) := by
  have e1 : (X : 𝕜[X]) + C t₂ - C ((Bg : 𝕜)) = X + C (t₂ - (Bg : 𝕜)) := by
    rw [map_sub]; ring
  have e2 : (X : 𝕜[X]) + C t₂ + C (1 : 𝕜) = X + C (t₂ + 1) := by
    rw [map_add]; ring
  simp only [yfac, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  rw [e1, e2]

private lemma translY_aux (R : ℕ → ℕ → 𝕜[X]) (A B w h : ℕ) (t₁ : 𝕜) (a' : ℕ) (d₁ d₂ : 𝕜) :
    translY (fun b' => shift R t₁ d₂ A B a' b') B w h d₁ d₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
            (bu d₁ ^ (w + h - r) * bu d₂ ^ (r + b)) := by
  have hstep : ∀ b' ∈ range B,
      (X : Biv 𝕜) ^ b' * (bu d₁ ^ h * homA w (shift R t₁ d₂ A B a' b') (bT * bu d₂) (bu d₁))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((b.choose b' : 𝕜) * d₂ ^ (b - b'))) * (X : Biv 𝕜) ^ b' *
              (C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) *
                (bu d₁ ^ h * homA w (R a b) (bT * bu d₂) (bu d₁))) := by
    intro b' _
    have e : homA w (shift R t₁ d₂ A B a' b') (bT * bu d₂) (bu d₁)
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) * C (C ((b.choose b' : 𝕜) * d₂ ^ (b - b'))) *
              homA w (R a b) (bT * bu d₂) (bu d₁) := by
      simp only [shift]
      rw [homA_finsum]
      refine sum_congr rfl fun a _ => ?_
      rw [homA_finsum]
      refine sum_congr rfl fun b _ => ?_
      rw [homA_C_mul, algMap_biv, map_mul, map_mul]
    rw [e]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [translY]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand d₂ (mem_range.mp hb), homA_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [algMap_biv, Finset.mul_sum, Nat.succ_eq_add_one]
  refine sum_congr rfl fun r hr => ?_
  have hrw : r ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [show w + h - r = w - r + h from by omega]
  simp only [bT, map_mul, map_pow, mul_pow]
  ring

private lemma subtrY_aux (R : ℕ → ℕ → 𝕜[X]) {A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (a' : ℕ) :
    subtr (fun b' => shift R t₁ t₂ A B a' b') B w h t₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
            bu t₂ ^ (w + h + b) := by
  have hstep : ∀ b' ∈ range B,
      (X : Biv 𝕜) ^ b' * (bu t₂ ^ (w + h) * C (shift R t₁ t₂ A B a' b'))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) * (X : Biv 𝕜) ^ b' *
              (C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) *
                (bu t₂ ^ (w + h) * C (R a b))) := by
    intro b' _
    simp only [shift, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [subtr]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand t₂ (mem_range.mp hb), C_as_sum (R a b) (hR a b)]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [map_mul, map_pow]
  ring

theorem bexpY_coeff (R : ℕ → ℕ → 𝕜[X]) {Bg A B w h B'' : ℕ} (hB'' : B + w + h ≤ B'')
    (t₁ t₂ : 𝕜) (a' b'' : ℕ) :
    (bexpY R Bg A B w h t₁ t₂ a').coeff b'' = shift (dyFam R Bg B w h) t₁ t₂ A B'' a' b'' := by
  have key : ∀ b ∈ range B, ∀ r ∈ range (w + 1),
      ((((X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
          - (X + C t₂) ^ (w + h + b) : 𝕜[X])).coeff b'')
        = ∑ m ∈ range B'', (m.choose b'' : 𝕜) * t₂ ^ (m - b'') * kY Bg w h b r m := by
    intro b hb r hr
    rw [mem_range] at hb hr
    have hrw : r ≤ w + h := by omega
    have hdeg : (yfac (𝕜 := 𝕜) Bg w h b r - X ^ (w + h + b)).natDegree < B'' := by
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) (show w + h + b < B'' by omega)
      rw [yfac_natDegree hrw, natDegree_X_pow]
      exact le_of_eq (max_self _)
    rw [← yfacSub_comp, coeff_comp_X_add_C hdeg]
    rfl
  have hL : (bexpY R Bg A B w h t₁ t₂ a').coeff b''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r
            * ((((X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
                - (X + C t₂) ^ (w + h + b) : 𝕜[X])).coeff b'')) * X ^ r := by
    unfold bexpY
    simp only [finsetSum_coeff]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_bu_term]
    simp only [map_mul, map_pow]
    ring
  have hR : shift (dyFam R Bg B w h) t₁ t₂ A B'' a' b''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1), ∑ m ∈ range B'',
          C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((m.choose b'' : 𝕜) * t₂ ^ (m - b''))) *
            (C (kY Bg w h b r m * (R a b).coeff r) * X ^ r) := by
    unfold shift dyFam
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum3_comm _ _ _ _
  rw [hL, hR]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => sum_congr rfl fun r hr => ?_
  rw [key b hb r hr, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow]
  ring

theorem bexpY_eq (R : ℕ → ℕ → 𝕜[X]) {Bg A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (a' : ℕ) :
    bexpY R Bg A B w h t₁ t₂ a'
      = translY (fun b' => shift R t₁ (t₂ + 1) A B a' b') B w h (t₂ - (Bg : 𝕜)) (t₂ + 1)
        - subtr (fun b' => shift R t₁ t₂ A B a' b') B w h t₂ := by
  rw [translY_aux, subtrY_aux R hR]
  simp only [bexpY, mul_sub, Finset.sum_sub_distrib]

end JSP773.DSec1
end
end

/- DTop -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma dxFam_coeff (R : ℕ → ℕ → 𝕜[X]) (Ag A w h a' b : ℕ) {r : ℕ} (hr : r ≤ w) :
    (dxFam R Ag A w h a' b).coeff r = ∑ a ∈ range A, kX Ag w h a r a' * (R a b).coeff r := by
  unfold dxFam
  rw [finsetSum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [finsetSum_coeff, sum_eq_single r]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro r₁ _ hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hmem

lemma dyFam_coeff (R : ℕ → ℕ → 𝕜[X]) (Bg B w h a b' : ℕ) {r : ℕ} (hr : r ≤ w) :
    (dyFam R Bg B w h a b').coeff r = ∑ b ∈ range B, kY Bg w h b r b' * (R a b).coeff r := by
  unfold dyFam
  rw [finsetSum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [finsetSum_coeff, sum_eq_single r]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro r₁ _ hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hmem

lemma dxFam_top (R : ℕ → ℕ → 𝕜[X]) {Ag A w h a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (haA : a < A) (hvanish : ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0) :
    (dxFam R Ag A w h (w + h + a - 1) b).coeff r
      = (((a : 𝕜) - ((Ag : 𝕜) + 1) * r) + ((w : 𝕜) - h * Ag)) * (R a b).coeff r := by
  rw [dxFam_coeff R Ag A w h _ b hr, sum_eq_single a]
  · rw [kX_next hr (by omega)]
  · intro a₁ ha₁ hne
    rw [mem_range] at ha₁
    rcases Nat.lt_or_ge a a₁ with hgt | hle
    · rw [hvanish a₁ hgt, mul_zero]
    · have h1 : a₁ < a := by omega
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with he | hlt
      · rw [show w + h + a - 1 = w + h + a₁ from by omega, kX_top hr, zero_mul]
      · rw [kX_eq_zero_of_gt hr (by omega), zero_mul]
  · intro hmem
    exact absurd (mem_range.mpr haA) hmem

lemma dyFam_top (R : ℕ → ℕ → 𝕜[X]) {Bg B w h a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hbB : b < B) (hvanish : ∀ b₁, b < b₁ → (R a b₁).coeff r = 0) :
    (dyFam R Bg B w h a (w + h + b - 1)).coeff r
      = (((b : 𝕜) + ((Bg : 𝕜) + 1) * r) - ((w : 𝕜) + h) * Bg) * (R a b).coeff r := by
  rw [dyFam_coeff R Bg B w h a _ hr, sum_eq_single b]
  · rw [kY_next (by omega) (by omega)]
  · intro b₁ hb₁ hne
    rw [mem_range] at hb₁
    rcases Nat.lt_or_ge b b₁ with hgt | hle
    · rw [hvanish b₁ hgt, mul_zero]
    · have h1 : b₁ < b := by omega
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with he | hlt
      · rw [show w + h + b - 1 = w + h + b₁ from by omega, kY_top (by omega), zero_mul]
      · rw [kY_eq_zero_of_gt (by omega) (by omega), zero_mul]
  · intro hmem
    exact absurd (mem_range.mpr hbB) hmem

lemma dx_iter_top {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h)
    {a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hmax : ∀ i, ∀ a₁, a + i * (w + h - 1) < a₁ → (F i a₁ b).coeff r = 0)
    (hA : ∀ i, a + i * (w + h - 1) < A i) :
    ∀ i, (F i (a + i * (w + h - 1)) b).coeff r
      = (∏ t ∈ range i, (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r)
          + ((w : 𝕜) - h * Ag))) * (F 0 a b).coeff r := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : a + (i + 1) * (w + h - 1) = w + h + (a + i * (w + h - 1)) - 1 := by
      rw [add_mul, one_mul]
      omega
    rw [hstep, hF i, dxFam_top (F i) hr hwh (hA i) (hmax i), ih, prod_range_succ]
    have hc : ((a + i * (w + h - 1) : ℕ) : 𝕜) = (a : 𝕜) + i * ((w : 𝕜) + h - 1) := by
      push_cast [Nat.cast_sub hwh]
      ring
    rw [hc]
    ring

lemma dy_iter_top {F : ℕ → ℕ → ℕ → 𝕜[X]} {Bg w h : ℕ} {B : ℕ → ℕ}
    (hF : ∀ j, F (j + 1) = dyFam (F j) Bg (B j) w h)
    {a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hmax : ∀ j, ∀ b₁, b + j * (w + h - 1) < b₁ → (F j a b₁).coeff r = 0)
    (hB : ∀ j, b + j * (w + h - 1) < B j) :
    ∀ j, (F j a (b + j * (w + h - 1))).coeff r
      = (∏ t ∈ range j, (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r)
          - ((w : 𝕜) + h) * Bg)) * (F 0 a b).coeff r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : b + (j + 1) * (w + h - 1) = w + h + (b + j * (w + h - 1)) - 1 := by
      rw [add_mul, one_mul]
      omega
    rw [hstep, hF j, dyFam_top (F j) hr hwh (hB j) (hmax j), ih, prod_range_succ]
    have hc : ((b + j * (w + h - 1) : ℕ) : 𝕜) = (b : 𝕜) + j * ((w : 𝕜) + h - 1) := by
      push_cast [Nat.cast_sub hwh]
      ring
    rw [hc]
    ring

end JSP773.DSec1
end
end

/- DWt -/
section
noncomputable section

namespace JSP773.DSec1
open Polynomial Finset
variable {𝕜 : Type*} [Field 𝕜]

def WtE (P : Biv 𝕜) (μ : 𝕜) (M e : ℕ) : Prop := ∀ s, (X - C μ) ^ (M - e * s) ∣ P.coeff s

lemma WtE_mono {P : Biv 𝕜} {μ : 𝕜} {M N e : ℕ} (h : WtE P μ N e) (hMN : M ≤ N) :
    WtE P μ M e := fun s => (pow_dvd_pow _ (by omega)).trans (h s)

lemma WtE_zero (P : Biv 𝕜) (μ : 𝕜) (e : ℕ) : WtE P μ 0 e := fun s => by simp

lemma WtE_of_Wt {P : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (h : Wt P μ N) (he : 1 ≤ e) :
    WtE P μ N e := by
  intro s
  have hs : s ≤ e * s := Nat.le_mul_of_pos_left s (by omega)
  exact (pow_dvd_pow _ (by omega)).trans (h s)

lemma WtE_mul {P Q : Biv 𝕜} {μ : 𝕜} {M N e : ℕ} (hP : WtE P μ M e) (hQ : WtE Q μ N e) :
    WtE (P * Q) μ (M + N) e := by
  intro s
  rw [coeff_mul]
  refine dvd_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hes : e * s = e * x.1 + e * x.2 := by rw [← Nat.mul_add, hx]
  have h1 : (X - C μ) ^ (M + N - e * s) ∣ (X - C μ) ^ ((M - e * x.1) + (N - e * x.2)) :=
    pow_dvd_pow _ (by omega)
  exact h1.trans (by rw [pow_add]; exact mul_dvd_mul (hP x.1) (hQ x.2))

lemma WtE_pow {P : Biv 𝕜} {μ : 𝕜} {M e : ℕ} (hP : WtE P μ M e) :
    ∀ n, WtE (P ^ n) μ (n * M) e
  | 0 => by simpa using WtE_zero _ _ _
  | (n + 1) => by
    have := WtE_mul (WtE_pow hP n) hP
    rwa [← pow_succ, show n * M + M = (n + 1) * M by ring] at this

lemma WtE_sum {ι : Type*} {s : Finset ι} {f : ι → Biv 𝕜} {μ : 𝕜} {N e : ℕ}
    (h : ∀ i ∈ s, WtE (f i) μ N e) : WtE (∑ i ∈ s, f i) μ N e := by
  intro t
  rw [finsetSum_coeff]
  exact dvd_sum fun i hi => h i hi t

lemma WtE_neg {P : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (h : WtE P μ N e) : WtE (-P) μ N e := by
  intro s
  rw [coeff_neg]
  exact (h s).neg_right

lemma WtE_sub {P Q : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (hP : WtE P μ N e) (hQ : WtE Q μ N e) :
    WtE (P - Q) μ N e := by
  intro s
  rw [coeff_sub]
  exact dvd_sub (hP s) (hQ s)

lemma WtE_C {p : 𝕜[X]} {μ : 𝕜} {M e : ℕ} (h : (X - C μ) ^ M ∣ p) :
    WtE (C p : Biv 𝕜) μ M e := by
  intro s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simpa using h
  · rw [if_neg hs]; exact dvd_zero _

lemma WtE_X_pow_mul {P : Biv 𝕜} {μ : 𝕜} {M e : ℕ} (hP : WtE P μ M e) (n : ℕ) :
    WtE ((X : Biv 𝕜) ^ n * P) μ (M + e * n) e := by
  intro s
  rw [mul_comm ((X : Biv 𝕜) ^ n) P, coeff_mul_X_pow']
  by_cases hs : n ≤ s
  · rw [if_pos hs]
    have hk : e * (s - n) + e * n = e * s := by rw [← Nat.mul_add]; congr 1; omega
    exact (pow_dvd_pow _ (by omega)).trans (hP (s - n))
  · rw [if_neg hs]; exact dvd_zero _

lemma WtE_X_pow (μ : 𝕜) (e n : ℕ) : WtE ((X : Biv 𝕜) ^ n) μ (e * n) e := by
  have := WtE_X_pow_mul (WtE_zero (1 : Biv 𝕜) μ e) n
  rwa [mul_one, zero_add] at this

end JSP773.DSec1
end
end

/- DGridInt -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma prod_range_sub_cast (n : ℕ) :
    ∏ j ∈ range n, ((n : 𝕜) - (j : 𝕜)) = (n.factorial : 𝕜) := by
  have hfac : (n.factorial : 𝕜) = ∏ j ∈ range n, ((j : 𝕜) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial n]
    push_cast
    rfl
  rw [hfac, ← Finset.prod_range_reflect (fun j => (n : 𝕜) - (j : 𝕜)) n]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 : (n - 1 - j) ≤ n := by omega
  have h2 : n - (n - 1 - j) = j + 1 := by omega
  rw [← Nat.cast_sub h1, h2]
  push_cast
  ring

private lemma prod_Ico_sub_cast (k i : ℕ) :
    ∏ i' ∈ Ico (i + 1) k, ((i : 𝕜) - (i' : 𝕜))
      = (-1) ^ (k - 1 - i) * (((k - 1 - i).factorial : ℕ) : 𝕜) := by
  have hk : k - (i + 1) = k - 1 - i := by omega
  rw [Finset.prod_Ico_eq_prod_range (fun i' => ((i : 𝕜) - (i' : 𝕜))) (i + 1) k, hk]
  have hstep : ∀ m ∈ range (k - 1 - i), ((i : 𝕜) - ((i + 1 + m : ℕ) : 𝕜)) = -((m : 𝕜) + 1) := by
    intro m _
    push_cast
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_neg, Finset.card_range]
  congr 1
  have hfac : (((k - 1 - i).factorial : ℕ) : 𝕜) = ∏ j ∈ range (k - 1 - i), ((j : 𝕜) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial (k - 1 - i)]
    push_cast
    rfl
  rw [hfac]

private lemma erase_range_eq (k i : ℕ) (hi : i < k) :
    (range k).erase i = range i ∪ Ico (i + 1) k := by
  ext j
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega

theorem dPg_int (k i : ℕ) (hi : i < k) :
    dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i
      = (-1) ^ (k - 1 - i) * (i.factorial : 𝕜) * ((k - 1 - i).factorial : 𝕜) := by
  have hdisj : Disjoint (range i) (Ico (i + 1) k) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [mem_range] at ha
    rw [mem_Ico] at hb
    omega
  simp only [dPg]
  rw [erase_range_eq k i hi, Finset.prod_union hdisj, prod_range_sub_cast i,
    prod_Ico_sub_cast k i]
  ring

theorem dPg_int_ne_zero (k i : ℕ) (hi : i < k) :
    dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i ≠ 0 := by
  rw [dPg_int k i hi]
  have h1 : ((i.factorial : ℕ) : 𝕜) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
  have h2 : (((k - 1 - i).factorial : ℕ) : 𝕜) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - 1 - i)).ne'
  have h3 : ((-1 : 𝕜)) ^ (k - 1 - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero h3 h1) h2

theorem dPg_int_ratio (k i : ℕ) (hi : i + 1 < k) :
    ((i : 𝕜) - ((k : 𝕜) - 1)) * dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k (i + 1)
      = ((i : 𝕜) + 1) * dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i := by
  have hM : k - 1 - (i + 1) = k - 2 - i := by omega
  have hN : k - 1 - i = (k - 2 - i) + 1 := by omega
  have hkc : (k : 𝕜) = ((k - 2 - i : ℕ) : 𝕜) + (i : 𝕜) + 2 := by
    have h2 : k = (k - 2 - i) + i + 2 := by omega
    rw [show ((k : ℕ) : 𝕜) = (((k - 2 - i) + i + 2 : ℕ) : 𝕜) by rw [← h2]]
    push_cast
    ring
  rw [dPg_int k (i + 1) hi, dPg_int k i (by omega), hM, hN, hkc]
  simp only [Nat.factorial_succ, pow_succ]
  push_cast
  ring

end JSP773.DSec1
end
end
