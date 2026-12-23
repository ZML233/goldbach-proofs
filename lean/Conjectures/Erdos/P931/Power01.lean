import Conjectures.Erdos.P931.Slopes04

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

/- DArith31 -/
section
noncomputable section

namespace JSP773.DSec1

open Finset

theorem hX_of_width {k A₀ s₀ : ℕ} (hk : A₀ + 3 * s₀ + 10 ≤ k) :
    ∀ a : ℕ, a < A₀ → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + s₀ →
      (a : ℤ) + 3 * t - (k : ℤ) * r + 4 - k ≠ 0 := by
  intro a ha r _ t ht h
  have hkr : (0 : ℤ) ≤ (k : ℤ) * r := mul_nonneg (by positivity) (by positivity)
  have h1 : (a : ℤ) + 1 ≤ (A₀ : ℤ) := by exact_mod_cast ha
  have h2 : (t : ℤ) + 1 ≤ 3 + (s₀ : ℤ) := by exact_mod_cast ht
  have h3 : (A₀ : ℤ) + 3 * s₀ + 10 ≤ (k : ℤ) := by exact_mod_cast hk
  linarith

theorem hY_of_width {ℓ B₀ s₀ : ℕ} (hl : B₀ + 3 * s₀ + 10 ≤ ℓ) :
    ∀ b : ℕ, b < B₀ → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + s₀ →
      (b : ℤ) + 3 * t + (ℓ : ℤ) * r - 4 * ℓ + 4 ≠ 0 := by
  intro b hb r hr t ht h
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast hr
  have hl0 : (0 : ℤ) ≤ (ℓ : ℤ) := by positivity
  have hmul : (ℓ : ℤ) * r ≤ 3 * (ℓ : ℤ) := by nlinarith
  have h1 : (b : ℤ) + 1 ≤ (B₀ : ℤ) := by exact_mod_cast hb
  have h2 : (t : ℤ) + 1 ≤ 3 + (s₀ : ℤ) := by exact_mod_cast ht
  have h3 : (B₀ : ℤ) + 3 * s₀ + 10 ≤ (ℓ : ℤ) := by exact_mod_cast hl
  linarith

theorem hX_fails_at_full_width :
    ¬ (∀ a : ℕ, a < 110 → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + 1 →
      (a : ℤ) + 3 * t - (110 : ℤ) * r + 4 - 110 ≠ 0) := by
  intro h
  exact h 106 (by norm_num) 0 (by norm_num) 0 (by norm_num) (by norm_num)

theorem hY_fails_at_full_height :
    ¬ (∀ b : ℕ, b < 100 → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + 1 →
      (b : ℤ) + 3 * t + (112 : ℤ) * r - 4 * 112 + 4 ≠ 0) := by
  intro h
  exact h 99 (by norm_num) 3 (by norm_num) 3 (by norm_num) (by norm_num)

lemma dvd_sub_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {a a' b b' : ℕ}
    (h : (a : ℤ) * m + (b : ℤ) * n = (a' : ℤ) * m + (b' : ℤ) * n) :
    (P : ℤ) ∣ ((a : ℤ) - a') := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hm : (m : ℤ) * ((a : ℤ) - a') = (n : ℤ) * ((b' : ℤ) - b) := by linarith
  have key : (n : ℤ) * ((Q : ℤ) * ((a : ℤ) - a')) = (n : ℤ) * ((P : ℤ) * ((b' : ℤ) - b)) := by
    calc (n : ℤ) * ((Q : ℤ) * ((a : ℤ) - a')) = ((m : ℤ) * P) * ((a : ℤ) - a') := by
          rw [hρ]; ring
      _ = (P : ℤ) * ((m : ℤ) * ((a : ℤ) - a')) := by ring
      _ = (P : ℤ) * ((n : ℤ) * ((b' : ℤ) - b)) := by rw [hm]
      _ = (n : ℤ) * ((P : ℤ) * ((b' : ℤ) - b)) := by ring
  have key' : (Q : ℤ) * ((a : ℤ) - a') = (P : ℤ) * ((b' : ℤ) - b) :=
    mul_left_cancel₀ (ne_of_gt hn0) key
  have hcop : IsCoprime (P : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hPQ
  exact hcop.dvd_of_dvd_mul_left ⟨(b' : ℤ) - b, key'⟩

theorem card_le_of_spacing {A₀ d : ℕ} (hd : 0 < d) {T : Finset (ℕ × ℕ × ℕ)}
    (hA : ∀ z ∈ T, z.1 < A₀) (hinj : Set.InjOn (fun z : ℕ × ℕ × ℕ => z.1) T)
    (hdvd : ∀ z ∈ T, ∀ z' ∈ T, (d : ℤ) ∣ ((z.1 : ℤ) - (z'.1 : ℤ))) :
    T.card ≤ (A₀ - 1) / d + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with hempty | hTne
  · simp [hempty]
  · set S := T.image (fun z : ℕ × ℕ × ℕ => z.1) with hS
    have hSne : S.Nonempty := hTne.image _
    have hcard : T.card = S.card := (Finset.card_image_of_injOn hinj).symm
    have hcong : ∀ a ∈ S, ∀ a' ∈ S, a % d = a' % d := by
      intro a ha a' ha'
      rw [hS, Finset.mem_image] at ha ha'
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨z', hz', rfl⟩ := ha'
      exact (Nat.modEq_iff_dvd.2 (hdvd z hz z' hz')).symm
    have hmax := le_max_of_congruent (d := d) hSne hcong
    have hlt : S.max' hSne ≤ A₀ - 1 := by
      obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (S.max'_mem hSne)
      have := hA z hz
      omega
    have hmain : (S.card - 1) * d ≤ A₀ - 1 := by
      rw [Nat.mul_comm]; exact le_trans hmax hlt
    rw [hcard]
    exact Nat.sub_le_iff_le_add.1 ((Nat.le_div_iff_mul_le hd).2 hmain)

theorem slice_data {k ℓ m n A₀ B₀ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {E r : ℕ}
    {T : Finset (ℕ × ℕ × ℕ)}
    (hsub : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E) :
    (∀ z ∈ T, z.1 < A₀) ∧ Set.InjOn (fun z : ℕ × ℕ × ℕ => z.1) T ∧
      (∀ z ∈ T, ∀ z' ∈ T,
        (z.1 : ℤ) * m + (z.2.1 : ℤ) * n = (z'.1 : ℤ) * m + (z'.2.1 : ℤ) * n) := by
  have hw : ∀ z ∈ T, ∀ z' ∈ T,
      (z.1 : ℤ) * m + (z.2.1 : ℤ) * n = (z'.1 : ℤ) * m + (z'.2.1 : ℤ) * n := by
    intro z hz z' hz'
    refine weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := 3) hm hn
      (hsub z hz).1.2.2 (hsub z' hz').1.2.2 ?_ ?_
    · rw [(hsub z hz).2.1, (hsub z' hz').2.1]
    · rw [(hsub z hz).2.2, (hsub z' hz').2.2]
  refine ⟨fun z hz => (hsub z hz).1.1, ?_, hw⟩
  intro z hz z' hz' hzz
  simp only [Finset.mem_coe] at hz hz'
  simp only at hzz
  have h := hw z hz z' hz'
  rw [hzz] at h
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hb : (z.2.1 : ℤ) = (z'.2.1 : ℤ) :=
    mul_right_cancel₀ (ne_of_gt hn0) (by linarith : (z.2.1 : ℤ) * n = (z'.2.1 : ℤ) * n)
  have hb' : z.2.1 = z'.2.1 := by exact_mod_cast hb
  have hr' : z.2.2 = z'.2.2 := by rw [(hsub z hz).2.1, (hsub z' hz').2.1]
  obtain ⟨a, b, c⟩ := z
  obtain ⟨a', b', c'⟩ := z'
  simp only [Prod.mk.injEq]
  exact ⟨hzz, hb', hr'⟩

theorem slice_card_le_sub {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E) :
    T.card ≤ (A₀ - 1) / P + 1 := by
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  exact card_le_of_spacing hP hA hinj
    (fun z hz z' hz' => dvd_sub_of_weight_eq hn hPQ hρ (hw z hz z' hz'))

theorem slice_card_le_sub_parity {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q)
    {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hpar : ∀ z ∈ T, ∀ z' ∈ T, z.1 % 2 = z'.1 % 2) :
    T.card ≤ (A₀ - 1) / (2 * P) + 1 := by
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  refine card_le_of_spacing (by omega) hA hinj (fun z hz z' hz' => ?_)
  have h2 : ((2 : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z.1 z'.1 := hpar z hz z' hz'
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hPd : ((P : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) :=
    dvd_sub_of_weight_eq hn hPQ hρ (hw z hz z' hz')
  have hcop : IsCoprime (2 : ℤ) (P : ℤ) := by
    have : IsCoprime ((2 : ℕ) : ℤ) ((P : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hodd
    simpa using this
  have := hcop.mul_dvd h2 hPd
  push_cast
  exact this

theorem mem_slice_box {k ℓ m n A₀ B₀ E r : ℕ} {z : ℕ × ℕ × ℕ}
    (hz : z ∈ (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)) :
    (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E := by
  classical
  rw [Finset.mem_filter] at hz
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
  have h5 := Finset.mem_range.1 h4
  exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.1, hz.2.2⟩

theorem slice_card_le {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / P + 1 :=
  slice_card_le_sub (E := E) (r := r) hm hn hP hPQ hρ (fun _ hz => mem_slice_box hz)

theorem slice_card_le_coprime {k ℓ m n A₀ B₀ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hco : Nat.Coprime n m) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / n + 1 :=
  slice_card_le hm hn (by omega) hco (by ring) E r

theorem slice_card_le_parity {k ℓ m n A₀ B₀ P Q u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => (z.1 + (k - 1) * z.2.2) % 2 = u % 2 ∧ z.2.2 = r ∧
          expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / (2 * P) + 1 := by
  classical
  refine slice_card_le_sub_parity (k := k) (ℓ := ℓ) (A₀ := A₀) (B₀ := B₀) (E := E) (r := r)
    hm hn hP hodd hPQ hρ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    have h5 := Finset.mem_range.1 h4
    exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.2.1, hz.2.2.2⟩
  · intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have er : z.2.2 = z'.2.2 := by rw [hz.2.2.1, hz'.2.2.1]
    have e1 := hz.2.1
    have e2 := hz'.2.1
    rw [er] at e1
    omega

theorem slice_card_le_clsX {k ℓ m n A₀ B₀ P Q u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => clsX k z = u ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card
      ≤ (A₀ - 1) / (2 * P) + 1 := by
  classical
  refine slice_card_le_sub_parity (k := k) (ℓ := ℓ) (A₀ := A₀) (B₀ := B₀) (E := E) (r := r)
    hm hn hP hodd hPQ hρ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    have h5 := Finset.mem_range.1 h4
    exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.2.1, hz.2.2.2⟩
  · intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have er : z.2.2 = z'.2.2 := by rw [hz.2.2.1, hz'.2.2.1]
    have e1 := hz.2.1
    have e2 := hz'.2.1
    simp only [clsX] at e1 e2
    rw [er] at e1
    omega

lemma int_cut_of_real {m n P : ℕ} (hm : 0 < m) (hP : 0 < P) {Dm E : ℤ} {a b : ℕ}
    (h : (1 + 3 / (2 * (P : ℝ))) * a + ((n : ℝ) / m) * b < ((Dm - E : ℤ) : ℝ) / m) :
    (m : ℤ) * a + (n : ℤ) * b + E < Dm := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP' : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hmul := mul_lt_mul_of_pos_left h hm'
  have e1 : (m : ℝ) * ((1 + 3 / (2 * (P : ℝ))) * a + ((n : ℝ) / m) * b)
      = (m : ℝ) * a + (n : ℝ) * b + 3 * (m : ℝ) * a / (2 * P) := by
    field_simp; ring
  have e2 : (m : ℝ) * (((Dm - E : ℤ) : ℝ) / m) = ((Dm - E : ℤ) : ℝ) := by field_simp
  rw [e1, e2] at hmul
  have hpos : (0 : ℝ) ≤ 3 * (m : ℝ) * a / (2 * P) := by positivity
  have key : (m : ℤ) * a + (n : ℤ) * b < Dm - E := by
    have hR : (((m : ℤ) * a + (n : ℤ) * b : ℤ) : ℝ) < ((Dm - E : ℤ) : ℝ) := by
      push_cast; push_cast at hmul; linarith
    exact_mod_cast hR
  linarith

theorem hcut_of_cut {k ℓ m n s₀ : ℕ} (hmn : m ≤ n) {Sset : Finset (ℕ × ℕ × ℕ)}
    (hc : ∀ z ∈ Sset, (m : ℤ) * z.1 + (n : ℤ) * z.2.1 + 3 * (2 + (s₀ : ℤ)) * n
      < DmR k ℓ m n z.2.2) :
    ∀ z ∈ Sset, ∀ i j : ℕ, i + j + 1 ≤ 3 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 z := by
  intro z hz i j hij
  have h := hc z hz
  have hs : slack k ℓ m n 3 1 1 z
      = DmR k ℓ m n z.2.2 - (m : ℤ) * z.1 - (n : ℤ) * z.2.1 := slack_three k ℓ m n z.1 z.2.1 z.2.2
  have hmn' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  have hij' : (i : ℤ) + (j : ℤ) ≤ 2 + (s₀ : ℤ) := by
    have : i + j ≤ 2 + s₀ := by omega
    exact_mod_cast this
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  rw [hs]
  push_cast
  nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hmn'), mul_nonneg hn0 (sub_nonneg.mpr hij')]

theorem hcut_of_cut_row {k ℓ m n s₀ : ℕ} {Sset : Finset (ℕ × ℕ × ℕ)}
    (hc : ∀ z ∈ Sset, (m : ℤ) * z.1 + (n : ℤ) * z.2.1 + (9 * (n : ℤ) + 3 * (2 + (s₀ : ℤ)) * m)
      < DmR k ℓ m n z.2.2) :
    ∀ z ∈ Sset, ∀ i j : ℕ, j ≤ 3 → i + j + 1 ≤ 3 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 z := by
  intro z hz i j hj hij
  have h := hc z hz
  have hs : slack k ℓ m n 3 1 1 z
      = DmR k ℓ m n z.2.2 - (m : ℤ) * z.1 - (n : ℤ) * z.2.1 := slack_three k ℓ m n z.1 z.2.1 z.2.2
  have hj' : (j : ℤ) ≤ 3 := by exact_mod_cast hj
  have hi' : (i : ℤ) ≤ 2 + (s₀ : ℤ) := by
    have : i ≤ 2 + s₀ := by omega
    exact_mod_cast this
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  rw [hs]
  push_cast
  nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hi'), mul_nonneg hn0 (sub_nonneg.mpr hj')]

lemma margin_cut_iff {k ℓ m n a b r : ℕ} {C : ℤ} :
    C < slack k ℓ m n 3 1 1 (a, b, r) ↔ (m : ℤ) * a + (n : ℤ) * b + C < DmR k ℓ m n r := by
  rw [slack_three]
  omega

end JSP773.DSec1

end
end

/- DClip31 -/
section
noncomputable section

namespace JSP773.DClip

open Finset JSP773.DSec1

private lemma sum_range_cast' (m : ℕ) : ∑ a ∈ range m, (a : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_max_sub_eq {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    ∑ a ∈ range Na, max (S - α * a) 0
      = (min Na ⌈S / α⌉₊ : ℕ) * S
        - α * ((min Na ⌈S / α⌉₊ : ℕ) * ((min Na ⌈S / α⌉₊ : ℕ) - 1) / 2) := by
  classical
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hMNa : M ≤ Na := Nat.min_le_left _ _
  have hsplit : ∑ a ∈ range Na, max (S - α * a) 0
      = (∑ a ∈ Ico 0 M, max (S - α * a) 0) + ∑ a ∈ Ico M Na, max (S - α * a) 0 := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le M) hMNa, Finset.range_eq_Ico]
  have hzero : ∑ a ∈ Ico M Na, max (S - α * a) 0 = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hce : ⌈S / α⌉₊ ≤ a := by omega
    have h1 : S / α ≤ (a : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hce)
    have h2 : S ≤ α * a := by rw [div_le_iff₀ hα] at h1; linarith
    exact max_eq_right (by linarith)
  have hpos : ∑ a ∈ Ico 0 M, max (S - α * a) 0 = ∑ a ∈ range M, (S - α * a) := by
    rw [← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hca : a < ⌈S / α⌉₊ := lt_of_lt_of_le ha (Nat.min_le_right _ _)
    have h1 : (a : ℝ) < S / α := Nat.lt_ceil.1 hca
    have h2 : α * a < S := by rw [lt_div_iff₀ hα] at h1; linarith
    exact max_eq_left (by linarith)
  rw [hsplit, hzero, hpos, add_zero, Finset.sum_sub_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast']

lemma sum_max_lower {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 ≤ 2 * α * ∑ a ∈ range Na, max (S - α * a) 0 := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * Na := by positivity
      linarith
    rw [hM0, h1, h2]; norm_num
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2]
      nlinarith [sq_nonneg (α * (M : ℝ) - S)]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2]
      nlinarith [mul_nonneg (mul_nonneg hα.le hα.le) hNa0]

lemma sum_max_upper {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    2 * α * ∑ a ∈ range Na, max (S - α * a) 0
      ≤ max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 + 2 * α * (max S 0 + α) := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * Na := by positivity
      linarith
    rw [hM0, h1, h2]
    have : (0 : ℝ) < α * α := mul_pos hα hα
    norm_num
    nlinarith
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2]
      nlinarith [sq_nonneg (α * (M : ℝ) - S), mul_pos hα hα]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2]
      nlinarith [mul_lt_mul_of_pos_left hNa hα, mul_pos hα hα]

lemma le_card_fibre_clip {ρ : ℝ} (hρ : 0 < ρ) (c T : ℝ) (Nb : ℕ) :
    (max (T - c) 0 - max (T - c - ρ * Nb) 0) / ρ
      ≤ (((range Nb).filter (fun b : ℕ => c + ρ * b < T)).card : ℝ) := by
  classical
  set M : ℕ := min Nb ⌈(T - c) / ρ⌉₊ with hM
  have hsub : range M ⊆ (range Nb).filter (fun b : ℕ => c + ρ * b < T) := by
    intro b hb
    rw [mem_range] at hb
    have hbNb : b < Nb := lt_of_lt_of_le hb (Nat.min_le_left _ _)
    have hbc : b < ⌈(T - c) / ρ⌉₊ := lt_of_lt_of_le hb (Nat.min_le_right _ _)
    have h1 : (b : ℝ) < (T - c) / ρ := Nat.lt_ceil.1 hbc
    have h2 : ρ * b < T - c := by rw [lt_div_iff₀' hρ] at h1; linarith
    exact mem_filter.2 ⟨mem_range.2 hbNb, by linarith⟩
  have hcard : (M : ℝ) ≤ (((range Nb).filter (fun b : ℕ => c + ρ * b < T)).card : ℝ) := by
    have := card_le_card hsub
    rw [card_range] at this
    exact_mod_cast this
  refine le_trans ?_ hcard
  rcases le_or_gt (T - c) 0 with hT | hT
  · have h1 : max (T - c) 0 = 0 := max_eq_right hT
    have h2 : max (T - c - ρ * Nb) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ ρ * Nb := by positivity
      linarith
    rw [h1, h2]
    simp [Nat.cast_nonneg]
  · have h1 : max (T - c) 0 = T - c := max_eq_left hT.le
    rcases le_or_gt (T - c) (ρ * Nb) with hfit | hfit
    ·
      have hMe : M = ⌈(T - c) / ρ⌉₊ := by
        have : ⌈(T - c) / ρ⌉₊ ≤ Nb := Nat.ceil_le.2 (by rw [div_le_iff₀ hρ]; linarith)
        omega
      have h2 : max (T - c - ρ * Nb) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2, sub_zero, div_le_iff₀ hρ, hMe]
      have := Nat.le_ceil ((T - c) / ρ)
      rw [div_le_iff₀ hρ] at this
      linarith
    ·
      have hMe : M = Nb := by
        have : Nb < ⌈(T - c) / ρ⌉₊ := by
          refine Nat.lt_ceil.2 ?_
          rw [lt_div_iff₀ hρ]; linarith
        omega
      have h2 : max (T - c - ρ * Nb) 0 = T - c - ρ * Nb := max_eq_left (by linarith)
      rw [h1, h2, hMe]
      have : T - c - (T - c - ρ * Nb) = ρ * Nb := by ring
      rw [this, mul_comm, mul_div_assoc, div_self (ne_of_gt hρ), mul_one]

lemma card_cutPts_eq_sum {α ρ T : ℝ} (Na Nb : ℕ) :
    (cutPts α ρ T Na Nb).card
      = ∑ a ∈ range Na, ((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card := by
  classical
  rw [cutPts, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

theorem card_cutPts_ge_clip {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (Na Nb : ℕ) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2 - max (T - ρ * Nb) 0 ^ 2
        + max (T - α * Na - ρ * Nb) 0 ^ 2) / (2 * α * ρ)
        - (max (T - ρ * Nb) 0 + α) / ρ
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
  classical
  have hfib : ∀ a ∈ range Na,
      (max (T - α * a) 0 - max ((T - ρ * Nb) - α * a) 0) / ρ
        ≤ (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
    intro a _
    have h := le_card_fibre_clip hρ (α * a) T Nb
    have e : T - α * a - ρ * Nb = (T - ρ * Nb) - α * a := by ring
    rwa [e] at h
  have hsum : ∑ a ∈ range Na, (max (T - α * a) 0 - max ((T - ρ * Nb) - α * a) 0) / ρ
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
    rw [card_cutPts_eq_sum]
    push_cast
    exact Finset.sum_le_sum hfib
  refine le_trans ?_ hsum
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hL := sum_max_lower hα T Na
  have hU := sum_max_upper hα (T - ρ * Nb) Na
  have e2 : T - α * (Na : ℝ) - ρ * (Nb : ℕ) = T - ρ * (Nb : ℕ) - α * (Na : ℝ) := by ring
  rw [e2, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) hρ]
  have hC : max T 0 ^ 2 - max (T - α * (Na : ℝ)) 0 ^ 2 - max (T - ρ * (Nb : ℕ)) 0 ^ 2
        + max (T - ρ * (Nb : ℕ) - α * (Na : ℝ)) 0 ^ 2
      ≤ 2 * α * ((∑ a ∈ range Na, max (T - α * a) 0
          - ∑ a ∈ range Na, max (T - ρ * (Nb : ℕ) - α * a) 0)
        + (max (T - ρ * (Nb : ℕ)) 0 + α)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hC hρ.le]

lemma sum_max_lower_slack {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 + α * min (max S 0) (α * Na)
      ≤ 2 * α * ∑ a ∈ range Na, max (S - α * a) 0 := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  have hαNa : (0 : ℝ) ≤ α * Na := by positivity
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
    rw [hM0, h1, h2, min_eq_left hαNa]
    norm_num
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2, min_eq_left hNa]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α * (M : ℝ) - S)
        (by linarith : (0:ℝ) ≤ α - (α * (M : ℝ) - S))]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2, min_eq_right hNa.le]
      nlinarith

lemma card_cutPts_ge_clipX {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) {Na Nb : ℕ}
    (hNb : T ≤ ρ * Nb) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2 + α * min (max T 0) (α * Na)) / (2 * α * ρ)
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
  classical
  have hfib : ∀ a ∈ range Na, max (T - α * a) 0 / ρ
      ≤ (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
    intro a _
    have h := le_card_fibre_clip hρ (α * a) T Nb
    have hz : max (T - α * a - ρ * Nb) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * (a : ℝ) := by positivity
      linarith
    rwa [hz, sub_zero] at h
  have hsum : ∑ a ∈ range Na, max (T - α * a) 0 / ρ ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
    rw [card_cutPts_eq_sum]
    push_cast
    exact Finset.sum_le_sum hfib
  refine le_trans ?_ hsum
  rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hρ]
  have h := sum_max_lower_slack hα T Na
  nlinarith [mul_le_mul_of_nonneg_right h hρ.le, hρ, hα]

lemma card_cutPts_gt_clipX {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) {Na Nb : ℕ}
    (hNb : T ≤ ρ * Nb) (hT : 0 < T) (hNa : 0 < Na) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2) / (2 * α * ρ)
      < ((cutPts α ρ T Na Nb).card : ℝ) := by
  refine lt_of_lt_of_le ?_ (card_cutPts_ge_clipX hα hρ hNb)
  have hNaR : (0 : ℝ) < Na := by exact_mod_cast hNa
  have hmin : 0 < min (max T 0) (α * Na) := by
    refine lt_min ?_ (by positivity)
    rw [max_eq_left hT.le]; exact hT
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  rw [div_lt_div_iff_of_pos_right hd]
  nlinarith [mul_pos hα hmin]

lemma tangent_clip {M c x : ℝ} (hM : 0 ≤ M) (hMc : M ≤ c) :
    2 * M * x - M ^ 2 ≤ max x 0 ^ 2 - max (x - c) 0 ^ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · have h1 : max x 0 = 0 := max_eq_right hx
    have h2 : max (x - c) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2]
    nlinarith
  · have h1 : max x 0 = x := max_eq_left hx.le
    rcases le_or_gt x c with hxc | hxc
    · have h2 : max (x - c) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2]
      nlinarith [sq_nonneg (x - M)]
    · have h2 : max (x - c) 0 = x - c := max_eq_left (by linarith)
      rw [h1, h2]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c - M) (by linarith : (0:ℝ) ≤ 2*x - c - M)]

lemma clip_sum_four {c M : ℝ} {T : Fin 4 → ℝ} (hM : 0 ≤ M) (hMc : M ≤ c)
    (hs : 4 * M = ∑ r, T r) :
    4 * M ^ 2 ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2) := by
  have h : ∀ r : Fin 4, 2 * M * T r - M ^ 2 ≤ max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2 :=
    fun r => tangent_clip hM hMc
  have hsum : ∑ r : Fin 4, (2 * M * T r - M ^ 2)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2) :=
    Finset.sum_le_sum fun r _ => h r
  have he : ∑ r : Fin 4, (2 * M * T r - M ^ 2) = 2 * M * (∑ r, T r) - 4 * M ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_fin]
  rw [he, ← hs] at hsum
  nlinarith [hsum]

theorem kl_lt_card_cutMons_clip {p q : ℝ} {k' ℓ' : ℕ} {ρ α : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < (k' : ℝ)) (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ (k' : ℝ) - 3) (hl12 : 0 ≤ (ℓ' : ℝ) - 12) (hkρ : ρ * ((ℓ' : ℝ) - 12) ≤ (k' : ℝ))
    (h9 : 48 * p + 12 * q + 3 * (ℓ' : ℝ) ≤ 2 * p * (ℓ' : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ))
    (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa0 : 0 < Na)
    (hMc : (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ) / 2 ≤ α * Na)
    (hNb : ∀ r, T r ≤ ρ * Nb) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  set M : ℝ := (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ) / 2 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; linarith [hk3, mul_nonneg hl12 hρ.le]
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  obtain ⟨r₀, -, hr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset (Fin 4)), 0 < T r₀ := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.sum_nonpos fun r hr => hcon r hr) (not_le.2 hTpos)
  have hstep1 : (k' : ℝ) * ℓ' ≤ (2 * M) ^ 2 / (2 * α * ρ) := by
    have := kl_le_area (p := p) (q := q) (k := (k' : ℝ)) (l := (ℓ' : ℝ)) hp hq hk hρdef hαdef hkρ h9
    have he : ((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ = 2 * M := by rw [hMdef]; ring
    rwa [he] at this
  have hstep2 : (2 * M) ^ 2 / (2 * α * ρ)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ) := by
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hd]
    have := clip_sum_four (c := α * Na) (M := M) (T := T) hM0 hMc (by rw [hT, hMdef]; ring)
    nlinarith [this]
  have hstep3 : ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ)
      < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · exact le_trans (by
        rw [div_le_div_iff_of_pos_right hd]
        have : (0 : ℝ) ≤ α * min (max (T r) 0) (α * Na) := by
          refine mul_nonneg hα.le (le_min (le_max_right _ _) ?_)
          positivity
        linarith) (card_cutPts_ge_clipX hα hρ (hNb r))
    · exact card_cutPts_gt_clipX hα hρ (hNb r₀) hr₀ hNa0
  have hfin : ((k' * ℓ' : ℕ) : ℝ) < ((∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card : ℕ) : ℝ) := by
    push_cast
    linarith [hstep1, hstep2, hstep3]
  rw [card_cutMons]
  exact_mod_cast hfin

theorem card_cutPts_ge_clip_of_fits {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    max T 0 ^ 2 / (2 * α * ρ) ≤ ((cutPts α ρ T Na Nb).card : ℝ) :=
  card_cutPts_ge_area hα hρ hNa hNb

end JSP773.DClip
end
end

/- DFinal31 -/
section
noncomputable section

namespace JSP773.DFinal

open Finset Polynomial JSP773.DSec1 JSP773.DClip

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma mem_cutMons_cut {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ cutMons α ρ T Na Nb) :
    ∃ r : Fin 4, (r : ℕ) = p.2.2 ∧ α * p.1 + ρ * p.2.1 < T r := by
  classical
  rw [cutMons, Finset.mem_biUnion] at hp
  obtain ⟨r, -, hr⟩ := hp
  rw [Finset.mem_image] at hr
  obtain ⟨z, hz, hzp⟩ := hr
  rw [cutPts, Finset.mem_filter] at hz
  refine ⟨r, ?_, ?_⟩
  · subst hzp; rfl
  · subst hzp; exact hz.2

theorem hcut_of_cutMons {k ℓ m n Na Nb : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hα : 1 ≤ α) (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + 1 →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt i j _ hij
  obtain ⟨r, hrval, hcut⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm

  have hijr : i + j ≤ pt.2.2 := by omega
  have hexp : i * 3 * m + j * 3 * n ≤ pt.2.2 * 3 * n := by
    have h1 : i * 3 * m ≤ i * 3 * n := Nat.mul_le_mul_left _ hmn
    have h2 : i * 3 * n + j * 3 * n = (i + j) * 3 * n := by ring
    have h3 : (i + j) * 3 * n ≤ pt.2.2 * 3 * n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hijr)
    omega

  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ := by
    have := (hTle r)
    rw [hrval] at this
    linarith
  have ha0 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg _
  have hαa : (pt.1 : ℝ) ≤ α * pt.1 := by nlinarith
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (pt.2.2 : ℝ) * n
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ)
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ) := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]

  have hZ : ((m * pt.1 + n * pt.2.1 + pt.2.2 * 3 * n : ℕ) : ℤ) < DmR k ℓ m n pt.2.2 := by
    have : ((m * pt.1 + n * pt.2.1 + pt.2.2 * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hexpZ : ((i * 3 * m + j * 3 * n : ℕ) : ℤ) ≤ ((pt.2.2 * 3 * n : ℕ) : ℤ) := by
    exact_mod_cast hexp
  push_cast at hZ hexpZ ⊢
  linarith

theorem hslice_of_narrow {k ℓ m n Na Nb P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (hNaP : Na ≤ P) (E r : ℕ) :
    ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ 1 := by
  have h := slice_card_le (k := k) (ℓ := ℓ) (A₀ := Na) (B₀ := Nb) hm hn hP hPQ hρ E r
  have hz : (Na - 1) / P = 0 := Nat.div_eq_of_lt (by omega)
  rw [hz] at h
  exact h

private lemma narrow_arith {k ℓ m n pn qn : ℕ}
    (hn : 1 ≤ n) (hqp : qn < pn) (hlk : ℓ ≤ k)
    (hkpos : 0 < k) (hppos : 0 < pn)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hlong : (k - 1) * n < k * m) :
    m < n ∧ k < pn ∧ (pn : ℤ) * ((ℓ : ℤ) - 12) ≤ (k : ℤ) * qn := by

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]
      nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this

  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub h1]; ring
  have hlongZ : ((k : ℤ) - 1) * n < (k : ℤ) * m := by
    have : ((k - 1 : ℕ) : ℤ) * n < (k : ℤ) * m := by exact_mod_cast hlong
    rwa [hk1] at this
  have key2 : ((k : ℤ) - 1) * pn < (k : ℤ) * qn := by
    have e1 : (k : ℤ) * ((m : ℤ) * pn) = (k : ℤ) * ((n : ℤ) * qn) := by rw [hrho]
    have h1 : (((k : ℤ) - 1) * n) * pn < ((k : ℤ) * m) * pn :=
      mul_lt_mul_of_pos_right hlongZ hpZ
    have key : (((k : ℤ) - 1) * pn) * n < ((k : ℤ) * qn) * n := by nlinarith [h1, e1]
    nlinarith [key, hnZ]

  have hkp : k < pn := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (k : ℤ) * qn ≤ (k : ℤ) * ((pn : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    have : (k : ℤ) < pn := by nlinarith [key2, hmul]
    exact_mod_cast this

  have hkρZ : (pn : ℤ) * ((ℓ : ℤ) - 12) ≤ (k : ℤ) * qn := by
    have hlkZ : (ℓ : ℤ) - 12 ≤ (k : ℤ) - 1 := by
      have : (ℓ : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
      linarith
    nlinarith [key2, hpZ, hlkZ]
  exact ⟨hmn, hkp, hkρZ⟩

theorem excluded_of_108_all_k [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hlong : (k - 1) * g.natDegree < k * f.natDegree) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  obtain ⟨hmn, hkp, hkρZ⟩ := narrow_arith hn hqp hlk hkpos hppos hrho hlong

  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by rw [hαdef]; have : (0:ℝ) < 3 / (2 * pn) := by positivity
                               linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_le_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 12) ≤ (k : ℝ) * (qn : ℝ) := by exact_mod_cast hkρZ
    linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  set Nb : ℕ := (Finset.univ.sup fun r : Fin 4 => ⌈T r / ρ⌉₊) + 1 with hNbdef
  have hNb0 : 0 < Nb := by rw [hNbdef]; omega
  have hNbge : ∀ r : Fin 4, T r ≤ ρ * Nb := by
    intro r
    have hceil : ⌈T r / ρ⌉₊ ≤ Nb := by
      refine le_trans (Finset.le_sup (f := fun r : Fin 4 => ⌈T r / ρ⌉₊) (Finset.mem_univ r)) ?_
      rw [hNbdef]; omega
    calc T r ≤ ρ * (⌈T r / ρ⌉₊ : ℝ) := le_mul_ceil hρpos
      _ ≤ ρ * (Nb : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hρpos.le
          exact_mod_cast hceil

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hkR : (0 : ℝ) < (k : ℝ) := by linarith
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108

  have hMc : (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) / 2 ≤ α * (k : ℝ) := by
    have h1 : ((ℓ : ℝ) - 12) * ρ ≤ (k : ℝ) := by linarith [hkρ]
    nlinarith
  have hgt : k * ℓ < (cutMons α ρ T k Nb).card := by
    refine kl_lt_card_cutMons_clip (p := (pn : ℝ)) (q := (qn : ℝ)) hpR hqR hkR hρdef hαdef
      hk3 hl12 ?_ h9 hT hTpos hkpos ?_ hNbge
    · linarith [hkρ]
    · exact_mod_cast hMc

  exact excluded_of_cut_count (s₀ := 1) hf hg hcA hcB hAg hBg hlone hkpos hNb0 le_rfl hgt
    (by omega)
    (fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho (by omega) E r)
    (hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl))

end JSP773.DFinal
end
end

/- DThm31 -/
section
namespace JSP773.DThm

open Finset Polynomial JSP773.DSec1 JSP773.DFinal

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma DmR_div {k ℓ m n : ℕ} {ρ : ℝ} (hm : 0 < m) (hρmn : ρ = (n : ℝ) / m) (r : ℕ) :
    ((DmR k ℓ m n r : ℤ) : ℝ) / m
      = ((r : ℝ) - 1) * ((k : ℝ) - 1) + ρ * (2 - (r : ℝ)) * ((ℓ : ℝ) - 1) - 1 - ρ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
  simp only [DmR]
  push_cast
  rw [hρmn]
  field_simp

lemma T_bounds {k ℓ m n : ℕ} {ρ : ℝ} (hm : 0 < m) (hρmn : ρ = (n : ℝ) / m) (hρpos : 0 < ρ)
    (hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ)) (hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ)) (r : Fin 4) :
    ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ ≤ (k : ℝ)
      ∧ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ ≤ ρ * (ℓ : ℝ) := by
  have key := DmR_div (k := k) (ℓ := ℓ) (m := m) (n := n) hm hρmn (r : ℕ)
  fin_cases r <;> rw [key] <;> push_cast <;>
    exact ⟨by nlinarith [hρpos, hL, hU], by nlinarith [hρpos, hL, hU]⟩

theorem excluded_of_cond1_narrow [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)

    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)

    (hkp : k ≤ pn) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]

  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108

  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1

  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this

  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108 (s₀ := 1) (Na := k) (Nb := ℓ) hf hg hcA hcB hAg hBg hlone
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    (by omega) ?_ ?_
  · exact fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho hkp E r
  · exact hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)

namespace Shift

open JSP773.DClip

theorem hcut_of_cutMons_shift {k ℓ m n Na Nb s₀ : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hα : 1 ≤ α) (hρ1 : 1 ≤ ρ) (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ
      - 3 * ((s₀ : ℝ) - 1)) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt i j hjr hij
  obtain ⟨r, hrval, hcutr⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hjR : (j : ℝ) ≤ (pt.2.2 : ℝ) := by exact_mod_cast hjr
  have hiR : (i : ℝ) + j + 1 ≤ (pt.2.2 : ℝ) + s₀ := by exact_mod_cast hij

  have hscalar : (i : ℝ) * 3 + (j : ℝ) * 3 * ρ
      ≤ 3 * ((s₀ : ℝ) - 1) + 3 * (pt.2.2 : ℝ) * ρ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hjR), hiR]
  have htower : (i : ℝ) * 3 * m + (j : ℝ) * 3 * n
      ≤ 3 * ((s₀ : ℝ) - 1) * m + 3 * (pt.2.2 : ℝ) * n := by
    have h := mul_le_mul_of_nonneg_left hscalar hmR.le
    rw [← hmρ]
    nlinarith [h]

  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ - 3 * ((s₀ : ℝ) - 1) := by
    have := hTle r
    rw [hrval] at this
    linarith
  have ha0 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg _
  have hαa : (pt.1 : ℝ) ≤ α * pt.1 := by nlinarith
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (pt.2.2 : ℝ) * n
      + 3 * ((s₀ : ℝ) - 1) * m < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ
        - 3 * ((s₀ : ℝ) - 1))
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ)
          - 3 * ((s₀ : ℝ) - 1) * m := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hcastR : ((i * 3 * m + j * 3 * n : ℕ) : ℝ) < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ)
      - (m : ℝ) * pt.1 - (n : ℝ) * pt.2.1 := by
    push_cast
    linarith [htower, hkey]
  have : ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
      < DmR k ℓ m n pt.2.2 - (m : ℤ) * pt.1 - (n : ℤ) * pt.2.1 := by
    have : ((i * 3 * m + j * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 - (m : ℤ) * pt.1 - (n : ℤ) * pt.2.1 : ℤ) : ℝ) := by
      push_cast
      push_cast at hcastR
      linarith
    exact_mod_cast this
  simpa using this

theorem kl_lt_card_cutMons_area {k' ℓ' : ℕ} {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    {T : Fin 4 → ℝ} (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa0 : 0 < Na)
    (hMc : (∑ r : Fin 4, T r) / 4 ≤ α * Na)
    (hNb : ∀ r, T r ≤ ρ * Nb)
    (harea : (k' : ℝ) * ℓ' ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ)) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  set M : ℝ := (∑ r : Fin 4, T r) / 4 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; linarith
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  obtain ⟨r₀, -, hr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset (Fin 4)), 0 < T r₀ := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.sum_nonpos fun r hr => hcon r hr) (not_le.2 hTpos)
  have hstep1 : (k' : ℝ) * ℓ' ≤ (2 * M) ^ 2 / (2 * α * ρ) := by
    have he : (2 : ℝ) * M = (∑ r : Fin 4, T r) / 2 := by rw [hMdef]; ring
    rw [he]
    exact harea
  have hstep2 : (2 * M) ^ 2 / (2 * α * ρ)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ) := by
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hd]
    have := clip_sum_four (c := α * Na) (M := M) (T := T) hM0 hMc (by rw [hMdef]; ring)
    nlinarith [this]
  have hstep3 : ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ)
      < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · exact le_trans (by
        rw [div_le_div_iff_of_pos_right hd]
        have : (0 : ℝ) ≤ α * min (max (T r) 0) (α * Na) := by
          refine mul_nonneg hα.le (le_min (le_max_right _ _) ?_)
          positivity
        linarith) (card_cutPts_ge_clipX hα hρ (hNb r))
    · exact card_cutPts_gt_clipX hα hρ (hNb r₀) hr₀ hNa0
  have hfin : ((k' * ℓ' : ℕ) : ℝ) < ((∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card : ℕ) : ℝ) := by
    push_cast
    linarith [hstep1, hstep2, hstep3]
  rw [card_cutMons]
  exact_mod_cast hfin

end Shift

theorem excluded_of_cond1 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hSpos : 12 * (((k - 1) / pn : ℕ) : ℝ) < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    (hbig : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
      ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρmn, le_div_iff₀ hmR]
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hmn
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  set s₁ : ℕ := (k - 1) / pn with hs1def
  have hs1nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg _
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ - 3 * (s₁ : ℝ)
    with hTdef
  have hTsum : ∑ r, T r
      = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (s₁ : ℝ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hTpos : 0 < ∑ r : Fin 4, T r := by rw [hTsum]; linarith
  have hTl : ∀ r, T r ≤ ρ * (ℓ : ℝ) := by
    intro r
    have h := (hTb r).2
    rw [hTdef]
    simp only
    linarith

  have hMc : (∑ r : Fin 4, T r) / 4 ≤ α * k := by
    rw [hTsum]
    have : (k : ℝ) ≤ α * k := by nlinarith [hkR, hα1]
    linarith
  have harea : (k : ℝ) * (ℓ : ℝ) ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α * ρ), hTsum]
    linarith only [hbig]
  have hgt : k * ℓ < (cutMons α ρ T k ℓ).card := by
    refine Shift.kl_lt_card_cutMons_area (k' := k) (ℓ' := ℓ) hρpos hαpos hTpos hkpos hMc
      (fun r => by push_cast; linarith [hTl r]) ?_
    push_cast
    exact harea
  have hslice : ∀ E r : ℕ, ((range k ×ˢ (range ℓ ×ˢ range (3 + 1))).filter
      (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₁ + 1 := by
    intro E r
    have := slice_card_le (k := k) (ℓ := ℓ) (m := m) (n := n) (A₀ := k) (B₀ := ℓ)
      (P := pn) (Q := qn) hm hn hppos hcop hrho E r
    rw [hs1def]
    exact this
  have hcut : ∀ pt ∈ cutMons α ρ T k ℓ, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + (s₁ + 1) →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
    refine Shift.hcut_of_cutMons_shift (s₀ := s₁ + 1) (by omega) (le_of_lt hmn) hα1 hρ1 hρmn ?_
    intro r
    rw [hTdef]
    push_cast
    linarith
  exact excluded_of_cut_count (s₀ := s₁ + 1) hf hg hcA hcB hAg hBg hlone hkpos
    (by omega) le_rfl hgt (by omega) hslice hcut

lemma core_ineq {k u : ℝ} (hk : 108 ≤ k) (hu : k - 1 ≤ u) :
    35 / 4 * k * u ≤ (5 / 4 * k - 21 / 4 + 16 / 9 * u) ^ 2 := by
  nlinarith [sq_nonneg (u - (k - 1)), mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ k),
    mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hu), sq_nonneg k, hu, hk,
    mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ u)]

lemma big_of_p16 {k ℓ pn : ℕ} {ρ α : ℝ} (hl108 : 108 ≤ ℓ) (hk108 : 108 ≤ k) (hp16 : 16 ≤ pn)
    (hρ1 : (1 : ℝ) ≤ ρ) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ)) :
    0 < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)
      ∧ 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
        ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2 := by
  have hpR : (16 : ℝ) ≤ (pn : ℝ) := by exact_mod_cast hp16
  have hpR0 : (0 : ℝ) < (pn : ℝ) := by linarith
  have hkR : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108
  have hlR : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith

  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub h1]; ring
  have hs1 : (((k - 1) / pn : ℕ) : ℝ) ≤ ((k : ℝ) - 1) / (pn : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := k - 1) (n := pn)
    rwa [hk1] at this
  have hs1le : 12 * (((k - 1) / pn : ℕ) : ℝ) ≤ 3 / 4 * ((k : ℝ) - 1) := by
    have h2 : ((k : ℝ) - 1) / (pn : ℝ) ≤ ((k : ℝ) - 1) / 16 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hpR
    linarith

  have h24 : 24 * ρ ≤ 2 / 9 * (ρ * (ℓ : ℝ)) := by nlinarith [hρ0, hlR]

  have hSlow : 5 / 4 * (k : ℝ) - 21 / 4 + 16 / 9 * (ρ * (ℓ : ℝ))
      ≤ 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ) := by
    nlinarith [hs1le, h24]
  have hu : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := hL
  have hpos0 : 0 < 5 / 4 * (k : ℝ) - 21 / 4 + 16 / 9 * (ρ * (ℓ : ℝ)) := by linarith
  refine ⟨by linarith, ?_⟩

  have hα : α ≤ 35 / 32 := by
    rw [hαdef]
    have : 3 / (2 * (pn : ℝ)) ≤ 3 / 32 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hku : (0 : ℝ) ≤ (k : ℝ) * (ρ * (ℓ : ℝ)) := by nlinarith
  have hstep : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ)) ≤ 35 / 4 * (k : ℝ) * (ρ * (ℓ : ℝ)) := by
    nlinarith [hα, hku]
  have hcore := core_ineq (k := (k : ℝ)) (u := ρ * (ℓ : ℝ)) hkR hu
  nlinarith [hstep, hcore, hSlow, hpos0]

theorem excluded_of_cond1_p16 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False := by
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hppos : 0 < pn := by omega
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρdef, le_div_iff₀ hqR]
    have : (qn : ℝ) ≤ (pn : ℝ) := by exact_mod_cast le_of_lt hqp
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  obtain ⟨hSpos, hbig⟩ :=
    big_of_p16 (k := k) (ℓ := ℓ) (pn := pn) (ρ := ρ) (α := 1 + 3 / (2 * (pn : ℝ)))
      hl108 hkN hp16 hρ1 rfl hL
  exact excluded_of_cond1 hf hg hcA hcB hAg hBg hlone (by omega) hq1 hqp hcop hl108 hlk hrho
    hA hB hρdef rfl (by linarith [hSpos]) hbig

end JSP773.DThm
end
