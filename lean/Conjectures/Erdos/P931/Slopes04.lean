import Conjectures.Erdos.P931.Slopes03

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

/- DCut31 -/
section
noncomputable section

namespace JSP773.DSec1

open Finset

lemma cut_gives_cons2_bound {p : ℝ} (hp : 0 < p) {Dr a b ρ r s : ℝ}
    (hcut : (1 + 3 / (2 * p)) * a + ρ * b < Dr - 3 * r * ρ)
    (ha : 2 * p * (s - 1) ≤ a) :
    3 * (ρ * r + (s - 1)) < Dr - a - ρ * b := by
  have h2p : (0 : ℝ) < 2 * p := by linarith
  have h1 : 3 * (s - 1) ≤ 3 / (2 * p) * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2p]
    nlinarith
  nlinarith

private lemma sum_range_cast (m : ℕ) : ∑ a ∈ range m, (a : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma le_card_fibre {ρ T c : ℝ} (hρ : 0 < ρ) {Nb : ℕ} (hNb : (T - c) / ρ ≤ Nb) :
    (T - c) / ρ ≤ (((range Nb).filter (fun b : ℕ => c + ρ * b < T)).card : ℝ) := by
  classical
  have hsub : range ⌈(T - c) / ρ⌉₊ ⊆ (range Nb).filter (fun b : ℕ => c + ρ * b < T) := by
    intro b hb
    rw [mem_range, Nat.lt_ceil] at hb
    have hbb : ρ * b < T - c := by
      rw [← lt_div_iff₀' hρ]; exact hb
    refine mem_filter.2 ⟨mem_range.2 ?_, by linarith⟩
    exact lt_of_lt_of_le (Nat.lt_ceil.2 hb) (Nat.ceil_le.2 hNb)
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  calc (T - c) / ρ ≤ (⌈(T - c) / ρ⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast hcard

theorem card_cut_ge_area {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hT : 0 ≤ T)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    T ^ 2 / (2 * α * ρ) ≤ (((range Na ×ˢ range Nb).filter
      (fun z : ℕ × ℕ => α * z.1 + ρ * z.2 < T)).card : ℝ) := by
  classical
  have hTα : (0 : ℝ) ≤ T / α := by positivity
  set m := ⌈T / α⌉₊ with hmdef
  have hsle : T / α ≤ (m : ℝ) := Nat.le_ceil _
  have hslt : (m : ℝ) < T / α + 1 := Nat.ceil_lt_add_one hTα
  have hA : T ≤ α * m := by rw [div_le_iff₀ hα] at hsle; linarith
  have hB : α * (m : ℝ) < T + α := by
    have h : (m : ℝ) * α < (T / α + 1) * α := mul_lt_mul_of_pos_right hslt hα
    have e : (T / α + 1) * α = T + α := by field_simp
    rw [e] at h; linarith
  have hmNa : m ≤ Na := Nat.ceil_le.2 (by rw [div_le_iff₀ hα]; linarith)

  have hcard : ((range Na ×ˢ range Nb).filter
      (fun z : ℕ × ℕ => α * z.1 + ρ * z.2 < T)).card
      = ∑ a ∈ range Na, ((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

  have hsum : ∑ a ∈ range m, (T - α * a) / ρ = ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_cast]
  have hfirst : T ^ 2 / (2 * α * ρ) ≤ ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := by
    rw [div_le_div_iff₀ (by positivity) hρ]
    have hv0 : 0 ≤ α * (m : ℝ) - T := by linarith
    have hv1 : α * (m : ℝ) - T ≤ α := by linarith
    have h2 : (α * (m : ℝ) - T) ^ 2 ≤ α * (α * (m : ℝ) - T) := by nlinarith
    nlinarith [mul_nonneg hα.le hT, hρ]
  calc T ^ 2 / (2 * α * ρ)
      ≤ ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := hfirst
    _ = ∑ a ∈ range m, (T - α * a) / ρ := hsum.symm
    _ ≤ ∑ a ∈ range m, (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hab : (T - α * a) / ρ ≤ Nb := by
          rw [div_le_iff₀ hρ]
          have hpos : (0 : ℝ) ≤ α * (a : ℝ) := by positivity
          linarith
        simpa using le_card_fibre (c := α * a) hρ hab
    _ ≤ ∑ a ∈ range Na, (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hmNa) fun a _ _ => ?_
        positivity
    _ = _ := by rw [hcard]; push_cast; ring

lemma sq_max_sum_four {t₀ t₁ t₂ t₃ M : ℝ} (hM : 0 ≤ M) (hs : 4 * M = t₀ + t₁ + t₂ + t₃) :
    4 * M ^ 2 ≤ max t₀ 0 ^ 2 + max t₁ 0 ^ 2 + max t₂ 0 ^ 2 + max t₃ 0 ^ 2 := by
  have e₀ : t₀ ≤ max t₀ 0 := le_max_left _ _
  have e₁ : t₁ ≤ max t₁ 0 := le_max_left _ _
  have e₂ : t₂ ≤ max t₂ 0 := le_max_left _ _
  have e₃ : t₃ ≤ max t₃ 0 := le_max_left _ _
  have n₀ : (0 : ℝ) ≤ max t₀ 0 := le_max_right _ _
  have n₁ : (0 : ℝ) ≤ max t₁ 0 := le_max_right _ _
  have n₂ : (0 : ℝ) ≤ max t₂ 0 := le_max_right _ _
  have n₃ : (0 : ℝ) ≤ max t₃ 0 := le_max_right _ _
  nlinarith [sq_nonneg (max t₀ 0 - max t₁ 0), sq_nonneg (max t₀ 0 - max t₂ 0),
    sq_nonneg (max t₀ 0 - max t₃ 0), sq_nonneg (max t₁ 0 - max t₂ 0),
    sq_nonneg (max t₁ 0 - max t₃ 0), sq_nonneg (max t₂ 0 - max t₃ 0)]

lemma amgm_step {k l ρ : ℝ} (_hρ : 0 < ρ) (hkρ : ρ * (l - 12) ≤ k) :
    4 * k * ρ * (l - 12) - 12 * k ≤ ((k - 3) + (l - 12) * ρ) ^ 2 := by
  nlinarith [sq_nonneg ((k - 3) - (l - 12) * ρ)]

lemma kl_le_of_nine {k l p q : ℝ} (hp : 0 < p) (hk : 0 < k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l) :
    k * l ≤ 2 * k * (l - 12 - 3 * q / p) / (1 + 3 / (2 * p)) := by
  have hd : (0 : ℝ) < 1 + 3 / (2 * p) := by positivity
  rw [le_div_iff₀ hd]
  have hkey : k * (48 * p + 12 * q + 3 * l) ≤ k * (2 * p * l) :=
    mul_le_mul_of_nonneg_left h9 hk.le
  have hp' : p ≠ 0 := ne_of_gt hp
  have key : (k * l * (1 + 3 / (2 * p))) * (2 * p)
      ≤ (2 * k * (l - 12 - 3 * q / p)) * (2 * p) := by
    have e1 : (k * l * (1 + 3 / (2 * p))) * (2 * p) = k * (2 * p * l) + k * (3 * l) := by
      field_simp
    have e2 : (2 * k * (l - 12 - 3 * q / p)) * (2 * p)
        = k * (4 * p * l) - k * (48 * p) - k * (12 * q) := by
      field_simp; ring
    rw [e1, e2]
    nlinarith [hkey]
  exact le_of_mul_le_mul_right key (by linarith)

theorem nine_of_108 {p q l : ℕ} (hp : 2 ≤ p) (hq : q < p) (hl : 108 ≤ l) :
    48 * p + 12 * q + 3 * l ≤ 2 * p * l := by
  have h1 : (2 * p - 3) * 108 ≤ (2 * p - 3) * l := Nat.mul_le_mul_left _ hl
  have h3 : (2 * p - 3) * l + 3 * l = 2 * p * l := by
    rw [Nat.sub_mul]
    have h4 : 3 * l ≤ 2 * p * l := Nat.mul_le_mul_right _ (by omega)
    omega
  calc 48 * p + 12 * q + 3 * l ≤ (2 * p - 3) * 108 + 3 * l := by omega
    _ ≤ (2 * p - 3) * l + 3 * l := Nat.add_le_add_right h1 _
    _ = 2 * p * l := h3

def cutPts (α ρ T : ℝ) (Na Nb : ℕ) : Finset (ℕ × ℕ) :=
  (range Na ×ˢ range Nb).filter (fun z : ℕ × ℕ => α * z.1 + ρ * z.2 < T)

lemma card_cutPts_ge_area {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    max T 0 ^ 2 / (2 * α * ρ) ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
  rcases le_or_gt 0 T with hT | hT
  · rw [max_eq_left hT]
    exact card_cut_ge_area hα hρ hT hNa hNb
  · have hzero : max T 0 ^ 2 / (2 * α * ρ) = 0 := by
      rw [max_eq_right hT.le]; simp
    rw [hzero]
    positivity

theorem area_sum_ge {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) {k l : ℝ} {T : Fin 4 → ℝ}
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12)
    (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ)) :
    ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ)
      ≤ ∑ r, max (T r) 0 ^ 2 / (2 * α * ρ) := by
  have hM : 0 ≤ ((k - 3) + (l - 12) * ρ) / 2 := by
    have h := mul_nonneg hl12 hρ.le
    linarith
  rw [Fin.sum_univ_four] at hT
  have h4 : 4 * (((k - 3) + (l - 12) * ρ) / 2) = T 0 + T 1 + T 2 + T 3 := by linarith
  have hsq := sq_max_sum_four hM h4
  have hX : 4 * (((k - 3) + (l - 12) * ρ) / 2) ^ 2 = ((k - 3) + (l - 12) * ρ) ^ 2 := by ring
  rw [hX] at hsq
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  rw [Fin.sum_univ_four, ← add_div, ← add_div, ← add_div]
  exact (div_le_div_iff_of_pos_right hd).2 hsq

theorem kl_le_area {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p)) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l) :
    k * l ≤ ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  have h1 := amgm_step hρ hkρ
  have h2 := kl_le_of_nine hp hk h9
  have heq : 2 * k * (l - 12 - 3 * q / p) / (1 + 3 / (2 * p))
      = (4 * k * ρ * (l - 12) - 12 * k) / (2 * α * ρ) := by
    rw [hρdef, hαdef]
    have hp' : p ≠ 0 := ne_of_gt hp
    have hq' : q ≠ 0 := ne_of_gt hq
    field_simp
    ring
  rw [heq] at h2
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  exact h2.trans ((div_le_div_iff_of_pos_right hd).2 h1)

theorem kl_le_total_card {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, T r ≤ α * Na) (hNb : ∀ r, T r ≤ ρ * Nb) :
    k * l ≤ ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  calc k * l ≤ ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ) :=
        kl_le_area hp hq hk hρdef hαdef hkρ h9
    _ ≤ ∑ r, max (T r) 0 ^ 2 / (2 * α * ρ) := area_sum_ge hα hρ hk3 hl12 hT
    _ ≤ ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) :=
        Finset.sum_le_sum fun r _ => card_cutPts_ge_area hα hρ (hNa r) (hNb r)

def Hn (n u : ℕ) : ℕ := (n + 1 - u % 2) / 2

lemma Hn_add (n : ℕ) : Hn n 0 + Hn n 1 = n := by unfold Hn; omega

lemma sum_Hn (n : ℕ) : ∑ u ∈ range 2, Hn n u = n := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]; exact Hn_add n

lemma equation_total (k l : ℕ) :
    ∑ u ∈ range 2, ∑ v ∈ range 2, Hn k u * Hn l v = k * l := by
  rw [← Finset.sum_mul_sum, sum_Hn, sum_Hn]

lemma exists_class_exceeding {k l : ℕ} {c : ℕ → ℕ → ℕ}
    (h : k * l < ∑ u ∈ range 2, ∑ v ∈ range 2, c u v) :
    ∃ u ∈ range 2, ∃ v ∈ range 2, Hn k u * Hn l v < c u v := by
  by_contra hcon
  have hle : ∀ u ∈ range 2, ∀ v ∈ range 2, c u v ≤ Hn k u * Hn l v := by
    intro u hu v hv
    by_contra hlt
    exact hcon ⟨u, hu, v, hv, by omega⟩
  have hsum := Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hle u hu v hv))
  rw [equation_total] at hsum
  omega

lemma le_max_of_congruent {d : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % d = b % d) :
    d * (S.card - 1) ≤ S.max' hS := by
  classical
  set M := S.max' hS with hM
  have hinj : Set.InjOn (fun a => a / d) S := by
    intro a ha b hb hab
    simp only at hab
    have hres := hmod a ha b hb
    have ea := Nat.div_add_mod a d
    have eb := Nat.div_add_mod b d
    rw [hab, hres] at ea
    exact ea.symm.trans eb
  have hsub : S.image (fun a => a / d) ⊆ range (M / d + 1) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (S.le_max' a ha)))
  have hcard : S.card ≤ M / d + 1 := by
    calc S.card = (S.image (fun a => a / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (M / d + 1)).card := Finset.card_le_card hsub
      _ = M / d + 1 := card_range _
  have h1 : d * (S.card - 1) ≤ d * (M / d) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_of_le_add hcard)
  have h2 : d * (M / d) ≤ M := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self M d
  exact le_trans h1 h2

lemma le_mul_ceil {α T : ℝ} (hα : 0 < α) : T ≤ α * (⌈T / α⌉₊ : ℝ) := by
  have h1 : T / α ≤ (⌈T / α⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : α * (T / α) = T := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]

lemma exists_relation_of_card_lt {𝕜 : Type*} [Field 𝕜] {ι : Type*} {S : Finset ι} {E : ℕ}
    (col : ι → (Fin E → 𝕜)) (hcard : E < S.card) :
    ∃ g : ι → 𝕜, (∑ i ∈ S, g i • col i) = 0 ∧ ∃ i ∈ S, g i ≠ 0 := by
  classical
  have hdim : Module.finrank 𝕜 (Fin E → 𝕜) < Fintype.card {x // x ∈ S} := by
    rw [Module.finrank_fin_fun, Fintype.card_coe]; exact hcard
  have hni : ¬ LinearIndependent 𝕜 (fun i : {x // x ∈ S} => col i) := by
    intro h
    exact absurd h.fintype_card_le_finrank (by omega)
  obtain ⟨g, hg0, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hni
  refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0, ?_, i, i.2, ?_⟩
  · rw [← Finset.sum_coe_sort S (fun x => (if hx : x ∈ S then g ⟨x, hx⟩ else 0) • col x), ← hg0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  · simpa [i.2] using hi

lemma two_mul_dvd_of_coprime {p q : ℤ} (hpq : IsCoprime p q) {d e : ℤ}
    (h : q * d = p * e) (hd : (2 : ℤ) ∣ d) (he : (2 : ℤ) ∣ e) : 2 * p ∣ d := by
  obtain ⟨d', rfl⟩ := hd
  obtain ⟨e', rfl⟩ := he
  have h' : q * d' = p * e' := by linarith
  have hdvd : p ∣ d' := hpq.dvd_of_dvd_mul_left ⟨e', h'⟩
  obtain ⟨d'', rfl⟩ := hdvd
  exact ⟨d'', by ring⟩

lemma le_max_of_slack_row {p q : ℕ} (hpq : Nat.Coprime p q) {S : Finset ℕ} (hS : S.Nonempty)
    (hgap : ∀ a ∈ S, ∀ a' ∈ S, ∃ e : ℤ,
      (q : ℤ) * ((a : ℤ) - a') = (p : ℤ) * e ∧ (2 : ℤ) ∣ e)
    (hpar : ∀ a ∈ S, ∀ a' ∈ S, (2 : ℤ) ∣ ((a : ℤ) - a')) :
    2 * p * (S.card - 1) ≤ S.max' hS := by
  refine le_max_of_congruent hS ?_
  intro a ha b hb
  obtain ⟨e, he, he2⟩ := hgap b hb a ha
  have hdvd : (2 * p : ℤ) ∣ ((b : ℤ) - a) :=
    two_mul_dvd_of_coprime (Nat.isCoprime_iff_coprime.2 hpq) he (hpar b hb a ha) he2
  have : (((2 * p : ℕ) : ℤ)) ∣ ((b : ℤ) - (a : ℤ)) := by push_cast; exact hdvd
  exact Nat.modEq_iff_dvd.2 this

def DmR (k l m n r : ℕ) : ℤ :=
  m * ((r : ℤ) - 1) * ((k : ℤ) - 1) + n * (2 - (r : ℤ)) * ((l : ℤ) - 1) - m - n

lemma slack_three (k l m n a b r : ℕ) :
    slack k l m n 3 1 1 (a, b, r) = DmR k l m n r - m * a - n * b := by
  simp only [slack, DmR]
  push_cast
  ring

lemma cons2_bound_of_cut {m n p a r₀ s slk : ℤ} (hm : 0 ≤ m) (hp : 0 < p)
    (hcut : 3 * m * a + 6 * p * n * r₀ < 2 * p * slk)
    (ha : 2 * p * (s - 1) ≤ a) :
    3 * n * r₀ + 3 * m * (s - 1) < slk := by
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℤ) ≤ 3 * m)]

lemma cut_int_of_real {m n p : ℕ} (hm : 0 < m) (hp : 0 < p) {Dm : ℤ} {a b r : ℕ}
    (h : (1 + 3 / (2 * (p : ℝ))) * a + ((n : ℝ) / m) * b
      < (Dm : ℝ) / m - 3 * r * ((n : ℝ) / m)) :
    3 * (m : ℤ) * a + 6 * p * n * r < 2 * p * (Dm - m * a - n * b) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2 : (0 : ℝ) < 2 * (p : ℝ) * m := by positivity
  have hmul := mul_lt_mul_of_pos_left h h2
  have e1 : (2 * (p : ℝ) * m) * ((1 + 3 / (2 * (p : ℝ))) * a + ((n : ℝ) / m) * b)
      = 2 * p * m * a + 3 * m * a + 2 * p * n * b := by
    field_simp
  have e2 : (2 * (p : ℝ) * m) * ((Dm : ℝ) / m - 3 * r * ((n : ℝ) / m))
      = 2 * p * (Dm : ℝ) - 6 * p * r * n := by
    field_simp
    ring
  rw [e1, e2] at hmul
  have hR : ((3 * (m : ℤ) * a + 6 * p * n * r : ℤ) : ℝ)
      < ((2 * (p : ℤ) * (Dm - m * a - n * b) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hR

def cutT (k l m n : ℕ) (r : ℕ) : ℝ := (DmR k l m n r : ℝ) / m - 3 * r * ((n : ℝ) / m)

lemma sum_cutT (k l m n : ℕ) (hm : (m : ℝ) ≠ 0) :
    cutT k l m n 0 + cutT k l m n 1 + cutT k l m n 2 + cutT k l m n 3
      = 2 * (((k : ℝ) - 3) + ((l : ℝ) - 12) * ((n : ℝ) / m)) := by
  simp only [cutT, DmR]
  push_cast
  field_simp
  ring

lemma sum_cutT_fin (k l m n : ℕ) (hm : (m : ℝ) ≠ 0) :
    ∑ r : Fin 4, cutT k l m n (r : ℕ)
      = 2 * (((k : ℝ) - 3) + ((l : ℝ) - 12) * ((n : ℝ) / m)) := by
  rw [Fin.sum_univ_four]
  norm_num
  exact sum_cutT k l m n hm

open Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma forcing_three {e d a b : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (h : e * (1 + a) + d * (1 + b) < 3) : e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, e * (1 + a) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, d * (1 + b) = v := ⟨_, rfl⟩
  have h1 : 1 + a ≤ u := by rw [← hu]; exact Nat.le_mul_of_pos_left _ he
  have h2 : 1 + b ≤ v := by rw [← hv]; exact Nat.le_mul_of_pos_left _ hd
  rw [hu, hv] at h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha; subst hb
  rw [Nat.add_zero, Nat.mul_one] at hu hv
  omega

private lemma exp_three : (3 : ℕ) - (1 * (1 + 0) + 1 * (1 + 0)) = 1 := by norm_num

lemma cond3_three_iff (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Cond3 R cA cB k ℓ A B 3 1 1 ↔
      ∀ i < k, ∀ j < ℓ,
        (shift R (i : 𝕜) (j : 𝕜) A B 0 0).eval (muP cA cB k ℓ 1 1 i j) = 0 := by
  constructor
  · intro h i hi j hj
    have hdvd := h i hi j hj 1 1 le_rfl le_rfl 0 hA 0 hB
    rw [exp_three, pow_one] at hdvd
    exact dvd_iff_isRoot.1 hdvd
  · intro h i hi j hj e d he hd a' ha' b' hb'
    rcases Nat.lt_or_ge (e * (1 + a') + d * (1 + b')) 3 with hlt | hge
    · obtain ⟨he1, hd1, ha0, hb0⟩ := forcing_three he hd hlt
      subst he1; subst hd1; subst ha0; subst hb0
      rw [exp_three, pow_one]
      exact dvd_iff_isRoot.2 (h i hi j hj)
    · rw [Nat.sub_eq_zero_of_le hge, pow_zero]
      exact one_dvd _

lemma shift_zero_zero (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) (A B : ℕ) :
    shift R t₁ t₂ A B 0 0 = ∑ a ∈ range A, ∑ b ∈ range B, C (t₁ ^ a * t₂ ^ b) * R a b := by
  simp [shift]

lemma eval_shift_zero_zero (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ μ : 𝕜) (A B : ℕ) :
    (shift R t₁ t₂ A B 0 0).eval μ
      = ∑ a ∈ range A, ∑ b ∈ range B, t₁ ^ a * t₂ ^ b * (R a b).eval μ := by
  rw [shift_zero_zero]
  simp [eval_finsetSum]

def colEntry (cA cB : 𝕜) (k ℓ : ℕ) (p : ℕ × ℕ × ℕ) (i j : ℕ) : 𝕜 :=
  (i : 𝕜) ^ p.1 * (j : 𝕜) ^ p.2.1 * muP cA cB k ℓ 1 1 i j ^ p.2.2

lemma eval_shift_eq_col_sum (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w i j : ℕ)
    (hdeg : ∀ a b, (R a b).natDegree < w) :
    (shift R (i : 𝕜) (j : 𝕜) A B 0 0).eval (muP cA cB k ℓ 1 1 i j)
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range w,
          (R a b).coeff r * colEntry cA cB k ℓ (a, b, r) i j := by
  rw [eval_shift_zero_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.eval_eq_sum_range' (hdeg a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [colEntry]
  ring

lemma cond3_three_iff_cols (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hdeg : ∀ a b, (R a b).natDegree < 3) :
    Cond3 R cA cB k ℓ A B 3 1 1 ↔
      ∀ i < k, ∀ j < ℓ,
        (∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range 3,
          (R a b).coeff r * colEntry cA cB k ℓ (a, b, r) i j) = 0 := by
  rw [cond3_three_iff R cA cB k ℓ A B hA hB]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
    forall_congr' fun _ => by rw [eval_shift_eq_col_sum R cA cB k ℓ A B 3 i j hdeg]

theorem kl_le_total_card_box {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb) :
    k * l ≤ ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  refine kl_le_total_card hp hq hk hρdef hαdef hk3 hl12 hkρ h9 hT (fun r => ?_) (fun r => ?_)
  · exact (le_mul_ceil hα).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNa r) hα.le)
  · exact (le_mul_ceil hρ).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNb r) hρ.le)

def reps (n u : ℕ) : Finset ℕ := (range n).filter (fun i => 2 * i + u % 2 < n)

lemma reps_eq_range (n u : ℕ) : reps n u = range (Hn n u) := by
  ext i
  simp only [reps, Finset.mem_filter, Finset.mem_range, Hn]
  omega

@[simp] lemma card_reps (n u : ℕ) : (reps n u).card = Hn n u := by
  rw [reps_eq_range, card_range]

private lemma vanish_of_reps {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {F : ℕ → 𝕜} (n u : ℕ)
    (hsym : ∀ i < n, F (n - 1 - i) = (-1) ^ u * F i)
    (hrep : ∀ i ∈ reps n u, F i = 0) : ∀ i < n, F i = 0 := by
  intro i hi
  by_cases hmem : i ∈ reps n u
  · exact hrep i hmem
  · simp only [reps, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hmem
    have hmem' := hmem hi
    by_cases hmem2 : (n - 1 - i) ∈ reps n u
    · have hs := hsym (n - 1 - i) (by omega)
      rw [show n - 1 - (n - 1 - i) = i by omega] at hs
      rw [hs, hrep _ hmem2, mul_zero]
    · simp only [reps, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hmem2
      have h2 := hmem2 (by omega)
      have hodd : u % 2 = 1 := by omega
      have hfix : n - 1 - i = i := by omega
      have hs := hsym i hi
      rw [hfix, Odd.neg_one_pow (Nat.odd_iff.2 hodd)] at hs
      have h2' : (2 : 𝕜) * F i = 0 := by linear_combination hs
      exact (mul_eq_zero.1 h2').resolve_left (by norm_num)

variable {ι : Type*}

theorem relation_extends {S : Finset ι} (k l u v : ℕ) (g : ι → 𝕜) (col : ι → ℕ → ℕ → 𝕜)
    (hsx : ∀ p ∈ S, ∀ i < k, ∀ j, col p (k - 1 - i) j = (-1) ^ u * col p i j)
    (hsy : ∀ p ∈ S, ∀ i, ∀ j < l, col p i (l - 1 - j) = (-1) ^ v * col p i j)
    (hrel : ∀ i ∈ reps k u, ∀ j ∈ reps l v, (∑ p ∈ S, g p * col p i j) = 0) :
    ∀ i < k, ∀ j < l, (∑ p ∈ S, g p * col p i j) = 0 := by
  have step1 : ∀ i ∈ reps k u, ∀ j < l, (∑ p ∈ S, g p * col p i j) = 0 := by
    intro i hi
    refine vanish_of_reps (F := fun j => ∑ p ∈ S, g p * col p i j) l v ?_ ?_
    · intro j hj
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [hsy p hp i j hj]; ring
    · intro j hj; exact hrel i hi j hj
  intro i hi j hj
  refine vanish_of_reps (F := fun i => ∑ p ∈ S, g p * col p i j) k u ?_ ?_ i hi
  · intro x hx
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hsx p hp x hx j]; ring
  · intro x hx; exact step1 x hx j hj

theorem exists_relation_of_card_lt' {S : Finset ι} {κ : Type*} [Fintype κ]
    (col : ι → (κ → 𝕜)) (hcard : Fintype.card κ < S.card) :
    ∃ g : ι → 𝕜, (∑ i ∈ S, g i • col i) = 0 ∧ ∃ i ∈ S, g i ≠ 0 := by
  classical
  have hfr : Module.finrank 𝕜 (κ → 𝕜) < Fintype.card { x // x ∈ S } := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hcard
  have hdep : ¬ LinearIndependent 𝕜 (fun i : { x // x ∈ S } => col i) := by
    intro h
    exact absurd h.fintype_card_le_finrank (by omega)
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0, ?_, i, i.2, ?_⟩
  · rw [← Finset.sum_coe_sort S (fun x => (if hx : x ∈ S then g ⟨x, hx⟩ else 0) • col x), ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  · simpa [i.2] using hi

theorem exists_grid_relation {S : Finset ι} (k l u v : ℕ) (col : ι → ℕ → ℕ → 𝕜)
    (hsx : ∀ p ∈ S, ∀ i < k, ∀ j, col p (k - 1 - i) j = (-1) ^ u * col p i j)
    (hsy : ∀ p ∈ S, ∀ i, ∀ j < l, col p i (l - 1 - j) = (-1) ^ v * col p i j)
    (hcard : Hn k u * Hn l v < S.card) :
    ∃ g : ι → 𝕜, (∀ i < k, ∀ j < l, (∑ p ∈ S, g p * col p i j) = 0) ∧ ∃ p ∈ S, g p ≠ 0 := by
  classical
  have hcard' : Fintype.card { z // z ∈ reps k u ×ˢ reps l v } < S.card := by
    rwa [Fintype.card_coe, Finset.card_product, card_reps, card_reps]
  obtain ⟨g, hsum, p, hp, hgp⟩ :=
    exists_relation_of_card_lt' (S := S)
      (fun p => fun z : { z // z ∈ reps k u ×ˢ reps l v } => col p z.1.1 z.1.2) hcard'
  refine ⟨g, ?_, p, hp, hgp⟩
  refine relation_extends k l u v g col hsx hsy ?_
  intro i hi j hj
  have := congrFun hsum ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩⟩
  simpa [Finset.sum_apply] using this

def shiftX (S : ℕ → 𝕜[X]) (t : 𝕜) (A a' : ℕ) : 𝕜[X] :=
  ∑ a ∈ range A, C ((a.choose a' : 𝕜) * t ^ (a - a')) * S a

lemma choose_shift_sum {A : ℕ} (t u : 𝕜) {a a' : ℕ} (ha : a < A) :
    ∑ m ∈ range A, (m.choose a' : 𝕜) * u ^ (m - a') * (a.choose m : 𝕜) * t ^ (a - m)
      = (a.choose a' : 𝕜) * (t + u) ^ (a - a') := by
  classical
  by_cases ha' : a' ≤ a
  · have hsub : (range (a - a' + 1)).image (fun p => a' + p) ⊆ range A := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_range] at hm ⊢
      obtain ⟨p, hp, rfl⟩ := hm
      omega
    have hzero : ∀ m ∈ range A, m ∉ (range (a - a' + 1)).image (fun p => a' + p) →
        (m.choose a' : 𝕜) * u ^ (m - a') * (a.choose m : 𝕜) * t ^ (a - m) = 0 := by
      intro m _ hnm
      simp only [Finset.mem_image, Finset.mem_range, not_exists] at hnm
      rcases Nat.lt_or_ge m a' with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
      · have hma : a < m := by
          by_contra hle
          exact hnm (m - a') ⟨by omega, by omega⟩
        rw [Nat.choose_eq_zero_of_lt hma]; push_cast; ring
    rw [← Finset.sum_subset hsub hzero,
      Finset.sum_image (fun p _ q _ h => by omega), add_comm t u, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    have hcm : a.choose (a' + p) * (a' + p).choose a' = a.choose a' * (a - a').choose p := by
      have h := Nat.choose_mul (n := a) (k := a' + p) (s := a') (by omega)
      simpa [Nat.add_sub_cancel_left] using h
    have hcm' : ((a.choose (a' + p) : 𝕜)) * ((a' + p).choose a' : 𝕜)
        = (a.choose a' : 𝕜) * ((a - a').choose p : 𝕜) := by exact_mod_cast congrArg Nat.cast hcm
    rw [show a - (a' + p) = a - a' - p by omega, show a' + p - a' = p by omega,
      show ((a' + p).choose a' : 𝕜) * u ^ p * (a.choose (a' + p) : 𝕜) * t ^ (a - a' - p)
        = ((a.choose (a' + p) : 𝕜) * ((a' + p).choose a' : 𝕜)) * (u ^ p * t ^ (a - a' - p)) by
        ring, hcm']
    ring
  · have ha'' : a < a' := by omega
    rw [Nat.choose_eq_zero_of_lt ha'']
    push_cast
    rw [zero_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases Nat.lt_or_ge m a' with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (show a < m by omega)]; push_cast; ring

lemma shiftX_shiftX (S : ℕ → 𝕜[X]) (t u : 𝕜) (A a' : ℕ) :
    shiftX (fun m => shiftX S t A m) u A a' = shiftX S (t + u) A a' := by
  unfold shiftX
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  simp only [← mul_assoc, ← C_mul]
  rw [← Finset.sum_mul, ← map_sum, choose_shift_sum (A := A) t u ha]

lemma shiftX_comm (G : ℕ → ℕ → 𝕜[X]) (t u : 𝕜) (A B a' b' : ℕ) :
    shiftX (fun n => shiftX (fun a => G a n) t A a') u B b'
      = shiftX (fun a => shiftX (G a) u B b') t A a' := by
  unfold shiftX
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
    mul_comm ((n.choose b' : 𝕜) * u ^ (n - b')) ((a.choose a' : 𝕜) * t ^ (a - a'))]

lemma shift_eq_shiftX (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) (A B a' b' : ℕ) :
    shift R t₁ t₂ A B a' b' = shiftX (fun a => shiftX (R a) t₂ B b') t₁ A a' := by
  unfold shift shiftX
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc (C ((a.choose a' : 𝕜) * t₁ ^ (a - a')))
        (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) (R a b), ← C_mul]

lemma shiftX_congr {S S' : ℕ → 𝕜[X]} (h : ∀ a, S a = S' a) (t : 𝕜) (A a' : ℕ) :
    shiftX S t A a' = shiftX S' t A a' := by
  unfold shiftX
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma shift_shift (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ u₁ u₂ : 𝕜) (A B a' b' : ℕ) :
    shift (fun a b => shift R t₁ t₂ A B a b) u₁ u₂ A B a' b'
      = shift R (t₁ + u₁) (t₂ + u₂) A B a' b' := by
  rw [shift_eq_shiftX, shift_eq_shiftX]
  calc shiftX (fun m => shiftX (fun b => shift R t₁ t₂ A B m b) u₂ B b') u₁ A a'
      = shiftX (fun m => shiftX (fun b => shiftX (fun a => shiftX (R a) t₂ B b) t₁ A m) u₂ B b')
          u₁ A a' :=
        shiftX_congr (fun m => shiftX_congr (fun b => shift_eq_shiftX R t₁ t₂ A B m b) u₂ B b')
          u₁ A a'
    _ = shiftX (fun m => shiftX (fun a => shiftX (fun b => shiftX (R a) t₂ B b) u₂ B b') t₁ A m)
          u₁ A a' :=
        shiftX_congr (fun m => shiftX_comm (fun a b => shiftX (R a) t₂ B b) t₁ u₂ A B m b') u₁ A a'
    _ = shiftX (fun a => shiftX (fun b => shiftX (R a) t₂ B b) u₂ B b') (t₁ + u₁) A a' :=
        shiftX_shiftX _ t₁ u₁ A a'
    _ = shiftX (fun a => shiftX (R a) (t₂ + u₂) B b') (t₁ + u₁) A a' :=
        shiftX_congr (fun a => shiftX_shiftX (R a) t₂ u₂ B b') (t₁ + u₁) A a'

lemma shift_centred (R' : ℕ → ℕ → 𝕜[X]) (c c' t₁ t₂ : 𝕜) (A B a' b' : ℕ) :
    shift (fun a b => shift R' (-c) (-c') A B a b) t₁ t₂ A B a' b'
      = shift R' (t₁ - c) (t₂ - c') A B a' b' := by
  rw [shift_shift, show -c + t₁ = t₁ - c by ring, show -c' + t₂ = t₂ - c' by ring]

lemma shift_zero_base (R' : ℕ → ℕ → 𝕜[X]) {A B a' b' : ℕ} (ha : a' < A) (hb : b' < B) :
    shift R' 0 0 A B a' b' = R' a' b' := by
  unfold shift
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · simp
    · intro b _ hb'
      rcases Nat.lt_or_ge b b' with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp
      · rw [zero_pow (show b - b' ≠ 0 by omega)]; simp
    · intro h; exact absurd (Finset.mem_range.2 hb) h
  · intro a _ ha'
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases Nat.lt_or_ge a a' with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [zero_pow (show a - a' ≠ 0 by omega)]; simp
  · intro h; exact absurd (Finset.mem_range.2 ha) h

lemma cond3_centred_iff (R' : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w x y : ℕ) (c c' : 𝕜) :
    Cond3 (fun a b => shift R' (-c) (-c') A B a b) cA cB k ℓ A B w x y ↔
      ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
        (X - C (muP cA cB k ℓ e d i j)) ^ (w - (e * (x + a') + d * (y + b'))) ∣
          shift R' ((i : 𝕜) - c) ((j : 𝕜) - c') A B a' b' := by
  simp only [Cond3, shift_centred]

lemma shift_of_zero {S : ℕ → ℕ → 𝕜[X]} (h : ∀ a b, S a b = 0) (t₁ t₂ : 𝕜) (A B a' b' : ℕ) :
    shift S t₁ t₂ A B a' b' = 0 := by
  unfold shift
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [h a b, mul_zero]

lemma ne_zero_of_centred {R' : ℕ → ℕ → 𝕜[X]} {c c' : 𝕜} {A B a' b' : ℕ} (ha : a' < A) (hb : b' < B)
    (h : ∀ a b, shift R' (-c) (-c') A B a b = 0) : R' a' b' = 0 := by
  have h0 : shift (fun a b => shift R' (-c) (-c') A B a b) c c' A B a' b' = 0 :=
    shift_of_zero h c c' A B a' b'
  rwa [shift_centred, sub_self, sub_self, shift_zero_base R' ha hb] at h0

lemma cast_refl_index {k i : ℕ} (hi : i < k) : ((k - 1 - i : ℕ) : 𝕜) = (k : 𝕜) - 1 - (i : 𝕜) := by
  have h1 : 1 ≤ k := by omega
  have h2 : i ≤ k - 1 := by omega
  rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]

lemma dPg_translate (xs : ℕ → 𝕜) (c : 𝕜) (k i : ℕ) :
    dPg (fun n => xs n + c) k i = dPg xs k i := by
  unfold dPg
  exact Finset.prod_congr rfl fun i' _ => by ring

lemma dPg_reflect {xs : ℕ → 𝕜} {k : ℕ} (hrefl : ∀ n < k, xs (k - 1 - n) = - xs n) {i : ℕ}
    (hi : i < k) : dPg xs k (k - 1 - i) = (-1) ^ (k - 1) * dPg xs k i := by
  classical
  have hset : (range k).erase (k - 1 - i) = ((range k).erase i).image (fun m => k - 1 - m) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hne, hm⟩
      exact ⟨k - 1 - m, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨hne, hn⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  have hinj : ∀ m ∈ (range k).erase i, ∀ m' ∈ (range k).erase i,
      k - 1 - m = k - 1 - m' → m = m' := by
    intro m hm m' hm' h
    simp only [Finset.mem_erase, Finset.mem_range] at hm hm'
    omega
  unfold dPg
  rw [hset, Finset.prod_image hinj]
  have hfac : ∀ m ∈ (range k).erase i,
      xs (k - 1 - i) - xs (k - 1 - m) = -(xs i - xs m) := by
    intro m hm
    simp only [Finset.mem_erase, Finset.mem_range] at hm
    rw [hrefl i hi, hrefl m hm.2]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_range.2 hi),
    Finset.card_range]

lemma dPg_int_reflect {k i : ℕ} (hi : i < k) :
    dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k (k - 1 - i)
      = (-1) ^ (k - 1) * dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i := by
  have htr : ∀ m : ℕ, dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k m
      = dPg (fun n : ℕ => (n : 𝕜) - ((k : 𝕜) - 1) / 2) k m := by
    intro m
    unfold dPg
    refine Finset.prod_congr rfl fun i' _ => ?_
    show (m : 𝕜) - (i' : 𝕜)
      = ((m : 𝕜) - ((k : 𝕜) - 1) / 2) - ((i' : 𝕜) - ((k : 𝕜) - 1) / 2)
    ring
  rw [htr (k - 1 - i), htr i]
  refine dPg_reflect (fun n hn => ?_) hi
  rw [cast_refl_index hn]
  ring

lemma neg_one_pow_mod_two (m : ℕ) : (-1 : 𝕜) ^ m = (-1) ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]
  simp

lemma div_neg_one_pow (a b : 𝕜) (m : ℕ) : a / ((-1) ^ m * b) = (-1) ^ m * (a / b) := by
  have h : ((-1 : 𝕜) ^ m)⁻¹ = (-1) ^ m := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_pow]
    norm_num
  rw [div_eq_mul_inv, mul_inv, h, div_eq_mul_inv]
  ring

lemma muP_reflect_x (cA cB : 𝕜) (k ℓ e d : ℕ) {i : ℕ} (hi : i < k) (j : ℕ) :
    muP cA cB k ℓ e d (k - 1 - i) j = (-1) ^ (k - 1) * muP cA cB k ℓ e d i j := by
  unfold muP
  rw [dPg_int_reflect hi,
    show cB * (d : 𝕜) * ((-1) ^ (k - 1) * dPg (fun n : ℕ => (n : 𝕜)) k i)
      = (-1) ^ (k - 1) * (cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i) by ring,
    div_neg_one_pow]

lemma muP_reflect_y (cA cB : 𝕜) (k ℓ e d i : ℕ) {j : ℕ} (hj : j < ℓ) :
    muP cA cB k ℓ e d i (ℓ - 1 - j) = (-1) ^ (ℓ - 1) * muP cA cB k ℓ e d i j := by
  unfold muP
  rw [dPg_int_reflect hj]
  ring

def ctr (n : ℕ) : 𝕜 := ((n : 𝕜) - 1) / 2

def colC (cA cB : 𝕜) (k ℓ : ℕ) (p : ℕ × ℕ × ℕ) (i j : ℕ) : 𝕜 :=
  ((i : 𝕜) - ctr k) ^ p.1 * ((j : 𝕜) - ctr ℓ) ^ p.2.1 * muP cA cB k ℓ 1 1 i j ^ p.2.2

lemma colC_reflect_x {cA cB : 𝕜} {k ℓ : ℕ} (p : ℕ × ℕ × ℕ) {u : ℕ}
    (hu : (p.1 + (k - 1) * p.2.2) % 2 = u % 2) {i : ℕ} (hi : i < k) (j : ℕ) :
    colC cA cB k ℓ p (k - 1 - i) j = (-1) ^ u * colC cA cB k ℓ p i j := by
  have hsign : ((-1 : 𝕜)) ^ (p.1 + (k - 1) * p.2.2) = (-1) ^ u := by
    rw [neg_one_pow_mod_two, hu, ← neg_one_pow_mod_two]
  unfold colC
  rw [cast_refl_index hi, muP_reflect_x cA cB k ℓ 1 1 hi j,
    show (k : 𝕜) - 1 - (i : 𝕜) - ctr k = -((i : 𝕜) - ctr k) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign, pow_add]
  ring

lemma colC_reflect_y {cA cB : 𝕜} {k ℓ : ℕ} (p : ℕ × ℕ × ℕ) {v : ℕ}
    (hv : (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2) (i : ℕ) {j : ℕ} (hj : j < ℓ) :
    colC cA cB k ℓ p i (ℓ - 1 - j) = (-1) ^ v * colC cA cB k ℓ p i j := by
  have hsign : ((-1 : 𝕜)) ^ (p.2.1 + (ℓ - 1) * p.2.2) = (-1) ^ v := by
    rw [neg_one_pow_mod_two, hv, ← neg_one_pow_mod_two]
  unfold colC
  rw [cast_refl_index hj, muP_reflect_y cA cB k ℓ 1 1 i hj,
    show (ℓ : 𝕜) - 1 - (j : 𝕜) - ctr ℓ = -((j : 𝕜) - ctr ℓ) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign, pow_add]
  ring

theorem exists_grid_relation_colC {cA cB : 𝕜} (k ℓ u v : ℕ) {S : Finset (ℕ × ℕ × ℕ)}
    (hu : ∀ p ∈ S, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ S, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < S.card) :
    ∃ g : ℕ × ℕ × ℕ → 𝕜, (∀ i < k, ∀ j < ℓ,
        (∑ p ∈ S, g p * colC cA cB k ℓ p i j) = 0) ∧ ∃ p ∈ S, g p ≠ 0 :=
  exists_grid_relation k ℓ u v (colC cA cB k ℓ)
    (fun p hp i hi j => colC_reflect_x p (hu p hp) hi j)
    (fun p hp i j hj => colC_reflect_y p (hv p hp) i hj) hcard

def famOf (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜) (a b : ℕ) : 𝕜[X] :=
  ∑ p ∈ Sset.filter (fun p => (p.1, p.2.1) = (a, b)), C (g p) * X ^ p.2.2

lemma eval_famOf (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜) (a b : ℕ) (z : 𝕜) :
    (famOf Sset g a b).eval z
      = ∑ p ∈ Sset.filter (fun p => (p.1, p.2.1) = (a, b)), g p * z ^ p.2.2 := by
  simp [famOf, eval_finsetSum]

lemma natDegree_famOf_lt {w : ℕ} (hw : 0 < w) (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hr : ∀ p ∈ Sset, p.2.2 < w) (a b : ℕ) :
    (famOf Sset g a b).natDegree < w := by
  have hle : (famOf Sset g a b).natDegree ≤ w - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun q hq => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    have := hr q (Finset.mem_filter.1 hq).1
    omega
  omega

lemma coeff_famOf (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜) {a b r : ℕ}
    (hp : (a, b, r) ∈ Sset) : (famOf Sset g a b).coeff r = g (a, b, r) := by
  classical
  rw [famOf, finsetSum_coeff, Finset.sum_eq_single (a, b, r)]
  · simp
  · intro q hq hqp
    obtain ⟨q1, q2, q3⟩ := q
    have hq' := (Finset.mem_filter.1 hq).2
    simp only [Prod.mk.injEq] at hq'
    simp only [ne_eq, Prod.mk.injEq, not_and] at hqp
    have h3 : q3 ≠ r := fun h => hqp hq'.1 hq'.2 h
    simp [coeff_C_mul, coeff_X_pow, Ne.symm h3]
  · intro h
    refine absurd ?_ h
    exact Finset.mem_filter.mpr ⟨hp, rfl⟩

lemma famOf_ne_zero {Sset : Finset (ℕ × ℕ × ℕ)} {g : ℕ × ℕ × ℕ → 𝕜} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ Sset) (hg : g p ≠ 0) : famOf Sset g p.1 p.2.1 ≠ 0 := by
  intro h
  apply hg
  have hc := coeff_famOf Sset g (a := p.1) (b := p.2.1) (r := p.2.2) hp
  rw [h] at hc
  simpa using hc.symm

lemma coeff_famOf_eq_zero (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜) {a b r : ℕ}
    (hp : (a, b, r) ∉ Sset) : (famOf Sset g a b).coeff r = 0 := by
  classical
  rw [famOf, finsetSum_coeff]
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨q1, q2, q3⟩ := q
  have hq' := (Finset.mem_filter.1 hq).2
  simp only [Prod.mk.injEq] at hq'
  have h3 : q3 ≠ r := by
    intro h
    refine absurd ?_ hp
    have hqe : (q1, q2, q3) = (a, b, r) := by rw [hq'.1, hq'.2, h]
    rw [← hqe]
    exact (Finset.mem_filter.1 hq).1
  simp [coeff_C_mul, coeff_X_pow, Ne.symm h3]

lemma shift_out_of_range (R' : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) {A B a' b' : ℕ}
    (h : ¬ (a' < A ∧ b' < B)) : shift R' t₁ t₂ A B a' b' = 0 := by
  unfold shift
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_range] at ha hb
  rcases not_and_or.1 h with hA | hB
  · rw [Nat.choose_eq_zero_of_lt (show a < a' by omega)]; simp
  · rw [Nat.choose_eq_zero_of_lt (show b < b' by omega)]; simp

lemma shift_coeff_eq_zero (R' : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) (A B a' b' r : ℕ)
    (h0 : ∀ a b, a < A → b < B → a' ≤ a → b' ≤ b → (R' a b).coeff r = 0) :
    (shift R' t₁ t₂ A B a' b').coeff r = 0 := by
  classical
  rw [shift, finsetSum_coeff]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_range] at ha hb
  by_cases ha' : a' ≤ a
  · by_cases hb' : b' ≤ b
    · rw [coeff_C_mul, h0 a b ha hb ha' hb', mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show b < b' by omega)]; simp
  · rw [Nat.choose_eq_zero_of_lt (show a < a' by omega)]; simp

lemma shift_support {R' : ℕ → ℕ → 𝕜[X]} {t₁ t₂ : 𝕜} {A B a' b' r : ℕ}
    (hne : (shift R' t₁ t₂ A B a' b').coeff r ≠ 0) :
    ∃ a b, a < A ∧ b < B ∧ a' ≤ a ∧ b' ≤ b ∧ (R' a b).coeff r ≠ 0 := by
  classical
  by_contra hcon
  refine hne (shift_coeff_eq_zero R' t₁ t₂ A B a' b' r fun a b ha hb ha' hb' => ?_)
  by_contra hz
  exact hcon ⟨a, b, ha, hb, ha', hb', hz⟩

lemma eval_shift_famOf {A B : ℕ} (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜)
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (t₁ t₂ z : 𝕜) :
    (shift (famOf Sset g) t₁ t₂ A B 0 0).eval z
      = ∑ p ∈ Sset, g p * (t₁ ^ p.1 * t₂ ^ p.2.1 * z ^ p.2.2) := by
  classical
  have hmem : ∀ p ∈ Sset, (p.1, p.2.1) ∈ range A ×ˢ range B := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbox p hp
    simp [Finset.mem_product, h1, h2]
  rw [eval_shift_zero_zero, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to hmem
      (fun p => g p * (t₁ ^ p.1 * t₂ ^ p.2.1 * z ^ p.2.2))]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨a, b⟩ := y
  rw [eval_famOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := (Finset.mem_filter.1 hq).2
  simp only [Prod.mk.injEq] at hq'
  rw [hq'.1, hq'.2]
  ring

theorem cond3_of_class_overflow (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 0 < A) (hB : 0 < B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ 3) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B 3 1 1 ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 4) (by norm_num) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_three_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

def iterFam (R : ℕ → ℕ → 𝕜[X]) (Ag w h : ℕ) (A : ℕ → ℕ) : ℕ → ℕ → ℕ → 𝕜[X]
  | 0 => R
  | i + 1 => dxFam (iterFam R Ag w h A i) Ag (A i) w h

@[simp] lemma iterFam_zero (R : ℕ → ℕ → 𝕜[X]) (Ag w h : ℕ) (A : ℕ → ℕ) :
    iterFam R Ag w h A 0 = R := rfl

lemma iterFam_succ (R : ℕ → ℕ → 𝕜[X]) (Ag w h : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    iterFam R Ag w h A (i + 1) = dxFam (iterFam R Ag w h A i) Ag (A i) w h := rfl

lemma iterFam_natDegree_le {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (Ag h : ℕ) (A : ℕ → ℕ) : ∀ i a b, (iterFam R Ag w h A i a b).natDegree ≤ w
  | 0 => hR
  | i + 1 => fun a b => dxFam_natDegree_le _ _ _ _ _ a b

theorem iterFam_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ B w x y h Ag : ℕ} {A : ℕ → ℕ} (hAg : Ag + 1 = k)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hstep : ∀ i, A i + w + h ≤ A (i + 1))
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y)
    (hT0 : Cond3 R cA cB k ℓ (A 0) B w x y) :
    ∀ i, Cond3 (iterFam R Ag w h A i) cA cB k ℓ (A i) B w x y := by
  intro i
  induction i with
  | zero => exact hT0
  | succ i ih =>
      exact dxFam_cond3 hcB hAg (iterFam_natDegree_le hR Ag h A i) (hstep i) hlast ih

def widths (A₀ w h : ℕ) (i : ℕ) : ℕ := A₀ + i * (w + h)

lemma widths_zero (A₀ w h : ℕ) : widths A₀ w h 0 = A₀ := by simp [widths]

lemma widths_step (A₀ w h : ℕ) (i : ℕ) : widths A₀ w h i + w + h ≤ widths A₀ w h (i + 1) := by
  simp only [widths]
  ring_nf
  omega

lemma hlast_three : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → 3 ≤ e * (1 + 1) + d * 1 := by
  intro e d he hd
  omega

theorem iterFam_cond3_three {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ A₀ B Ag : ℕ}
    (hAg : Ag + 1 = k) (hR : ∀ a b, (R a b).natDegree ≤ 3)
    (hT0 : Cond3 R cA cB k ℓ A₀ B 3 1 1) :
    ∀ i, Cond3 (iterFam R Ag 3 1 (widths A₀ 3 1) i) cA cB k ℓ (widths A₀ 3 1 i) B 3 1 1 :=
  iterFam_cond3 hcB hAg hR (widths_step A₀ 3 1) hlast_three
    (by rw [widths_zero]; exact hT0)

lemma kX_eq_zero_of_ge {A w h m a r a' : ℕ} (hr : r ≤ w) (hm : w + h = m + 1)
    (ha' : a + m < a') : kX (𝕜 := 𝕜) A w h a r a' = 0 := by
  rcases Nat.lt_or_ge (w + h + a) a' with h1 | h1
  · exact kX_eq_zero_of_gt hr h1
  · have he : a' = w + h + a := by omega
    subst he
    exact kX_top hr

lemma coeff_dxFam (R : ℕ → ℕ → 𝕜[X]) (Ag A w h a' b r : ℕ) (hr : r ≤ w) :
    (dxFam R Ag A w h a' b).coeff r
      = ∑ a ∈ range A, kX Ag w h a r a' * (R a b).coeff r := by
  rw [dxFam, finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single r]
  · simp [mul_assoc, coeff_C_mul, coeff_X_pow]
  · intro r' _ hr'
    simp [mul_assoc, coeff_C_mul, coeff_X_pow, Ne.symm hr']
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma iterFam_coeff_zero_of_gt {R : ℕ → ℕ → 𝕜[X]} {Ag w h m : ℕ} {A : ℕ → ℕ} {b r a₀ : ℕ}
    (hr : r ≤ w) (hm : w + h = m + 1)
    (h0 : ∀ a₁, a₀ < a₁ → (R a₁ b).coeff r = 0) :
    ∀ j a₁, a₀ + j * m < a₁ → (iterFam R Ag w h A j a₁ b).coeff r = 0 := by
  intro j
  induction j with
  | zero =>
      intro a₁ ha₁
      rw [iterFam_zero]
      exact h0 a₁ (by simpa using ha₁)
  | succ j ih =>
      intro a₁ ha₁
      rw [iterFam_succ, coeff_dxFam _ _ _ _ _ _ _ _ hr]
      refine Finset.sum_eq_zero fun a _ => ?_
      rcases Nat.lt_or_ge (a₀ + j * m) a with hcase | hcase
      · rw [ih a hcase, mul_zero]
      · have heq : a₀ + (j + 1) * m = a₀ + j * m + m := by ring
        rw [heq] at ha₁
        rw [kX_eq_zero_of_ge hr hm (lt_of_le_of_lt (Nat.add_le_add_right hcase m) ha₁), zero_mul]

theorem hmaxcol_iterFam {R : ℕ → ℕ → 𝕜[X]} {Ag : ℕ} {A : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)}
    (hr : ∀ p ∈ G, p.2.2 ≤ 3)
    (h0 : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0) :
    ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (3 + 1 - 1) < a₁ →
      (iterFam R Ag 3 1 A j a₁ p.2.1).coeff p.2.2 = 0 := by
  intro p hp j a₁ ha₁
  exact iterFam_coeff_zero_of_gt (m := 3) (hr p hp) (by norm_num) (h0 p hp) j a₁
    (by simpa using ha₁)

theorem hAcol_widths {A₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (hG : ∀ p ∈ G, p.1 < A₀) :
    ∀ p ∈ G, ∀ j, p.1 + j * (3 + 1 - 1) < widths A₀ 3 1 j := by
  intro p hp j
  have h1 := hG p hp
  simp only [widths]
  have h2 : j * (3 + 1) = j * 3 + j := by ring
  have h3 : j * (3 + 1 - 1) = j * 3 := by norm_num
  omega

private lemma alpha_cancel {k : ℕ} (a₁ a₂ r₁ r₂ : ℕ) (h1 : a₁ < k) (h2 : a₂ < k)
    (heq : a₁ + k * r₂ = a₂ + k * r₁) : r₁ = r₂ ∧ a₁ = a₂ := by
  obtain ⟨K₁, hK₁⟩ : ∃ K, k * r₁ = K := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, k * r₂ = K := ⟨_, rfl⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
  · exfalso
    have hmul : k * r₁ + k ≤ k * r₂ := by
      calc k * r₁ + k = k * (r₁ + 1) := by ring
        _ ≤ k * r₂ := Nat.mul_le_mul_left k hlt
    rw [hK₁, hK₂] at hmul heq
    omega
  · subst heqr
    rw [hK₁] at heq
    exact ⟨rfl, by omega⟩
  · exfalso
    have hmul : k * r₂ + k ≤ k * r₁ := by
      calc k * r₂ + k = k * (r₂ + 1) := by ring
        _ ≤ k * r₁ := Nat.mul_le_mul_left k hgt
    rw [hK₁, hK₂] at hmul heq
    omega

theorem hinj_of_lt {Ag k : ℕ} (hAg : Ag + 1 = k) {G : Finset (ℕ × ℕ × ℕ)}
    (hcol : ∀ p ∈ G, p.1 < k)
    (hrow : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2.2 = q.2.2 → p.2.1 = q.2.1) :
    ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
  intro p hp q hq hα
  have hk : ((Ag : 𝕜) + 1) = (k : 𝕜) := by
    rw [← hAg]; push_cast; ring
  rw [alphaV, alphaV, hk] at hα
  have hcast : ((p.1 + k * q.2.2 : ℕ) : 𝕜) = ((q.1 + k * p.2.2 : ℕ) : 𝕜) := by
    push_cast
    linear_combination hα
  have hnat : p.1 + k * q.2.2 = q.1 + k * p.2.2 := Nat.cast_injective hcast
  obtain ⟨hr, ha⟩ := alpha_cancel p.1 q.1 p.2.2 q.2.2 (hcol p hp) (hcol q hq) hnat
  have hb := hrow p hp q hq ha hr
  obtain ⟨a₁, b₁, r₁⟩ := p
  obtain ⟨a₂, b₂, r₂⟩ := q
  simp only at ha hb hr
  simp [ha, hb, hr]

lemma expo_cast (k ℓ m n w : ℕ) (p : ℕ × ℕ × ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : p.2.2 ≤ w) :
    (expo k ℓ m n w p : ℤ)
      = p.1 * m + p.2.1 * n + p.2.2 * ((m : ℤ) - 1 + ℓ * n)
        + ((w : ℤ) - p.2.2) * ((n : ℤ) - 1 + k * m) := by
  unfold expo
  push_cast [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_sub hr]
  ring

lemma weight_eq_of_expo_eq {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p q : ℕ × ℕ × ℕ}
    (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w) (hrr : p.2.2 = q.2.2)
    (h : expo k ℓ m n w p = expo k ℓ m n w q) :
    (p.1 : ℤ) * m + p.2.1 * n = (q.1 : ℤ) * m + q.2.1 * n := by
  have he : (expo k ℓ m n w p : ℤ) = expo k ℓ m n w q := by exact_mod_cast h
  rw [expo_cast k ℓ m n w p hm hn hrp, expo_cast k ℓ m n w q hm hn hrq, hrr] at he
  linarith

theorem slack_eq_of_expo_eq {k ℓ m n w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p q : ℕ × ℕ × ℕ}
    (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w) (hrr : p.2.2 = q.2.2)
    (h : expo k ℓ m n w p = expo k ℓ m n w q) :
    slack k ℓ m n w x y p = slack k ℓ m n w x y q := by
  have hab := weight_eq_of_expo_eq hm hn hrp hrq hrr h
  unfold slack
  rw [hrr]
  linear_combination -hab

theorem hrow_of_expo {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {G : Finset (ℕ × ℕ × ℕ)} {E : ℕ}
    (hG : ∀ p ∈ G, expo k ℓ m n w p = E) (hrw : ∀ p ∈ G, p.2.2 ≤ w) :
    ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2.2 = q.2.2 → p.2.1 = q.2.1 := by
  intro p hp q hq ha hrr
  have hab := weight_eq_of_expo_eq hm hn (hrw p hp) (hrw q hq) hrr
    ((hG p hp).trans (hG q hq).symm)
  rw [ha] at hab
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have : (p.2.1 : ℤ) = q.2.1 := by
    have h' : (p.2.1 : ℤ) * n = (q.2.1 : ℤ) * n := by linarith
    exact mul_right_cancel₀ (ne_of_gt hn0) h'
  exact_mod_cast this

theorem hinj_of_expo {Ag k ℓ m n w : ℕ} (hAg : Ag + 1 = k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {G : Finset (ℕ × ℕ × ℕ)} {E : ℕ} (hcol : ∀ p ∈ G, p.1 < k)
    (hG : ∀ p ∈ G, expo k ℓ m n w p = E) (hrw : ∀ p ∈ G, p.2.2 ≤ w) :
    ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q :=
  hinj_of_lt hAg hcol (hrow_of_expo hm hn hG hrw)

theorem exists_max_expo {k ℓ m n w A B : ℕ} (R : ℕ → ℕ → 𝕜[X])
    (hne : ∃ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    ∃ E, (∃ p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
        (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧ expo k ℓ m n w p₀ = E) ∧
      ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
        (R p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ m n w p ≤ E := by
  classical
  obtain ⟨p, hp, hc⟩ := hne
  set T := (range A ×ˢ (range B ×ˢ range (w + 1))).filter
    (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0) with hT
  have hTne : T.Nonempty := ⟨p, by rw [hT]; exact Finset.mem_filter.2 ⟨hp, hc⟩⟩
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image T (expo k ℓ m n w) hTne
  rw [hT, Finset.mem_filter] at hp₀
  refine ⟨expo k ℓ m n w p₀, ⟨p₀, hp₀.1, hp₀.2, rfl⟩, fun q hq hcq => ?_⟩
  exact hmax q (by rw [hT]; exact Finset.mem_filter.2 ⟨hq, hcq⟩)

lemma slack_pos_iff_three (k l m n a b r : ℕ) :
    0 < slack k l m n 3 1 1 (a, b, r) ↔ (m : ℤ) * a + n * b < DmR k l m n r := by
  rw [slack_three]
  omega

theorem moments_of_biv_shift_relations {ι : Type*} {S : Finset ι} {α β d : ι → 𝕜} {N : ℕ}
    {c₁ K₁ c₂ K₂ : 𝕜}
    (h : ∀ i j : ℕ, i + j + 1 ≤ N →
      ∑ t ∈ S, d t * ((∏ u ∈ range i, (α t + (c₁ * u + K₁))) *
        ∏ v ∈ range j, (β t + (c₂ * v + K₂))) = 0) :
    ∀ i j : ℕ, i + j + 1 ≤ N → ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0 := by
  intro i j hij
  obtain ⟨cc, hcc⟩ := mem_span_triangular (P := fun u => shiftPoly (1 : 𝕜) c₁ K₁ u)
    (fun u => (shiftPoly_natDegree one_ne_zero c₁ K₁ u).le)
    (fun u => shiftPoly_coeff one_ne_zero c₁ K₁ u) i (X ^ i) (by simp)
  obtain ⟨ee, hee⟩ := mem_span_triangular (P := fun v => shiftPoly (1 : 𝕜) c₂ K₂ v)
    (fun v => (shiftPoly_natDegree one_ne_zero c₂ K₂ v).le)
    (fun v => shiftPoly_coeff one_ne_zero c₂ K₂ v) j (X ^ j) (by simp)
  have hα : ∀ t : ι, α t ^ i
      = ∑ u ∈ range (i + 1), cc u * ∏ x ∈ range u, (α t + (c₁ * x + K₁)) := by
    intro t
    have hev := congrArg (fun P : 𝕜[X] => P.eval (α t)) hcc
    simpa [eval_finsetSum, shiftPoly_eval] using hev
  have hβ : ∀ t : ι, β t ^ j
      = ∑ v ∈ range (j + 1), ee v * ∏ y ∈ range v, (β t + (c₂ * y + K₂)) := by
    intro t
    have hev := congrArg (fun P : 𝕜[X] => P.eval (β t)) hee
    simpa [eval_finsetSum, shiftPoly_eval] using hev
  calc ∑ t ∈ S, d t * (α t ^ i * β t ^ j)
      = ∑ t ∈ S, ∑ u ∈ range (i + 1), ∑ v ∈ range (j + 1),
          cc u * ee v * (d t * ((∏ x ∈ range u, (α t + (c₁ * x + K₁))) *
            ∏ y ∈ range v, (β t + (c₂ * y + K₂)))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hα t, hβ t, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u ∈ range (i + 1), ∑ v ∈ range (j + 1), cc u * ee v *
          ∑ t ∈ S, d t * ((∏ x ∈ range u, (α t + (c₁ * x + K₁))) *
            ∏ y ∈ range v, (β t + (c₂ * y + K₂))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        rw [Finset.mem_range] at hu hv
        rw [h u v (by omega), mul_zero]

def iterFamY (R : ℕ → ℕ → 𝕜[X]) (Bg w h : ℕ) (B : ℕ → ℕ) : ℕ → ℕ → ℕ → 𝕜[X]
  | 0 => R
  | j + 1 => dyFam (iterFamY R Bg w h B j) Bg (B j) w h

@[simp] lemma iterFamY_zero (R : ℕ → ℕ → 𝕜[X]) (Bg w h : ℕ) (B : ℕ → ℕ) :
    iterFamY R Bg w h B 0 = R := rfl

lemma iterFamY_succ (R : ℕ → ℕ → 𝕜[X]) (Bg w h : ℕ) (B : ℕ → ℕ) (j : ℕ) :
    iterFamY R Bg w h B (j + 1) = dyFam (iterFamY R Bg w h B j) Bg (B j) w h := rfl

lemma iterFamY_natDegree_le {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (Bg h : ℕ) (B : ℕ → ℕ) : ∀ j a b, (iterFamY R Bg w h B j a b).natDegree ≤ w
  | 0 => hR
  | j + 1 => fun a b => dyFam_natDegree_le _ _ _ _ _ a b

theorem iterFamY_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A w x y h Bg : ℕ} {B : ℕ → ℕ} (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hstep : ∀ j, B j + w + h ≤ B (j + 1))
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h))
    (hT0 : Cond3 R cA cB k ℓ A (B 0) w x y) :
    ∀ j, Cond3 (iterFamY R Bg w h B j) cA cB k ℓ A (B j) w x y := by
  intro j
  induction j with
  | zero => exact hT0
  | succ j ih =>
      exact dyFam_cond3 hcB hBg (iterFamY_natDegree_le hR Bg h B j) (hstep j) hlast ih

lemma kY_eq_zero_of_ge {B w h m b r b' : ℕ} (hr : r ≤ w + h) (hm : w + h = m + 1)
    (hb' : b + m < b') : kY (𝕜 := 𝕜) B w h b r b' = 0 := by
  rcases Nat.lt_or_ge (w + h + b) b' with h1 | h1
  · exact kY_eq_zero_of_gt hr h1
  · have he : b' = w + h + b := by omega
    subst he
    exact kY_top hr

lemma iterFamY_coeff_zero_of_gt {R : ℕ → ℕ → 𝕜[X]} {Bg w h m : ℕ} {B : ℕ → ℕ} {a r b₀ : ℕ}
    (hr : r ≤ w) (hm : w + h = m + 1)
    (h0 : ∀ b₁, b₀ < b₁ → (R a b₁).coeff r = 0) :
    ∀ j b₁, b₀ + j * m < b₁ → (iterFamY R Bg w h B j a b₁).coeff r = 0 := by
  intro j
  induction j with
  | zero =>
      intro b₁ hb₁
      rw [iterFamY_zero]
      exact h0 b₁ (by simpa using hb₁)
  | succ j ih =>
      intro b₁ hb₁
      rw [iterFamY_succ, dyFam_coeff _ _ _ _ _ _ _ hr]
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases Nat.lt_or_ge (b₀ + j * m) b with hcase | hcase
      · rw [ih b hcase, mul_zero]
      · have heq : b₀ + (j + 1) * m = b₀ + j * m + m := by ring
        rw [heq] at hb₁
        rw [kY_eq_zero_of_ge (by omega) hm
          (lt_of_le_of_lt (Nat.add_le_add_right hcase m) hb₁), zero_mul]

def iterFamXY (R : ℕ → ℕ → 𝕜[X]) (Ag Bg w h : ℕ) (A B : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ → 𝕜[X] :=
  iterFamY (iterFam R Ag w h A i) Bg w h B j

theorem iterFamXY_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ w x y h Ag Bg : ℕ} {A B : ℕ → ℕ} (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hstepA : ∀ i, A i + w + h ≤ A (i + 1)) (hstepB : ∀ j, B j + w + h ≤ B (j + 1))
    (hlastX : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y)
    (hlastY : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h))
    (hT0 : Cond3 R cA cB k ℓ (A 0) (B 0) w x y) :
    ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y := by
  intro i j
  exact iterFamY_cond3 hcB hBg (iterFam_natDegree_le hR Ag h A i) hstepB hlastY
    (iterFam_cond3 hcB hAg hR hstepA hlastX hT0 i) j

lemma iterFam_coeff_zero_of_row {R : ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {r b₀ : ℕ}
    (hr : r ≤ w) (h0 : ∀ a₁ b₁, b₀ < b₁ → (R a₁ b₁).coeff r = 0) :
    ∀ i a₁ b₁, b₀ < b₁ → (iterFam R Ag w h A i a₁ b₁).coeff r = 0 := by
  intro i
  induction i with
  | zero => intro a₁ b₁ hb; exact h0 a₁ b₁ hb
  | succ i ih =>
      intro a₁ b₁ hb
      rw [iterFam_succ, dxFam_coeff _ _ _ _ _ _ _ hr]
      exact Finset.sum_eq_zero fun a _ => by rw [ih a b₁ hb, mul_zero]

lemma dxFam_support {R : ℕ → ℕ → 𝕜[X]} {Ag A w h c a' b r : ℕ} (hr : r ≤ w) (hc : w + h = c + 1)
    (hne : (dxFam R Ag A w h a' b).coeff r ≠ 0) :
    ∃ a, (R a b).coeff r ≠ 0 ∧ a' ≤ a + c := by
  rw [dxFam_coeff R Ag A w h a' b hr] at hne
  obtain ⟨a, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨a, fun h0 => hterm (by rw [h0, mul_zero]), ?_⟩
  by_contra hgt
  exact hterm (by rw [kX_eq_zero_of_ge hr hc (by omega), zero_mul])

lemma iterFam_support {R : ℕ → ℕ → 𝕜[X]} {Ag w h c : ℕ} {A : ℕ → ℕ} {r : ℕ}
    (hr : r ≤ w) (hc : w + h = c + 1) :
    ∀ (i a' b : ℕ), (iterFam R Ag w h A i a' b).coeff r ≠ 0 →
      ∃ a, (R a b).coeff r ≠ 0 ∧ a' ≤ a + i * c := by
  intro i
  induction i with
  | zero => intro a' b hne; exact ⟨a', by simpa using hne, by simp⟩
  | succ i ih =>
      intro a' b hne
      rw [iterFam_succ] at hne
      obtain ⟨a₁, hne₁, hle₁⟩ := dxFam_support (c := c) hr hc hne
      obtain ⟨a₀, hne₀, hle₀⟩ := ih a₁ b hne₁
      refine ⟨a₀, hne₀, ?_⟩
      have hmul : (i + 1) * c = i * c + c := by ring
      omega

lemma iterFam_coeff_zero_of_row' {R : ℕ → ℕ → 𝕜[X]} {Ag w h c : ℕ} {A : ℕ → ℕ} {r b₀ a₀ : ℕ}
    (hr : r ≤ w) (hc : w + h = c + 1)
    (h0 : ∀ a₁ b₁, b₀ < b₁ → a₀ ≤ a₁ → (R a₁ b₁).coeff r = 0) :
    ∀ i b₁, b₀ < b₁ → (iterFam R Ag w h A i (a₀ + i * c) b₁).coeff r = 0 := by
  intro i b₁ hb₁
  by_contra hne
  obtain ⟨a₁, hne₁, hle₁⟩ := iterFam_support (c := c) hr hc i (a₀ + i * c) b₁ hne
  exact hne₁ (h0 a₁ b₁ hb₁ (by omega))

theorem iterFamXY_corner {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ} {a b r : ℕ}
    (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hcol : ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0)
    (hrow : ∀ a₁ b₁, b < b₁ → a ≤ a₁ → (R a₁ b₁).coeff r = 0)
    (hA : ∀ i, a + i * (w + h - 1) < A i) (hB : ∀ j, b + j * (w + h - 1) < B j) (i j : ℕ) :
    (iterFamXY R Ag Bg w h A B i j (a + i * (w + h - 1)) (b + j * (w + h - 1))).coeff r
      = (∏ t ∈ range j, (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r)
            - ((w : 𝕜) + h) * Bg))
        * ((∏ t ∈ range i, (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r)
            + ((w : 𝕜) - h * Ag))) * (R a b).coeff r) := by
  have hm : w + h = (w + h - 1) + 1 := by omega
  have hmaxY : ∀ j' : ℕ, ∀ b₁, b + j' * (w + h - 1) < b₁ →
      (iterFamY (iterFam R Ag w h A i) Bg w h B j' (a + i * (w + h - 1)) b₁).coeff r = 0 :=
    fun j' b₁ hb₁ => iterFamY_coeff_zero_of_gt hr hm
      (fun b₂ hb₂ => iterFam_coeff_zero_of_row' hr hm hrow i b₂ hb₂) j' b₁ hb₁
  have hY := dy_iter_top (F := iterFamY (iterFam R Ag w h A i) Bg w h B)
      (fun j' => iterFamY_succ _ _ _ _ _ j') hr hwh hmaxY hB j
  have hX := dx_iter_top (F := iterFam R Ag w h A) (fun i' => iterFam_succ _ _ _ _ _ i')
      hr hwh (fun i' a₁ ha₁ => iterFam_coeff_zero_of_gt hr hm hcol i' a₁ ha₁) hA i
  rw [iterFamXY, hY]
  simp only [iterFamY_zero] at *
  rw [hX]
  simp only [iterFam_zero]

def betaV (Bg : ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 := (p.2.1 : 𝕜) + ((Bg : 𝕜) + 1) * p.2.2

def shiftKY (Bg w h : ℕ) : 𝕜 := -(((w : 𝕜) + h) * Bg)

lemma ywt_eq (Bg w h : ℕ) (p : ℕ × ℕ × ℕ) (j : ℕ) :
    (∏ t ∈ range j, (((p.2.1 : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * p.2.2)
        - ((w : 𝕜) + h) * Bg))
      = ∏ t ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * t + shiftKY Bg w h)) := by
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold betaV shiftKY
  ring

theorem moments_of_biv_shift_relations_gen {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α β d : ι → 𝕜} {c₁ K₁ c₂ K₂ : 𝕜} {Allowed : ℕ → ℕ → Prop}
    (hmono : ∀ i j i' j', i' ≤ i → j' ≤ j → Allowed i j → Allowed i' j')
    (h : ∀ i j, Allowed i j →
      ∑ t ∈ S, d t * ((∏ u ∈ range i, (α t + (c₁ * u + K₁))) *
        ∏ v ∈ range j, (β t + (c₂ * v + K₂))) = 0) :
    ∀ i j, Allowed i j → ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0 := by
  refine eq_zero_of_biv_triangular_moments
    (P := fun u => shiftPoly (1 : 𝕜) c₁ K₁ u) (Q := fun v => shiftPoly (1 : 𝕜) c₂ K₂ v)
    (fun u => (shiftPoly_natDegree one_ne_zero c₁ K₁ u).le)
    (fun u => shiftPoly_coeff one_ne_zero c₁ K₁ u)
    (fun v => (shiftPoly_natDegree one_ne_zero c₂ K₂ v).le)
    (fun v => shiftPoly_coeff one_ne_zero c₂ K₂ v) hmono ?_
  intro i j hij
  simpa [shiftPoly_eval] using h i j hij

lemma group_sum_eq_xy_weak [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) {α β : 𝕜[X]} {k ℓ E : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i j : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
      ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E))
    (hzero : ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E),
      (term (iterFamXY R Ag Bg w h A B i j) w f g α β p).leadingCoeff
      = f.leadingCoeff ^ (i * (w + h - 1)) * g.leadingCoeff ^ (j * (w + h - 1)) *
        ∑ p ∈ G, dV (fun _ => R) w f g α β p *
          ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
            ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) := by
  rw [← Finset.sum_subset hsub (fun q hq hnot => by
        rw [leadingCoeff_term, hzero q hq hnot]; ring),
      Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [leadingCoeff_term]
    have hco := iterFamXY_corner (R := R) (Ag := Ag) (Bg := Bg) (A := A) (B := B)
      (hr p hp) hwh (hcol p hp) (hrow p hp) (fun i' => hA p hp i') (fun j' => hB p hp j') i j
    rw [hco, xwt_eq, ywt_eq, pow_add, pow_add]
    simp only [dV]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, b₁, r₁⟩ := p
    obtain ⟨a₂, b₂, r₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, by omega, hpq.2.2⟩

theorem consequence_two_of_tower [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ}
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
        ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expo k ℓ f.natDegree g.natDegree w p = E i j))
    (hzero : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expo k ℓ f.natDegree g.natDegree w p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expo k ℓ f.natDegree g.natDegree w p ≤ E i j)
    (hwit : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p₀ ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 →
          expo k ℓ f.natDegree g.natDegree w p₀ = E i j →
          0 < slack k ℓ f.natDegree g.natDegree w x y p₀)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, p.2.2 = r₀ → (R p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hxs : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range k : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hys : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range ℓ : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hα := alphaP_ne_zero (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA ℓ
  have hβ := betaP_ne_zero (xs := fun n : ℕ => (n : 𝕜)) hf hg hcB k
  set αP := alphaP cA (fun n : ℕ => (n : 𝕜)) f g ℓ with hαdef
  set βP := betaP cB (fun n : ℕ => (n : 𝕜)) f g k with hβdef

  have hrel : ∀ i j : ℕ, (j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀) →
      ∑ p ∈ G, dV (fun _ => R) w f g αP βP p *
        ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
          ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) = 0 := by
    rintro i j ⟨hj, hij⟩
    have hzero' : ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i j),
        (term (iterFamXY R Ag Bg w h A B i j) w f g αP βP p).leadingCoeff = 0 := by
      by_cases hex : ∃ p₀ ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E i j),
          (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0
      · obtain ⟨p₀, hp₀f, hc₀⟩ := hex
        have hp₀mem := (Finset.mem_filter.1 hp₀f).1
        have hE₀ := (Finset.mem_filter.1 hp₀f).2
        have hpos₀ := hwit i j hj hij p₀ hp₀mem hc₀ hE₀
        rw [hαdef, hβdef, ← phi_coeff_top (xs := fun n : ℕ => (n : 𝕜))
          (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA hcB (iterFamXY R Ag Bg w h A B i j)
          (A i) (B j) w (hmaxE i j hj hij)]
        exact least_slack_relation (A := A i) (B := B j) hf hg hxs hys hcA hcB
          (fun a b => iterFamY_natDegree_le (iterFam_natDegree_le hR Ag h A i) Bg h B j a b)
          hx hy hxw hyw hlone (hT i j) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i j hj hij)
      · push_neg at hex
        refine Finset.sum_eq_zero fun p hp => ?_
        have hc : (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := hex p hp
        simp [term, hc]
    rw [group_sum_eq_xy_weak hwh i j hr hcol hrow hA hB (hsub i j hj hij)
      (hzero i j hj hij)] at hzero'
    have hpowf : (f.leadingCoeff : 𝕜) ^ (i * (w + h - 1)) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
    have hpowg : (g.leadingCoeff : 𝕜) ^ (j * (w + h - 1)) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)
    rcases mul_eq_zero.mp hzero' with h1 | h1
    · exact absurd h1 (mul_ne_zero hpowf hpowg)
    · exact h1

  have hmom := moments_of_biv_shift_relations_gen (S := G)
    (α := fun p => (alphaV Ag p : 𝕜)) (β := fun p => (betaV Bg p : 𝕜))
    (d := fun p => dV (fun _ => R) w f g αP βP p)
    (c₁ := (w : 𝕜) + h - 1) (K₁ := shiftK Ag w h)
    (c₂ := (w : 𝕜) + h - 1) (K₂ := shiftKY Bg w h)
    (Allowed := fun i j => j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀)
    (fun i j i' j' hi hj hij => ⟨le_trans hj hij.1, by omega⟩) hrel

  intro p hp hpr
  have hd : dV (fun _ => R) w f g αP βP p = 0 :=
    consequence_two (S := G) (α := fun q => (alphaV Ag q : 𝕜))
      (β := fun q => (betaV Bg q : 𝕜)) (d := fun q => dV (fun _ => R) w f g αP βP q)
      (rv := fun q => q.2.2) hρ hlin hle₀ hcard₀ hinj₀
      (fun i j hj hij => hmom i j ⟨hj, hij⟩) p hp hpr
  rw [dV] at hd
  have h1 : (f.leadingCoeff : 𝕜) ^ p.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
  have h2 : (g.leadingCoeff : 𝕜) ^ p.2.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)
  have h3 : (αP.leadingCoeff : 𝕜) ^ p.2.2 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hα)
  have h4 : (βP.leadingCoeff : 𝕜) ^ (w - p.2.2) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hβ)
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 h1
    · exact absurd h6 h2
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 h3
      · exact absurd h7 h4

lemma expo_shift (k ℓ m n w : ℕ) (p : ℕ × ℕ × ℕ) (i j c : ℕ) :
    expo k ℓ m n w (p.1 + i * c, (p.2.1 + j * c, p.2.2))
      = expo k ℓ m n w p + i * c * m + j * c * n := by
  simp only [expo]
  ring

lemma slack_shift (k ℓ m n w x y : ℕ) (p : ℕ × ℕ × ℕ) (i j c : ℕ) :
    slack k ℓ m n w x y (p.1 + i * c, (p.2.1 + j * c, p.2.2))
      = slack k ℓ m n w x y p - (i * c * m + j * c * n) := by
  simp only [slack]
  push_cast
  ring

theorem expo_eq_iff_slack_eq {k ℓ m n w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ} (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w) :
    expo k ℓ m n w p = expo k ℓ m n w q ↔
      slack k ℓ m n w x y p = slack k ℓ m n w x y q := by
  have hip := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hrp
  have hiq := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hrq
  constructor
  · intro h
    have : ((expo k ℓ m n w p + w : ℕ) : ℤ) = ((expo k ℓ m n w q + w : ℕ) : ℤ) := by
      exact_mod_cast congrArg (fun t => t + w) h
    linarith
  · intro h
    have hcast : ((expo k ℓ m n w p + w : ℕ) : ℤ) = ((expo k ℓ m n w q + w : ℕ) : ℤ) := by
      linarith
    have := Nat.cast_injective (R := ℤ) hcast
    omega

theorem dvd_sub_of_expo_eq {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hco : Nat.Coprime m n)
    {p q : ℕ × ℕ × ℕ} (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w) (hrr : p.2.2 = q.2.2)
    (h : expo k ℓ m n w p = expo k ℓ m n w q) :
    (n : ℤ) ∣ ((p.1 : ℤ) - q.1) := by
  have hw := weight_eq_of_expo_eq (k := k) (ℓ := ℓ) hm hn hrp hrq hrr h
  have key : (n : ℤ) ∣ (m : ℤ) * ((p.1 : ℤ) - q.1) := ⟨(q.2.1 : ℤ) - p.2.1, by linarith⟩
  have hcop : IsCoprime (n : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hco.symm
  exact hcop.dvd_of_dvd_mul_left key

theorem image_subset_level {k ℓ m n w : ℕ} {G : Finset (ℕ × ℕ × ℕ)} {E₀ : ℕ} {A B : ℕ → ℕ}
    {c : ℕ} (hrw : ∀ p ∈ G, p.2.2 ≤ w)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * c < A i') (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * c < B j')
    (hG : ∀ p ∈ G, expo k ℓ m n w p = E₀) (i j : ℕ) :
    G.image (fun p => (p.1 + i * c, (p.2.1 + j * c, p.2.2)))
      ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ m n w p = E₀ + i * c * m + j * c * n) := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hA p hp i), ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hB p hp j),
      Finset.mem_range.mpr (show p.2.2 < w + 1 by have := hrw p hp; omega)⟩
  · rw [expo_shift, hG p hp]

lemma dyFam_support {R : ℕ → ℕ → 𝕜[X]} {Bg B w h c a b' r : ℕ} (hr : r ≤ w) (hc : w + h = c + 1)
    (hne : (dyFam R Bg B w h a b').coeff r ≠ 0) :
    ∃ b, (R a b).coeff r ≠ 0 ∧ b' ≤ b + c := by
  rw [dyFam_coeff R Bg B w h a b' hr] at hne
  obtain ⟨b, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨b, fun h0 => hterm (by rw [h0, mul_zero]), ?_⟩
  by_contra hgt
  exact hterm (by rw [kY_eq_zero_of_ge (by omega) hc (by omega), zero_mul])

lemma iterFamY_support {R : ℕ → ℕ → 𝕜[X]} {Bg w h c : ℕ} {B : ℕ → ℕ} {r : ℕ}
    (hr : r ≤ w) (hc : w + h = c + 1) :
    ∀ (j a b' : ℕ), (iterFamY R Bg w h B j a b').coeff r ≠ 0 →
      ∃ b, (R a b).coeff r ≠ 0 ∧ b' ≤ b + j * c := by
  intro j
  induction j with
  | zero => intro a b' hne; exact ⟨b', by simpa using hne, by simp⟩
  | succ j ih =>
      intro a b' hne
      rw [iterFamY_succ] at hne
      obtain ⟨b₁, hne₁, hle₁⟩ := dyFam_support (c := c) hr hc hne
      obtain ⟨b₀, hne₀, hle₀⟩ := ih a b₁ hne₁
      refine ⟨b₀, hne₀, ?_⟩
      have hmul : (j + 1) * c = j * c + c := by ring
      omega

theorem iterFamXY_support {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h c : ℕ} {A B : ℕ → ℕ} {r : ℕ}
    (hr : r ≤ w) (hc : w + h = c + 1) (i j a' b' : ℕ)
    (hne : (iterFamXY R Ag Bg w h A B i j a' b').coeff r ≠ 0) :
    ∃ a b, (R a b).coeff r ≠ 0 ∧ a' ≤ a + i * c ∧ b' ≤ b + j * c := by
  rw [iterFamXY] at hne
  obtain ⟨b₀, hne₀, hleb⟩ := iterFamY_support (c := c) hr hc j a' b' hne
  obtain ⟨a₀, hnea, hlea⟩ := iterFam_support (c := c) hr hc i a' b₀ hne₀
  exact ⟨a₀, b₀, hnea, hlea, hleb⟩

lemma expo_mono (k ℓ m n w : ℕ) {a a' b b' r : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    expo k ℓ m n w (a, b, r) ≤ expo k ℓ m n w (a', b', r) := by
  simp only [expo]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)) le_rfl) le_rfl

lemma expo_eq_imp {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a a' b b' r : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (h : expo k ℓ m n w (a, b, r) = expo k ℓ m n w (a', b', r)) :
    a = a' ∧ b = b' := by
  simp only [expo] at h
  have hA : a * m ≤ a' * m := Nat.mul_le_mul_right _ ha
  have hB : b * n ≤ b' * n := Nat.mul_le_mul_right _ hb
  have e1 : a * m = a' * m := by omega
  have e2 : b * n = b' * n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hm e1, Nat.eq_of_mul_eq_mul_right hn e2⟩

lemma expo_shift' (k ℓ m n w : ℕ) (a b r i j c : ℕ) :
    expo k ℓ m n w (a + i * c, (b + j * c, r))
      = expo k ℓ m n w (a, b, r) + i * c * m + j * c * n := by
  simpa using expo_shift k ℓ m n w (a, b, r) i j c

lemma slack_shift' (k ℓ m n w x y : ℕ) (a b r i j c : ℕ) :
    slack k ℓ m n w x y (a + i * c, (b + j * c, r))
      = slack k ℓ m n w x y (a, b, r) - (i * c * m + j * c * n) := by
  simpa using slack_shift k ℓ m n w x y (a, b, r) i j c

theorem iterFamXY_maxE {k ℓ m n : ℕ} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h c : ℕ} {A B : ℕ → ℕ} {E₀ : ℕ}
    (hc : w + h = c + 1)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (i j : ℕ) : ∀ p : ℕ × ℕ × ℕ, p.2.2 ≤ w →
      (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ m n w p ≤ E₀ + i * c * m + j * c * n := by
  intro p hrp hne
  obtain ⟨a, b, hne₀, hlea, hleb⟩ := iterFamXY_support hrp hc i j p.1 p.2.1 hne
  have h0 := hmax a b p.2.2 hrp hne₀
  have hmono : expo k ℓ m n w p ≤ expo k ℓ m n w (a + i * c, (b + j * c, p.2.2)) :=
    expo_mono k ℓ m n w hlea hleb
  have hshift := expo_shift' k ℓ m n w a b p.2.2 i j c
  omega

theorem iterFamXY_level_shift {k ℓ m n : ℕ} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h c : ℕ} {A B : ℕ → ℕ}
    {E₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (hc : w + h = c + 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) = E₀ →
      (a, b, r) ∈ G)
    (i j : ℕ) : ∀ p : ℕ × ℕ × ℕ, p.2.2 ≤ w →
      expo k ℓ m n w p = E₀ + i * c * m + j * c * n →
      (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
      p ∈ G.image (fun q => (q.1 + i * c, (q.2.1 + j * c, q.2.2))) := by
  intro p hrp hexp hne
  obtain ⟨a, b, hne₀, hlea, hleb⟩ := iterFamXY_support hrp hc i j p.1 p.2.1 hne
  have h0 := hmax a b p.2.2 hrp hne₀
  have hmono : expo k ℓ m n w p ≤ expo k ℓ m n w (a + i * c, (b + j * c, p.2.2)) :=
    expo_mono k ℓ m n w hlea hleb
  have hshift := expo_shift' k ℓ m n w a b p.2.2 i j c
  have hE : expo k ℓ m n w (a, b, p.2.2) = E₀ := by omega
  have hpq : expo k ℓ m n w (p.1, p.2.1, p.2.2)
      = expo k ℓ m n w (a + i * c, (b + j * c, p.2.2)) := by
    show expo k ℓ m n w p = _
    omega
  obtain ⟨ha, hb⟩ := expo_eq_imp hm hn hlea hleb hpq
  refine Finset.mem_image.mpr ⟨(a, b, p.2.2), hG a b p.2.2 hrp hne₀ hE, ?_⟩
  obtain ⟨a', b', r'⟩ := p
  simp only [Prod.mk.injEq] at ha hb ⊢
  exact ⟨ha.symm, hb.symm, trivial⟩

theorem hmaxE_of_tower {k ℓ m n : ℕ} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h c : ℕ} {A B : ℕ → ℕ} {E₀ : ℕ}
    (hc : w + h = c + 1)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (i j : ℕ) : ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
      (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ m n w p ≤ E₀ + i * c * m + j * c * n := by
  intro p hp hne
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
    Finset.mem_range] at hp
  exact iterFamXY_maxE hc hmax i j p (by omega) hne

theorem hzero_of_tower {k ℓ m n : ℕ} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h c : ℕ} {A B : ℕ → ℕ}
    {E₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (hc : w + h = c + 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) = E₀ →
      (a, b, r) ∈ G)
    (i j : ℕ) : ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E₀ + i * c * m + j * c * n),
      p ∉ G.image (fun q => (q.1 + i * c, (q.2.1 + j * c, q.2.2))) →
      (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := by
  intro p hp hnot
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hp
  by_contra hne
  exact hnot (iterFamXY_level_shift hc hm hn hmax hG i j p (by omega) hp.2 hne)

theorem corner_ne_zero {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ} {a b r : ℕ}
    (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hcol : ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0)
    (hrow : ∀ a₁ b₁, b < b₁ → a ≤ a₁ → (R a₁ b₁).coeff r = 0)
    (hA : ∀ i, a + i * (w + h - 1) < A i) (hB : ∀ j, b + j * (w + h - 1) < B j) (i j : ℕ)
    (hX : ∀ t ∈ range i, (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r)
      + ((w : 𝕜) - h * Ag)) ≠ 0)
    (hY : ∀ t ∈ range j, (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r)
      - ((w : 𝕜) + h) * Bg) ≠ 0)
    (h0 : (R a b).coeff r ≠ 0) :
    (iterFamXY R Ag Bg w h A B i j (a + i * (w + h - 1)) (b + j * (w + h - 1))).coeff r ≠ 0 := by
  rw [iterFamXY_corner hr hwh hcol hrow hA hB i j]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hY)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr hX) h0)

theorem hwit_of_group {k ℓ : ℕ} {f g : 𝕜[X]} {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ}
    {A B : ℕ → ℕ} {E₀ : ℕ} {a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hcol : ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0)
    (hrow : ∀ a₁ b₁, b < b₁ → a ≤ a₁ → (R a₁ b₁).coeff r = 0)
    (hA : ∀ i, a + i * (w + h - 1) < A i) (hB : ∀ j, b + j * (w + h - 1) < B j) (i j : ℕ)
    (hX : ∀ t ∈ range i, (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r)
      + ((w : 𝕜) - h * Ag)) ≠ 0)
    (hY : ∀ t ∈ range j, (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r)
      - ((w : 𝕜) + h) * Bg) ≠ 0)
    (h0 : (R a b).coeff r ≠ 0)
    (hE : expo k ℓ f.natDegree g.natDegree w (a, b, r) = E₀)
    (hcut : ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
      < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    ∃ p₀ ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
      (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
        expo k ℓ f.natDegree g.natDegree w p₀
          = E₀ + i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree ∧
        0 < slack k ℓ f.natDegree g.natDegree w x y p₀ := by
  refine ⟨(a + i * (w + h - 1), (b + j * (w + h - 1), r)), ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hA i), ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hB j),
      Finset.mem_range.mpr (show r < w + 1 by omega)⟩
  · exact corner_ne_zero hr hwh hcol hrow hA hB i j hX hY h0
  · rw [expo_shift', hE]
  · rw [slack_shift']
    push_cast at hcut ⊢
    linarith

lemma xwt_cast (Ag w h a r t : ℕ) :
    (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r) + ((w : 𝕜) - h * Ag))
      = ((((a : ℤ) + t * ((w : ℤ) + h - 1) - ((Ag : ℤ) + 1) * r + ((w : ℤ) - h * Ag)) : ℤ) : 𝕜) := by
  push_cast
  ring

lemma ywt_cast (Bg w h b r t : ℕ) :
    (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r) - ((w : 𝕜) + h) * Bg)
      = ((((b : ℤ) + t * ((w : ℤ) + h - 1) + ((Bg : ℤ) + 1) * r - ((w : ℤ) + h) * Bg) : ℤ)
          : 𝕜) := by
  push_cast
  ring

theorem xwt_ne_zero {Ag w h a r t : ℕ}
    (hz : (a : ℤ) + t * ((w : ℤ) + h - 1) - ((Ag : ℤ) + 1) * r + ((w : ℤ) - h * Ag) ≠ 0) :
    (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r) + ((w : 𝕜) - h * Ag)) ≠ 0 := by
  rw [xwt_cast]
  exact_mod_cast Int.cast_ne_zero.mpr hz

theorem ywt_ne_zero {Bg w h b r t : ℕ}
    (hz : (b : ℤ) + t * ((w : ℤ) + h - 1) + ((Bg : ℤ) + 1) * r - ((w : ℤ) + h) * Bg ≠ 0) :
    (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r) - ((w : 𝕜) + h) * Bg) ≠ 0 := by
  rw [ywt_cast]
  exact_mod_cast Int.cast_ne_zero.mpr hz

theorem hcol_of_maxE {k ℓ m n w : ℕ} {R : ℕ → ℕ → 𝕜[X]} {E₀ a b r : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : r ≤ w)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (hE : expo k ℓ m n w (a, b, r) = E₀) :
    ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0 := by
  intro a₁ ha
  by_contra hne
  have h1 : expo k ℓ m n w (a, b, r) ≤ expo k ℓ m n w (a₁, b, r) :=
    expo_mono k ℓ m n w ha.le le_rfl
  have h2 := hmax a₁ b r hr hne
  have h3 : expo k ℓ m n w (a, b, r) = expo k ℓ m n w (a₁, b, r) := by omega
  obtain ⟨heq, -⟩ := expo_eq_imp hm hn ha.le (le_refl b) h3
  omega

theorem hrow_of_maxE {k ℓ m n w : ℕ} {R : ℕ → ℕ → 𝕜[X]} {E₀ a b r : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : r ≤ w)
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 → expo k ℓ m n w (a, b, r) ≤ E₀)
    (hE : expo k ℓ m n w (a, b, r) = E₀) :
    ∀ a₁ b₁, b < b₁ → a ≤ a₁ → (R a₁ b₁).coeff r = 0 := by
  intro a₁ b₁ hb ha
  by_contra hne
  have h1 : expo k ℓ m n w (a, b, r) ≤ expo k ℓ m n w (a₁, b₁, r) :=
    expo_mono k ℓ m n w ha hb.le
  have h2 := hmax a₁ b₁ r hr hne
  have h3 : expo k ℓ m n w (a, b, r) = expo k ℓ m n w (a₁, b₁, r) := by omega
  obtain ⟨-, heq⟩ := expo_eq_imp hm hn ha hb.le h3
  omega

theorem exclusion_of_tower [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ}
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) ≤ E₀)
    (hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) = E₀ → (a, b, r) ∈ G)
    (hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree w p = E₀)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ G)
    (hcut : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y p₀)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q)
    {p₁ : ℕ × ℕ × ℕ} (hp₁ : p₁ ∈ G) (hp₁r : p₁.2.2 = r₀) : False := by
  have hc : w + h = (w + h - 1) + 1 := by omega
  have hm : 1 ≤ f.natDegree := hf
  have hn : 1 ≤ g.natDegree := hg
  have hrG : ∀ p ∈ G, p.2.2 ≤ w := fun p hp => (hGmem p hp).1
  have hEG : ∀ p ∈ G, expo k ℓ f.natDegree g.natDegree w p = E₀ := fun p hp => (hGmem p hp).2.2
  have hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0 := fun p hp =>
    hcol_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0 := fun p hp =>
    hrow_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hzero := fun (i j : ℕ) =>
    hzero_of_tower (A := A) (B := B) (Ag := Ag) (Bg := Bg) hc hm hn hmax hG i j
  refine absurd ?_ ((hGmem p₁ hp₁).2.1)
  refine consequence_two_of_tower (E := fun i j =>
      E₀ + i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree)
    hf hg hcA hcB hwh hR hx hy hxw hyw hlone hT hrG hcol hrow hA hB
    (fun i j _ _ => image_subset_level (A := A) (B := B) hrG hA hB hEG i j)
    (fun i j _ _ => hzero i j) (fun i j _ _ => hmaxE_of_tower (A := A) (B := B)
      (Ag := Ag) (Bg := Bg) hc hmax i j)
    ?_ hρ hlin hle₀ hcard₀ hinj₀ p₁ hp₁ hp₁r

  intro i j hj hij p hpmem _ hEp
  have hrp : p.2.2 ≤ w :=
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
      (Finset.mem_product.1 hpmem).2).2)
  have h1 := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hrp
  have h2 := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw (hrG p₀ hp₀)
  have hE := hEG p₀ hp₀
  have hc := hcut i j hj hij
  omega

lemma hlastY_three : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → 3 ≤ e * 1 + d * (1 + 1) := by
  intro e d he hd
  omega

lemma slack_anti (k ℓ m n w x y : ℕ) {a a' b b' r : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) :
    slack k ℓ m n w x y (a, b, r) ≤ slack k ℓ m n w x y (a', b', r) := by
  have h1 : (a' : ℤ) ≤ a := by exact_mod_cast ha
  have h2 : (b' : ℤ) ≤ b := by exact_mod_cast hb
  have hm : (0 : ℤ) ≤ m := by positivity
  have hn : (0 : ℤ) ≤ n := by positivity
  simp only [slack]
  nlinarith [mul_nonneg hm (sub_nonneg.mpr h1), mul_nonneg hn (sub_nonneg.mpr h2)]

lemma slack_eq_of_level {k ℓ m n w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ} (hp : p.2.2 ≤ w) (hq : q.2.2 ≤ w)
    (hE : expo k ℓ m n w p = expo k ℓ m n w q) :
    slack k ℓ m n w x y p = slack k ℓ m n w x y q := by
  have h1 := slack_identity (k := k) (ℓ := ℓ) (m := m) (n := n) (w := w) (x := x) (y := y)
    hm hn hxw hyw hp
  have h2 := slack_identity (k := k) (ℓ := ℓ) (m := m) (n := n) (w := w) (x := x) (y := y)
    hm hn hxw hyw hq
  rw [hE] at h1
  omega

theorem hlin_of_level {k ℓ m n w Ag Bg : ℕ} (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {G : Finset (ℕ × ℕ × ℕ)} {E₀ : ℕ} {ρ κ : 𝕜}
    (hρ : ρ * m = n) (hκ : κ * m = (E₀ : 𝕜) - w * ((n : 𝕜) - 1 + k * m))
    (hrw : ∀ p ∈ G, p.2.2 ≤ w) (hG : ∀ p ∈ G, expo k ℓ m n w p = E₀) :
    ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜) := by
  intro p hp
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : ((E₀ : ℤ)) = (p.1 : ℤ) * m + p.2.1 * n + p.2.2 * ((m : ℤ) - 1 + ℓ * n)
      + ((w : ℤ) - p.2.2) * ((n : ℤ) - 1 + k * m) := by
    rw [← hG p hp]
    exact expo_cast k ℓ m n w p hm hn (hrw p hp)
  have he' : ((E₀ : 𝕜)) = (p.1 : 𝕜) * m + p.2.1 * n + p.2.2 * ((m : 𝕜) - 1 + ℓ * n)
      + ((w : 𝕜) - p.2.2) * ((n : 𝕜) - 1 + k * m) := by exact_mod_cast he
  have hAg' : ((Ag : 𝕜) + 1) = (k : 𝕜) := by
    rw [← hAg]; push_cast; ring
  have hBg' : ((Bg : 𝕜) + 1) = (ℓ : 𝕜) := by
    rw [← hBg]; push_cast; ring
  refine mul_right_cancel₀ hm0 ?_
  simp only [alphaV, betaV, hAg', hBg']
  linear_combination ((p.2.1 : 𝕜) + ℓ * p.2.2 - p.2.2) * hρ - hκ - he'

theorem no_relation_three [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨R, hRdeg, ⟨a₁, ha₁, b₁, hb₁, hRne⟩, hT0, hsupp⟩ :=
    cond3_of_class_overflow cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hR : ∀ a b, (R a b).natDegree ≤ 3 := hRdeg

  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne

  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩

  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega

  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hR
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)

  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + s₀ →
      ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 q₀ := by
    intro i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp p₁.1 p₁.2.1 p₁.2.2 (hGmem p₁ hp₁).2.1
    have hs := slack_anti k ℓ f.natDegree g.natDegree 3 1 1 (r := p₁.2.2) h1 h2
    have hp' : (p.1, p.2.1, p₁.2.2) = p := by rw [h3]
    rw [hp'] at hs
    have hlev : slack k ℓ f.natDegree g.natDegree 3 1 1 p₁
        = slack k ℓ f.natDegree g.natDegree 3 1 1 q₀ :=
      slack_eq_of_level hf hg (by norm_num) (by norm_num)
        (hGmem p₁ hp₁).1 (hGmem q₀ hq₀G).1
        (by rw [(hGmem p₁ hp₁).2.2, (hGmem q₀ hq₀G).2.2])
    have hjp : j ≤ p.2.2 := h3 ▸ hj
    have hijp : i + j + 1 ≤ p.2.2 + s₀ := h3 ▸ hij
    have hlt := hcut p hpS i j hjp hijp
    have heq : ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        = ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ) := by norm_num
    rw [heq, ← hlev]
    exact lt_of_lt_of_le hlt hs

  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ s₀ := by
    refine le_trans (Finset.card_le_card ?_) (hslice E₀ p₁.2.2)
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨⟨h1, h2, h3⟩, _, h5⟩ := (hGiff q).1 hq.1
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 h1,
      Finset.mem_product.2 ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h3⟩⟩, hq.2, h5⟩
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hf hg
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2), ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h

  have hm0 : ((f.natDegree : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact exclusion_of_tower hf hg hcA hcB (by norm_num) hR le_rfl le_rfl (by norm_num) (by norm_num)
    hlone hT hmax hG hGmem (hAcol_widths hGA) hBcol hq₀G
    hcutq hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hf hg
      (ρ := (g.natDegree : 𝕜) / (f.natDegree : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((g.natDegree : 𝕜) - 1 + k * f.natDegree)) / (f.natDegree : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ hp₁ rfl

def clsX (k : ℕ) (p : ℕ × ℕ × ℕ) : ℕ := (p.1 + (k - 1) * p.2.2) % 2

def clsY (ℓ : ℕ) (p : ℕ × ℕ × ℕ) : ℕ := (p.2.1 + (ℓ - 1) * p.2.2) % 2

def cutMons (α ρ : ℝ) (T : Fin 4 → ℝ) (Na Nb : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.univ.biUnion fun r : Fin 4 =>
    (cutPts α ρ (T r) Na Nb).image fun z => (z.1, z.2, (r : ℕ))

lemma mem_cutMons {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ cutMons α ρ T Na Nb) :
    p.1 < Na ∧ p.2.1 < Nb ∧ p.2.2 < 4 := by
  classical
  rw [cutMons, Finset.mem_biUnion] at hp
  obtain ⟨r, -, hr⟩ := hp
  rw [Finset.mem_image] at hr
  obtain ⟨z, hz, hzp⟩ := hr
  rw [cutPts, Finset.mem_filter] at hz
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz.1
  subst hzp
  exact ⟨Finset.mem_range.1 hz1, Finset.mem_range.1 hz2, r.2⟩

lemma card_cutMons (α ρ : ℝ) (T : Fin 4 → ℝ) (Na Nb : ℕ) :
    (cutMons α ρ T Na Nb).card = ∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card := by
  classical
  rw [cutMons, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.card_image_of_injective _ fun z₁ z₂ h => ?_
    obtain ⟨a₁, b₁⟩ := z₁
    obtain ⟨a₂, b₂⟩ := z₂
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2.1]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun q hq₁ hq₂ => ?_
    rw [Finset.mem_image] at hq₁ hq₂
    obtain ⟨z₁, _, h₁⟩ := hq₁
    obtain ⟨z₂, _, h₂⟩ := hq₂
    rw [← h₂] at h₁
    simp only [Prod.mk.injEq] at h₁
    exact hne (Fin.ext h₁.2.2)

lemma card_eq_sum_classes (k ℓ : ℕ) (S : Finset (ℕ × ℕ × ℕ)) :
    S.card = ∑ u ∈ range 2, ∑ v ∈ range 2,
      (S.filter fun p => clsX k p = u ∧ clsY ℓ p = v).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := clsX k) (t := range 2)
    (fun p _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := clsY ℓ) (t := range 2)
    (fun p _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ext q
  simp only [Finset.mem_filter]
  tauto

theorem exists_overflow_class {k' ℓ' : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb : ℕ}
    (hgt : k' * ℓ' < (cutMons α ρ T Na Nb).card) :
    ∃ u ∈ range 2, ∃ v ∈ range 2, Hn k' u * Hn ℓ' v <
      ((cutMons α ρ T Na Nb).filter fun p => clsX k' p = u ∧ clsY ℓ' p = v).card := by
  refine exists_class_exceeding ?_
  rw [← card_eq_sum_classes k' ℓ']
  exact hgt

theorem excluded_of_cut_count [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb s₀ : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three hf hg hcA hcB hAg hBg hlone hNa hNb hAk
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn hslice ?_
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hcut p (Finset.mem_filter.1 hp).1

lemma nine_strict {p q l : ℕ} (hp : 2 ≤ p) (hl : 108 ≤ l)
    (hpl : 48 * p + 12 * q < (2 * p - 3) * l) :
    48 * p + 12 * q + 3 * l < 2 * p * l := by
  have h3 : (2 * p - 3) * l + 3 * l = 2 * p * l := by
    rw [Nat.sub_mul]
    have h4 : 3 * l ≤ 2 * p * l := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

lemma nine_strict_of_three {p q l : ℕ} (hp : 3 ≤ p) (hq : q < p) (hl : 108 ≤ l) :
    48 * p + 12 * q + 3 * l < 2 * p * l := by
  refine nine_strict (by omega) hl ?_
  have h1 : (2 * p - 3) * 108 ≤ (2 * p - 3) * l := Nat.mul_le_mul_left _ hl
  omega

lemma nine_strict_of_two {l : ℕ} (hl : 109 ≤ l) :
    48 * 2 + 12 * 1 + 3 * l < 2 * 2 * l := by omega

lemma kl_lt_of_nine {k l p q : ℝ} (hp : 0 < p) (hk : 0 < k)
    (h9 : 48 * p + 12 * q + 3 * l < 2 * p * l) :
    k * l < 2 * k * (l - 12 - 3 * q / p) / (1 + 3 / (2 * p)) := by
  have hd : (0 : ℝ) < 1 + 3 / (2 * p) := by positivity
  rw [lt_div_iff₀ hd]
  have hkey : k * (48 * p + 12 * q + 3 * l) < k * (2 * p * l) :=
    mul_lt_mul_of_pos_left h9 hk
  have hp' : p ≠ 0 := ne_of_gt hp
  have key : (k * l * (1 + 3 / (2 * p))) * (2 * p)
      < (2 * k * (l - 12 - 3 * q / p)) * (2 * p) := by
    have e1 : (k * l * (1 + 3 / (2 * p))) * (2 * p) = k * (2 * p * l) + k * (3 * l) := by
      field_simp
    have e2 : (2 * k * (l - 12 - 3 * q / p)) * (2 * p)
        = k * (4 * p * l) - k * (48 * p) - k * (12 * q) := by
      field_simp; ring
    rw [e1, e2]
    nlinarith [hkey]
  exact lt_of_mul_lt_mul_right key (by linarith)

theorem kl_lt_area {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p)) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l < 2 * p * l) :
    k * l < ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  have h1 := amgm_step hρ hkρ
  have h2 := kl_lt_of_nine hp hk h9
  have heq : 2 * k * (l - 12 - 3 * q / p) / (1 + 3 / (2 * p))
      = (4 * k * ρ * (l - 12) - 12 * k) / (2 * α * ρ) := by
    rw [hρdef, hαdef]
    have hp' : p ≠ 0 := ne_of_gt hp
    have hq' : q ≠ 0 := ne_of_gt hq
    field_simp
    ring
  rw [heq] at h2
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  exact h2.trans_le ((div_le_div_iff_of_pos_right hd).2 h1)

theorem kl_lt_total_card {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l < 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, T r ≤ α * Na) (hNb : ∀ r, T r ≤ ρ * Nb) :
    k * l < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  calc k * l < ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ) :=
        kl_lt_area hp hq hk hρdef hαdef hkρ h9
    _ ≤ ∑ r, max (T r) 0 ^ 2 / (2 * α * ρ) := area_sum_ge hα hρ hk3 hl12 hT
    _ ≤ ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) :=
        Finset.sum_le_sum fun r _ => card_cutPts_ge_area hα hρ (hNa r) (hNb r)

theorem kl_lt_total_card_box {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l < 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb) :
    k * l < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  refine kl_lt_total_card hp hq hk hρdef hαdef hk3 hl12 hkρ h9 hT (fun r => ?_) (fun r => ?_)
  · exact (le_mul_ceil hα).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNa r) hα.le)
  · exact (le_mul_ceil hρ).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNb r) hρ.le)

theorem kl_lt_card_cutMons {p q : ℝ} {k' ℓ' : ℕ} {ρ α : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < (k' : ℝ)) (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ (k' : ℝ) - 3) (hl12 : 0 ≤ (ℓ' : ℝ) - 12) (hkρ : ρ * ((ℓ' : ℝ) - 12) ≤ (k' : ℝ))
    (h9 : 48 * p + 12 * q + 3 * (ℓ' : ℝ) < 2 * p * (ℓ' : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  have h := kl_lt_total_card_box hp hq hk hρdef hαdef hk3 hl12 hkρ h9 hT hNa hNb
  rw [card_cutMons]
  have hcast : ((k' * ℓ' : ℕ) : ℝ) < ((∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card : ℕ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast hcast

theorem excluded_of_nine [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {p q ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hρdef : ρ = p / q)
    (hαdef : α = 1 + 3 / (2 * p))
    (hk0 : 0 < (k : ℝ)) (hk3 : 0 ≤ (k : ℝ) - 3) (hl12 : 0 ≤ (ℓ : ℝ) - 12)
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    (h9 : 48 * p + 12 * q + 3 * (ℓ : ℝ) < 2 * p * (ℓ : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb s₀ : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 3 pt = E)).card ≤ s₀)
    (hcut : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 pt) :
    False :=
  excluded_of_cut_count (s₀ := s₀) hf hg hcA hcB hAg hBg hlone hNa0 hNb0 hAk
    (kl_lt_card_cutMons hp hq hk0 hρdef hαdef hk3 hl12 hkρ h9 hT hNa hNb)
    hmn hslice hcut

theorem card_cut_gt_area {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hT : 0 < T)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    T ^ 2 / (2 * α * ρ) < (((range Na ×ˢ range Nb).filter
      (fun z : ℕ × ℕ => α * z.1 + ρ * z.2 < T)).card : ℝ) := by
  classical
  have hTα : (0 : ℝ) ≤ T / α := by positivity
  set m := ⌈T / α⌉₊ with hmdef
  have hsle : T / α ≤ (m : ℝ) := Nat.le_ceil _
  have hslt : (m : ℝ) < T / α + 1 := Nat.ceil_lt_add_one hTα
  have hA : T ≤ α * m := by rw [div_le_iff₀ hα] at hsle; linarith
  have hB : α * (m : ℝ) < T + α := by
    have h : (m : ℝ) * α < (T / α + 1) * α := mul_lt_mul_of_pos_right hslt hα
    have e : (T / α + 1) * α = T + α := by field_simp
    rw [e] at h; linarith
  have hmNa : m ≤ Na := Nat.ceil_le.2 (by rw [div_le_iff₀ hα]; linarith)
  have hcard : ((range Na ×ˢ range Nb).filter
      (fun z : ℕ × ℕ => α * z.1 + ρ * z.2 < T)).card
      = ∑ a ∈ range Na, ((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  have hsum : ∑ a ∈ range m, (T - α * a) / ρ = ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_cast]
  have hfirst : T ^ 2 / (2 * α * ρ) < ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := by
    rw [div_lt_div_iff₀ (by positivity) hρ]
    have hv0 : 0 ≤ α * (m : ℝ) - T := by linarith
    have hv1 : α * (m : ℝ) - T ≤ α := by linarith
    have h2 : (α * (m : ℝ) - T) ^ 2 ≤ α * (α * (m : ℝ) - T) := by nlinarith
    nlinarith [mul_pos hα hT, hρ, h2]
  calc T ^ 2 / (2 * α * ρ)
      < ((m : ℝ) * T - α * ((m : ℝ) * (m - 1) / 2)) / ρ := hfirst
    _ = ∑ a ∈ range m, (T - α * a) / ρ := hsum.symm
    _ ≤ ∑ a ∈ range m, (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hab : (T - α * a) / ρ ≤ Nb := by
          rw [div_le_iff₀ hρ]
          have hpos : (0 : ℝ) ≤ α * (a : ℝ) := by positivity
          linarith
        simpa using le_card_fibre (c := α * a) hρ hab
    _ ≤ ∑ a ∈ range Na, (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hmNa) fun a _ _ => ?_
        positivity
    _ = _ := by rw [hcard]; push_cast; ring

lemma card_cutPts_gt_area {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hT : 0 < T)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    max T 0 ^ 2 / (2 * α * ρ) < ((cutPts α ρ T Na Nb).card : ℝ) := by
  rw [max_eq_left hT.le]
  exact card_cut_gt_area hα hρ hT hNa hNb

theorem kl_lt_total_card_of_pos {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa : ∀ r, T r ≤ α * Na) (hNb : ∀ r, T r ≤ ρ * Nb) :
    k * l < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  obtain ⟨r₀, -, hr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset (Fin 4)), 0 < T r₀ := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.sum_nonpos fun r hr => hcon r hr) (not_le.2 hTpos)
  calc k * l ≤ ((k - 3) + (l - 12) * ρ) ^ 2 / (2 * α * ρ) :=
        kl_le_area hp hq hk hρdef hαdef hkρ h9
    _ ≤ ∑ r, max (T r) 0 ^ 2 / (2 * α * ρ) := area_sum_ge hα hρ hk3 hl12 hT
    _ < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
        refine Finset.sum_lt_sum (fun r _ => card_cutPts_ge_area hα hρ (hNa r) (hNb r))
          ⟨r₀, Finset.mem_univ _, card_cutPts_gt_area hα hρ hr₀ (hNa r₀) (hNb r₀)⟩

theorem kl_lt_total_card_box_of_pos {p q k l ρ α : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ k - 3) (hl12 : 0 ≤ l - 12) (hkρ : ρ * (l - 12) ≤ k)
    (h9 : 48 * p + 12 * q + 3 * l ≤ 2 * p * l)
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * ((k - 3) + (l - 12) * ρ))
    (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb) :
    k * l < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  refine kl_lt_total_card_of_pos hp hq hk hρdef hαdef hk3 hl12 hkρ h9 hT hTpos
    (fun r => ?_) (fun r => ?_)
  · exact (le_mul_ceil hα).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNa r) hα.le)
  · exact (le_mul_ceil hρ).trans (by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNb r) hρ.le)

theorem kl_lt_card_cutMons_of_pos {p q : ℝ} {k' ℓ' : ℕ} {ρ α : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < (k' : ℝ)) (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ (k' : ℝ) - 3) (hl12 : 0 ≤ (ℓ' : ℝ) - 12) (hkρ : ρ * ((ℓ' : ℝ) - 12) ≤ (k' : ℝ))
    (h9 : 48 * p + 12 * q + 3 * (ℓ' : ℝ) ≤ 2 * p * (ℓ' : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ))
    (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  have h := kl_lt_total_card_box_of_pos hp hq hk hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb
  rw [card_cutMons]
  have hcast : ((k' * ℓ' : ℕ) : ℝ) < ((∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card : ℕ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast hcast

theorem excluded_of_108 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb s₀ : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 3 pt = E)).card ≤ s₀)
    (hcut : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 pt) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count (s₀ := s₀) hf hg hcA hcB hAg hBg hlone hNa0 hNb0 hAk
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hslice hcut

end JSP773.DSec1

end
end
