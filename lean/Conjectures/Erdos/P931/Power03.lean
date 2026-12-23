import Conjectures.Erdos.P931.Power02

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

/- DCut32 -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma forcing_gen {w x y e d a b : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (he : 1 ≤ e) (hd : 1 ≤ d) (h : e * (x + a) + d * (y + b) < w) :
    e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 0 := by
  have h1 : x + a ≤ e * (x + a) := Nat.le_mul_of_pos_left _ he
  have h2 : y + b ≤ d * (y + b) := Nat.le_mul_of_pos_left _ hd
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha; subst hb
  simp only [Nat.add_zero] at h h1 h2
  refine ⟨?_, ?_, rfl, rfl⟩
  · by_contra hne
    have he2 : 2 ≤ e := by omega
    have : 2 * x ≤ e * x := Nat.mul_le_mul he2 (le_refl x)
    omega
  · by_contra hne
    have hd2 : 2 ≤ d := by omega
    have : 2 * y ≤ d * y := Nat.mul_le_mul hd2 (le_refl y)
    omega

lemma exp_gen {w x y : ℕ} (hw : x + y + 1 = w) : w - (1 * (x + 0) + 1 * (y + 0)) = 1 := by
  omega

lemma cond3_gen_iff (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w x y : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w) :
    Cond3 R cA cB k ℓ A B w x y ↔
      ∀ i < k, ∀ j < ℓ,
        (shift R (i : 𝕜) (j : 𝕜) A B 0 0).eval (muP cA cB k ℓ 1 1 i j) = 0 := by
  constructor
  · intro h i hi j hj
    have hdvd := h i hi j hj 1 1 le_rfl le_rfl 0 hA 0 hB
    rw [exp_gen hw, pow_one] at hdvd
    exact dvd_iff_isRoot.1 hdvd
  · intro h i hi j hj e d he hd a' ha' b' hb'
    rcases Nat.lt_or_ge (e * (x + a') + d * (y + b')) w with hlt | hge
    · obtain ⟨he1, hd1, ha0, hb0⟩ := forcing_gen hx hy hw he hd hlt
      subst he1; subst hd1; subst ha0; subst hb0
      rw [exp_gen hw, pow_one]
      exact dvd_iff_isRoot.2 (h i hi j hj)
    · rw [Nat.sub_eq_zero_of_le hge, pow_zero]
      exact one_dvd _

theorem cond3_of_class_overflow_gen (cA cB : 𝕜) {k ℓ A B u v w x y : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ w - 1) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B w x y ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := w) (by omega) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_gen_iff _ cA cB k ℓ A B w x y hA hB hx hy hw]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

lemma hlast_gen {w x y : ℕ} (hw : x + y + 1 = w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + 1) + d * y := by
  intro e d he hd
  have h1 : x + 1 ≤ e * (x + 1) := Nat.le_mul_of_pos_left _ he
  have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
  omega

lemma hlastY_gen {w x y : ℕ} (hw : x + y + 1 = w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + 1) := by
  intro e d he hd
  have h1 : x ≤ e * x := Nat.le_mul_of_pos_left _ he
  have h2 : y + 1 ≤ d * (y + 1) := Nat.le_mul_of_pos_left _ hd
  omega

theorem hAcol_widths_gen {A₀ w : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (hG : ∀ p ∈ G, p.1 < A₀) :
    ∀ p ∈ G, ∀ j, p.1 + j * (w + 1 - 1) < widths A₀ w 1 j := by
  intro p hp j
  have h1 := hG p hp
  simp only [widths]
  have h2 : j * (w + 1) = j * w + j := by ring
  have h3 : j * (w + 1 - 1) = j * w := by rw [Nat.add_sub_cancel]
  omega

theorem exclusion_of_cond3 [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree w p = E)).card ≤ s₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i j : ℕ, j ≤ r → i + j + 1 ≤ r + s₀ →
      ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  have hmemq : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree), hmemq _ _ _ (hR a₁ b₁) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := w) R hex
  have hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < w + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx', hy'⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
      exact ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx', hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx',
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree w p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < w + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  have hAcol : ∀ p ∈ G, ∀ i' : ℕ, p.1 + i' * (w + h - 1) < widths A₀ w h i' := by
    intro p hp i'
    have h1 := hGA p hp
    simp only [widths]
    have h2 : i' * (w + h - 1) ≤ i' * (w + h) :=
      Nat.mul_le_mul (le_refl i') (by omega)
    omega
  have hBcol : ∀ p ∈ G, ∀ j' : ℕ, p.2.1 + j' * (w + h - 1) < widths B₀ w h j' := by
    intro p hp j'
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j' * (w + h - 1) ≤ j' * (w + h) :=
      Nat.mul_le_mul (le_refl j') (by omega)
    omega
  have hlastX : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y := by
    intro e d he hd
    have h1 : x + h ≤ e * (x + h) := Nat.le_mul_of_pos_left _ he
    have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
    omega
  have hlastY : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h) := by
    intro e d he hd
    have h1 : x ≤ e * x := Nat.le_mul_of_pos_left _ he
    have h2 : y + h ≤ d * (y + h) := Nat.le_mul_of_pos_left _ hd
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hR
    (fun i => widths_step A₀ w h i) (fun j => widths_step B₀ w h j)
    hlastX hlastY (by rw [widths_zero, widths_zero]; exact hT0)
  have hr1 : p₁.2.2 ≤ w := (hGmem p₁ hp₁).1
  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + s₀ →
      ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y q₀ := by
    intro i j hj hij
    have hlev : slack k ℓ f.natDegree g.natDegree w x y p₁
        = slack k ℓ f.natDegree g.natDegree w x y q₀ :=
      slack_eq_of_level hf hg hxw hyw (hGmem p₁ hp₁).1 (hGmem q₀ hq₀G).1
        (by rw [(hGmem p₁ hp₁).2.2, (hGmem q₀ hq₀G).2.2])
    rw [← hlev]
    exact hcutR p₁.1 p₁.2.1 p₁.2.2 (hGmem p₁ hp₁).1 (hGmem p₁ hp₁).2.1 i j hj hij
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
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq hqq =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hqq
  have hm0 : ((f.natDegree : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) - 1 ≠ 0 := by
    intro hcon
    have h' : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) = 1 := eq_of_sub_eq_zero hcon
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact exclusion_of_tower hf hg hcA hcB (by omega) hR hx hy hxw hyw
    hlone hT hmax hG hGmem hAcol hBcol hq₀G
    hcutq hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hf hg
      (ρ := (g.natDegree : 𝕜) / (f.natDegree : 𝕜))
      (κ := ((E₀ : 𝕜) - w * ((g.natDegree : 𝕜) - 1 + k * f.natDegree)) / (f.natDegree : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ hp₁ rfl

theorem no_relation_gen [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree w p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * w * f.natDegree + j * w * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3 w x y 1 hx hy (by norm_num) (by omega) (by omega) (by omega)
    hf hg hcA hcB hAg hBg hlone hA₀ hB₀ hAk
    (fun a b => by have := hRdeg a b; omega) hRne hT0 hRbox hmn hslice ?_
  · intro a b r hr hne i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
    have hs := slack_anti k ℓ f.natDegree g.natDegree w x y (r := r) h1 h2
    have hp' : (p.1, p.2.1, r) = p := by rw [h3]
    rw [hp'] at hs
    have heq : ((i * (w + 1 - 1) * f.natDegree + j * (w + 1 - 1) * g.natDegree : ℕ) : ℤ)
        = ((i * w * f.natDegree + j * w * g.natDegree : ℕ) : ℤ) := by
      rw [Nat.add_sub_cancel]
    rw [heq]
    exact lt_of_lt_of_le (hcut p hpS i j (h3 ▸ hj) (h3 ▸ hij)) hs

theorem no_relation_311 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 3)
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
  refine no_relation_gen 3 1 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut

theorem no_relation_421 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (4 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 4 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 4 * f.natDegree + j * 4 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 4 2 1 p) :
    False := by
  refine no_relation_gen 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut

theorem no_relation_531 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (5 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 5 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 5 * f.natDegree + j * 5 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 3 1 p) :
    False := by
  refine no_relation_gen 5 3 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut

lemma forcing_521 {e d a b : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (h : e * (2 + a) + d * (1 + b) < 5) :
    (e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 0) ∨ (e = 1 ∧ d = 1 ∧ a = 1 ∧ b = 0) ∨
      (e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 1) ∨ (e = 1 ∧ d = 2 ∧ a = 0 ∧ b = 0) := by
  have h1 : 2 + a ≤ e * (2 + a) := Nat.le_mul_of_pos_left _ he
  have h2 : 1 + b ≤ d * (1 + b) := Nat.le_mul_of_pos_left _ hd
  have h3 : e * 2 ≤ e * (2 + a) := Nat.mul_le_mul (le_refl e) (by omega)
  have h4 : d * 1 ≤ d * (1 + b) := Nat.mul_le_mul (le_refl d) (by omega)
  have he1 : e = 1 := by omega
  subst he1
  rw [one_mul] at h
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · rcases Nat.eq_zero_or_pos b with rfl | hb1
    · have hd3 : d = 1 ∨ d = 2 := by omega
      rcases hd3 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    · have hb' : b = 1 := by omega
      subst hb'
      have hd1 : d = 1 := by omega
      subst hd1
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · have ha' : a = 1 := by omega
    subst ha'
    have hb' : b = 0 := by omega
    subst hb'
    have hd1 : d = 1 := by omega
    subst hd1
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

lemma cond3_521_iff (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Cond3 R cA cB k ℓ A B 5 2 1 ↔
      ∀ i < k, ∀ j < ℓ,
        ((X - C (muP cA cB k ℓ 1 1 i j)) ^ 2 ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 0) ∧
        ((X - C (muP cA cB k ℓ 1 1 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 1 0) ∧
        ((X - C (muP cA cB k ℓ 1 1 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 1) ∧
        ((X - C (muP cA cB k ℓ 1 2 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 0) := by
  constructor
  · intro h i hi j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h i hi j hj 1 1 le_rfl le_rfl 0 (by omega) 0 (by omega)
      simpa using this
    · have := h i hi j hj 1 1 le_rfl le_rfl 1 (by omega) 0 (by omega)
      simpa using this
    · have := h i hi j hj 1 1 le_rfl le_rfl 0 (by omega) 1 (by omega)
      simpa using this
    · have := h i hi j hj 1 2 le_rfl (by norm_num) 0 (by omega) 0 (by omega)
      simpa using this
  · intro h i hi j hj e d he hd a' ha' b' hb'
    obtain ⟨h1, h2, h3, h4⟩ := h i hi j hj
    rcases Nat.lt_or_ge (e * (2 + a') + d * (1 + b')) 5 with hlt | hge
    · rcases forcing_521 he hd hlt with ⟨he1, hd1, ha0, hb0⟩ | ⟨he1, hd1, ha0, hb0⟩ |
        ⟨he1, hd1, ha0, hb0⟩ | ⟨he1, hd1, ha0, hb0⟩ <;>
        subst he1 <;> subst hd1 <;> subst ha0 <;> subst hb0 <;> norm_num
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · rw [Nat.sub_eq_zero_of_le hge, pow_zero]
      exact one_dvd _

theorem exists_grid_relation_multi {ι : Type*} {S : Finset ι} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (k l : ℕ) (U V : κ → ℕ) (col : κ → ι → ℕ → ℕ → 𝕜)
    (hsx : ∀ c, ∀ p ∈ S, ∀ i < k, ∀ j, col c p (k - 1 - i) j = (-1) ^ (U c) * col c p i j)
    (hsy : ∀ c, ∀ p ∈ S, ∀ i, ∀ j < l, col c p i (l - 1 - j) = (-1) ^ (V c) * col c p i j)
    (hcard : ∑ c : κ, Hn k (U c) * Hn l (V c) < S.card) :
    ∃ g : ι → 𝕜, (∀ c, ∀ i < k, ∀ j < l, (∑ p ∈ S, g p * col c p i j) = 0) ∧
      ∃ p ∈ S, g p ≠ 0 := by
  classical
  have hcard' : Fintype.card ((c : κ) × { z // z ∈ reps k (U c) ×ˢ reps l (V c) }) < S.card := by
    rw [Fintype.card_sigma]
    refine lt_of_le_of_lt (le_of_eq ?_) hcard
    exact Finset.sum_congr rfl fun c _ => by
      rw [Fintype.card_coe, Finset.card_product, card_reps, card_reps]
  obtain ⟨g, hsum, p, hp, hgp⟩ :=
    exists_relation_of_card_lt' (S := S)
      (fun p => fun z : ((c : κ) × { z // z ∈ reps k (U c) ×ˢ reps l (V c) }) =>
        col z.1 p z.2.1.1 z.2.1.2) hcard'
  refine ⟨g, fun c => ?_, p, hp, hgp⟩
  refine relation_extends k l (U c) (V c) g (col c) (hsx c) (hsy c) ?_
  intro i hi j hj
  have := congrFun hsum ⟨c, ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩⟩⟩
  simpa [Finset.sum_apply] using this

lemma sq_dvd_iff_double_root {p : 𝕜[X]} {t : 𝕜} :
    (X - C t) ^ 2 ∣ p ↔ p.eval t = 0 ∧ (derivative p).eval t = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [← le_rootMultiplicity_iff hp]
    have hiff := one_lt_rootMultiplicity_iff_isRoot (t := t) hp
    simp only [Polynomial.IsRoot.def] at hiff
    constructor
    · intro h; exact hiff.1 (by omega)
    · intro h; have := hiff.2 h; omega

lemma map_shift_famOf {A B : ℕ} (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜)
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (t₁ t₂ : 𝕜) (a' b' : ℕ) (L : 𝕜[X] →ₗ[𝕜] 𝕜) :
    L (shift (famOf Sset g) t₁ t₂ A B a' b')
      = ∑ p ∈ Sset, g p * ((p.1.choose a' : 𝕜) * t₁ ^ (p.1 - a') *
          ((p.2.1.choose b' : 𝕜) * t₂ ^ (p.2.1 - b')) * L (X ^ p.2.2)) := by
  classical
  have hmem : ∀ p ∈ Sset, (p.1, p.2.1) ∈ range A ×ˢ range B := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbox p hp
    simp [Finset.mem_product, h1, h2]
  have step : L (shift (famOf Sset g) t₁ t₂ A B a' b')
      = ∑ a ∈ range A, ∑ b ∈ range B,
          ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
            L (famOf Sset g a b) := by
    unfold shift
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [C_mul', map_smul, smul_eq_mul]
  rw [step, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to hmem
      (fun p => g p * ((p.1.choose a' : 𝕜) * t₁ ^ (p.1 - a') *
        ((p.2.1.choose b' : 𝕜) * t₂ ^ (p.2.1 - b')) * L (X ^ p.2.2)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨a, b⟩ := z
  have hfam : L (famOf Sset g a b)
      = ∑ q ∈ Sset.filter (fun q => (q.1, q.2.1) = (a, b)), g q * L (X ^ q.2.2) := by
    unfold famOf
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [C_mul', map_smul, smul_eq_mul]
  rw [hfam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := (Finset.mem_filter.1 hq).2
  simp only [Prod.mk.injEq] at hq'
  rw [hq'.1, hq'.2]
  ring

def colQ (cA cB : 𝕜) (k ℓ a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) (i j : ℕ) : 𝕜 :=
  (p.1.choose a' : 𝕜) * ((i : 𝕜) - ctr k) ^ (p.1 - a') *
    ((p.2.1.choose b' : 𝕜) * ((j : 𝕜) - ctr ℓ) ^ (p.2.1 - b')) *
    ((p.2.2.descFactorial dd : 𝕜) * muP cA cB k ℓ e d i j ^ (p.2.2 - dd))

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : 𝕜)) ^ n * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma colQ_reflect_x {cA cB : 𝕜} {k ℓ : ℕ} (a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) {u : ℕ}
    (hu : (p.1 + (k - 1) * p.2.2) % 2 = u % 2) {i : ℕ} (hi : i < k) (j : ℕ) :
    colQ cA cB k ℓ a' b' dd e d p (k - 1 - i) j
      = (-1) ^ (u + (a' + (k - 1) * dd)) * colQ cA cB k ℓ a' b' dd e d p i j := by
  unfold colQ
  by_cases h1 : p.1 < a'
  · rw [Nat.choose_eq_zero_of_lt h1]; push_cast; ring
  by_cases h2 : p.2.2 < dd
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h2]; push_cast; ring
  push_neg at h1 h2
  have hmul : (k - 1) * (p.2.2 - dd) + (k - 1) * dd = (k - 1) * p.2.2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hsum : p.1 - a' + (k - 1) * (p.2.2 - dd) + (a' + (k - 1) * dd)
      = p.1 + (k - 1) * p.2.2 := by omega
  have h0 : ((-1 : 𝕜)) ^ (p.1 + (k - 1) * p.2.2) = (-1) ^ u := by
    rw [neg_one_pow_mod_two, hu, ← neg_one_pow_mod_two]
  have hmix : ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) * (-1) ^ (a' + (k - 1) * dd)
      = (-1) ^ u := by rw [← pow_add, hsum, h0]
  have hsign : ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd))
      = (-1) ^ (u + (a' + (k - 1) * dd)) := by
    calc ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd))
        = ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) *
            ((-1) ^ (a' + (k - 1) * dd) * (-1) ^ (a' + (k - 1) * dd)) := by
          rw [neg_one_pow_sq, mul_one]
      _ = (((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) * (-1) ^ (a' + (k - 1) * dd)) *
            (-1) ^ (a' + (k - 1) * dd) := by ring
      _ = (-1) ^ u * (-1) ^ (a' + (k - 1) * dd) := by rw [hmix]
      _ = (-1) ^ (u + (a' + (k - 1) * dd)) := by ring
  rw [cast_refl_index hi, muP_reflect_x cA cB k ℓ e d hi j,
    show (k : 𝕜) - 1 - (i : 𝕜) - ctr k = -((i : 𝕜) - ctr k) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign]
  ring

lemma colQ_reflect_y {cA cB : 𝕜} {k ℓ : ℕ} (a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) {v : ℕ}
    (hv : (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2) (i : ℕ) {j : ℕ} (hj : j < ℓ) :
    colQ cA cB k ℓ a' b' dd e d p i (ℓ - 1 - j)
      = (-1) ^ (v + (b' + (ℓ - 1) * dd)) * colQ cA cB k ℓ a' b' dd e d p i j := by
  unfold colQ
  by_cases h1 : p.2.1 < b'
  · rw [Nat.choose_eq_zero_of_lt h1]; push_cast; ring
  by_cases h2 : p.2.2 < dd
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h2]; push_cast; ring
  push_neg at h1 h2
  have hmul : (ℓ - 1) * (p.2.2 - dd) + (ℓ - 1) * dd = (ℓ - 1) * p.2.2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hsum : p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd) + (b' + (ℓ - 1) * dd)
      = p.2.1 + (ℓ - 1) * p.2.2 := by omega
  have h0 : ((-1 : 𝕜)) ^ (p.2.1 + (ℓ - 1) * p.2.2) = (-1) ^ v := by
    rw [neg_one_pow_mod_two, hv, ← neg_one_pow_mod_two]
  have hmix : ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) * (-1) ^ (b' + (ℓ - 1) * dd)
      = (-1) ^ v := by rw [← pow_add, hsum, h0]
  have hsign : ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd))
      = (-1) ^ (v + (b' + (ℓ - 1) * dd)) := by
    calc ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd))
        = ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) *
            ((-1) ^ (b' + (ℓ - 1) * dd) * (-1) ^ (b' + (ℓ - 1) * dd)) := by
          rw [neg_one_pow_sq, mul_one]
      _ = (((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) * (-1) ^ (b' + (ℓ - 1) * dd)) *
            (-1) ^ (b' + (ℓ - 1) * dd) := by ring
      _ = (-1) ^ v * (-1) ^ (b' + (ℓ - 1) * dd) := by rw [hmix]
      _ = (-1) ^ (v + (b' + (ℓ - 1) * dd)) := by ring
  rw [cast_refl_index hj, muP_reflect_y cA cB k ℓ e d i hj,
    show (ℓ : 𝕜) - 1 - (j : 𝕜) - ctr ℓ = -((j : 𝕜) - ctr ℓ) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign]
  ring

lemma map_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' dd e d i j : ℕ)
    (L : 𝕜[X] →ₗ[𝕜] 𝕜)
    (hL : ∀ r : ℕ, L (X ^ r) = (r.descFactorial dd : 𝕜) * muP cA cB k ℓ e d i j ^ (r - dd)) :
    L (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b')
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' dd e d p i j := by
  rw [shift_centred, map_shift_famOf Sset g hbox _ _ a' b' L]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hL]
  unfold colQ
  ring

lemma eval_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' e d i j : ℕ) :
    (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b').eval (muP cA cB k ℓ e d i j)
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' 0 e d p i j :=
  map_shift_famOf_colQ Sset g hbox a' b' 0 e d i j (leval (muP cA cB k ℓ e d i j))
    (fun r => by simp)

lemma deriv_eval_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' e d i j : ℕ) :
    (derivative (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b')).eval (muP cA cB k ℓ e d i j)
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' 1 e d p i j :=
  map_shift_famOf_colQ Sset g hbox a' b' 1 e d i j
    ((leval (muP cA cB k ℓ e d i j)).comp derivative) (fun r => by simp [derivative_X_pow])

theorem cond3_of_class_overflow_521 (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ 4) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B 5 2 1 ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_multi (S := Sset) k ℓ
      ![u, u + (k - 1), u + 1, u, u] ![v, v + (ℓ - 1), v, v + 1, v]
      ![colQ cA cB k ℓ 0 0 0 1 1, colQ cA cB k ℓ 0 0 1 1 1, colQ cA cB k ℓ 1 0 0 1 1,
        colQ cA cB k ℓ 0 1 0 1 1, colQ cA cB k ℓ 0 0 0 1 2]
      (by
        intro c q hq i hi j
        fin_cases c
        · simpa using colQ_reflect_x 0 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 1 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 1 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 1 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 0 1 2 q (hu q hq) hi j)
      (by
        intro c q hq i j hj
        fin_cases c
        · simpa using colQ_reflect_y 0 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 1 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 1 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 1 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 0 1 2 q (hv q hq) i hj)
      (by simpa [Fin.sum_univ_five] using hcard)
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 5) (by norm_num) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_521_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sq_dvd_iff_double_root]
      refine ⟨?_, ?_⟩
      · rw [eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 0 i hi j hj
      · rw [deriv_eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 1 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 1 0 1 1 i j]
      simpa using hrel 2 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 1 1 1 i j]
      simpa using hrel 3 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 0 1 2 i j]
      simpa using hrel 4 i hi j hj
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

theorem no_relation_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (5 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 5 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 6 * f.natDegree + j * 6 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 2 1 p) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521 cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg hlone (by omega) (by omega) hAk
    (fun a b => by have := hRdeg a b; omega) hRne hT0 hRbox hmn hslice ?_
  · intro a b r hr hne i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
    have hs := slack_anti k ℓ f.natDegree g.natDegree 5 2 1 (r := r) h1 h2
    have hp' : (p.1, p.2.1, r) = p := by rw [h3]
    rw [hp'] at hs
    exact lt_of_lt_of_le (hcut p hpS i j (h3 ▸ hj) (h3 ▸ hij)) hs

end JSP773.DSec1

end
end

/- DX32 -/
section
namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma iterFamXY_right_zero (R : ℕ → ℕ → 𝕜[X]) (Ag Bg w h : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    iterFamXY R Ag Bg w h A B i 0 = iterFam R Ag w h A i := rfl

lemma group_sum_eq_sub [IsAlgClosed 𝕜] [DecidableEq 𝕜] {f g : 𝕜[X]} {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {α β : 𝕜[X]} {k ℓ : ℕ} {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i))
    (hz : ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      (term (F i) w f g α β p).leadingCoeff
      = f.leadingCoeff ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dV F w f g α β p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  classical
  have hsplit : ∑ p ∈ G.image (fun p => (p.1 + i * (w + h - 1), p.2)),
        (term (F i) w f g α β p).leadingCoeff
      = ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g α β p).leadingCoeff :=
    Finset.sum_subset hsub fun p hp hnp => by
      rw [leadingCoeff_term, hz p hp hnp]; ring
  rw [← hsplit, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [leadingCoeff_term]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dV]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

theorem consequence_one_sub [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ}
    {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h x y : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    (hR : ∀ i a b, (F i a b).natDegree ≤ w)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hT : ∀ i, Cond3 (F i) cA cB k ℓ (A i) B w x y)
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≤ E i)
    (hwit : ∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ f.natDegree g.natDegree w p₀ = E i ∧
          0 < slack k ℓ f.natDegree g.natDegree w x y p₀))
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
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
  have hrel : ∀ i < s, ∑ p ∈ G, dV F w f g αP βP p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    have hzero : ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g αP βP p).leadingCoeff = 0 := by
      rcases hwit i hi with hnone | ⟨p₀, hp₀mem, hc₀, hE₀, hpos₀⟩
      · refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_filter] at hp
        by_cases hc : (F i p.1 p.2.1).coeff p.2.2 = 0
        · rw [leadingCoeff_term, hc]; ring
        · exact absurd hp.2 (hnone p hp.1 hc)
      · rw [hαdef, hβdef, ← phi_coeff_top (xs := fun n : ℕ => (n : 𝕜))
          (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA hcB (F i) (A i) B w (hmaxE i hi)]
        exact least_slack_relation (A := A i) (B := B) hf hg hxs hys hcA hcB
          (fun a b => hR i a b) hx hy hxw hyw hlone (hT i) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i hi)
    rw [group_sum_eq_sub hF hwh i hr hmaxcol hAcol (hsub i hi) (hz i hi)] at hzero
    have hpow : (f.leadingCoeff : 𝕜) ^ (i * (w + h - 1)) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
    exact (mul_eq_zero.mp hzero).resolve_left hpow
  intro p hp
  have hd : dV F w f g αP βP p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dV F w f g αP βP q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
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

theorem hmaxcol_iterFam_gen {R : ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ}
    {G : Finset (ℕ × ℕ × ℕ)} (hwh : 1 ≤ w + h)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (h0 : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0) :
    ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ →
      (iterFam R Ag w h A j a₁ p.2.1).coeff p.2.2 = 0 := by
  intro p hp j a₁ ha₁
  exact iterFam_coeff_zero_of_gt (m := w + h - 1) (hr p hp) (by omega) (h0 p hp) j a₁ ha₁

lemma image_shift_right_zero (G : Finset (ℕ × ℕ × ℕ)) (i c : ℕ) :
    G.image (fun q : ℕ × ℕ × ℕ => (q.1 + i * c, (q.2.1 + 0 * c, q.2.2)))
      = G.image (fun q : ℕ × ℕ × ℕ => (q.1 + i * c, q.2)) := by
  refine Finset.image_congr ?_
  intro q _
  simp

private lemma alpha_cancel_two {k : ℕ} (a₁ a₂ r₁ r₂ : ℕ) (h1 : a₁ < 2 * k) (h2 : a₂ < 2 * k)
    (heq : a₁ + k * r₂ = a₂ + k * r₁) :
    (r₁ = r₂ ∧ a₁ = a₂) ∨ (r₁ = r₂ + 1 ∧ a₁ = a₂ + k) ∨ (r₂ = r₁ + 1 ∧ a₂ = a₁ + k) := by
  rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
  · rcases Nat.lt_or_ge (r₁ + 1) r₂ with h2step | h2step
    · exfalso
      have hb : k * (r₁ + 2) ≤ k * r₂ := Nat.mul_le_mul_left k (by omega)
      have he : k * (r₁ + 2) = k * r₁ + 2 * k := by ring
      omega
    · have hr : r₂ = r₁ + 1 := by omega
      have he : k * r₂ = k * r₁ + k := by rw [hr]; ring
      exact Or.inr (Or.inr ⟨hr, by omega⟩)
  · refine Or.inl ⟨heqr, ?_⟩
    rw [heqr] at heq
    omega
  · rcases Nat.lt_or_ge (r₂ + 1) r₁ with h2step | h2step
    · exfalso
      have hb : k * (r₂ + 2) ≤ k * r₁ := Nat.mul_le_mul_left k (by omega)
      have he : k * (r₂ + 2) = k * r₂ + 2 * k := by ring
      omega
    · have hr : r₁ = r₂ + 1 := by omega
      have he : k * r₁ = k * r₂ + k := by rw [hr]; ring
      exact Or.inr (Or.inl ⟨hr, by omega⟩)

private lemma no_jump_of_expo {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m < n)
    {p q : ℕ × ℕ × ℕ} (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w)
    (hr : p.2.2 = q.2.2 + 1) (ha : p.1 = q.1 + k)
    (h : expo k ℓ m n w p = expo k ℓ m n w q) : False := by
  have he : (expo k ℓ m n w p : ℤ) = expo k ℓ m n w q := by exact_mod_cast h
  rw [expo_cast k ℓ m n w p hm hn hrp, expo_cast k ℓ m n w q hm hn hrq] at he
  have hr' : (p.2.2 : ℤ) = (q.2.2 : ℤ) + 1 := by exact_mod_cast hr
  have ha' : (p.1 : ℤ) = (q.1 : ℤ) + k := by exact_mod_cast ha
  rw [hr', ha'] at he
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hmn' : (m : ℤ) < n := by exact_mod_cast hmn

  have hkey : (m : ℤ) + (n : ℤ) * ((p.2.1 : ℤ) - q.2.1 + (ℓ : ℤ) - 1) = 0 := by linarith [he]
  set d : ℤ := (q.2.1 : ℤ) - p.2.1 - (ℓ : ℤ) + 1 with hd
  have hnd : (n : ℤ) * d = m := by rw [hd]; linarith [hkey]
  by_cases hc : d ≤ 0
  · have h0 : (0 : ℤ) ≤ (n : ℤ) * (-d) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hc1 : (1 : ℤ) ≤ d := by omega
    have : (n : ℤ) * 1 ≤ (n : ℤ) * d := by
      exact mul_le_mul_of_nonneg_left hc1 (by linarith)
    linarith

theorem hinj_of_expo_two {Ag k ℓ m n w : ℕ} (hAg : Ag + 1 = k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m < n) {G : Finset (ℕ × ℕ × ℕ)} {E : ℕ} (hcol : ∀ p ∈ G, p.1 < 2 * k)
    (hG : ∀ p ∈ G, expo k ℓ m n w p = E) (hrw : ∀ p ∈ G, p.2.2 ≤ w) :
    ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
  intro p hp q hq hα
  have hk : ((Ag : 𝕜) + 1) = (k : 𝕜) := by rw [← hAg]; push_cast; ring
  rw [alphaV, alphaV, hk] at hα
  have hcast : ((p.1 + k * q.2.2 : ℕ) : 𝕜) = ((q.1 + k * p.2.2 : ℕ) : 𝕜) := by
    push_cast
    linear_combination hα
  have hnat : p.1 + k * q.2.2 = q.1 + k * p.2.2 := Nat.cast_injective hcast
  have hexpo : expo k ℓ m n w p = expo k ℓ m n w q := (hG p hp).trans (hG q hq).symm
  rcases alpha_cancel_two p.1 q.1 p.2.2 q.2.2 (hcol p hp) (hcol q hq) hnat with
    ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩
  · have hb := hrow_of_expo hm hn hG hrw p hp q hq ha hr
    obtain ⟨a₁, b₁, r₁⟩ := p
    obtain ⟨a₂, b₂, r₂⟩ := q
    simp only at ha hb hr
    simp [ha, hb, hr]
  · exact (no_jump_of_expo hm hn hmn (hrw p hp) (hrw q hq) hr ha hexpo).elim
  · exact (no_jump_of_expo hm hn hmn (hrw q hq) (hrw p hp) hr ha hexpo.symm).elim

theorem exclusion_of_cond3_X [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i : ℕ,
      i < ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
            expo k ℓ f.natDegree g.natDegree w q
              = expo k ℓ f.natDegree g.natDegree w (a, b, r))).card →
      ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne'⟩ := hRne
  have hmemq : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne'
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree), hmemq _ _ _ (hR a₁ b₁) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := w) R hex
  have hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < w + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx', hy'⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
      exact ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx', hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx',
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree w p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < w + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩

  have hGcard : G.card = ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
        expo k ℓ f.natDegree g.natDegree w q
          = expo k ℓ f.natDegree g.natDegree w q₀)).card := by
    rw [hGdef]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [hq₀E]
  have hcutq : ∀ i < G.card,
      ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y q₀ := by
    intro i hi
    refine hcutR q₀.1 q₀.2.1 q₀.2.2 (hGmem q₀ hq₀G).1 (hGmem q₀ hq₀G).2.1 i ?_
    calc i < G.card := hi
      _ = _ := hGcard

  have hlastX : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y := by
    intro e d he hd
    have h1 : x + h ≤ e * (x + h) := Nat.le_mul_of_pos_left _ he
    have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
    omega
  have hT : ∀ i, Cond3 (iterFam R Ag w h (widths A₀ w h) i) cA cB k ℓ (widths A₀ w h i) B₀ w x y :=
    iterFam_cond3 (B := B₀) hcB hAg hR (widths_step A₀ w h) hlastX
      (by rw [widths_zero]; exact hT0)
  have hAcol : ∀ p ∈ G, ∀ i' : ℕ, p.1 + i' * (w + h - 1) < widths A₀ w h i' := by
    intro p hp i'
    have h1 := hGA p hp
    simp only [widths]
    have h2 : i' * (w + h - 1) ≤ i' * (w + h) := Nat.mul_le_mul (le_refl i') (by omega)
    omega
  have hmaxcol := hmaxcol_iterFam_gen (R := R) (Ag := Ag) (w := w) (h := h)
    (A := widths A₀ w h) (G := G)
    (by omega) (fun p hp => (hGmem p hp).1)
    (fun p hp => hcol_of_maxE hf hg (hGmem p hp).1 hmax (hGmem p hp).2.2)

  have hzT := hzero_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (G := G) (w := w) (h := h) (k := k) (ℓ := ℓ)
    (m := f.natDegree) (n := g.natDegree) (by omega) hf hg hmax hG
  have hmaxET := hmaxE_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (E₀ := E₀) (h := h) (w := w) (by omega)
    (m := f.natDegree) (n := g.natDegree) (k := k) (ℓ := ℓ) hmax
  have hsub : ∀ i < G.card, G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p
          = E₀ + i * (w + h - 1) * f.natDegree) := by
    intro i _ z hz
    obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
          Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
    · have hsh := expo_shift' k ℓ f.natDegree g.natDegree w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
      have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
          = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
      rw [hp2, hsh, (hGmem p hpG).2.2]
      simp
  have hz : ∀ i < G.card, ∀ p ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀ + i * (w + h - 1) * f.natDegree),
      p ∉ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) →
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 = 0 := by
    intro i _ p hp hnot
    rw [← image_shift_right_zero G i (w + h - 1)] at hnot
    refine hzT i 0 p ?_ hnot
    simpa using hp
  have hmaxE : ∀ i < G.card, ∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀ + i * (w + h - 1) * f.natDegree := by
    intro i _ p hp hne
    have := hmaxET i 0 p (by simpa using hp) hne
    simpa using this
  have hwit : ∀ i < G.card,
      (∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expo k ℓ f.natDegree g.natDegree w p ≠ E₀ + i * (w + h - 1) * f.natDegree) ∨
      (∃ p₀ ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ f.natDegree g.natDegree w p₀ = E₀ + i * (w + h - 1) * f.natDegree ∧
          0 < slack k ℓ f.natDegree g.natDegree w x y p₀) := by
    intro i hi
    by_cases hexi : ∃ p ∈ G, (iterFam R Ag w h (widths A₀ w h) i (p.1 + i * (w + h - 1))
        p.2.1).coeff p.2.2 ≠ 0
    · obtain ⟨p, hpG, hpne⟩ := hexi
      refine Or.inr ⟨(p.1 + i * (w + h - 1), p.2), ?_, hpne, ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
            Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
      · have hsh := expo_shift' k ℓ f.natDegree g.natDegree w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh, (hGmem p hpG).2.2]
        simp
      · have hsh := slack_shift' k ℓ f.natDegree g.natDegree w x y p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hlev : slack k ℓ f.natDegree g.natDegree w x y p
            = slack k ℓ f.natDegree g.natDegree w x y q₀ :=
          slack_eq_of_level hf hg hxw hyw (hGmem p hpG).1 (hGmem q₀ hq₀G).1
            (by rw [(hGmem p hpG).2.2, (hGmem q₀ hq₀G).2.2])
        have hc := hcutq i hi
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh]
        have hpq : slack k ℓ f.natDegree g.natDegree w x y (p.1, p.2.1, p.2.2)
            = slack k ℓ f.natDegree g.natDegree w x y q₀ := hlev
        rw [hpq]
        push_cast at hc ⊢
        omega
    · refine Or.inl ?_
      intro q hqbox hqne hqE
      push_neg at hexi
      have hmemf : q ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p
            = E₀ + i * (w + h - 1) * f.natDegree) :=
        Finset.mem_filter.2 ⟨hqbox, hqE⟩
      by_cases hin : q ∈ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2))
      · obtain ⟨p, hpG, hpq⟩ := Finset.mem_image.mp hin
        rw [← hpq] at hqne
        exact hqne (hexi p hpG)
      · exact hqne (hz i hi q hmemf hin)
  have hinjG : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
    rcases hAk with hAk | ⟨hAk, hmn⟩
    · exact hinj_of_expo (𝕜 := 𝕜) hAg hf hg (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
    · exact hinj_of_expo_two (𝕜 := 𝕜) hAg hf hg hmn
        (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
  refine absurd ?_ (hGmem q₀ hq₀G).2.1
  exact consequence_one_sub
    (E := fun i => E₀ + i * (w + h - 1) * f.natDegree) (s := G.card)
    hf hg hcA hcB (fun i => iterFam_succ R Ag w h (widths A₀ w h) i) (by omega)
    (iterFam_natDegree_le hR Ag h (widths A₀ w h)) hx hy hxw hyw hlone hT le_rfl
    (fun p hp => (hGmem p hp).1) hmaxcol hAcol hsub hz hmaxE hwit
    hinjG q₀ hq₀G

lemma exists_big_index {L : Finset (ℕ × ℕ × ℕ)} {idx : ℕ → ℕ → ℕ}
    (hnem : L.Nonempty)
    (hinj : ∀ p ∈ L, ∀ q ∈ L, idx p.2.2 p.2.1 = idx q.2.2 q.2.1 → p = q)
    {i : ℕ} (hi : i < L.card) : ∃ q ∈ L, i ≤ idx q.2.2 q.2.1 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : L.image (fun q => idx q.2.2 q.2.1) ⊆ Finset.range i := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.2 (hcon q hq)
  have hcard : (L.image (fun q => idx q.2.2 q.2.1)).card = L.card :=
    Finset.card_image_of_injOn fun p hp q hq hpq =>
      hinj p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq) hpq
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hle
  omega

theorem exclusion_of_cond3_X_idx [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    False := by
  classical
  refine exclusion_of_cond3_X w x y h hx hy hh hwh hxw hyw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
    hR hRne hT0 hRbox ?_
  intro a b r hr hne i hi
  obtain ⟨q, hqL, hqi⟩ :=
    exists_big_index (idx := idx)
      (hnem := by
        refine ⟨(a, b, r), ?_⟩
        obtain ⟨ha, hb⟩ := hRbox a b r hne
        refine Finset.mem_filter.2 ⟨?_, hne, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
          Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
            Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩)
      (hinj := by
        intro p hp q hq hpq
        obtain ⟨hpbox, hp4, hp5⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqbox, hq4, hq5⟩ := Finset.mem_filter.1 hq
        obtain ⟨hp1, hp23⟩ := Finset.mem_product.1 hpbox
        obtain ⟨hp2, hp3⟩ := Finset.mem_product.1 hp23
        obtain ⟨hq1, hq23⟩ := Finset.mem_product.1 hqbox
        obtain ⟨hq2, hq3⟩ := Finset.mem_product.1 hq23
        rw [Finset.mem_range] at hp1 hp2 hp3 hq1 hq2 hq3
        obtain ⟨hrr, hbb⟩ :=
          hidxinj p.2.2 (by omega) p.2.1 hp2 q.2.2 (by omega) q.2.1 hq2 hpq
        have hwt := weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := w) hf hg
          (p := p) (q := q) (by omega) (by omega) hrr (hp5.trans hq5.symm)
        rw [hbb] at hwt
        have hm : (f.natDegree : ℤ) ≠ 0 := by
          have : (0 : ℤ) < f.natDegree := by exact_mod_cast hf
          omega
        have hfst : p.1 = q.1 := by
          have hmul : (p.1 : ℤ) * f.natDegree = (q.1 : ℤ) * f.natDegree := by linarith
          exact_mod_cast mul_right_cancel₀ hm hmul
        exact Prod.ext hfst (Prod.ext hbb hrr))
      hi
  obtain ⟨hqbox, hq4, hq5⟩ := Finset.mem_filter.1 hqL
  obtain ⟨hq1, hq23⟩ := Finset.mem_product.1 hqbox
  obtain ⟨hq2, hq3⟩ := Finset.mem_product.1 hq23
  rw [Finset.mem_range] at hq1 hq2 hq3
  have hcq := hcutidx q.1 q.2.1 q.2.2 (by omega) hq4
  have hqeq : (q.1, q.2.1, q.2.2) = q := rfl
  rw [hqeq] at hcq
  have hsl : slack k ℓ f.natDegree g.natDegree w x y q
      = slack k ℓ f.natDegree g.natDegree w x y (a, b, r) :=
    (expo_eq_iff_slack_eq hf hg hxw hyw (by omega) (by simpa using hr)).1 hq5
  calc ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
      ≤ ((idx q.2.2 q.2.1 * (w + h - 1) * f.natDegree : ℕ) : ℤ) := by
        have := Nat.mul_le_mul_right (f.natDegree)
          (Nat.mul_le_mul_right (w + h - 1) hqi)
        exact_mod_cast this
    _ < slack k ℓ f.natDegree g.natDegree w x y q := hcq
    _ = _ := hsl

theorem cond3_of_class_overflow_gen_top (cA cB : 𝕜) {k ℓ A B u v w x y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ w) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B w x y ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := w + 1) (by omega) Sset g
      (fun q hq => by have := hr q hq; omega) a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_gen_iff _ cA cB k ℓ A B w x y hA hB hx hy hw]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

theorem cond3_of_class_overflow_521_top (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 ≤ 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ 5) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B 5 2 1 ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_multi (S := Sset) k ℓ
      ![u, u + (k - 1), u + 1, u, u] ![v, v + (ℓ - 1), v, v + 1, v]
      ![colQ cA cB k ℓ 0 0 0 1 1, colQ cA cB k ℓ 0 0 1 1 1, colQ cA cB k ℓ 1 0 0 1 1,
        colQ cA cB k ℓ 0 1 0 1 1, colQ cA cB k ℓ 0 0 0 1 2]
      (by
        intro c q hq i hi j
        fin_cases c
        · simpa using colQ_reflect_x 0 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 1 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 1 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 1 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 0 1 2 q (hu q hq) hi j)
      (by
        intro c q hq i j hj
        fin_cases c
        · simpa using colQ_reflect_y 0 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 1 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 1 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 1 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 0 1 2 q (hv q hq) i hj)
      (by simpa [Fin.sum_univ_five] using hcard)
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 6) (by norm_num) Sset g
      (fun q hq => by have := hr q hq; omega) a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_521_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sq_dvd_iff_double_root]
      refine ⟨?_, ?_⟩
      · rw [eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 0 i hi j hj
      · rw [deriv_eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 1 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 1 0 1 1 i j]
      simpa using hrel 2 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 1 1 1 i j]
      simpa using hrel 3 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 0 1 2 i j]
      simpa using hrel 4 i hi j hj
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

theorem no_relation_X_gen [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen_top cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx w x y 1 hx hy le_rfl (by omega) (by omega) (by omega)
    hf hg hcA hcB hAg hlone hA₀ hB₀ hAk hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  simp only [Nat.add_sub_cancel]
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ f.natDegree g.natDegree w x y (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

theorem no_relation_X_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ 5, ∀ b < B₀, ∀ r' ≤ 5, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * 6 * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 2 1 (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521_top cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hg hcA hcB hAg hlone (by omega) (by omega) hAk
    hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  norm_num
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ f.natDegree g.natDegree 5 2 1 (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

def layerCnt (m : ℕ) (Q : ℤ) : ℕ := (Q.toNat + m - 1) / m

def layerCntPar (m : ℕ) (Q : ℤ) (e : ℕ) : ℕ := (layerCnt m Q + 1 - e) / 2

lemma layerCnt_mul_ge {m : ℕ} (hm : 0 < m) (Q : ℤ) : Q ≤ (layerCnt m Q : ℤ) * m := by
  by_cases hQ : Q ≤ 0
  · exact hQ.trans (by positivity)
  · have hd := Nat.div_add_mod (Q.toNat + m - 1) m
    have hr := Nat.mod_lt (Q.toNat + m - 1) hm
    have hmul : Q.toNat ≤ m * layerCnt m Q := by
      simp only [layerCnt]; omega
    have : Q.toNat ≤ layerCnt m Q * m := by rw [Nat.mul_comm] at hmul; exact hmul
    have hc : (Q.toNat : ℤ) ≤ ((layerCnt m Q * m : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hc
    omega

lemma lt_layerCnt_mul {m a : ℕ} (hm : 0 < m) {Q : ℤ} (ha : a < layerCnt m Q) :
    (a : ℤ) * m < Q := by
  have hle : (a + 1) * m ≤ layerCnt m Q * m := Nat.mul_le_mul_right m ha
  have hdm : layerCnt m Q * m ≤ Q.toNat + m - 1 := by
    simpa [layerCnt] using Nat.div_mul_le_self (Q.toNat + m - 1) m
  rw [add_mul, one_mul] at hle
  have hQpos : 0 < Q.toNat := by
    rcases Nat.eq_zero_or_pos Q.toNat with h | h
    · simp only [layerCnt, h] at ha; omega
    · exact h
  have hnat : a * m < Q.toNat := by omega
  have : ((a * m : ℕ) : ℤ) < (Q.toNat : ℤ) := by exact_mod_cast hnat
  push_cast at this
  omega

lemma layerCntPar_add (m : ℕ) (Q : ℤ) :
    layerCntPar m Q 0 + layerCntPar m Q 1 = layerCnt m Q := by
  simp only [layerCntPar]; omega

lemma lt_of_lt_layerCntPar {m t e : ℕ} (he : e ≤ 1) {Q : ℤ} (ht : t < layerCntPar m Q e) :
    2 * t + e < layerCnt m Q := by
  simp only [layerCntPar] at ht; omega

def layerQ (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (q : ℕ × ℕ) : ℤ :=
  slack k ℓ m n w x y (0, q.2, q.1) - (c * idx q.1 q.2 * m : ℕ)

def parA (k u r : ℕ) : ℕ := (u + (k - 1) * r) % 2

lemma parA_le_one (k u r : ℕ) : parA k u r ≤ 1 := by
  simp only [parA]; omega

def colsOf (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) (u : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  S.biUnion fun q =>
    (Finset.range (layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1))).image
      fun t => (2 * t + parA k u q.1, q.2, q.1)

lemma mem_colsOf {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} :
    p ∈ colsOf k ℓ m n w x y c idx S u ↔
      ∃ q ∈ S, ∃ t < layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1),
        p = (2 * t + parA k u q.1, q.2, q.1) := by
  classical
  simp only [colsOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩; exact ⟨q, hq, t, ht, rfl⟩
  · rintro ⟨q, hq, t, ht, rfl⟩; exact ⟨q, hq, t, ht, rfl⟩

lemma colsOf_card (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) (u : ℕ) :
    (colsOf k ℓ m n w x y c idx S u).card
      = ∑ q ∈ S, layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1) := by
  classical
  rw [colsOf, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hinj : Function.Injective (fun t : ℕ => (2 * t + parA k u q.1, q.2, q.1)) := by
      intro t t' h
      simp only [Prod.mk.injEq] at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro q hq q' hq' hne
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range]
    rintro p ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    refine absurd ?_ hne
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2.symm heq.2.1.symm

lemma colsOf_card_add (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) :
    (colsOf k ℓ m n w x y c idx S 0).card + (colsOf k ℓ m n w x y c idx S 1).card
      = ∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y c idx q) := by
  rw [colsOf_card, colsOf_card, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h0 : parA k 0 q.1 = 0 ∧ parA k 1 q.1 = 1 ∨ parA k 0 q.1 = 1 ∧ parA k 1 q.1 = 0 := by
    simp only [parA]; omega
  rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
  · exact layerCntPar_add m _
  · rw [Nat.add_comm]; exact layerCntPar_add m _

lemma colsOf_cut {k ℓ m n w x y c : ℕ} (hm : 0 < m) {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {u : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) :
    ((c * idx p.2.2 p.2.1 * m : ℕ) : ℤ) < slack k ℓ m n w x y p := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  have h1 : 2 * t + parA k u q.1 < layerCnt m (layerQ k ℓ m n w x y c idx q) :=
    lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
  have h2 := lt_layerCnt_mul (m := m) (a := 2 * t + parA k u q.1) hm h1
  simp only [layerQ] at h2
  simp only [slack] at h2 ⊢
  push_cast at h2 ⊢
  linarith

lemma colsOf_layer {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) : (p.2.2, p.2.1) ∈ S := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  simpa using hq

lemma colsOf_par {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) :
    (p.1 + (k - 1) * p.2.2) % 2 = u % 2 := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  simp only [parA]
  omega

theorem no_relation_X_cols [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    (S : Finset (ℕ × ℕ)) (idx : ℕ → ℕ → ℕ)
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hSr : ∀ q ∈ S, q.1 ≤ w) (hSb : ∀ q ∈ S, q.2 < B₀)
    (hSv : ∀ q ∈ S, (q.2 + (ℓ - 1) * q.1) % 2 = v % 2)
    (hA : ∀ u, ∀ p ∈ colsOf k ℓ f.natDegree g.natDegree w x y w idx S u, p.1 < A₀)
    (hcut : ∀ u, ∀ p ∈ colsOf k ℓ f.natDegree g.natDegree w x y w idx S u, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (p.1, b, p.2.2))
    (hcount : k * Hn ℓ v
      < ∑ q ∈ S, layerCnt f.natDegree (layerQ k ℓ f.natDegree g.natDegree w x y w idx q)) :
    False := by
  classical
  have hsum := colsOf_card_add k ℓ f.natDegree g.natDegree w x y w idx S
  have hH := Hn_add k
  have hpig : Hn k 0 * Hn ℓ v < (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0).card ∨
      Hn k 1 * Hn ℓ v < (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hle : (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0).card
        + (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1).card
        ≤ Hn k 0 * Hn ℓ v + Hn k 1 * Hn ℓ v := by omega
    rw [← add_mul, hH] at hle
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_gen w x y hx hy hw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
      (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 0)
  · exact no_relation_X_gen w x y hx hy hw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
      (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 1)

lemma sum_layerQ_le {m : ℕ} (hm : 0 < m) (k ℓ n w x y c : ℕ) (idx : ℕ → ℕ → ℕ)
    (S : Finset (ℕ × ℕ)) :
    ∑ q ∈ S, layerQ k ℓ m n w x y c idx q
      ≤ ((∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y c idx q) : ℕ) : ℤ) * m := by
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ => layerCnt_mul_ge hm _

lemma layerCnt_le {m : ℕ} (hm : 0 < m) {Q : ℤ} {K : ℕ} (hQ : Q ≤ ((K * m : ℕ) : ℤ)) :
    layerCnt m Q ≤ K := by
  have h1 : Q.toNat ≤ K * m := by omega
  have hKm : (K + 1) * m = K * m + m := by ring
  have h2 : Q.toNat + m - 1 < (K + 1) * m := by omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 h2)

lemma colsOf_cut_down {k ℓ m n w x y c : ℕ} (hm : 0 < m) {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {u : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u)
    (hfill : ∀ b ≤ p.2.1, ((c * idx p.2.2 b * m : ℕ) : ℤ)
      ≤ ((c * idx p.2.2 p.2.1 * m : ℕ) : ℤ) + (n : ℤ) * ((p.2.1 : ℤ) - b)) :
    ∀ b ≤ p.2.1, ((c * idx p.2.2 b * m : ℕ) : ℤ) < slack k ℓ m n w x y (p.1, b, p.2.2) := by
  intro b hb
  have hc := colsOf_cut hm hp
  have hs : slack k ℓ m n w x y (p.1, b, p.2.2)
      = slack k ℓ m n w x y p + (n : ℤ) * ((p.2.1 : ℤ) - b) := by
    simp only [slack]
    push_cast
    ring
  have hf' := hfill b hb
  rw [hs]
  linarith

def S4D : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (4, 2)}

def S4E : Finset (ℕ × ℕ) := {(0, 0), (2, 0), (3, 1), (4, 0), (4, 2)}

def idx4D : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 2, 0 => 1 | 4, 0 => 2 | 1, 1 => 3 | 3, 1 => 4 | 4, 2 => 5
  | 1, 0 => 6 | 3, 0 => 7 | 4, 1 => 8
  | r, b => 9 + 3 * r + b

def idx4E : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 2, 0 => 1 | 4, 0 => 2 | 3, 1 => 3 | 4, 2 => 4
  | 3, 0 => 5 | 4, 1 => 6
  | r, b => 7 + 3 * r + b

lemma sum_S4D (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S4D, F q = F (0, 0) + F (1, 1) + F (2, 0) + F (3, 1) + F (4, 0) + F (4, 2) := by
  simp only [S4D]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sum_S4E (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S4E, F q = F (0, 0) + F (2, 0) + F (3, 1) + F (4, 0) + F (4, 2) := by
  simp only [S4E]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma idx4D_inj' : ∀ r ∈ Finset.range 5, ∀ b ∈ Finset.range 3, ∀ r' ∈ Finset.range 5,
    ∀ b' ∈ Finset.range 3, idx4D r b = idx4D r' b' → r = r' ∧ b = b' := by decide

lemma idx4E_inj' : ∀ r ∈ Finset.range 5, ∀ b ∈ Finset.range 3, ∀ r' ∈ Finset.range 5,
    ∀ b' ∈ Finset.range 3, idx4E r b = idx4E r' b' → r = r' ∧ b = b' := by decide

lemma idx4D_inj : ∀ r ≤ 4, ∀ b < 3, ∀ r' ≤ 4, ∀ b' < 3,
    idx4D r b = idx4D r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx4D_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

lemma idx4E_inj : ∀ r ≤ 4, ∀ b < 3, ∀ r' ≤ 4, ∀ b' < 3,
    idx4E r b = idx4E r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx4E_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

@[simp] lemma idx4D_00 : idx4D 0 0 = 0 := rfl
@[simp] lemma idx4D_20 : idx4D 2 0 = 1 := rfl
@[simp] lemma idx4D_40 : idx4D 4 0 = 2 := rfl
@[simp] lemma idx4D_11 : idx4D 1 1 = 3 := rfl
@[simp] lemma idx4D_31 : idx4D 3 1 = 4 := rfl
@[simp] lemma idx4D_42 : idx4D 4 2 = 5 := rfl
@[simp] lemma idx4D_10 : idx4D 1 0 = 6 := rfl
@[simp] lemma idx4D_30 : idx4D 3 0 = 7 := rfl
@[simp] lemma idx4D_41 : idx4D 4 1 = 8 := rfl

@[simp] lemma idx4E_00 : idx4E 0 0 = 0 := rfl
@[simp] lemma idx4E_20 : idx4E 2 0 = 1 := rfl
@[simp] lemma idx4E_40 : idx4E 4 0 = 2 := rfl
@[simp] lemma idx4E_31 : idx4E 3 1 = 3 := rfl
@[simp] lemma idx4E_42 : idx4E 4 2 = 4 := rfl
@[simp] lemma idx4E_30 : idx4E 3 0 = 5 := rfl
@[simp] lemma idx4E_41 : idx4E 4 1 = 6 := rfl

lemma fill_S4D {m n : ℕ} (hmn : 12 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S4D) :
    ∀ b ≤ b₀, ((4 * idx4D r b * m : ℕ) : ℤ)
      ≤ ((4 * idx4D r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42, idx4D_10, idx4D_30,
      idx4D_41] <;> push_cast <;> linarith

lemma fill_S4E {m n : ℕ} (hmn : 8 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S4E) :
    ∀ b ≤ b₀, ((4 * idx4E r b * m : ℕ) : ℤ)
      ≤ ((4 * idx4E r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S4E, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42, idx4E_30, idx4E_41] <;>
    push_cast <;> linarith

lemma layerQ_S4D_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    ∀ q ∈ S4D, layerQ k 4 m n 4 2 1 4 idx4D q ≤ ((k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S4D, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

lemma layerQ_S4E_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    ∀ q ∈ S4E, layerQ k 4 m n 4 2 1 4 idx4E q ≤ ((k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S4E, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

theorem excluded_32_four_D [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree)
    (h37 : 37 * (f.natDegree : ℤ) < g.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hkm : (0 : ℤ) ≤ (k : ℤ) * f.natDegree := by positivity
  have hQ := layerQ_S4D_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg
    hlone (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4D idx4D idx4D_inj
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  ·
    intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < k
    omega
  ·
    intro u p hp b hb
    have hlay := colsOf_layer hp
    have h12 : 12 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4D h12 hlay) b hb
    have heq : idx4D p.2.2 b * 4 * f.natDegree = 4 * idx4D p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  ·
    have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := f.natDegree) hm k 4 g.natDegree 4 2 1 4 idx4D S4D
    have hgt : ((k * 2 * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S4D, layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q := by
      rw [sum_S4D]
      simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S4D, layerCnt f.natDegree
            (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4D, layerCnt f.natDegree
        (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q) := by exact_mod_cast hlt
    omega

theorem excluded_32_four_E [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree)
    (h37 : (g.natDegree : ℤ) ≤ 37 * f.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hk128 : (128 : ℤ) * f.natDegree ≤ (k : ℤ) * f.natDegree :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hQ := layerQ_S4E_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg
    hlone (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4E idx4E idx4E_inj
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have h8 : 8 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4E h8 hlay) b hb
    have heq : idx4E p.2.2 b * 4 * f.natDegree = 4 * idx4E p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := f.natDegree) hm k 4 g.natDegree 4 2 1 4 idx4E S4E
    have hgt : ((k * 2 * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S4E, layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q := by
      rw [sum_S4E]
      simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S4E, layerCnt f.natDegree
            (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4E, layerCnt f.natDegree
        (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q) := by exact_mod_cast hlt
    omega

theorem excluded_32_four [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree) :
    False := by
  by_cases h : 37 * (f.natDegree : ℤ) < g.natDegree
  · exact excluded_32_four_D hf hg hcA hcB hAg (by omega) hlone hρL hρH h
  · exact excluded_32_four_E hf hg hcA hcB hAg hk hlone hρL hρH (by linarith)

def S5A : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2), (5, 0), (5, 2)}

def S5B : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2), (5, 0), (5, 2), (5, 4)}

def idx5 : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 1, 0 => 1 | 2, 0 => 2 | 3, 0 => 3 | 4, 0 => 4 | 5, 0 => 5
  | 2, 2 => 6 | 3, 2 => 7 | 4, 2 => 8 | 5, 2 => 9 | 5, 4 => 10
  | 2, 1 => 11 | 3, 1 => 12 | 4, 1 => 13 | 5, 1 => 14 | 5, 3 => 15
  | r, b => 16 + 5 * r + b

@[simp] lemma idx5_00 : idx5 0 0 = 0 := rfl
@[simp] lemma idx5_10 : idx5 1 0 = 1 := rfl
@[simp] lemma idx5_20 : idx5 2 0 = 2 := rfl
@[simp] lemma idx5_30 : idx5 3 0 = 3 := rfl
@[simp] lemma idx5_40 : idx5 4 0 = 4 := rfl
@[simp] lemma idx5_50 : idx5 5 0 = 5 := rfl
@[simp] lemma idx5_22 : idx5 2 2 = 6 := rfl
@[simp] lemma idx5_32 : idx5 3 2 = 7 := rfl
@[simp] lemma idx5_42 : idx5 4 2 = 8 := rfl
@[simp] lemma idx5_52 : idx5 5 2 = 9 := rfl
@[simp] lemma idx5_54 : idx5 5 4 = 10 := rfl
@[simp] lemma idx5_21 : idx5 2 1 = 11 := rfl
@[simp] lemma idx5_31 : idx5 3 1 = 12 := rfl
@[simp] lemma idx5_41 : idx5 4 1 = 13 := rfl
@[simp] lemma idx5_51 : idx5 5 1 = 14 := rfl
@[simp] lemma idx5_53 : idx5 5 3 = 15 := rfl

lemma idx5_inj' : ∀ r ∈ Finset.range 6, ∀ b ∈ Finset.range 5, ∀ r' ∈ Finset.range 6,
    ∀ b' ∈ Finset.range 5, idx5 r b = idx5 r' b' → r = r' ∧ b = b' := by decide

lemma idx5_inj : ∀ r ≤ 5, ∀ b < 5, ∀ r' ≤ 5, ∀ b' < 5,
    idx5 r b = idx5 r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx5_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

lemma sum_S5A (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S5A, F q = F (0, 0) + F (1, 0) + F (2, 0) + F (2, 2) + F (3, 0) + F (3, 2)
      + F (4, 0) + F (4, 2) + F (5, 0) + F (5, 2) := by
  simp only [S5A]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

lemma sum_S5B (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S5B, F q = F (0, 0) + F (1, 0) + F (2, 0) + F (2, 2) + F (3, 0) + F (3, 2)
      + F (4, 0) + F (4, 2) + F (5, 0) + F (5, 2) + F (5, 4) := by
  simp only [S5B]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma fill_S5B {m n : ℕ} (hmn : 30 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S5B) :
    ∀ b ≤ b₀, ((6 * idx5 r b * m : ℕ) : ℤ)
      ≤ ((6 * idx5 r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22, idx5_32, idx5_42,
      idx5_52, idx5_54, idx5_21, idx5_31, idx5_41, idx5_51, idx5_53] <;>
    push_cast <;> linarith

lemma fill_S5A {m n : ℕ} (hmn : 30 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S5A) :
    ∀ b ≤ b₀, ((6 * idx5 r b * m : ℕ) : ℤ)
      ≤ ((6 * idx5 r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  refine fill_S5B hmn ?_
  simp only [S5A, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma layerQ_S5B_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    ∀ q ∈ S5B, layerQ k 3 m n 5 2 1 6 idx5 q ≤ ((2 * k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
      idx5_32, idx5_42, idx5_52, idx5_54] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

lemma layerQ_S5A_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    ∀ q ∈ S5A, layerQ k 3 m n 5 2 1 6 idx5 q ≤ ((2 * k * m : ℕ) : ℤ) := by
  intro q hq
  refine layerQ_S5B_le hm hρL hρH q ?_
  simp only [S5A, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton]
  tauto

def bnd521 (k u : ℕ) : ℕ :=
  Hn k u * Hn 3 0 + Hn k (u + (k - 1)) * Hn 3 (0 + (3 - 1)) + Hn k (u + 1) * Hn 3 0
    + Hn k u * Hn 3 (0 + 1) + Hn k u * Hn 3 0

lemma bnd521_add {k : ℕ} (hk : 1 ≤ k) : bnd521 k 0 + bnd521 k 1 = 9 * k := by
  have e0 : Hn 3 0 = 2 := rfl
  have e1 : Hn 3 1 = 1 := rfl
  have e2 : Hn 3 2 = 2 := rfl
  simp only [bnd521]
  norm_num only [e0, e1, e2]
  simp only [Hn]
  omega

theorem no_relation_X_cols_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hmn : f.natDegree < g.natDegree)
    (S : Finset (ℕ × ℕ))
    (hSr : ∀ q ∈ S, q.1 ≤ 5) (hSb : ∀ q ∈ S, q.2 < 5) (hSv : ∀ q ∈ S, q.2 % 2 = 0)
    (hA : ∀ u, ∀ p ∈ colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S u, p.1 < 2 * k)
    (hcut : ∀ u, ∀ p ∈ colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S u, ∀ b ≤ p.2.1,
      ((idx5 p.2.2 b * 6 * f.natDegree : ℕ) : ℤ)
        < slack k 3 f.natDegree g.natDegree 5 2 1 (p.1, b, p.2.2))
    (hcount : 9 * k
      < ∑ q ∈ S, layerCnt f.natDegree (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q)) :
    False := by
  classical
  have hsum := colsOf_card_add k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S
  have hbs := bnd521_add (k := k) hk
  have hpig : bnd521 k 0 < (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 0).card ∨
      bnd521 k 1 < (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_521 hf hg hcA hcB hAg hlone (A₀ := 2 * k) (B₀ := 5) (u := 0) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 0)
  · exact no_relation_X_521 hf hg hcA hcB hAg hlone (A₀ := 2 * k) (B₀ := 5) (u := 1) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 1)

theorem excluded_32_three_A [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree)
    (h299 : 299 * (f.natDegree : ℤ) < 4 * g.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have h30 : 30 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
  have hmn : f.natDegree < g.natDegree := by
    have : (f.natDegree : ℤ) < g.natDegree := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5A_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols_521 hf hg hcA hcB hAg hk hlone hmn S5A (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < 2 * k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have hcd := colsOf_cut_down hm hp (fill_S5A h30 hlay) b hb
    have heq : idx5 p.2.2 b * 6 * f.natDegree = 6 * idx5 p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := f.natDegree) hm k 3 g.natDegree 5 2 1 6 idx5 S5A
    have hgt : ((9 * k * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S5A, layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q := by
      rw [sum_S5A]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S5A, layerCnt f.natDegree
            (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

theorem excluded_32_three_B [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree)
    (h299 : 4 * (g.natDegree : ℤ) ≤ 299 * f.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hk197 : (197 : ℤ) * f.natDegree ≤ (k : ℤ) * f.natDegree :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have h30 : 30 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
  have hmn : f.natDegree < g.natDegree := by
    have : (f.natDegree : ℤ) < g.natDegree := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5B_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols_521 hf hg hcA hcB hAg (by omega) hlone hmn S5B (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < 2 * k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have hcd := colsOf_cut_down hm hp (fill_S5B h30 hlay) b hb
    have heq : idx5 p.2.2 b * 6 * f.natDegree = 6 * idx5 p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := f.natDegree) hm k 3 g.natDegree 5 2 1 6 idx5 S5B
    have hgt : ((9 * k * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S5B, layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q := by
      rw [sum_S5B]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52, idx5_54]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S5B, layerCnt f.natDegree
            (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

theorem excluded_32_three [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree) :
    False := by
  by_cases h : 299 * (f.natDegree : ℤ) < 4 * g.natDegree
  · exact excluded_32_three_A hf hg hcA hcB hAg (by omega) hlone hρL hρH h
  · exact excluded_32_three_B hf hg hcA hcB hAg hk hlone hρL hρH (by linarith)

end JSP773.DSec1
end

/- DConsGenSub -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

lemma group_sum_eq_sub_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i))
    (hz : ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p
      = cf ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ F w p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  classical
  have hsplit : ∑ p ∈ G.image (fun p => (p.1 + i * (w + h - 1), p.2)), L i p
      = ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p :=
    Finset.sum_subset hsub fun p hp hnp => by rw [hL, hz p hp hnp]; ring
  rw [← hsplit, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [hL]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dVg]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

theorem consequence_one_sub_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => ex i p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0)
    (hvan : ∀ i < s,
      ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p = 0)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hrel : ∀ i < s, ∑ p ∈ G, dVg cf cg cα cβ F w p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    have hzero := hvan i hi
    rw [group_sum_eq_sub_gen hF hwh hL i hr hmaxcol hAcol (hsub i hi) (hz i hi)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hcf)
  intro p hp
  have hd : dVg cf cg cα cβ F w p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dVg cf cg cα cβ F w q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
  rw [dVg] at hd
  have h1 : (cf : 𝕜) ^ p.1 ≠ 0 := pow_ne_zero _ hcf
  have h2 : (cg : 𝕜) ^ p.2.1 ≠ 0 := pow_ne_zero _ hcg
  have h3 : (cα : 𝕜) ^ p.2.2 ≠ 0 := pow_ne_zero _ hcα
  have h4 : (cβ : 𝕜) ^ (w - p.2.2) ≠ 0 := pow_ne_zero _ hcβ
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 h1
    · exact absurd h6 h2
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 h3
      · exact absurd h7 h4

end JSP773.DSec1
end
end

/- DTwoPoleSlack -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

lemma slack_add_fst (k ℓ m n w x y a b r c : ℕ) :
    slack k ℓ m n w x y (a + c, b, r) = slack k ℓ m n w x y (a, b, r) - m * c := by
  simp only [slack]
  push_cast
  ring

lemma slack_add_snd (k ℓ m n w x y a b r c : ℕ) :
    slack k ℓ m n w x y (a, b + c, r) = slack k ℓ m n w x y (a, b, r) - n * c := by
  simp only [slack]
  push_cast
  ring

lemma slack_iter (k ℓ m n w x y a b r c i j : ℕ) :
    slack k ℓ m n w x y (a + i * c, b + j * c, r)
      = slack k ℓ m n w x y (a, b, r) - m * (i * c) - n * (j * c) := by
  simp only [slack]
  push_cast
  ring

lemma slack_le_of_fst_le (k ℓ m n w x y : ℕ) {a a' b r : ℕ} (h : a ≤ a') :
    slack k ℓ m n w x y (a', b, r) ≤ slack k ℓ m n w x y (a, b, r) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slack_add_fst]
  have : (0 : ℤ) ≤ m * c := by positivity
  omega

lemma slack_le_of_snd_le (k ℓ m n w x y : ℕ) {a b b' r : ℕ} (h : b ≤ b') :
    slack k ℓ m n w x y (a, b', r) ≤ slack k ℓ m n w x y (a, b, r) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slack_add_snd]
  have : (0 : ℤ) ≤ n * c := by positivity
  omega

lemma slack_pos_iter {k ℓ m n w x y a b r c i j : ℕ} {D : ℤ}
    (hbase : D ≤ slack k ℓ m n w x y (a, b, r))
    (hiter : (m : ℤ) * (i * c) + (n : ℤ) * (j * c) < D) :
    0 < slack k ℓ m n w x y (a + i * c, b + j * c, r) := by
  rw [slack_iter]
  push_cast at hiter ⊢
  omega

lemma slack_nonneg_of_le {k ℓ m n w x y a b r c i j : ℕ} {a' b' : ℕ} {D : ℤ}
    (hbase : D ≤ slack k ℓ m n w x y (a, b, r))
    (hiter : (m : ℤ) * (i * c) + (n : ℤ) * (j * c) < D)
    (ha : a' ≤ a + i * c) (hb : b' ≤ b + j * c) :
    0 ≤ slack k ℓ m n w x y (a', b', r) := by
  have h1 : slack k ℓ m n w x y (a + i * c, b + j * c, r)
      ≤ slack k ℓ m n w x y (a', b + j * c, r) := slack_le_of_fst_le _ _ _ _ _ _ _ ha
  have h2 : slack k ℓ m n w x y (a', b + j * c, r) ≤ slack k ℓ m n w x y (a', b', r) :=
    slack_le_of_snd_le _ _ _ _ _ _ _ hb
  have h3 : 0 < slack k ℓ m n w x y (a + i * c, b + j * c, r) := slack_pos_iter hbase hiter
  omega

end JSP773.DSec1
end
end

/- DTwoPoleCons1Sub -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem consequence_one_sub_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h x y : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hFam : ∀ i, R (i + 1) = dxFam (R i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    (hR : ∀ i a b, (R i a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i, Cond3 (R i) cA cB k ℓ (A i) B w x y)
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (R j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) B w p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) B w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (R i p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → expoH k ℓ m n (A i) B w p ≤ E i)
    (hwit : ∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → expoH k ℓ m n (A i) B w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (R i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧ expoH k ℓ m n (A i) B w p₀ = E i ∧
          0 < slack k ℓ m n w x y p₀))

    (hsl : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → 0 ≤ slack k ℓ m n w x y p)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (R 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hFne : F₀ ≠ 0 := fun hh => hF0 (by simp [hh])
  have hGne : G₀ ≠ 0 := fun hh => hG0 (by simp [hh])
  set gi : ℕ → 𝕜 := fun t : ℕ => (t : 𝕜) with hgi
  have hinjg : ∀ j : ℕ, Set.InjOn gi (range j : Set ℕ) :=
    fun _ i _ j _ hij => Nat.cast_injective hij
  set α := alphaL cA gi F₀ G₀ m n k ℓ with hαdef
  set β := betaL cB gi F₀ G₀ m n k ℓ with hβdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hL : ∀ i p, (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((R i p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]
  have hvan : ∀ i < s, ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => expoH k ℓ m n (A i) B w p = E i),
      (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff = 0 := by
    intro i hi
    rcases hwit i hi with hnone | ⟨p₀, hp₀, hc₀, hE₀, hpos₀⟩
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      by_cases hc : (R i p.1 p.2.1).coeff p.2.2 = 0
      · rw [hL, hc]; ring
      · exact absurd hp.2 (hnone p hp.1 hc)
    · rw [hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB (R i) (A i) B w
          (hmaxE i hi)]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => hR i a b) hxw hyw hmatch (hT i) (hsl i hi) hp₀ hc₀ hE₀ hpos₀ (hmaxE i hi)
  exact consequence_one_sub_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i p => (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff)
    (ex := fun i => expoH k ℓ m n (A i) B w)
    hFam hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hcard hr hmaxcol hAcol
    hsub hz hvan hinj

end JSP773.DSec1
end
end
