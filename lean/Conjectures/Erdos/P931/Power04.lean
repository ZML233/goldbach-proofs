import Conjectures.Erdos.P931.Power03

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

/- DGen32 -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def XCons1 (cA cB : 𝕜) (k ℓ m n : ℕ) : Prop :=
  ∀ (F : ℕ → ℕ → ℕ → 𝕜[X]) (Ag w h x y : ℕ) (A : ℕ → ℕ) (B : ℕ),
    (∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) → 1 ≤ w + h →
    (∀ i a b, (F i a b).natDegree ≤ w) → 1 ≤ x → 1 ≤ y → x ≤ w → y ≤ w →
    (∀ i, Cond3 (F i) cA cB k ℓ (A i) B w x y) →
    ∀ (E : ℕ → ℕ) (G : Finset (ℕ × ℕ × ℕ)) (s : ℕ), G.card ≤ s →
    (∀ p ∈ G, p.2.2 ≤ w) →
    (∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0) →
    (∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j) →
    (∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E i)) →
    (∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) →
    (∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ m n w p ≤ E i) →
    (∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ m n w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧ expo k ℓ m n w p₀ = E i ∧
          0 < slack k ℓ m n w x y p₀)) →
    (∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) →
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0

theorem xCons1_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar) :
    XCons1 cA cB k ℓ f.natDegree g.natDegree := by
  intro F Ag w h x y A B hF hwh hR hx hy hxw hyw hT E G s hcard hr hmaxcol hAcol hsub hz
    hmaxE hwit hinj
  exact consequence_one_sub hf hg hcA hcB hF hwh hR hx hy hxw hyw hlone hT hcard hr hmaxcol
    hAcol hsub hz hmaxE hwit hinj

theorem xCons1_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0)) :
    XCons1 cA cB k ℓ m n := by
  classical
  intro R Ag w h x y A B hFam hwh hR _hx _hy hxw hyw hT E G s hcard hr hmaxcol hAcol hsub hz
    hmaxE hwit hinj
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
      (fun p => expo k ℓ m n w p = E i),
      (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff = 0 := by
    intro i hi
    set box := range (A i) ×ˢ (range B ×ˢ range (w + 1)) with hbox
    rcases hwit i hi with hnone | ⟨q, hqbox, hcq, hqE, hposq⟩
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      by_cases hc : (R i p.1 p.2.1).coeff p.2.2 = 0
      · rw [hL, hc]; ring
      · exact absurd hp.2 (hnone p hp.1 hc)
    · have hqa : q.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hqbox).1
      have hqb : q.2.1 < B := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).1
      have hqr : q.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).2)
      have hidq := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hqr

      have hslq : ∀ p ∈ box, (R i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p := by
        intro p hp hcp
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE i hi p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega

      have hmaxH : ∀ p ∈ box, (R i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) B w p ≤ expoH k ℓ m n (A i) B w q := by
        intro p hp hcp
        have hpa : p.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        have hpb : p.2.1 < B := Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).1
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        rw [expoH_le_iff_slack_le (x := x) (y := y) hk hl hxw hyw hpa hpb hpr hqa hqb hqr]
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE i hi p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      have hfeq : box.filter (fun p => expo k ℓ m n w p = E i)
          = box.filter (fun p => expoH k ℓ m n (A i) B w p = expoH k ℓ m n (A i) B w q) := by
        rw [hbox, filter_expoH_eq_filter_expo (x := x) (y := y) hm hn hk hl hxw hyw hqa hqb hqr]
        exact Finset.filter_congr fun p _ => by rw [hqE]
      rw [hfeq, hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB (R i) (A i) B w hmaxH]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => hR i a b) hxw hyw hmatch (hT i) hslq hqbox hcq rfl hposq hmaxH
  exact consequence_one_sub_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i p => (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff)
    (ex := fun _ => expo k ℓ m n w)
    hFam hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hcard hr hmaxcol hAcol
    hsub hz hvan hinj

end JSP773.DSec1
end
end

/- DGen32b -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem exclusion_of_cond3_X_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i : ℕ,
      i < ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
            expo k ℓ m n w q
              = expo k ℓ m n w (a, b, r))).card →
      ((i * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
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
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := w) R hex
  have hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n w p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < w + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n w p = E₀) := by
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
      expo k ℓ m n w p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) = E₀ → (a, b, r) ∈ G := by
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
        expo k ℓ m n w q
          = expo k ℓ m n w q₀)).card := by
    rw [hGdef]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [hq₀E]
  have hcutq : ∀ i < G.card,
      ((i * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y q₀ := by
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
    (fun p hp => hcol_of_maxE hm hn (hGmem p hp).1 hmax (hGmem p hp).2.2)

  have hzT := hzero_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (G := G) (w := w) (h := h) (k := k) (ℓ := ℓ)
    (m := m) (n := n) (by omega) hm hn hmax hG
  have hmaxET := hmaxE_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (E₀ := E₀) (h := h) (w := w) (by omega)
    (m := m) (n := n) (k := k) (ℓ := ℓ) hmax
  have hsub : ∀ i < G.card, G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p
          = E₀ + i * (w + h - 1) * m) := by
    intro i _ z hz
    obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
          Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
    · have hsh := expo_shift' k ℓ m n w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
      have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
          = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
      rw [hp2, hsh, (hGmem p hpG).2.2]
      simp
  have hz : ∀ i < G.card, ∀ p ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E₀ + i * (w + h - 1) * m),
      p ∉ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) →
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 = 0 := by
    intro i _ p hp hnot
    rw [← image_shift_right_zero G i (w + h - 1)] at hnot
    refine hzT i 0 p ?_ hnot
    simpa using hp
  have hmaxE : ∀ i < G.card, ∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ m n w p ≤ E₀ + i * (w + h - 1) * m := by
    intro i _ p hp hne
    have := hmaxET i 0 p (by simpa using hp) hne
    simpa using this
  have hwit : ∀ i < G.card,
      (∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expo k ℓ m n w p ≠ E₀ + i * (w + h - 1) * m) ∨
      (∃ p₀ ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ m n w p₀ = E₀ + i * (w + h - 1) * m ∧
          0 < slack k ℓ m n w x y p₀) := by
    intro i hi
    by_cases hexi : ∃ p ∈ G, (iterFam R Ag w h (widths A₀ w h) i (p.1 + i * (w + h - 1))
        p.2.1).coeff p.2.2 ≠ 0
    · obtain ⟨p, hpG, hpne⟩ := hexi
      refine Or.inr ⟨(p.1 + i * (w + h - 1), p.2), ?_, hpne, ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
            Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
      · have hsh := expo_shift' k ℓ m n w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh, (hGmem p hpG).2.2]
        simp
      · have hsh := slack_shift' k ℓ m n w x y p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hlev : slack k ℓ m n w x y p
            = slack k ℓ m n w x y q₀ :=
          slack_eq_of_level hm hn hxw hyw (hGmem p hpG).1 (hGmem q₀ hq₀G).1
            (by rw [(hGmem p hpG).2.2, (hGmem q₀ hq₀G).2.2])
        have hc := hcutq i hi
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh]
        have hpq : slack k ℓ m n w x y (p.1, p.2.1, p.2.2)
            = slack k ℓ m n w x y q₀ := hlev
        rw [hpq]
        push_cast at hc ⊢
        omega
    · refine Or.inl ?_
      intro q hqbox hqne hqE
      push_neg at hexi
      have hmemf : q ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ m n w p
            = E₀ + i * (w + h - 1) * m) :=
        Finset.mem_filter.2 ⟨hqbox, hqE⟩
      by_cases hin : q ∈ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2))
      · obtain ⟨p, hpG, hpq⟩ := Finset.mem_image.mp hin
        rw [← hpq] at hqne
        exact hqne (hexi p hpG)
      · exact hqne (hz i hi q hmemf hin)
  have hinjG : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
    rcases hAk with hAk | ⟨hAk, hmn⟩
    · exact hinj_of_expo (𝕜 := 𝕜) hAg hm hn (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
    · exact hinj_of_expo_two (𝕜 := 𝕜) hAg hm hn hmn
        (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
  refine absurd ?_ (hGmem q₀ hq₀G).2.1
  exact hcons _ _ _ _ _ _ _ _
    (fun i => iterFam_succ R Ag w h (widths A₀ w h) i) (by omega)
    (iterFam_natDegree_le hR Ag h (widths A₀ w h)) hx hy hxw hyw hT
    (fun i => E₀ + i * (w + h - 1) * m) G G.card le_rfl
    (fun p hp => (hGmem p hp).1) hmaxcol hAcol hsub hz hmaxE hwit
    hinjG q₀ hq₀G

theorem exclusion_of_cond3_X_idx_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False := by
  classical
  refine exclusion_of_cond3_X_abs w x y h hx hy hh hwh hxw hyw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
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
        have hwt := weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := w) hm hn
          (p := p) (q := q) (by omega) (by omega) hrr (hp5.trans hq5.symm)
        rw [hbb] at hwt
        have hm : (m : ℤ) ≠ 0 := by
          have : (0 : ℤ) < m := by exact_mod_cast hm
          omega
        have hfst : p.1 = q.1 := by
          have hmul : (p.1 : ℤ) * m = (q.1 : ℤ) * m := by linarith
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
  have hsl : slack k ℓ m n w x y q
      = slack k ℓ m n w x y (a, b, r) :=
    (expo_eq_iff_slack_eq hm hn hxw hyw (by omega) (by simpa using hr)).1 hq5
  calc ((i * (w + h - 1) * m : ℕ) : ℤ)
      ≤ ((idx q.2.2 q.2.1 * (w + h - 1) * m : ℕ) : ℤ) := by
        have := Nat.mul_le_mul_right (m)
          (Nat.mul_le_mul_right (w + h - 1) hqi)
        exact_mod_cast this
    _ < slack k ℓ m n w x y q := hcq
    _ = _ := hsl

theorem no_relation_X_gen_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ u v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen_top cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx_abs w x y 1 hx hy le_rfl (by omega) (by omega) (by omega)
    hm hn hcA hcB hAg hcons hA₀ hB₀ hAk hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  simp only [Nat.add_sub_cancel]
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ m n w x y (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

theorem no_relation_X_521_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ u v : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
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
      ((idx p.2.2 b * 6 * m : ℕ) : ℤ)
        < slack k ℓ m n 5 2 1 (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521_top cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx_abs 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hm hn hcA hcB hAg hcons (by omega) (by omega) hAk
    hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  norm_num
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ m n 5 2 1 (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

theorem no_relation_X_cols_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    (S : Finset (ℕ × ℕ)) (idx : ℕ → ℕ → ℕ)
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hSr : ∀ q ∈ S, q.1 ≤ w) (hSb : ∀ q ∈ S, q.2 < B₀)
    (hSv : ∀ q ∈ S, (q.2 + (ℓ - 1) * q.1) % 2 = v % 2)
    (hA : ∀ u, ∀ p ∈ colsOf k ℓ m n w x y w idx S u, p.1 < A₀)
    (hcut : ∀ u, ∀ p ∈ colsOf k ℓ m n w x y w idx S u, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (p.1, b, p.2.2))
    (hcount : k * Hn ℓ v
      < ∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y w idx q)) :
    False := by
  classical
  have hsum := colsOf_card_add k ℓ m n w x y w idx S
  have hH := Hn_add k
  have hpig : Hn k 0 * Hn ℓ v < (colsOf k ℓ m n w x y w idx S 0).card ∨
      Hn k 1 * Hn ℓ v < (colsOf k ℓ m n w x y w idx S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hle : (colsOf k ℓ m n w x y w idx S 0).card
        + (colsOf k ℓ m n w x y w idx S 1).card
        ≤ Hn k 0 * Hn ℓ v + Hn k 1 * Hn ℓ v := by omega
    rw [← add_mul, hH] at hle
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_gen_abs w x y hx hy hw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
      (colsOf k ℓ m n w x y w idx S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 0)
  · exact no_relation_X_gen_abs w x y hx hy hw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
      (colsOf k ℓ m n w x y w idx S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 1)

theorem excluded_32_four_D_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m)
    (h37 : 37 * (m : ℤ) < n) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  have hQ := layerQ_S4D_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_abs 4 2 1 (by norm_num) (by norm_num) (by norm_num) hm hn hcA hcB hAg
    hcons (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4D idx4D idx4D_inj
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
    have h12 : 12 * (m : ℤ) ≤ n := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4D h12 hlay) b hb
    have heq : idx4D p.2.2 b * 4 * m = 4 * idx4D p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  ·
    have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := m) hm k 4 n 4 2 1 4 idx4D S4D
    have hgt : ((k * 2 * m : ℕ) : ℤ)
        < ∑ q ∈ S4D, layerQ k 4 m n 4 2 1 4 idx4D q := by
      rw [sum_S4D]
      simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * m
        < ((∑ q ∈ S4D, layerCnt m
            (layerQ k 4 m n 4 2 1 4 idx4D q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4D, layerCnt m
        (layerQ k 4 m n 4 2 1 4 idx4D q) := by exact_mod_cast hlt
    omega

theorem excluded_32_four_E_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m)
    (h37 : (n : ℤ) ≤ 37 * m) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk128 : (128 : ℤ) * m ≤ (k : ℤ) * m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hQ := layerQ_S4E_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_abs 4 2 1 (by norm_num) (by norm_num) (by norm_num) hm hn hcA hcB hAg
    hcons (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4E idx4E idx4E_inj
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
    have h8 : 8 * (m : ℤ) ≤ n := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4E h8 hlay) b hb
    have heq : idx4E p.2.2 b * 4 * m = 4 * idx4E p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := m) hm k 4 n 4 2 1 4 idx4E S4E
    have hgt : ((k * 2 * m : ℕ) : ℤ)
        < ∑ q ∈ S4E, layerQ k 4 m n 4 2 1 4 idx4E q := by
      rw [sum_S4E]
      simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * m
        < ((∑ q ∈ S4E, layerCnt m
            (layerQ k 4 m n 4 2 1 4 idx4E q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4E, layerCnt m
        (layerQ k 4 m n 4 2 1 4 idx4E q) := by exact_mod_cast hlt
    omega

theorem excluded_32_four_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False := by
  by_cases h : 37 * (m : ℤ) < n
  · exact excluded_32_four_D_abs hm hn hcA hcB hAg (by omega) hcons hρL hρH h
  · exact excluded_32_four_E_abs hm hn hcA hcB hAg hk hcons hρL hρH (by linarith)

theorem no_relation_X_cols_521_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hmn : m < n)
    (S : Finset (ℕ × ℕ))
    (hSr : ∀ q ∈ S, q.1 ≤ 5) (hSb : ∀ q ∈ S, q.2 < 5) (hSv : ∀ q ∈ S, q.2 % 2 = 0)
    (hA : ∀ u, ∀ p ∈ colsOf k 3 m n 5 2 1 6 idx5 S u, p.1 < 2 * k)
    (hcut : ∀ u, ∀ p ∈ colsOf k 3 m n 5 2 1 6 idx5 S u, ∀ b ≤ p.2.1,
      ((idx5 p.2.2 b * 6 * m : ℕ) : ℤ)
        < slack k 3 m n 5 2 1 (p.1, b, p.2.2))
    (hcount : 9 * k
      < ∑ q ∈ S, layerCnt m (layerQ k 3 m n 5 2 1 6 idx5 q)) :
    False := by
  classical
  have hsum := colsOf_card_add k 3 m n 5 2 1 6 idx5 S
  have hbs := bnd521_add (k := k) hk
  have hpig : bnd521 k 0 < (colsOf k 3 m n 5 2 1 6 idx5 S 0).card ∨
      bnd521 k 1 < (colsOf k 3 m n 5 2 1 6 idx5 S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_521_abs hm hn hcA hcB hAg hcons (A₀ := 2 * k) (B₀ := 5) (u := 0) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 m n 5 2 1 6 idx5 S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 0)
  · exact no_relation_X_521_abs hm hn hcA hcB hAg hcons (A₀ := 2 * k) (B₀ := 5) (u := 1) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 m n 5 2 1 6 idx5 S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 1)

theorem excluded_32_three_A_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m)
    (h299 : 299 * (m : ℤ) < 4 * n) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have h30 : 30 * (m : ℤ) ≤ n := by linarith
  have hmn : m < n := by
    have : (m : ℤ) < n := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5A_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_521_abs hm hn hcA hcB hAg hk hcons hmn S5A (by decide) (by decide)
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
    have heq : idx5 p.2.2 b * 6 * m = 6 * idx5 p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := m) hm k 3 n 5 2 1 6 idx5 S5A
    have hgt : ((9 * k * m : ℕ) : ℤ)
        < ∑ q ∈ S5A, layerQ k 3 m n 5 2 1 6 idx5 q := by
      rw [sum_S5A]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * m
        < ((∑ q ∈ S5A, layerCnt m
            (layerQ k 3 m n 5 2 1 6 idx5 q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

theorem excluded_32_three_B_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m)
    (h299 : 4 * (n : ℤ) ≤ 299 * m) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk197 : (197 : ℤ) * m ≤ (k : ℤ) * m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have h30 : 30 * (m : ℤ) ≤ n := by linarith
  have hmn : m < n := by
    have : (m : ℤ) < n := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5B_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_521_abs hm hn hcA hcB hAg (by omega) hcons hmn S5B (by decide) (by decide)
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
    have heq : idx5 p.2.2 b * 6 * m = 6 * idx5 p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := m) hm k 3 n 5 2 1 6 idx5 S5B
    have hgt : ((9 * k * m : ℕ) : ℤ)
        < ∑ q ∈ S5B, layerQ k 3 m n 5 2 1 6 idx5 q := by
      rw [sum_S5B]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52, idx5_54]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * m
        < ((∑ q ∈ S5B, layerCnt m
            (layerQ k 3 m n 5 2 1 6 idx5 q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

theorem excluded_32_three_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False := by
  by_cases h : 299 * (m : ℤ) < 4 * n
  · exact excluded_32_three_A_abs hm hn hcA hcB hAg (by omega) hcons hρL hρH h
  · exact excluded_32_three_B_abs hm hn hcA hcB hAg hk hcons hρL hρH (by linarith)

end JSP773.DSec1
end
end

/- DX32Two -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem exclusion_of_cond3_X_idx_two (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ} (hAg : Ag + 1 = k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False :=
  exclusion_of_cond3_X_idx_abs w x y h hx hy hh hwh hxw hyw hm hn hcA hcB hAg
    (xCons1_two hm hn hk hl hF hG hF0 hG0 hcA hcB hmatch)
    hA₀ hB₀ hAk hR hRne hT0 hRbox hidxinj hcutidx

theorem excluded_32_four_two {F₀ G₀ : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n 4).eval τ = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False :=
  excluded_32_four_abs hm hn hcA hcB hAg hk
    (xCons1_two hm hn (by omega) (by norm_num) hF hG hF0 hG0 hcA hcB hmatch) hρL hρH

theorem excluded_32_three_two {F₀ G₀ : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n 3).eval τ = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False :=
  excluded_32_three_abs hm hn hcA hcB hAg hk
    (xCons1_two hm hn (by omega) (by norm_num) hF hG hF0 hG0 hcA hcB hmatch) hρL hρH

theorem exclusion_of_cond3_X_idx_two_of_prod (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ} (hAg : Ag + 1 = k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False :=
  exclusion_of_cond3_X_idx_two w x y h hx hy hh hwh hxw hyw hm hn hk hl
    (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg
    (hmatch_int_of_prod hprod) hA₀ hB₀ hAk hR hRne hT0 hRbox hidxinj hcutidx

theorem excluded_32_four_two_of_prod {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 4, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False :=
  excluded_32_four_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hk
    (hmatch_int_of_prod hprod) hρL hρH

theorem excluded_32_three_two_of_prod {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False :=
  excluded_32_three_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hk
    (hmatch_int_of_prod hprod) hρL hρH

end JSP773.DSec1
end
end

/- DLCount -/
section
noncomputable section

namespace JSP773.LCount

open Polynomial Finset JSP773.Fibre

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def levL (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : 𝕜[X] := F + C c * X ^ m

def wronL (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

lemma wronL_identity (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    X * derivative (levL F m c) = wronL F m + C (m : 𝕜) * levL F m c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hX : (X : 𝕜[X]) * X ^ m' = X ^ (m' + 1) := by rw [← pow_succ']
  simp only [levL, wronL, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
    zero_mul, zero_add, Nat.add_sub_cancel, mul_add]
  rw [show (X : 𝕜[X]) * (C c * (C ((m' + 1 : ℕ) : 𝕜) * X ^ m')) =
      C ((m' + 1 : ℕ) : 𝕜) * (C c * (X * X ^ m')) by ring, hX]
  ring

lemma levL_eval_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    (levL F m c).eval 0 = F.eval 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [levL]

lemma levL_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    (levL F m c).natDegree = 2 * m := by
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hF; omega
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [levL, C_0, zero_mul, add_zero]
    exact hF
  · simp only [levL]
    rw [natDegree_add_eq_left_of_natDegree_lt, hF]
    rw [hF, natDegree_C_mul_X_pow m c hc]
    omega

lemma levL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    levL F m c ≠ 0 := by
  intro h
  have := levL_natDegree hm hF c
  rw [h, natDegree_zero] at this
  omega

lemma wronL_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (wronL F m).natDegree = 2 * m := by
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hF; omega
  have hlc : F.coeff (2 * m) ≠ 0 := by
    rw [← hF]; exact leadingCoeff_ne_zero.mpr hF0
  have hcoe : (wronL F m).coeff (2 * m) = (m : 𝕜) * F.coeff (2 * m) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [wronL, coeff_sub, coeff_C_mul]
    rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by ring, coeff_X_mul, coeff_derivative]
    push_cast
    ring
  have hne : (wronL F m).coeff (2 * m) ≠ 0 := by
    rw [hcoe]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_X]
    have := natDegree_derivative_le F
    omega
  · refine (natDegree_C_mul_le _ _).trans ?_
    omega

lemma wronL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    wronL F m ≠ 0 := by
  intro h
  have := wronL_natDegree hm hF
  rw [h, natDegree_zero] at this
  omega

def ptsL (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : Finset 𝕜 := (levL F m c).roots.toFinset

lemma mem_ptsL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {c t : 𝕜} :
    t ∈ ptsL F m c ↔ (levL F m c).eval t = 0 := by
  simp [ptsL, Multiset.mem_toFinset, mem_roots (levL_ne_zero hm hF c), IsRoot]

lemma ne_zero_of_mem_ptsL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {c t : 𝕜} (ht : t ∈ ptsL F m c) : t ≠ 0 := by
  rintro rfl
  rw [mem_ptsL hm hF, levL_eval_zero hm] at ht
  exact hF0 ht

lemma isCoprime_X_sub_C_X {t : 𝕜} (ht : t ≠ 0) : IsCoprime (X - C t) (X : 𝕜[X]) := by
  refine ⟨- C t⁻¹, C t⁻¹, ?_⟩
  have h : (C t⁻¹ * C t : 𝕜[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
  linear_combination h

lemma wronL_rootMultiplicity {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {c t : 𝕜} (ht : t ∈ ptsL F m c) :
    (wronL F m).rootMultiplicity t + 1 = (levL F m c).rootMultiplicity t := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 ht
  have hPne : levL F m c ≠ 0 := levL_ne_zero hm hF c
  have hroot : (levL F m c).IsRoot t := (mem_ptsL hm hF).1 ht
  have he1 : 1 ≤ (levL F m c).rootMultiplicity t := (rootMultiplicity_pos hPne).mpr hroot
  have hder : (derivative (levL F m c)).rootMultiplicity t =
      (levL F m c).rootMultiplicity t - 1 := derivative_rootMultiplicity_of_root hroot
  have hdne : derivative (levL F m c) ≠ 0 := by
    intro h
    have h0 := natDegree_eq_zero_of_derivative_eq_zero h
    rw [levL_natDegree hm hF] at h0
    omega
  have hWne : wronL F m ≠ 0 := wronL_ne_zero hm hF
  have hid : (X : 𝕜[X]) * derivative (levL F m c) = wronL F m + C (m : 𝕜) * levL F m c :=
    wronL_identity F hm c
  have hW : wronL F m = X * derivative (levL F m c) - C (m : 𝕜) * levL F m c := by
    rw [hid]; ring

  have hlow : (levL F m c).rootMultiplicity t - 1 ≤ (wronL F m).rootMultiplicity t := by
    rw [le_rootMultiplicity_iff hWne, hW]
    refine dvd_sub ?_ ?_
    · refine dvd_mul_of_dvd_right ?_ _
      rw [← hder]
      exact pow_rootMultiplicity_dvd _ _
    · refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) (pow_rootMultiplicity_dvd _ _)

  have hhigh : ¬ (levL F m c).rootMultiplicity t ≤ (wronL F m).rootMultiplicity t := by
    rw [le_rootMultiplicity_iff hWne]
    intro hdvd
    have h1 : (X - C t) ^ (levL F m c).rootMultiplicity t ∣
        (X : 𝕜[X]) * derivative (levL F m c) := by
      rw [hid]
      exact dvd_add hdvd (dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd _ _) _)
    have h2 : (X - C t) ^ (levL F m c).rootMultiplicity t ∣ derivative (levL F m c) :=
      ((isCoprime_X_sub_C_X ht0).pow_left).dvd_of_dvd_mul_left h1
    rw [← le_rootMultiplicity_iff hdne, hder] at h2
    omega
  omega

lemma level_countL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (c : 𝕜) :
    2 * m = (ptsL F m c).card + ∑ t ∈ ptsL F m c, (wronL F m).rootMultiplicity t := by
  have hPne : levL F m c ≠ 0 := levL_ne_zero hm hF c
  have hcard : Multiset.card (levL F m c).roots = 2 * m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, levL_natDegree hm hF]
  rw [← hcard, ptsL, ← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t htm => ?_
  have ht : t ∈ ptsL F m c := by simpa [ptsL] using htm
  rw [count_roots, add_comm 1 _, wronL_rootMultiplicity hm hF hF0 ht]

lemma ptsL_disjoint (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (S : Finset 𝕜) :
    (S : Set 𝕜).PairwiseDisjoint (ptsL F m) := by
  intro v _ w _ hvw
  refine Finset.disjoint_left.mpr fun t h1 h2 => hvw ?_
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 h1
  rw [mem_ptsL hm hF] at h1 h2
  have e1 : F.eval t + v * t ^ m = 0 := by simpa [levL] using h1
  have e2 : F.eval t + w * t ^ m = 0 := by simpa [levL] using h2
  have hvw' : v * t ^ m = w * t ^ m := by linear_combination e1 - e2
  exact mul_right_cancel₀ (pow_ne_zero m ht0) hvw'

def levsL (k : ℕ) : Finset 𝕜 := (Icc 1 k).image fun i : ℕ => (i : 𝕜)

lemma levsL_card (k : ℕ) : (levsL (𝕜 := 𝕜) k).card = k := by
  rw [levsL, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega

def marksL (F : 𝕜[X]) (m k : ℕ) : Finset 𝕜 := (levsL k).biUnion (ptsL F m)

lemma mem_marksL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∃ i ∈ Icc 1 k, F.eval t + (i : 𝕜) * t ^ m = 0 := by
  simp only [marksL, mem_biUnion, levsL, mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩
    rw [mem_ptsL hm hF] at ht
    exact ⟨i, hi, by simpa [levL] using ht⟩
  · rintro ⟨i, hi, ht⟩
    refine ⟨(i : 𝕜), ⟨i, hi, rfl⟩, (mem_ptsL hm hF).2 ?_⟩
    simpa [levL] using ht

lemma mem_marksL_prod {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∏ i ∈ Icc 1 k, (F.eval t + (i : 𝕜) * t ^ m) = 0 := by
  rw [mem_marksL hm hF, prod_eq_zero_iff]

lemma ne_zero_of_mem_marksL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {k : ℕ} {t : 𝕜} (ht : t ∈ marksL F m k) : t ≠ 0 := by
  obtain ⟨_, _, ht'⟩ := mem_biUnion.1 ht
  exact ne_zero_of_mem_ptsL hm hF hF0 ht'

theorem marksL_count {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (k : ℕ) :
    k * (2 * m) =
      (marksL F m k).card + ∑ t ∈ marksL F m k, (wronL F m).rootMultiplicity t := by
  have hd := ptsL_disjoint F hm hF hF0 (levsL k)
  rw [marksL, card_biUnion hd, sum_biUnion hd, ← sum_add_distrib]
  calc k * (2 * m) = (levsL (𝕜 := 𝕜) k).card * (2 * m) := by rw [levsL_card]
    _ = ∑ _v ∈ levsL (𝕜 := 𝕜) k, 2 * m := by rw [card_eq_sum_ones, sum_mul, one_mul]
    _ = _ := sum_congr rfl fun v _ => level_countL hm hF hF0 v

lemma sum_ord_leL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (T : Finset 𝕜) :
    ∑ t ∈ T, (wronL F m).rootMultiplicity t ≤ 2 * m := by
  calc _ = ∑ t ∈ T, (wronL F m).roots.count t :=
        sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card (wronL F m).roots := sum_count_le _ _
    _ ≤ (wronL F m).natDegree := card_roots' _
    _ = 2 * m := wronL_natDegree hm hF

theorem lower_boundL {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hsym : ((marksL F m k \ marksL G n ℓ) ∪ (marksL G n ℓ \ marksL F m k)).card ≤ 1) :
    (k - 1) * m ≤ ℓ * n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSf := sum_ord_leL hm hF (marksL F m k)

  have hAB : (marksL F m k \ marksL G n ℓ).card + (marksL F m k ∩ marksL G n ℓ).card =
      (marksL F m k).card := card_sdiff_add_card_inter _ _
  have hd1 : (marksL F m k \ marksL G n ℓ).card ≤ 1 := by
    refine le_trans (card_le_card ?_) hsym
    exact subset_union_left
  have hle : (marksL F m k ∩ marksL G n ℓ).card ≤ (marksL G n ℓ).card :=
    card_le_card inter_subset_right

  have hmul : (k - 1) * (2 * m) + 2 * m = k * (2 * m) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Nat.succ_mul]
  have hhalf : 2 * ((k - 1) * m) ≤ 2 * (ℓ * n) + 1 := by
    have e1 : (k - 1) * (2 * m) = 2 * ((k - 1) * m) := by ring
    have e2 : ℓ * (2 * n) = 2 * (ℓ * n) := by ring
    rw [e1] at hmul
    rw [e2] at hg1
    omega
  omega

theorem lower_boundL' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Ag : ℕ} (hAg : Ag + 1 = k)
    (hsym : ((marksL F m k \ marksL G n ℓ) ∪ (marksL G n ℓ \ marksL F m k)).card ≤ 1) :
    Ag * m ≤ ℓ * n := by
  have := lower_boundL hm hn hF hG hF0 hG0 hsym
  rwa [show k - 1 = Ag by omega] at this

theorem marksL_eq_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    marksL F m k = marksL G n ℓ := by
  ext t
  constructor
  · intro ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_marksL hm hF hF0 ht
    exact (mem_marksL_prod hn hG).2
      ((hmatch t ht0).1 ((mem_marksL_prod hm hF).1 ht))
  · intro ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_marksL hn hG hG0 ht
    exact (mem_marksL_prod hm hF).2
      ((hmatch t ht0).2 ((mem_marksL_prod hn hG).1 ht))

theorem lower_bound_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (k - 1) * m ≤ ℓ * n := by
  refine lower_boundL hm hn hF hG hF0 hG0 ?_
  rw [marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch]
  simp

theorem lower_bound_of_matching' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Ag : ℕ} (hAg : Ag + 1 = k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    Ag * m ≤ ℓ * n := by
  have := lower_bound_of_matching hm hn hF hG hF0 hG0 hmatch
  rwa [show k - 1 = Ag by omega] at this

theorem upper_boundL {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (heq : marksL F m k = marksL G n ℓ) :
    (ℓ - 1) * n ≤ k * m := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hl
  · simp
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSg := sum_ord_leL hn hG (marksL G n ℓ)
  rw [heq] at hf1
  have hmul : (ℓ - 1) * (2 * n) + 2 * n = ℓ * (2 * n) := by
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    simp [Nat.succ_mul]
  have e1 : (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
  have e2 : k * (2 * m) = 2 * (k * m) := by ring
  rw [e1] at hmul
  rw [e2] at hf1
  omega

theorem upper_bound_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (ℓ - 1) * n ≤ k * m :=
  upper_boundL hm hn hF hG hF0 hG0 (marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch)

theorem upper_bound_of_matching' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Bg : ℕ} (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    Bg * n ≤ k * m := by
  have := upper_bound_of_matching hm hn hF hG hF0 hG0 hmatch
  rwa [show ℓ - 1 = Bg by omega] at this

theorem extremalL_of_eq {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ} (hl : 1 ≤ ℓ)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) :
    (∀ t ∈ marksL F m k, (wronL F m).rootMultiplicity t = 0) ∧
      (∑ t ∈ marksL F m k, (wronL G n).rootMultiplicity t) = 2 * n ∧
      (marksL F m k).card = k * (2 * m) := by
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSg := sum_ord_leL hn hG (marksL G n ℓ)
  rw [← heq] at hg1 hSg
  have hmul : (ℓ - 1) * (2 * n) + 2 * n = ℓ * (2 * n) := by
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    simp [Nat.succ_mul]
  have hdeg' : (ℓ - 1) * (2 * n) = k * (2 * m) := by
    have h2 : 2 * ((ℓ - 1) * n) = 2 * (k * m) := by rw [hdeg]
    calc (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
      _ = 2 * (k * m) := h2
      _ = k * (2 * m) := by ring
  have hzero : (∑ t ∈ marksL F m k, (wronL F m).rootMultiplicity t) = 0 := by omega
  exact ⟨fun t ht => (sum_eq_zero_iff.mp hzero) t ht, by omega, by omega⟩

end JSP773.LCount
end
end

/- DLApply -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

lemma hA_of_count {m n : ℕ} (hn : 1 ≤ n) {k ℓ Ag pn qn : ℕ} (hAg : Ag + 1 = k)
    (hpn : 1 ≤ pn) (hrho : (m : ℤ) * pn = (n : ℤ) * qn) (hcount : Ag * m ≤ ℓ * n) :
    ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ := by
  have hcountZ : (Ag : ℤ) * (m : ℤ) ≤ (ℓ : ℤ) * (n : ℤ) := by exact_mod_cast hcount
  have hpnZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hpn
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hk : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [hk]
  have e : (n : ℤ) * ((Ag : ℤ) * qn) = (Ag : ℤ) * (m : ℤ) * pn := by
    rw [show (Ag : ℤ) * (m : ℤ) * pn = (Ag : ℤ) * ((m : ℤ) * pn) from by ring, hrho]
    ring
  have key : (n : ℤ) * ((Ag : ℤ) * qn) ≤ (n : ℤ) * ((pn : ℤ) * ℓ) := by
    rw [e]
    calc (Ag : ℤ) * (m : ℤ) * pn ≤ (ℓ : ℤ) * (n : ℤ) * pn :=
          mul_le_mul_of_nonneg_right hcountZ hpnZ.le
      _ = (n : ℤ) * ((pn : ℤ) * ℓ) := by ring
  exact le_of_mul_le_mul_left key hnZ

theorem excluded_of_cond1_all_two_count {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hBg hprod hq1 hqp hcop
    hl108 hlk hrho
    (hA_of_count hn hAg (by omega) hrho
      (JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod))
    hB

lemma hB_of_count {m n : ℕ} (hm : 1 ≤ m) {k ℓ Bg pn qn : ℕ} (hBg : Bg + 1 = ℓ)
    (hq1 : 1 ≤ qn) (hrho : (m : ℤ) * pn = (n : ℤ) * qn) (hcount : Bg * n < k * m) :
    (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn := by
  have hcountZ : (Bg : ℤ) * (n : ℤ) < (k : ℤ) * (m : ℤ) := by exact_mod_cast hcount
  have hqnZ : (0 : ℤ) < (qn : ℤ) := by exact_mod_cast hq1
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hl : ((ℓ : ℤ) - 1) = (Bg : ℤ) := by
    have : (Bg : ℤ) + 1 = (ℓ : ℤ) := by exact_mod_cast hBg
    omega
  rw [hl]
  have e : (m : ℤ) * ((pn : ℤ) * Bg) = (Bg : ℤ) * (n : ℤ) * qn := by
    rw [show (m : ℤ) * ((pn : ℤ) * Bg) = (Bg : ℤ) * ((m : ℤ) * pn) from by ring, hrho]
    ring
  have key : (m : ℤ) * ((pn : ℤ) * Bg) < (m : ℤ) * ((k : ℤ) * qn) := by
    rw [e]
    calc (Bg : ℤ) * (n : ℤ) * qn < (k : ℤ) * (m : ℤ) * qn :=
          mul_lt_mul_of_pos_right hcountZ hqnZ
      _ = (m : ℤ) * ((k : ℤ) * qn) := by ring
  exact lt_of_mul_lt_mul_left key hmZ.le

theorem excluded_of_cond1_all_two_pole {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hstrict : Bg * n < k * m) :
    False :=
  excluded_of_cond1_all_two_count hm hn hF hG hF0 hG0 hcA hcB hAg hBg hprod hq1 hqp hcop
    hl108 hlk hrho (hB_of_count hm hBg hq1 hrho hstrict)

theorem excluded_32_four_two_count {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 4, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρH : 3 * (n : ℤ) < k * m) :
    False := by
  refine excluded_32_four_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hk hprod ?_ hρH
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hZ : (Ag : ℤ) * (m : ℤ) ≤ 4 * (n : ℤ) := by exact_mod_cast h
  have : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [this]; exact hZ

theorem excluded_32_three_two_count {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρH : 2 * (n : ℤ) < k * m) :
    False := by
  refine excluded_32_three_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hk hprod ?_ hρH
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hZ : (Ag : ℤ) * (m : ℤ) ≤ 3 * (n : ℤ) := by exact_mod_cast h
  have : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [this]; exact hZ

lemma k_eq_succ_of_eq_orders {k ℓ m n : ℕ} (hm : 1 ≤ m) (hlk : ℓ < k)
    (hcount : (k - 1) * m ≤ ℓ * n) (he : m = n) : k = ℓ + 1 := by
  subst he
  have h1 : (k - 1) * m ≤ ℓ * m := by simpa using hcount
  have : k - 1 ≤ ℓ := Nat.le_of_mul_le_mul_right h1 hm
  omega

theorem k_eq_succ_of_eq_orders_of_matching {F G : 𝕜[X]} {k ℓ m n Ag : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) (hAg : Ag + 1 = k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hlk : ℓ < k) (he : m = n) : k = ℓ + 1 := by
  refine k_eq_succ_of_eq_orders hm hlk ?_ he
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hk : k - 1 = Ag := by omega
  rw [hk]; exact h

end JSP773.DSec1
end
end

/- DUnAssembly -/
section
namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

open scoped Classical

theorem OnePoleData.degF_lt_degG {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ) :
    D.F.natDegree < D.G.natDegree := by
  rcases lt_or_eq_of_le D.deg_le with h | h
  · exact h
  · exact (D.not_equal_degree hℓ hk h).elim

theorem isEmpty_onePoleData_of_108 {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k) :
    IsEmpty (OnePoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hl3 : 3 ≤ ℓ := by omega
  have hlk' : ℓ ≤ k := le_of_lt hlk
  have hone : (1 : K) ≠ 0 := by simp

  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree := D.degF_lt_degG hl3 hlk'
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hm
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by
    rw [natDegree_neg_add_one]; exact le_trans hm (le_of_lt hmn)

  obtain ⟨tstar, hlone⟩ := DUn.exists_tstar_marks D.symm_card

  obtain ⟨pn, qn, hcop, hq1, hqp, hp2, hrho, hA, hB⟩ :=
    DUn.cond1_pq hm hmn (by omega) (by omega)
      D.lower_degree_bound (D.strict_degree_bound hl3 hlk)
  refine DPar.excluded_of_cond1_all hf hg hone hone (Ag := k - 1) (Bg := ℓ - 1)
    (by omega) (by omega) hlone hp2 hq1 hqp hcop hl108 hlk' ?_ hA hB
  rw [natDegree_neg_add_one, natDegree_neg_add_one]
  exact hrho

theorem isEmpty_twoPoleData_of_108_of {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k)
    (hne : ∀ D : TwoPoleData k ℓ, D.m ≠ D.n)
    (hstrict : ∀ D : TwoPoleData k ℓ, (ℓ - 1) * D.n < k * D.m) :
    IsEmpty (TwoPoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hmn : D.m < D.n := lt_of_le_of_ne D.m_le (hne D)
  obtain ⟨pn, qn, hcop, hq1, hqp, _hp2, hpq, _, _⟩ := DUn.exists_pq hm hmn
  exact DSec1.excluded_of_cond1_all_two_pole hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (Bg := ℓ - 1) (by omega) (by omega) D.matching hq1 hqp hcop hl108
    (le_of_lt hlk) (by exact_mod_cast hpq) (hstrict D)

theorem halves_of_108_of
    (hne : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n)
    (hstrict : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ,
      (ℓ - 1) * D.n < k * D.m) :
    ∀ k ℓ : ℕ, 108 ≤ ℓ → ℓ < k →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun k ℓ hl hk => ⟨isEmpty_onePoleData_of_108 hl hk,
    isEmpty_twoPoleData_of_108_of hl hk (hne k ℓ hl hk) (hstrict k ℓ hl hk)⟩

end JSP773
end

/- DTraceQ -/
section
noncomputable section

namespace JSP773.TraceQ

open Polynomial Finset

section Newton

variable {𝕜 : Type*} [Field 𝕜]

def psum (s : Multiset 𝕜) (r : ℕ) : 𝕜 := (s.map (· ^ r)).sum

def Qp (s : Multiset 𝕜) : 𝕜[X] := (s.map fun a => X - C a).prod

lemma psum_cons (a : 𝕜) (s : Multiset 𝕜) (r : ℕ) : psum (a ::ₘ s) r = a ^ r + psum s r := by
  simp [psum]

lemma psum_zero (s : Multiset 𝕜) : psum s 0 = Multiset.card s := by
  simp [psum]

lemma Qp_natDegree (s : Multiset 𝕜) : (Qp s).natDegree = Multiset.card s := by
  unfold Qp; exact natDegree_multiset_prod_X_sub_C_eq_card s

lemma Qp_monic (s : Multiset 𝕜) : (Qp s).Monic := by
  unfold Qp; exact monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

lemma geom_X (a : 𝕜) (N : ℕ) :
    (X - C a) * ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) = X ^ (N + 1) - C (a ^ (N + 1)) := by
  have h := geom_sum₂_mul (C a) (X : 𝕜[X]) (N + 1)
  simp only [Nat.add_sub_cancel] at h
  have h2 : ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) =
      ∑ i ∈ range (N + 1), C a ^ i * X ^ (N - i) := by
    refine sum_congr rfl fun r _ => ?_; rw [C_pow]
  rw [h2, map_pow]
  linear_combination -h

lemma newton_rem (N : ℕ) (s : Multiset 𝕜) :
    ∃ R : 𝕜[X], (∀ j, Multiset.card s ≤ j → R.coeff j = 0) ∧
      X ^ (N + 1) * derivative (Qp s) =
        Qp s * ∑ r ∈ range (N + 1), C (psum s r) * X ^ (N - r) + R := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨-∑ r ∈ range (N + 1), C (psum 0 r) * X ^ (N - r), ?_, ?_⟩
    · intro j _; simp [psum]
    · simp [Qp]
  | cons a s ih =>
    obtain ⟨R, hR, hid⟩ := ih
    refine ⟨(X - C a) * R + C (a ^ (N + 1)) * Qp s, ?_, ?_⟩
    · intro j hj
      simp only [Multiset.card_cons] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_add, mul_comm, coeff_mul_X_sub_C, coeff_C_mul,
        hR j' (by omega), hR (j' + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := Qp s) (by rw [Qp_natDegree]; omega)]
      simp
    · have hQ : Qp (a ::ₘ s) = (X - C a) * Qp s := by simp [Qp]
      have hg := geom_X a N
      have hps : ∑ r ∈ range (N + 1), C (psum (a ::ₘ s) r) * X ^ (N - r) =
          ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) +
            ∑ r ∈ range (N + 1), C (psum s r) * X ^ (N - r) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
        rw [psum_cons, C_add]; ring
      rw [hps, hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      linear_combination (X - C a) * hid - Qp s * hg

lemma newton_coeff (s : Multiset 𝕜) {u : ℕ} (hu : u ≤ Multiset.card s) :
    ((Multiset.card s - u : ℕ) : 𝕜) * (Qp s).coeff (Multiset.card s - u) =
      ∑ r ∈ range (u + 1), psum s r * (Qp s).coeff (Multiset.card s - u + r) := by
  obtain ⟨R, hR, hid⟩ := newton_rem u s
  set d := Multiset.card s with hd
  have h := congrArg (fun p => p.coeff d) hid
  simp only [coeff_add, hR d le_rfl, add_zero, mul_sum, finsetSum_coeff] at h
  have hr : ∀ r ∈ range (u + 1), (Qp s * (C (psum s r) * X ^ (u - r))).coeff d =
      psum s r * (Qp s).coeff (d - u + r) := by
    intro r hr; rw [mem_range] at hr
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', if_pos (show u - r ≤ d by omega)]
    congr 2; omega
  rw [sum_congr rfl hr] at h
  rw [← h, coeff_X_pow_mul']
  split_ifs with h1
  · rw [coeff_derivative]
    have : d - (u + 1) + 1 = d - u := by omega
    rw [this, mul_comm]; congr 1
    rw [show d - u = (d - (u + 1)) + 1 by omega]; push_cast; ring
  · rw [show d - u = 0 by omega]; simp

end Newton

section QF

variable {𝕜 : Type*} [Field 𝕜]

def QF (f : 𝕜 → 𝕜) (b γ : 𝕜) : Prop := ∃ a, ∀ c, f c = a + b * c + γ * c ^ 2

variable {f g : 𝕜 → 𝕜} {b γ b' γ' : 𝕜}

lemma QF.congr (hf : QF f b γ) (h : ∀ c, g c = f c) (hb : b = b') (hγ : γ = γ') : QF g b' γ' := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, fun c => by rw [h, ha, hb, hγ]⟩

lemma QF.const (a : 𝕜) : QF (fun _ => a) 0 0 := ⟨a, fun c => by ring⟩

lemma QF.id : QF (fun c : 𝕜 => c) 1 0 := ⟨0, fun c => by ring⟩

lemma QF.add (hf : QF f b γ) (hg : QF g b' γ') : QF (fun c => f c + g c) (b + b') (γ + γ') := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨a', ha'⟩ := hg
  exact ⟨a + a', fun c => by beta_reduce; rw [ha, ha']; ring⟩

lemma QF.sub (hf : QF f b γ) (hg : QF g b' γ') : QF (fun c => f c - g c) (b - b') (γ - γ') := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨a', ha'⟩ := hg
  exact ⟨a - a', fun c => by beta_reduce; rw [ha, ha']; ring⟩

lemma QF.cmul (k : 𝕜) (hf : QF f b γ) : QF (fun c => k * f c) (k * b) (k * γ) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨k * a, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.mulk (k : 𝕜) (hf : QF f b γ) : QF (fun c => f c * k) (b * k) (γ * k) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a * k, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.mul_id (hf : QF f b 0) : ∃ a, QF (fun c => f c * c) a b := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, 0, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.sum {ι : Type*} (s : Finset ι) (F : ι → 𝕜 → 𝕜) (B Γ : ι → 𝕜)
    (h : ∀ i ∈ s, QF (F i) (B i) (Γ i)) :
    QF (fun c => ∑ i ∈ s, F i c) (∑ i ∈ s, B i) (∑ i ∈ s, Γ i) := by
  classical
  choose! A hA using h
  exact ⟨∑ i ∈ s, A i, fun c => by
    beta_reduce; rw [sum_congr rfl fun i hi => hA i hi c, sum_add_distrib, sum_add_distrib, sum_mul, sum_mul]⟩

end QF

section Family

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma newton_P (P : 𝕜[X]) {u : ℕ} (hu : u ≤ P.natDegree) :
    P.leadingCoeff * psum P.roots u =
      ((P.natDegree - u : ℕ) : 𝕜) * P.coeff (P.natDegree - u) -
        ∑ r ∈ range u, psum P.roots r * P.coeff (P.natDegree - u + r) := by
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hP : C P.leadingCoeff * Qp P.roots = P := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hc : ∀ j, P.coeff j = P.leadingCoeff * (Qp P.roots).coeff j := fun j => by
    conv_lhs => rw [← hP]
    rw [coeff_C_mul]
  have hN := newton_coeff P.roots (u := u) (by rw [hcard]; exact hu)
  rw [hcard, sum_range_succ, show P.natDegree - u + u = P.natDegree by omega] at hN
  have h1 : (Qp P.roots).coeff P.natDegree = 1 := by
    have := (Qp_monic P.roots).coeff_natDegree; rwa [Qp_natDegree, hcard] at this
  rw [h1, mul_one] at hN
  have hs : ∑ r ∈ range u, psum P.roots r * P.coeff (P.natDegree - u + r) =
      P.leadingCoeff * ∑ r ∈ range u, psum P.roots r * (Qp P.roots).coeff (P.natDegree - u + r) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [hc]; ring
  rw [hs, hc]
  linear_combination -P.leadingCoeff * hN

lemma levL_coeff (D : 𝕜[X]) (m : ℕ) (c : 𝕜) (j : ℕ) :
    (levL D m c).coeff j = D.coeff j + if j = m then c else 0 := by
  simp [levL, coeff_C_mul_X_pow]

lemma levL_leadingCoeff {D : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (c : 𝕜) :
    (levL D m c).leadingCoeff = D.leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, levL_natDegree hm hD, levL_coeff, hD, if_neg (by omega), add_zero]

theorem family (D : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (u : ℕ)
    (hu : u ≤ 2 * m) :
    ∃ b, QF (fun c => psum (levL D m c).roots u) b
        (if u = 2 * m then (m : 𝕜) / D.leadingCoeff ^ 2 else 0) ∧
      (u < m → b = 0) ∧ (u = m → b = -(m : 𝕜) / D.leadingCoeff) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  have hlc : D.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by rintro rfl; rw [natDegree_zero] at hD; omega)
  set lc := D.leadingCoeff with hlcdef
  set p : ℕ → 𝕜 → 𝕜 := fun r c => psum (levL D m c).roots r with hp
  have hrec : ∀ c, p u c = lc⁻¹ * (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u) +
      ((2 * m - u : ℕ) : 𝕜) * (if u = m then c else 0)
        - ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r)
        - if m ≤ u then p (u - m) c * c else 0) := by
    intro c
    have h := newton_P (levL D m c) (u := u) (by rw [levL_natDegree hm hD]; exact hu)
    rw [levL_natDegree hm hD, levL_leadingCoeff hm hD] at h
    simp only [levL_coeff] at h
    have e1 : (2 * m - u = m) = (u = m) := propext (by omega)
    simp only [e1] at h
    have hT : ∑ r ∈ range u, psum (levL D m c).roots r *
        (D.coeff (2 * m - u + r) + if 2 * m - u + r = m then c else 0) =
        ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r) +
          (if m ≤ u then p (u - m) c * c else 0) := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      split_ifs with hmu
      · rw [sum_eq_single (u - m)]
        · rw [if_pos (by omega)]
        · intro r _ hr; rw [if_neg (by omega), mul_zero]
        · intro h'; exact absurd (mem_range.mpr (by omega)) h'
      · exact sum_eq_zero fun r _ => by rw [if_neg (by omega), mul_zero]
    rw [hT] at h
    rw [eq_inv_mul_iff_mul_eq₀ hlc]
    linear_combination h
  have hIH : ∀ r < u, ∃ b, QF (p r) b (if r = 2 * m then (m : 𝕜) / lc ^ 2 else 0) ∧
      (r < m → b = 0) ∧ (r = m → b = -(m : 𝕜) / lc) := fun r hr => ih r hr (by omega)
  choose! B hB using hIH
  have hS : QF (fun c => ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r))
      (∑ r ∈ range u, B r * D.coeff (2 * m - u + r)) 0 := by
    refine (QF.sum (range u) (fun r c => p r c * D.coeff (2 * m - u + r))
      (fun r => B r * D.coeff (2 * m - u + r))
      (fun r => (if r = 2 * m then (m : 𝕜) / lc ^ 2 else 0) * D.coeff (2 * m - u + r))
      fun r hr => (hB r (mem_range.mp hr)).1.mulk _).congr (fun c => rfl) rfl ?_
    exact sum_eq_zero fun r hr => by
      rw [if_neg (by have := mem_range.mp hr; omega), zero_mul]
  have hSle : u ≤ m → ∑ r ∈ range u, B r * D.coeff (2 * m - u + r) = 0 := fun hum =>
    sum_eq_zero fun r hr => by
      rw [(hB r (mem_range.mp hr)).2.1 (by have := mem_range.mp hr; omega), zero_mul]
  have hp0 : ∀ c, p 0 c = ((2 * m : ℕ) : 𝕜) := fun c => by
    simp only [hp, psum_zero, IsAlgClosed.card_roots_eq_natDegree, levL_natDegree hm hD]
  rcases lt_trichotomy u m with hum | rfl | hum
  ·
    refine ⟨0, ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
    rw [if_neg (by omega)]
    refine (((QF.const (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u))).sub hS).cmul lc⁻¹).congr
      (fun c => ?_) ?_ (by ring)
    · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_neg (by omega)]; ring
    · rw [hSle hum.le]; ring
  ·
    refine ⟨-(u : 𝕜) / lc, ?_, fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    rw [if_neg (by omega)]
    have hc0 : QF (fun c => p 0 c * c) ((2 * u : ℕ) : 𝕜) 0 :=
      (QF.id.cmul ((2 * u : ℕ) : 𝕜)).congr (fun c => by rw [hp0]) (by ring) (mul_zero _)
    refine (((((QF.const (((2 * u - u : ℕ) : 𝕜) * D.coeff (2 * u - u))).add
      (QF.id.cmul ((2 * u - u : ℕ) : 𝕜))).sub hS).sub hc0).cmul lc⁻¹).congr
      (fun c => ?_) ?_ (by ring)
    · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_pos rfl, if_pos le_rfl, Nat.sub_self]
    · rw [hSle le_rfl, show 2 * u - u = u by omega]; push_cast; field_simp <;> ring
  ·
    have hpm := hB (u - m) (by omega)
    rcases eq_or_lt_of_le hu with hu2 | hu2
    ·
      subst hu2
      rw [show 2 * m - m = m by omega] at hpm
      have hpm' := hpm.1; rw [if_neg (by omega), hpm.2.2 (by omega)] at hpm'
      obtain ⟨a, ha⟩ := hpm'.mul_id
      refine ⟨lc⁻¹ * (0 - ∑ r ∈ range (2 * m), B r * D.coeff (2 * m - 2 * m + r) - a),
        ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      rw [if_pos rfl]
      refine (((QF.const (((2 * m - 2 * m : ℕ) : 𝕜) * D.coeff (2 * m - 2 * m))).sub hS).sub
        ha |>.cmul lc⁻¹).congr (fun c => ?_) (by ring) ?_
      · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_pos (by omega), show 2 * m - m = m by omega]; ring
      · field_simp; ring
    · rw [if_neg (by omega)] at hpm ⊢
      have hpm' := hpm.1; rw [hpm.2.1 (by omega)] at hpm'
      obtain ⟨a, ha⟩ := hpm'.mul_id
      refine ⟨lc⁻¹ * (0 - ∑ r ∈ range u, B r * D.coeff (2 * m - u + r) - a),
        ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine (((QF.const (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u))).sub hS).sub
        ha |>.cmul lc⁻¹).congr (fun c => ?_) (by ring) (by ring)
      rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_pos (by omega)]; ring

end Family

section Reverse

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma reverse_X_sub_C' {a : 𝕜} (ha : a ≠ 0) : reverse (X - C a) = C (-a) * (X - C a⁻¹) := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · simp [ha]
  · simp
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_C]

lemma reverse_Qp (s : Multiset 𝕜) (hs : ∀ a ∈ s, a ≠ 0) :
    reverse (Qp s) = C ((s.map fun a => -a).prod) * Qp (s.map Inv.inv) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Qp, Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, reverse_C, ← C_mul, mul_one]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    simp only [Qp, Multiset.map_cons, Multiset.prod_cons] at ih' ⊢
    rw [reverse_mul_of_domain, reverse_X_sub_C' ha, ih', C_mul]; ring

lemma roots_reverse (P : 𝕜[X]) (hP0 : P.eval 0 ≠ 0) : (reverse P).roots = P.roots.map Inv.inv := by
  have hP : P ≠ 0 := by rintro rfl; simp at hP0
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hPe : C P.leadingCoeff * Qp P.roots = P := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hs : ∀ a ∈ P.roots, a ≠ 0 := fun a ha h0 => by
    subst h0; exact hP0 ((mem_roots hP).1 ha)
  have hne : P.leadingCoeff * (P.roots.map fun a => -a).prod ≠ 0 := by
    refine mul_ne_zero (leadingCoeff_ne_zero.2 hP) (Multiset.prod_ne_zero ?_)
    simp only [Multiset.mem_map, not_exists, not_and]
    intro a ha h; exact hs a ha (neg_eq_zero.mp h)
  conv_lhs => rw [← hPe]
  rw [reverse_mul_of_domain, reverse_C, reverse_Qp _ hs, ← mul_assoc, ← C_mul,
    roots_C_mul _ hne, Qp, roots_multiset_prod_X_sub_C]

lemma reverse_levL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    reverse (levL F m c) = levL (reverse F) m c := by
  ext n
  rw [coeff_reverse, levL_natDegree hm hF, levL_coeff, levL_coeff, coeff_reverse, hF]
  congr 1
  by_cases hn : n ≤ 2 * m
  · rw [revAt_le hn]
    have : (2 * m - n = m) = (n = m) := propext (by omega)
    simp only [this]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma reverse_natDegree' {F : 𝕜[X]} {m : ℕ} (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0) :
    (reverse F).natDegree = 2 * m := by
  rw [reverse_natDegree, hF, natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
    Nat.sub_zero]

lemma reverse_leadingCoeff' {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    (reverse F).leadingCoeff = F.eval 0 := by
  rw [reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
    coeff_zero_eq_eval_zero]

end Reverse

section Square

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma wronL_coeff (F : 𝕜[X]) (m a : ℕ) :
    (wronL F m).coeff a = ((a : 𝕜) - m) * F.coeff a := by
  unfold wronL
  rw [coeff_sub, coeff_C_mul]
  rcases a with _ | a
  · rw [coeff_X_mul_zero]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma dsum_single {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) (f : ℕ → ℕ → 𝕜) (v : 𝕜) :
    ∑ a ∈ s, ∑ b ∈ s, f a b * (if a = p then if b = p then v else 0 else 0) = f p p * v := by
  rw [sum_eq_single p (fun a _ ha => sum_eq_zero fun b _ => by rw [if_neg ha, mul_zero])
    (fun h => absurd hp h)]
  rw [sum_eq_single p (fun b _ hb => by rw [if_pos rfl, if_neg hb, mul_zero])
    (fun h => absurd hp h)]
  rw [if_pos rfl, if_pos rfl]

def Sq (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : 𝕜 :=
  ((levL F m c).roots.map fun t => ((wronL F m).eval t) ^ 2 / t ^ (2 * m)).sum

theorem Sq_quad {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) : ∃ b, QF (Sq F m) b (2 * (m : 𝕜) ^ 3) := by
  set W := wronL F m with hWdef
  set N := 2 * m + 1 with hN
  have hWdeg : W.natDegree < N := by rw [hWdef, wronL_natDegree hm hF]; omega
  set G : ℕ → ℕ → 𝕜 → 𝕜 := fun a b c =>
    if 2 * m ≤ a + b then psum (levL F m c).roots (a + b - 2 * m)
    else psum (levL (reverse F) m c).roots (2 * m - (a + b)) with hG
  have hterm : ∀ t : 𝕜, t ≠ 0 → (W.eval t) ^ 2 / t ^ (2 * m) =
      ∑ a ∈ range N, ∑ b ∈ range N, W.coeff a * W.coeff b *
        (if 2 * m ≤ a + b then t ^ (a + b - 2 * m) else t⁻¹ ^ (2 * m - (a + b))) := by
    intro t ht
    rw [eval_eq_sum_range' hWdeg, sq, sum_mul_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have : t ^ (a + b) = t ^ (2 * m) * t ^ (a + b - 2 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [div_eq_iff (pow_ne_zero _ ht)]
      calc _ = W.coeff a * W.coeff b * t ^ (a + b) := by ring
        _ = _ := by rw [this]; ring
    · have : t ^ (2 * m) = t ^ (a + b) * t ^ (2 * m - (a + b)) := by
        rw [← pow_add]; congr 1; omega
      rw [this, inv_pow]
      field_simp
      ring
  have hexp : ∀ c, Sq F m c =
      ∑ a ∈ range N, ∑ b ∈ range N, W.coeff a * W.coeff b * G a b c := by
    intro c
    have hne : ∀ t ∈ (levL F m c).roots, t ≠ 0 := fun t ht h0 => by
      subst h0
      have := (mem_roots (levL_ne_zero hm hF c)).1 ht
      rw [IsRoot, levL_eval_zero hm] at this; exact hF0 this
    have hrev : (levL (reverse F) m c).roots = (levL F m c).roots.map Inv.inv := by
      rw [← reverse_levL hm hF c]; exact roots_reverse _ (by rw [levL_eval_zero hm]; exact hF0)
    unfold Sq
    rw [Multiset.map_congr rfl fun t ht => hterm t (hne t ht), Multiset.sum_map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Multiset.sum_map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Multiset.sum_map_mul_left]
    congr 1
    simp only [hG]
    split_ifs
    · rfl
    · rw [hrev, psum, Multiset.map_map]; rfl
  set lc := F.leadingCoeff
  set f0 := F.eval 0
  have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; rw [natDegree_zero] at hF; omega)
  set Γ : ℕ → ℕ → 𝕜 := fun a b =>
    (if a = 2 * m then if b = 2 * m then (m : 𝕜) / lc ^ 2 else 0 else 0) +
      (if a = 0 then if b = 0 then (m : 𝕜) / f0 ^ 2 else 0 else 0) with hΓ
  have hQ : ∀ a ∈ range N, ∀ b ∈ range N, ∃ B, QF (G a b) B (Γ a b) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    by_cases hab : 2 * m ≤ a + b
    · obtain ⟨B, hB, -, -⟩ := family F hm hF (a + b - 2 * m) (by omega)
      refine ⟨B, hB.congr (fun c => by simp only [hG, if_pos hab]) rfl ?_⟩
      simp only [hΓ]
      by_cases h2 : a = 2 * m ∧ b = 2 * m
      · rw [if_pos (by omega), if_pos h2.1, if_pos h2.2, if_neg (by omega)]; ring
      · rw [if_neg (by omega)]
        split_ifs <;> first | rfl | omega | ring
    · obtain ⟨B, hB, -, -⟩ := family (reverse F) hm (reverse_natDegree' hF hF0) (2 * m - (a + b))
        (by omega)
      refine ⟨B, hB.congr (fun c => by simp only [hG, if_neg hab]) rfl ?_⟩
      rw [reverse_leadingCoeff' hF0]
      simp only [hΓ]
      by_cases h0 : a = 0 ∧ b = 0
      · rw [if_pos (by omega), if_pos h0.1, if_pos h0.2, if_neg (by omega)]; ring
      · rw [if_neg (by omega)]
        split_ifs <;> first | rfl | omega | ring
  choose! Bq hBq using hQ
  have hall := QF.sum (range N) (fun a c => ∑ b ∈ range N, W.coeff a * W.coeff b * G a b c)
    (fun a => ∑ b ∈ range N, W.coeff a * W.coeff b * Bq a b)
    (fun a => ∑ b ∈ range N, W.coeff a * W.coeff b * Γ a b)
    fun a ha => QF.sum (range N) (fun b c => W.coeff a * W.coeff b * G a b c) _ _
      fun b hb => (hBq a ha b hb).cmul _
  refine ⟨_, hall.congr hexp rfl ?_⟩
  have hW2 : W.coeff (2 * m) = (m : 𝕜) * lc := by
    have : lc = F.coeff (2 * m) := by rw [← hF]; rfl
    rw [hWdef, wronL_coeff, this]; push_cast; ring
  have hW0 : W.coeff 0 = -(m : 𝕜) * f0 := by
    rw [hWdef, wronL_coeff, coeff_zero_eq_eval_zero]; push_cast; ring
  have hf0 : f0 ≠ 0 := hF0
  have h2m : 2 * m ∈ range N := mem_range.mpr (by omega)
  have h0 : 0 ∈ range N := mem_range.mpr (by omega)
  simp only [hΓ, mul_add, sum_add_distrib]
  rw [dsum_single h2m, dsum_single h0, hW2, hW0]
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp
  ring

end Square

end JSP773.TraceQ
end
end

/- DStrictTwo -/
section
noncomputable section

namespace JSP773.StrictTwo

open Polynomial Finset

def fct (N j : ℕ) : ℚ := (((j - 1).factorial * (N - j).factorial : ℕ) : ℚ)

lemma fct_pos (N j : ℕ) : 0 < fct N j := by
  unfold fct; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

lemma fct_le {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : fct N j ≤ ((N - 1).factorial : ℚ) := by
  unfold fct
  have h := Nat.factorial_mul_factorial_dvd_factorial_add (j - 1) (N - j)
  rw [show j - 1 + (N - j) = N - 1 by omega] at h
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) h

lemma fct_one (N : ℕ) : fct N 1 = ((N - 1).factorial : ℚ) := by simp [fct]

lemma fct_self (N : ℕ) : fct N N = ((N - 1).factorial : ℚ) := by simp [fct, mul_comm]

lemma sum_binom (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Icc 1 N, ((N - 1).factorial : ℚ) / fct N j = 2 ^ (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h : ∀ j ∈ Icc 1 (M + 1), ((M + 1 - 1).factorial : ℚ) / fct (M + 1) j =
      (M.choose (j - 1) : ℚ) := by
    intro j hj; rw [mem_Icc] at hj
    have := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ M by omega)
    rw [show M - (j - 1) = M + 1 - j by omega] at this
    rw [div_eq_iff (fct_pos _ _).ne', fct, Nat.add_sub_cancel]
    rw [← this]; push_cast; ring
  rw [sum_congr rfl h, Nat.add_sub_cancel]
  have h2 : ∑ j ∈ Icc 1 (M + 1), (M.choose (j - 1) : ℚ) = ∑ i ∈ range (M + 1), (M.choose i : ℚ) := by
    refine sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hj ⊢; omega
    · intro i hi; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hi ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hj ⊢; omega
    · intro i _; simp
    · intro j _; rfl
  rw [h2]; exact_mod_cast Nat.sum_range_choose M

lemma pointwise {W a : ℚ} (hW : 0 ≤ W) (ha : 0 < a) : W * (3 - a ^ 2) ≤ 2 * W / a := by
  rw [le_div_iff₀ ha]
  nlinarith [mul_nonneg hW (mul_nonneg (sq_nonneg (a - 1)) (by linarith : (0 : ℚ) ≤ a + 2))]

section Pure

variable {ι : Type*} (T : Finset ι) (iF jG eG : ι → ℕ) (k ℓ : ℕ)

def rr (t : ι) : ℚ := fct ℓ (jG t) / ((eG t : ℚ) * fct k (iF t))

def UU (i : ℕ) : ℚ := ∑ t ∈ T with iF t = i, rr iF jG eG k ℓ t ^ 2

def RR : ℚ := ((ℓ - 1).factorial : ℚ) / ((k - 1).factorial : ℚ)

variable {T iF jG eG k ℓ}

lemma RR_pos : 0 < RR k ℓ := by
  unfold RR; exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

lemma rr_pos {t : ι} (he : 1 ≤ eG t) : 0 < rr iF jG eG k ℓ t := by
  unfold rr
  exact div_pos (fct_pos _ _) (mul_pos (by exact_mod_cast he) (fct_pos _ _))

lemma UU_le {m : ℕ} (hk : 2 ≤ k)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (β : ℚ) (hβ : 0 ≤ β)
    (hchord : ∀ i ∈ Icc 1 k, ((k : ℚ) - 1) * UU T iF jG eG k ℓ i =
      ((k : ℚ) - i) * UU T iF jG eG k ℓ 1 + ((i : ℚ) - 1) * UU T iF jG eG k ℓ k -
        2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i)) :
    ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2 := by
  have hend : ∀ i₀, (i₀ = 1 ∨ i₀ = k) → UU T iF jG eG k ℓ i₀ ≤ 2 * m * RR k ℓ ^ 2 := by
    intro i₀ hi₀
    have hmem : i₀ ∈ Icc 1 k := by rw [mem_Icc]; omega
    have hfk : fct k i₀ = ((k - 1).factorial : ℚ) := by
      rcases hi₀ with h | h <;> rw [h]
      · exact fct_one k
      · exact fct_self k
    calc UU T iF jG eG k ℓ i₀ ≤ ∑ t ∈ T with iF t = i₀, RR k ℓ ^ 2 := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_filter] at ht
          have h1 := rr_pos (iF := iF) (jG := jG) (k := k) (ℓ := ℓ) (he t ht.1)
          refine pow_le_pow_left₀ h1.le ?_ 2
          unfold rr RR
          rw [ht.2, hfk]
          have hjt := hj t ht.1; rw [mem_Icc] at hjt
          have hfl := fct_le hjt.1 hjt.2
          have he1 : (1 : ℚ) ≤ eG t := by exact_mod_cast he t ht.1
          have hkf : (0 : ℚ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
          have he0 : (0 : ℚ) < eG t := by linarith
          rw [div_le_div_iff₀ (mul_pos he0 hkf) hkf]
          have h3 := mul_le_mul_of_nonneg_right hfl hkf.le
          have h4 : ((ℓ - 1).factorial : ℚ) * (k - 1).factorial ≤
              ((ℓ - 1).factorial : ℚ) * ((eG t : ℚ) * (k - 1).factorial) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          linarith
      _ = 2 * m * RR k ℓ ^ 2 := by rw [sum_const, hcard i₀ hmem, nsmul_eq_mul]; push_cast; ring
  intro i hi
  have h1 := hend 1 (Or.inl rfl)
  have hk' := hend k (Or.inr rfl)
  have hc := hchord i hi
  rw [mem_Icc] at hi
  have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast hi.1
  have hik : (i : ℚ) ≤ k := by exact_mod_cast hi.2
  have hk1 : (1 : ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  have hprod : 0 ≤ 2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i) := by
    have : (0 : ℚ) ≤ (m : ℚ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this hβ) (by linarith : (0:ℚ) ≤ k - 1))
      (by linarith : (0:ℚ) ≤ i - 1)) (by linarith : (0:ℚ) ≤ k - i)
    nlinarith
  have hle : ((k : ℚ) - 1) * UU T iF jG eG k ℓ i ≤ ((k : ℚ) - 1) * (2 * m * RR k ℓ ^ 2) := by
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℚ) ≤ k - i),
      mul_le_mul_of_nonneg_left hk' (by linarith : (0:ℚ) ≤ i - 1)]
  exact le_of_mul_le_mul_left hle (by linarith)

theorem pure_bound {m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n)
    (hU : ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2) :
    (m : ℚ) * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1) := by
  set R := RR k ℓ
  have hR : 0 < R := RR_pos
  set Wv : ℕ → ℚ := fun i => ((k - 1).factorial : ℚ) / fct k i
  set Z : ℕ → ℚ := fun j => ((ℓ - 1).factorial : ℚ) / fct ℓ j
  have hWv : ∀ i, 0 ≤ Wv i := fun i =>
    div_nonneg (by exact_mod_cast (Nat.factorial_pos _).le) (fct_pos _ _).le
  have hkf : (0 : ℚ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlf : (0 : ℚ) < (ℓ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have key : ∀ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) ≤ 2 * (eG t : ℚ) * Z (jG t) := by
    intro t ht
    have hpos := rr_pos (iF := iF) (jG := jG) (k := k) (ℓ := ℓ) (he t ht)
    have h := pointwise (hWv (iF t)) (div_pos hpos hR)
    refine h.trans (le_of_eq ?_)
    have he0 : (0 : ℚ) < eG t := by exact_mod_cast he t ht
    have h1 := fct_pos k (iF t); have h2 := fct_pos ℓ (jG t)
    simp only [Wv, Z, R, RR, rr]
    field_simp
  have hL : ∑ t ∈ T, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * 2 ^ (ℓ - 1) := by
    rw [← sum_fiberwise_of_maps_to hj]
    have : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * Z j := by
      intro j hjm
      rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← sum_mul, ← mul_sum, hesum j hjm]
      ring
    rw [sum_congr rfl this, ← mul_sum, sum_binom ℓ hl]
  have hRs : ∑ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) =
      ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    rw [← sum_fiberwise_of_maps_to hi]
    refine sum_congr rfl fun i hi' => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← mul_sum, sum_sub_distrib,
      sum_const, hcard i hi', UU, sum_div]
    simp only [div_pow, nsmul_eq_mul]; push_cast; ring
  have hge : ∑ i ∈ Icc 1 k, Wv i * (4 * m) ≤ ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (hWv i)
    have h2 : UU T iF jG eG k ℓ i / R ^ 2 ≤ 2 * m :=
      (div_le_iff₀ (by positivity)).2 (hU i hi')
    linarith
  have hW2 : ∑ i ∈ Icc 1 k, Wv i * (4 * m) = 4 * m * 2 ^ (k - 1) := by
    rw [← sum_mul, sum_binom k hk]; ring
  have := sum_le_sum key
  linarith

end Pure

def dQ (N j : ℕ) : ℚ := ∏ x ∈ (Icc 1 N).erase j, ((x : ℚ) - j)

lemma dQ_ne_zero (N j : ℕ) : dQ N j ≠ 0 :=
  prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (by exact_mod_cast (mem_erase.1 hx).1)

lemma absprod_base (j : ℕ) (hj : 1 ≤ j) :
    ∏ x ∈ Ico 1 j, |(x : ℚ) - j| = ((j - 1).factorial : ℚ) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← prod_Ico_id_eq_factorial, Nat.cast_prod]
  refine prod_nbij' (fun x => j' + 1 - x) (fun y => j' + 1 - y) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx
    simp only [mem_Ico] at hx
    have h1 : (x : ℚ) < ((j' + 1 : ℕ) : ℚ) := by exact_mod_cast hx.2
    rw [abs_of_neg (by linarith)]
    push_cast [Nat.cast_sub hx.2.le]; ring

lemma absprod (j : ℕ) (hj : 1 ≤ j) (d : ℕ) :
    ∏ x ∈ (Icc 1 (j + d)).erase j, |(x : ℚ) - j| = ((j - 1).factorial * d.factorial : ℕ) := by
  induction d with
  | zero => rw [Nat.add_zero, Icc_erase_right, absprod_base j hj]; simp
  | succ d ih =>
    have hins : Icc 1 (j + (d + 1)) = insert (j + d + 1) (Icc 1 (j + d)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, erase_insert_of_ne (by omega), prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    rw [abs_of_pos (by linarith)]; ring

lemma dQ_sq {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : dQ N j ^ 2 = fct N j ^ 2 := by
  have h := absprod j hj (N - j)
  rw [show j + (N - j) = N by omega, ← abs_prod] at h
  rw [← sq_abs, dQ, h, fct]

section Alg

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount JSP773.TraceQ

lemma rootMult_prod (s : Finset ℕ) (f : ℕ → 𝕜[X]) (hf : ∀ i ∈ s, f i ≠ 0) (t : 𝕜) :
    (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, rootMultiplicity_mul, ih fun i hi => hf i (mem_insert_of_mem hi)]
    exact mul_ne_zero (hf a (mem_insert_self _ _))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi))

lemma levL_eval (F : 𝕜[X]) (m : ℕ) (c t : 𝕜) : (levL F m c).eval t = F.eval t + c * t ^ m := by
  simp [levL]

lemma lev_unique {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0)
    {a b t : 𝕜} (ha : t ∈ ptsL F m a) (hb : t ∈ ptsL F m b) : a = b := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 ha
  rw [mem_ptsL hm hF, levL_eval] at ha hb
  exact mul_right_cancel₀ (pow_ne_zero m ht0) (by linear_combination ha - hb)

lemma mem_marksL_iff {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∃ i ∈ Icc 1 k, t ∈ ptsL F m (i : 𝕜) := by
  rw [mem_marksL hm hF]
  simp only [mem_ptsL hm hF, levL_eval]

lemma rootMult_levels {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {k : ℕ} {t : 𝕜} {i₀ : ℕ} (hi₀ : i₀ ∈ Icc 1 k)
    (ht : t ∈ ptsL F m (i₀ : 𝕜)) :
    ∑ i ∈ Icc 1 k, (levL F m (i : 𝕜)).rootMultiplicity t =
      (levL F m (i₀ : 𝕜)).rootMultiplicity t := by
  refine sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd hi₀ h)
  refine rootMultiplicity_eq_zero fun hr => hi ?_
  have hr' : t ∈ ptsL F m (i : 𝕜) := (mem_ptsL hm hF).2 hr
  exact_mod_cast lev_unique hm hF hF0 hr' ht

lemma rootMult_levels_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    {k : ℕ} {t : 𝕜} (ht : t ∉ marksL F m k) :
    ∑ i ∈ Icc 1 k, (levL F m (i : 𝕜)).rootMultiplicity t = 0 := by
  refine sum_eq_zero fun i hi => rootMultiplicity_eq_zero fun hr => ht ?_
  exact (mem_marksL_iff hm hF).2 ⟨i, hi, (mem_ptsL hm hF).2 hr⟩

theorem rigid {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) (hl : 1 ≤ ℓ)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) :
    ∃ c : 𝕜, (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) =
      C c * ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n) ∧
      c = (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)).leadingCoeff /
        ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n).leadingCoeff := by
  obtain ⟨hW0, hVsum, -⟩ := extremalL_of_eq hm hn hF hG hF0 hG0 hl heq hdeg
  set PG := ∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)
  set PF := ∏ i ∈ Icc 1 k, levL F m (i : 𝕜)
  set V := wronL G n
  have hPG : PG ≠ 0 := prod_ne_zero_iff.2 fun j _ => levL_ne_zero hn hG _
  have hPF : PF ≠ 0 := prod_ne_zero_iff.2 fun i _ => levL_ne_zero hm hF _
  have hV : V ≠ 0 := wronL_ne_zero hn hG
  have hPFV : PF * V ≠ 0 := mul_ne_zero hPF hV
  have hmult : ∀ t, PG.rootMultiplicity t = (PF * V).rootMultiplicity t := by
    intro t
    rw [rootMultiplicity_mul hPFV, rootMult_prod _ _ (fun j _ => levL_ne_zero hn hG _),
      rootMult_prod _ _ (fun i _ => levL_ne_zero hm hF _)]
    by_cases ht : t ∈ marksL F m k
    · obtain ⟨i₀, hi₀, hti⟩ := (mem_marksL_iff hm hF).1 ht
      obtain ⟨j₀, hj₀, htj⟩ := (mem_marksL_iff hn hG).1 (heq ▸ ht)
      rw [rootMult_levels hm hF hF0 hi₀ hti, rootMult_levels hn hG hG0 hj₀ htj,
        ← wronL_rootMultiplicity hm hF hF0 hti, ← wronL_rootMultiplicity hn hG hG0 htj, hW0 t ht]
      ring
    · have htG : t ∉ marksL G n ℓ := heq ▸ ht
      rw [rootMult_levels_zero hm hF ht, rootMult_levels_zero hn hG htG]
      have h := sum_ord_leL hn hG (insert t (marksL F m k))
      rw [sum_insert ht, hVsum] at h
      have : (wronL G n).rootMultiplicity t = 0 := by omega
      rw [show V = wronL G n from rfl, this]
  have hroots : PG.roots = (PF * V).roots := by
    ext t; rw [count_roots, count_roots, hmult]
  have e1 : C PG.leadingCoeff * Qp PG.roots = PG :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have e2 : C (PF * V).leadingCoeff * Qp (PF * V).roots = PF * V :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : (PF * V).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hPFV
  refine ⟨PG.leadingCoeff / (PF * V).leadingCoeff, ?_, rfl⟩
  rw [hroots] at e1
  calc PG = C PG.leadingCoeff * Qp (PF * V).roots := e1.symm
    _ = C (PG.leadingCoeff / (PF * V).leadingCoeff) *
        (C (PF * V).leadingCoeff * Qp (PF * V).roots) := by
      rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hlc]
    _ = _ := by rw [e2]

lemma eval_erase_prod {G : 𝕜[X]} {n ℓ j : ℕ} {t : 𝕜} (hj : j ∈ Icc 1 ℓ)
    (hGt : G.eval t + (j : 𝕜) * t ^ n = 0) :
    (∏ x ∈ (Icc 1 ℓ).erase j, levL G n (x : 𝕜)).eval t = ((dQ ℓ j : ℚ) : 𝕜) * (t ^ n) ^ (ℓ - 1) := by
  rw [eval_prod, dQ, Rat.cast_prod, ← show ((Icc 1 ℓ).erase j).card = ℓ - 1 by
    rw [card_erase_of_mem hj, Nat.card_Icc]; omega, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [levL_eval]; push_cast; linear_combination hGt

theorem local_value {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hk : 1 ≤ k) (hdeg : (ℓ - 1) * n = k * m) {c : 𝕜}
    (hrig : (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) =
      C c * ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n))
    {t : 𝕜} {i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 ℓ)
    (hti : t ∈ ptsL F m (i : 𝕜)) (htj : t ∈ ptsL G n (j : 𝕜)) :
    ((dQ ℓ j : ℚ) : 𝕜) * t ^ m =
      c * (wronL F m).eval t * ((levL G n (j : 𝕜)).rootMultiplicity t : 𝕜) * ((dQ k i : ℚ) : 𝕜) := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 hti
  have hMt := (mem_ptsL hn hG).1 htj
  have hLt := (mem_ptsL hm hF).1 hti
  have hGt : G.eval t + (j : 𝕜) * t ^ n = 0 := by rw [← levL_eval]; exact hMt
  have hFt : F.eval t + (i : 𝕜) * t ^ m = 0 := by rw [← levL_eval]; exact hLt
  have hA := eval_erase_prod hj hGt
  have hB := eval_erase_prod hi hFt
  rw [← mul_prod_erase (Icc 1 ℓ) (fun x => levL G n (x : 𝕜)) hj,
    ← mul_prod_erase (Icc 1 k) (fun x => levL F m (x : 𝕜)) hi] at hrig
  have hWid := wronL_identity F hm (i : 𝕜)
  have hVid := wronL_identity G hn (j : 𝕜)
  generalize ∏ x ∈ (Icc 1 ℓ).erase j, levL G n (x : 𝕜) = A at hA hrig
  generalize ∏ x ∈ (Icc 1 k).erase i, levL F m (x : 𝕜) = B at hB hrig
  have hM0 : levL G n (j : 𝕜) ≠ 0 := levL_ne_zero hn hG _
  have he : 1 ≤ (levL G n (j : 𝕜)).rootMultiplicity t := (rootMultiplicity_pos hM0).2 hMt
  obtain ⟨U, hMU, hUdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hM0 t
  have hUt : U.eval t ≠ 0 := fun h => hUdvd (dvd_iff_isRoot.2 h)
  have hLV : (X - C t) * (levL F m (i : 𝕜) /ₘ (X - C t)) = levL F m (i : 𝕜) :=
    mul_divByMonic_eq_iff_isRoot.2 hLt
  generalize levL F m (i : 𝕜) /ₘ (X - C t) = Vv at hLV
  generalize (levL G n (j : 𝕜)).rootMultiplicity t = e at he hMU ⊢
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  generalize levL G n (j : 𝕜) = M at hMU hVid hrig hMt
  generalize levL F m (i : 𝕜) = L at hLV hWid hrig hLt
  subst hMU hLV

  have hWt : (wronL F m).eval t = t * Vv.eval t := by
    have h := congrArg (eval t) hWid
    simp [derivative_mul] at h
    linear_combination -h

  set Y := C ((e' + 1 : ℕ) : 𝕜) * X * U + (X - C t) * (X * derivative U - C (n : 𝕜) * U) with hY
  have hV : wronL G n = (X - C t) ^ e' * Y := by
    have h2 : wronL G n = X * derivative ((X - C t) ^ (e' + 1) * U) -
        C (n : 𝕜) * ((X - C t) ^ (e' + 1) * U) := by linear_combination -hVid
    rw [h2, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, hY]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring
  rw [hV] at hrig
  have hcancel : U * A = C c * Vv * B * Y := by
    apply mul_left_cancel₀ (pow_ne_zero (e' + 1) (X_sub_C_ne_zero t))
    linear_combination hrig
  have hev := congrArg (eval t) hcancel
  simp only [eval_mul, eval_C, hA, hB, hY, eval_add, eval_X, eval_sub, sub_self, zero_mul, add_zero] at hev
  have hpow : (t ^ n) ^ (ℓ - 1) = (t ^ m) ^ (k - 1) * t ^ m := by
    have h1 : m * (k - 1) + m = m * k := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [← pow_mul, ← pow_mul, ← pow_add, h1, mul_comm n, hdeg, mul_comm]
  rw [hpow] at hev
  rw [hWt]
  apply mul_left_cancel₀ (mul_ne_zero hUt (pow_ne_zero (k - 1) (pow_ne_zero m ht0)))
  linear_combination hev

lemma sq_rat_nonneg (φ : 𝕜 →+* ℂ) {c : 𝕜} (hc : (φ c).im = 0) {β : ℚ}
    (hβ : (β : 𝕜) = c ^ 2) : 0 ≤ β := by
  set z := φ c with hzdef
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hc])
  have h1 : ((β : ℝ) : ℂ) = ((z.re ^ 2 : ℝ) : ℂ) := by
    calc ((β : ℝ) : ℂ) = φ (β : 𝕜) := by rw [map_ratCast, Complex.ofReal_ratCast]
      _ = z ^ 2 := by rw [hβ, map_pow]
      _ = (z.re : ℂ) ^ 2 := by rw [← hz]
      _ = ((z.re ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (β : ℝ) = z.re ^ 2 := Complex.ofReal_injective h1
  have : (0 : ℝ) ≤ β := by rw [h2]; positivity
  exact_mod_cast this

lemma final_arith {m n k ℓ : ℕ} (hm : 1 ≤ m) (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (hdeg : (ℓ - 1) * n = k * m) (h : (m : ℚ) * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1)) : False := by
  have h' : m * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1) := by exact_mod_cast h
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = L + 2 + d := ⟨k - L - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hdeg h'
  rw [show L + 2 + d - 1 = L + (d + 1) by omega, pow_add] at h'
  have hpos : 0 < 2 ^ L := by positivity
  have h2 : m * 2 ^ (d + 1) ≤ n := by
    have : 2 ^ L * (m * 2 ^ (d + 1)) ≤ 2 ^ L * n := by
      calc 2 ^ L * (m * 2 ^ (d + 1)) = m * (2 ^ L * 2 ^ (d + 1)) := by ring
        _ ≤ n * 2 ^ L := h'
        _ = 2 ^ L * n := by ring
    exact Nat.le_of_mul_le_mul_left this hpos
  have hd : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self
  have h3 : L * (m * 2 ^ (d + 1)) ≤ (L + 2 + d) * m := by
    rw [← hdeg]; exact Nat.mul_le_mul_left L h2
  have h4 : L * m * (d + 2) ≤ L * (m * 2 ^ (d + 1)) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have h5 : 3 * m * d ≤ L * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right m (by omega))
  nlinarith

theorem no_equality (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) : False := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hW0, -, -⟩ := extremalL_of_eq hm hn hF hG hF0 hG0 (by omega) heq hdeg
  obtain ⟨c, hrig, hcdef⟩ := rigid hm hn hF hG hF0 hG0 (by omega) heq hdeg

  have hcR : (φ c).im = 0 := by
    have hVlc : (wronL G n).leadingCoeff = (n : 𝕜) * G.leadingCoeff := by
      rw [leadingCoeff, wronL_natDegree hn hG, wronL_coeff, leadingCoeff, hG]; push_cast; ring
    have ha : φ G.leadingCoeff = ((φ G.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hGr])
    have hb : φ F.leadingCoeff = ((φ F.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hFr])
    have key : φ c = (((φ G.leadingCoeff).re ^ ℓ /
        ((φ F.leadingCoeff).re ^ k * ((n : ℝ) * (φ G.leadingCoeff).re)) : ℝ) : ℂ) := by
      rw [hcdef, leadingCoeff_mul, leadingCoeff_prod, leadingCoeff_prod, hVlc]
      simp only [levL_leadingCoeff hn hG, levL_leadingCoeff hm hF, prod_const, Nat.card_Icc,
        Nat.add_sub_cancel]
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_natCast]
      push_cast
      rw [← ha, ← hb]
    rw [key, Complex.ofReal_im]
  have hex : ∀ t ∈ marksL F m k, ∃ i ∈ Icc 1 k, t ∈ ptsL F m (i : 𝕜) :=
    fun t ht => (mem_marksL_iff hm hF).1 ht
  have hexG : ∀ t ∈ marksL F m k, ∃ j ∈ Icc 1 ℓ, t ∈ ptsL G n (j : 𝕜) :=
    fun t ht => (mem_marksL_iff hn hG).1 (heq ▸ ht)
  choose! iF hiF hiF' using hex
  choose! jG hjG hjG' using hexG
  set T := marksL F m k with hT
  set eG : 𝕜 → ℕ := fun t => (levL G n (jG t : 𝕜)).rootMultiplicity t with heG
  have he : ∀ t ∈ T, 1 ≤ eG t := fun t ht =>
    (rootMultiplicity_pos (levL_ne_zero hn hG _)).2 ((mem_ptsL hn hG).1 (hjG' t ht))
  have hfilF : ∀ i ∈ Icc 1 k, T.filter (fun t => iF t = i) = ptsL F m (i : 𝕜) := by
    intro i hi; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hiF' t ht
    · intro ht
      have htT : t ∈ T := (mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hm hF hF0 (hiF' t htT) ht⟩
  have hfilG : ∀ j ∈ Icc 1 ℓ, T.filter (fun t => jG t = j) = ptsL G n (j : 𝕜) := by
    intro j hj; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hjG' t ht
    · intro ht
      have htT : t ∈ T := by
        rw [heq]; exact (mem_marksL_iff hn hG).2 ⟨j, hj, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hn hG hG0 (hjG' t htT) ht⟩
  have hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m := by
    intro i hi
    rw [hfilF i hi]
    have h := level_countL hm hF hF0 (i : 𝕜)
    rw [sum_eq_zero (fun t ht => hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)), add_zero] at h
    exact h.symm
  have hcnt : ∀ j : ℕ, ∑ t ∈ ptsL G n (j : 𝕜), (levL G n (j : 𝕜)).rootMultiplicity t = 2 * n := by
    intro j
    have hc := IsAlgClosed.card_roots_eq_natDegree (p := levL G n (j : 𝕜))
    rw [levL_natDegree hn hG] at hc
    rw [← hc, ptsL, ← Multiset.toFinset_sum_count_eq]
    exact sum_congr rfl fun t _ => (count_roots _).symm
  have hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n := by
    intro j hj
    rw [sum_congr (hfilG j hj) (g := fun t => (((levL G n (j : 𝕜)).rootMultiplicity t : ℕ) : ℚ))
      (fun t ht => by
        have h := (mem_filter.1 ((hfilG j hj).symm ▸ ht)).2
        simp only [heG, h])]
    rw [← Nat.cast_sum, hcnt j]; push_cast; ring

  have hrr : ∀ t ∈ T, ((rr iF jG eG k ℓ t ^ 2 : ℚ) : 𝕜) =
      c ^ 2 * ((wronL F m).eval t ^ 2 / t ^ (2 * m)) := by
    intro t ht
    have hi := hiF t ht
    have hj := hjG t ht
    have hti := hiF' t ht
    have htj := hjG' t ht
    have hloc : ((dQ ℓ (jG t) : ℚ) : 𝕜) * t ^ m =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) :=
      local_value hm hn hF hG hF0 hk1 hdeg hrig hi hj hti htj
    have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 hti
    have he0 : ((eG t : ℕ) : 𝕜) ≠ 0 := by
      have := he t ht
      exact_mod_cast (show eG t ≠ 0 by omega)
    have hdk : ((dQ k (iF t) : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast dQ_ne_zero _ _
    rw [mem_Icc] at hi hj
    have hq : rr iF jG eG k ℓ t ^ 2 = (dQ ℓ (jG t) / ((eG t : ℚ) * dQ k (iF t))) ^ 2 := by
      rw [rr, div_pow, div_pow, mul_pow, mul_pow, dQ_sq hi.1 hi.2, dQ_sq hj.1 hj.2]
    rw [hq]; push_cast
    have hd : ((dQ ℓ (jG t) : ℚ) : 𝕜) =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) / t ^ m := by
      rw [eq_div_iff (pow_ne_zero m ht0)]; exact hloc
    rw [hd]
    field_simp
    ring
  have hUi : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) = c ^ 2 * Sq F m (i : 𝕜) := by
    intro i hi
    have hnd : (levL F m (i : 𝕜)).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro t
      rw [count_roots]
      by_cases ht : t ∈ ptsL F m (i : 𝕜)
      · have h := wronL_rootMultiplicity hm hF hF0 ht
        rw [hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)] at h; omega
      · rw [rootMultiplicity_eq_zero (fun h => ht ((mem_ptsL hm hF).2 h))]; omega
    have hSq : Sq F m (i : 𝕜) =
        ∑ t ∈ ptsL F m (i : 𝕜), (wronL F m).eval t ^ 2 / t ^ (2 * m) := by
      rw [Sq, Finset.sum_eq_multiset_sum, ptsL, Multiset.toFinset_val,
        Multiset.dedup_eq_self.2 hnd]
    rw [UU, Rat.cast_sum, hSq, mul_sum, ← hfilF i hi]
    exact sum_congr rfl fun t ht => hrr t (mem_filter.1 ht).1
  obtain ⟨b, a, hQ⟩ := Sq_quad hm hF hF0
  have hUq : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) =
      c ^ 2 * (a + b * (i : 𝕜) + 2 * (m : 𝕜) ^ 3 * (i : 𝕜) ^ 2) := by
    intro i hi; rw [hUi i hi, hQ]
  have h1 : (1 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨le_rfl, hk1⟩
  have h2 : (2 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨by norm_num, by omega⟩
  have hkk : k ∈ Icc 1 k := mem_Icc.2 ⟨hk1, le_rfl⟩
  have hU1 := hUq 1 h1
  have hU2 := hUq 2 h2
  have hUk := hUq k hkk
  push_cast at hU1 hU2
  obtain ⟨β, hβdef⟩ : ∃ β : ℚ, β = (((k : ℚ) - 2) * UU T iF jG eG k ℓ 1 + UU T iF jG eG k ℓ k -
      ((k : ℚ) - 1) * UU T iF jG eG k ℓ 2) /
      (2 * (m : ℚ) ^ 3 * ((k : ℚ) - 1) * ((k : ℚ) - 2)) := ⟨_, rfl⟩
  have hk2 : ((k : 𝕜) - 2) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 2 by omega)
  have hk1' : ((k : 𝕜) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 1 by omega)
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hβ : (β : 𝕜) = c ^ 2 := by
    rw [hβdef]; push_cast
    rw [hU1, hU2, hUk]
    field_simp
    ring
  have hβnn : 0 ≤ β := sq_rat_nonneg φ hcR hβ
  have hchord : ∀ i ∈ Icc 1 k, ((k : ℚ) - 1) * UU T iF jG eG k ℓ i =
      ((k : ℚ) - i) * UU T iF jG eG k ℓ 1 + ((i : ℚ) - 1) * UU T iF jG eG k ℓ k -
        2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i) := by
    intro i hi
    apply Rat.cast_injective (α := 𝕜)
    push_cast
    rw [hUq i hi, hU1, hUk, hβ]
    ring
  have hU := UU_le (by omega) hiF hjG he hcard β hβnn hchord
  exact final_arith hm hl hlk hdeg (pure_bound hk1 (by omega) hiF hjG he hcard hesum hU)

theorem strict_bound (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (ℓ - 1) * n < k * m := by
  refine lt_of_le_of_ne (upper_bound_of_matching hm hn hF hG hF0 hG0 hmatch) fun hdeg => ?_
  exact no_equality φ hm hn hF hG hF0 hG0 hFr hGr hl hlk
    (marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch) hdeg

end Alg

end JSP773.StrictTwo
end
end

/- DStrictAssembly -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial Finset

lemma cx_eq_cxHom (z : K) : cx z = cxHom z := rfl

lemma im_leadingCoeff_eq_zero {p : K[X]} (hp : IsRealPoly p) :
    (cxHom p.leadingCoeff).im = 0 := by
  rw [← cx_eq_cxHom]; exact hp _

theorem TwoPoleData.strict_bound {k ℓ : ℕ} (hl : 4 ≤ ℓ) (hlk : ℓ < k) (D : TwoPoleData k ℓ) :
    (ℓ - 1) * D.n < k * D.m := by
  classical
  exact StrictTwo.strict_bound cxHom D.m_pos (le_trans D.m_pos D.m_le) D.degF D.degG D.F0 D.G0
    (im_leadingCoeff_eq_zero D.realF) (im_leadingCoeff_eq_zero D.realG) hl hlk D.matching

theorem isEmpty_twoPoleData_of_108 {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k)
    (hne : ∀ D : TwoPoleData k ℓ, D.m ≠ D.n) :
    IsEmpty (TwoPoleData k ℓ) :=
  isEmpty_twoPoleData_of_108_of hl108 hlk hne
    (fun D => D.strict_bound (by omega) hlk)

theorem halves_of_108 (hne : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n) :
    ∀ k ℓ : ℕ, 108 ≤ ℓ → ℓ < k →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun k ℓ hl hk => ⟨isEmpty_onePoleData_of_108 hl hk, isEmpty_twoPoleData_of_108 hl hk (hne k ℓ hl hk)⟩

end JSP773

end
end
