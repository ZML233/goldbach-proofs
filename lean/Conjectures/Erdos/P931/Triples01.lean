import Conjectures.Erdos.P931.Equal05
import Conjectures.Erdos.P931.LocalHigh02
import Conjectures.Erdos.P931.LocalLow09
import Conjectures.Erdos.P931.LocalMiddle04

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

/- TripleRanges -/
section
noncomputable section
open JSP773.TriCert

namespace JSP773.TriC6

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem Jval_ne_zero_high {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : 4 * (m : ℤ) < 3 * (n : ℤ)) (hhi : 2 * (n : ℤ) < 3 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certHigh f g ≠ 0 :=
  Jval_ne_zero_of_cert certHigh testShapeHigh certDescOK_high testSlopeHigh testLeadingHigh
    hm hn hlo hhi hfinf hginf

theorem Jval_ne_zero_low {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (m : ℤ) < (n : ℤ)) (hhi : 4 * (n : ℤ) < 5 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certLow f g ≠ 0 :=
  Jval_ne_zero_of_cert certLow testShapeLow certDescOK_low testSlopeLow testLeadingLow
    hm hn (by linarith) hhi hfinf hginf

end JSP773.TriC6

end

noncomputable section
open JSP773.TriCert

namespace JSP773.TriC8

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem Jval_ne_zero_middle_lo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hend : 4 * (n : ℤ) = 5 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certMiddle f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hlo : 5 * (m : ℤ) ≤ 4 * (n : ℤ) := by omega
  have hhi : 3 * (n : ℤ) ≤ 4 * (m : ℤ) := by omega
  exact JSP773.TriC9.Jval_ne_zero_atPoint certMiddle (-1) 1 5 4 _ testShapeMiddle
    certDescOK_middle (by norm_num) endsOK_middle_lo
    (classPoly_ne_zero_of_norootOK testLeadingMiddle (by norm_num) (by norm_num) (by norm_num)) hm hn (by linarith)
    (JSP773.TriC9.slackOKG_of_slackOK testShapeMiddle testSlopeMiddle hm hlo hhi) hfinf hginf

theorem Jval_ne_zero_middle_hi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hend : 3 * (n : ℤ) = 4 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certMiddle f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hlo : 5 * (m : ℤ) ≤ 4 * (n : ℤ) := by omega
  have hhi : 3 * (n : ℤ) ≤ 4 * (m : ℤ) := by omega
  exact JSP773.TriC9.Jval_ne_zero_atPoint certMiddle (-1) 1 4 3 _ testShapeMiddle
    certDescOK_middle (by norm_num) endsOK_middle_hi
    (classPoly_ne_zero_of_norootOK testLeadingMiddle (by norm_num) (by norm_num) (by norm_num)) hm hn (by linarith)
    (JSP773.TriC9.slackOKG_of_slackOK testShapeMiddle testSlopeMiddle hm hlo hhi) hfinf hginf

theorem middle_ends_Jne : ∀ (f g : RatFunc 𝕜) (m n : ℕ), 1 ≤ m → 1 ≤ n →
    (4 * (n : ℤ) = 5 * (m : ℤ) ∨ 3 * (n : ℤ) = 4 * (m : ℤ)) →
    RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval certMiddle f g ≠ 0 := by
  intro f g m n hm hn hend hfinf hginf
  rcases hend with hend | hend
  · exact Jval_ne_zero_middle_lo hm hn hend hfinf hginf
  · exact Jval_ne_zero_middle_hi hm hn hend hfinf hginf

end JSP773.TriC8

end
end

/- Triples -/
section
noncomputable section
open JSP773.TriCert

namespace JSP773.TriC7

open Polynomial JSP773.TriC0 JSP773.TriC2

def MarksC (c : Cert) : Prop :=
  ∀ (centF centG : Bool) (X Y p q : ℕ) (D₁ D₂ : List ℕ),
    1 ≤ X → 1 ≤ Y → 1 ≤ p → 1 ≤ q → p * X + q * Y + D₁.sum + D₂.sum < c.w →
    specCoef c centF centG X Y p q D₁ D₂ = 0

def MiddleEndsJne (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : Prop :=
  ∀ (f g : RatFunc 𝕜) (m n : ℕ), 1 ≤ m → 1 ≤ n →
    (4 * (n : ℤ) = 5 * (m : ℤ) ∨ 3 * (n : ℤ) = 4 * (m : ℤ)) →
    RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval certMiddle f g ≠ 0

section generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

theorem onePole_of_cert (c : Cert) (hcOK : certOK c = true) (hmarks : MarksC c)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkC f τ ↔ IsMarkC g τ))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hfne, hf1, hf2, -⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, -⟩ := coord_ne (by omega : 1 ≤ n) hginf
  exact exclusion_onePole c hcOK hm hmn hfreg hgreg hfinf hginf hslack hmatch
    (fun τ hmf hmg => ordGE_Jval_common_mark c hcOK (hfreg τ) hfne hf1 hf2
      (hgreg τ) hgne hg1 hg2 hmarks hmf hmg) hJne

theorem twoPole_of_cert (c : Cert) (hcOK : certOK c = true) (hmarks : MarksC c)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackOK c m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkC f τ ↔ IsMarkC g τ))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hfne, hf1, hf2, -⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, -⟩ := coord_ne (by omega : 1 ≤ n) hginf
  exact exclusion_twoPole c hcOK hm hmn hfreg hgreg hfinf hginf hf0 hg0 hslack hmatch
    (fun τ hτ hmf hmg => ordGE_Jval_common_mark c hcOK (hfreg τ hτ) hfne hf1 hf2
      (hgreg τ hτ) hgne hg1 hg2 hmarks hmf hmg) hJne

end generic

section frozen

open OAI.NumberTheory.Vojta.Unbounded.Four

open scoped Classical

lemma isMarkC_triP_numPoly {F : K[X]} (hF : 1 ≤ F.natDegree) (τ : K) :
    IsMarkC (triP F) τ ↔ (numPoly 3 0 0 F).eval τ = 0 := by
  have h : (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : K) * (τ - 0) ^ 0))
      = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : K)) :=
    Finset.prod_congr rfl fun i _ => by rw [pow_zero, mul_one]
  rw [isMarkC_triP hF, eval_numPoly, h]

lemma exists_lone_tri (D : OnePoleData 3 3) :
    ∃ δ : K, ∀ τ : K, τ ≠ δ →
      ((numPoly 3 0 0 D.F).eval τ = 0 ↔ (numPoly 3 0 0 D.G).eval τ = 0) := by
  obtain ⟨hfin, hcard⟩ := D.matching
  have hsub := (Set.ncard_le_one hfin).1 hcard
  have hex : ∃ δ : K, ∀ τ ∈ xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G), τ = δ := by
    rcases Set.eq_empty_or_nonempty (xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G)) with h | h
    · refine ⟨0, fun τ hτ => ?_⟩
      rw [h] at hτ
      simp at hτ
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun τ hτ => hsub τ hτ x hx⟩
  obtain ⟨δ, hδ⟩ := hex
  refine ⟨δ, fun τ hτ => ?_⟩
  have hnot : τ ∉ xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G) := fun h => hτ (hδ τ h)
  rw [xorZeros, Set.mem_setOf_eq] at hnot
  push_neg at hnot
  refine ⟨hnot.1, fun h => ?_⟩
  by_contra hF
  exact hnot.2 hF h

theorem range_data {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hub : 2 * n < 3 * m)
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne 𝕜) :
    ∃ c : Cert, certOK c = true ∧ MarksC c ∧ SlackOK c m n ∧
      ∀ f g : RatFunc 𝕜, RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval c f g ≠ 0 := by
  have hn : 1 ≤ n := by omega
  have hmnZ : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
  have hubZ : 2 * (n : ℤ) < 3 * (m : ℤ) := by exact_mod_cast hub
  obtain ⟨-, -, -, -, -, -, hlenL, -, -⟩ := certOK_spec hLok
  obtain ⟨-, -, -, -, -, -, hlenM, -, -⟩ := certOK_spec hMok
  obtain ⟨-, -, -, -, -, -, hlenH, -, -⟩ := certOK_spec hHok
  rcases lt_trichotomy (4 * n) (5 * m) with h1 | h1 | h1
  ·
    have h1Z : 4 * (n : ℤ) < 5 * (m : ℤ) := by exact_mod_cast h1
    exact ⟨certLow, hLok, hLm,
      slack_of_slackOK certLow hlenL testSlopeLow hm (by omega) (by omega),
      fun f g hf hg => JSP773.TriC6.Jval_ne_zero_low hm hn hmnZ h1Z hf hg⟩
  ·
    have h1Z : 4 * (n : ℤ) = 5 * (m : ℤ) := by exact_mod_cast h1
    exact ⟨certMiddle, hMok, hMm,
      slack_of_slackOK certMiddle hlenM testSlopeMiddle hm (by omega) (by omega),
      fun f g hf hg => hEnds f g m n hm hn (Or.inl h1Z) hf hg⟩
  · have h1Z : 5 * (m : ℤ) < 4 * (n : ℤ) := by exact_mod_cast h1
    rcases lt_trichotomy (3 * n) (4 * m) with h2 | h2 | h2
    ·
      have h2Z : 3 * (n : ℤ) < 4 * (m : ℤ) := by exact_mod_cast h2
      exact ⟨certMiddle, hMok, hMm,
        slack_of_slackOK certMiddle hlenM testSlopeMiddle hm (by omega) (by omega),
        fun f g hf hg => JSP773.TriC6.Jval_ne_zero_of_cert certMiddle
          testShapeMiddle certDescOK_middle
          testSlopeMiddle testLeadingMiddle hm hn h1Z h2Z hf hg⟩
    ·
      have h2Z : 3 * (n : ℤ) = 4 * (m : ℤ) := by exact_mod_cast h2
      exact ⟨certMiddle, hMok, hMm,
        slack_of_slackOK certMiddle hlenM testSlopeMiddle hm (by omega) (by omega),
        fun f g hf hg => hEnds f g m n hm hn (Or.inr h2Z) hf hg⟩
    ·
      have h2Z : 4 * (m : ℤ) < 3 * (n : ℤ) := by exact_mod_cast h2
      exact ⟨certHigh, hHok, hHm,
        slack_of_slackOK certHigh hlenH testSlopeHigh hm (by omega) (by omega),
        fun f g hf hg => JSP773.TriC6.Jval_ne_zero_high hm hn h2Z hubZ hf hg⟩

theorem onePole_empty_of
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne K) :
    IsEmpty (OnePoleData 3 3) := by
  refine ⟨fun D => ?_⟩
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree :=
    lt_of_le_of_ne D.deg_le fun h => D.not_equal_degree (by norm_num) le_rfl h
  have hn : 1 ≤ D.G.natDegree := by omega
  have hub : 2 * D.G.natDegree < 3 * D.F.natDegree := by
    have h := OnePoleData.strict_degree_bound_equal (k := 3) (by norm_num) D
    omega
  obtain ⟨c, hcOK, hmarks, hsl, hJ⟩ :=
    range_data hm hmn hub hLok hLm hMok hMm hHok hHm hEnds
  obtain ⟨δ, hδ⟩ := exists_lone_tri D
  have hfinf : RF.ordInf (triP D.F) = -(D.F.natDegree : ℤ) := ordInf_triP D.F
  have hginf : RF.ordInf (triP D.G) = -(D.G.natDegree : ℤ) := ordInf_triP D.G
  refine onePole_of_cert c hcOK hmarks hm hmn (triP_reg D.F) (triP_reg D.G) hfinf hginf hsl
    (δ := δ) ?_ (hJ _ _ hfinf hginf)
  intro τ hτ
  rw [isMarkC_triP_numPoly hm τ, isMarkC_triP_numPoly hn τ]
  exact hδ τ hτ

theorem twoPole_empty_of
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne K) :
    IsEmpty (TwoPoleData 3 3) := by
  refine ⟨fun D => ?_⟩
  have hm : 1 ≤ D.m := D.m_pos
  have hmn : D.m < D.n :=
    lt_of_le_of_ne D.m_le fun h => D.not_equal_degree (by norm_num) le_rfl h
  have hn : 1 ≤ D.n := by omega
  have hub : 2 * D.n < 3 * D.m := by
    have h := TwoPoleData.strict_degree_bound (k := 3) (ℓ := 3) (by norm_num) le_rfl D
    omega
  obtain ⟨c, hcOK, hmarks, hsl, hJ⟩ :=
    range_data hm hmn hub hLok hLm hMok hMm hHok hHm hEnds
  have hfinf : RF.ordInf (triL D.m D.F) = -(D.m : ℤ) := ordInf_triL hm D.degF
  have hginf : RF.ordInf (triL D.n D.G) = -(D.n : ℤ) := ordInf_triL hn D.degG
  refine twoPole_of_cert c hcOK hmarks hm hmn (fun τ hτ => triL_reg hm D.F0 hτ)
    (fun τ hτ => triL_reg hn D.G0 hτ) hfinf hginf (ordAt_triL_zero hm D.F0)
    (ordAt_triL_zero hn D.G0) hsl ?_ (hJ _ _ hfinf hginf)
  intro τ hτ
  rw [isMarkC_triL hm D.F0 hτ, isMarkC_triL hn D.G0 hτ]
  exact D.matching τ hτ

end frozen

end JSP773.TriC7

end

noncomputable section
open JSP773.TriCert

namespace JSP773.TriC7

open JSP773.TriC0 JSP773.TriC2 OAI.NumberTheory.Vojta.Unbounded.Four

theorem owed_marks (c : Cert) (hc : c = certLow ∨ c = certMiddle ∨ c = certHigh) :
    certOK c = true ∧ MarksC c := by
  rcases hc with rfl | rfl | rfl
  · exact ⟨testCompatLow, marksLow⟩
  · exact ⟨testCompatMiddle, marksMiddle⟩
  · exact ⟨testCompatHigh, marksHigh⟩

theorem owed_middle_ends : MiddleEndsJne K :=
  JSP773.TriC8.middle_ends_Jne

end JSP773.TriC7

end

noncomputable section
open JSP773.TriCert

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four JSP773.TriC0

theorem triples_onePole_isEmpty : IsEmpty (OnePoleData 3 3) :=
  TriC7.onePole_empty_of
    (TriC7.owed_marks certLow (Or.inl rfl)).1
    (TriC7.owed_marks certLow (Or.inl rfl)).2
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).1
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).2
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).1
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).2
    TriC7.owed_middle_ends

theorem triples_twoPole_isEmpty : IsEmpty (TwoPoleData 3 3) :=
  TriC7.twoPole_empty_of
    (TriC7.owed_marks certLow (Or.inl rfl)).1
    (TriC7.owed_marks certLow (Or.inl rfl)).2
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).1
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).2
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).1
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).2
    TriC7.owed_middle_ends

end JSP773

end
end
