import Conjectures.Erdos.P931.Equal05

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

/- EqBThmX -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

private lemma ordAt_one'_EqBThmX (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
  rw [h, RF.ordAt_C τ one_ne_zero]

private lemma ordInf_C'_EqBThmX (c : 𝕜) : RF.ordInf (RatFunc.C c : RatFunc 𝕜) = 0 := by
  have h : (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, RF.ordInf_ofPoly]
  simp

private lemma C_ne_zero'_EqBThmX {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)

private lemma ordAt_prod' {ι : Type*} {τ : 𝕜} {s : Finset ι} {F : ι → RatFunc 𝕜}
    (h : ∀ i ∈ s, F i ≠ 0) : RF.ordAt τ (∏ i ∈ s, F i) = ∑ i ∈ s, RF.ordAt τ (F i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ordAt_one'_EqBThmX τ]
  | cons i s hi ih =>
    have hmem : ∀ j ∈ s, F j ≠ 0 := fun j hj => h j (Finset.mem_cons_of_mem hj)
    rw [Finset.prod_cons, Finset.sum_cons,
      RF.ordAt_mul τ (h i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr hmem), ih hmem]

private lemma sub_C_ne_zero_of_ordInf {k m : ℕ} {f : RatFunc 𝕜} (hm : 1 ≤ m)
    (hf : RF.ordInf f = -(m : ℤ)) : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0 := by
  intro i _ hc
  rw [sub_eq_zero] at hc
  rw [hc, ordInf_C'_EqBThmX] at hf
  omega

private lemma Pat_facts {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0) :
    (¬ IsMark k f τ → RF.ordAt τ (Pat k f) = 0) ∧ (IsMark k f τ → 1 ≤ RF.ordAt τ (Pat k f)) := by
  classical
  have hge : ∀ i ∈ Finset.range k, 0 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := fun i hi =>
    (hf.sub (RF.OrdGE.C τ _)).resolve_left (hne i hi)
  have hsum : RF.ordAt τ (Pat k f)
      = ∑ i ∈ Finset.range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := ordAt_prod' hne
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne0
    exact hm ⟨i, Finset.mem_range.mp hi, by have := hge i hi; omega⟩
  · obtain ⟨i, hi, hposi⟩ := hm
    rw [hsum]
    have h1 : (1 : ℤ) ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by omega
    exact le_trans h1 (Finset.single_le_sum hge (Finset.mem_range.mpr hi))

private lemma ordGE_Jv_matched {k w : ℕ} {ι : Type*} (hk : 2 ≤ k)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0)
    (hgne : ∀ i ∈ Finset.range k, g - RatFunc.C (gv 𝕜 k i) ≠ 0)
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hiff : IsMark k f τ ↔ IsMark k g τ) :
    RF.OrdGE τ 0 (Jv k s tm Cc f g) := by
  classical
  by_cases hmf : IsMark k f τ
  · obtain ⟨i, hi, hposi⟩ := hmf
    obtain ⟨j, hj, hposj⟩ := hiff.mp ⟨i, hi, hposi⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ) :=
      ⟨(RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j)) = (q : ℤ) :=
      ⟨(RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    exact ordGE_Jv_mark hk hi hj hp1 hq1 hp hq hwt (hcert i hi j hj p q hp1 hq1)
  · have hmg : ¬ IsMark k g τ := fun h => hmf (hiff.mpr h)
    have hPf : RF.ordAt τ (Pat k f) = 0 := (Pat_facts hf hfne).1 hmf
    have hPg : RF.ordAt τ (Pat k g) = 0 := (Pat_facts hg hgne).1 hmg
    have hPf0 : Pat k f ≠ 0 := Finset.prod_ne_zero_iff.mpr hfne
    have hPg0 : Pat k g ≠ 0 := Finset.prod_ne_zero_iff.mpr hgne
    simp only [Jv]
    refine RF.OrdGE.sum fun x _ => ?_
    simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
      (ordGE_termV_regular hf hg hPf hPg hPf0 hPg0 (tm x))

private lemma ordGE_Jv_away {k w : ℕ} {ι : Type*} (hk : 2 ≤ k) (hw : 1 ≤ w)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0)
    (hgne : ∀ i ∈ Finset.range k, g - RatFunc.C (gv 𝕜 k i) ≠ 0)
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q) :
    RF.OrdGE τ (1 - (w : ℤ)) (Jv k s tm Cc f g) := by
  classical
  have hPf0 : Pat k f ≠ 0 := Finset.prod_ne_zero_iff.mpr hfne
  have hPg0 : Pat k g ≠ 0 := Finset.prod_ne_zero_iff.mpr hgne
  by_cases hmf : IsMark k f τ
  · by_cases hmg : IsMark k g τ
    · exact (ordGE_Jv_matched hk hf hg hfne hgne hwt hcert (iff_of_true hmf hmg)).mono (by omega)
    · have hPf : 1 ≤ RF.ordAt τ (Pat k f) := (Pat_facts hf hfne).2 hmf
      have hPg : RF.ordAt τ (Pat k g) = 0 := (Pat_facts hg hgne).1 hmg
      simp only [Jv]
      refine RF.OrdGE.sum fun x hx => ?_
      simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
        (ordGE_termV_lone hw hf hg hPf hPg hPf0 hPg0 (hwt x hx))
  · by_cases hmg : IsMark k g τ
    · have hPf : RF.ordAt τ (Pat k f) = 0 := (Pat_facts hf hfne).1 hmf
      have hPg : 1 ≤ RF.ordAt τ (Pat k g) := (Pat_facts hg hgne).2 hmg
      simp only [Jv]
      refine RF.OrdGE.sum fun x hx => ?_
      simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
        (ordGE_termV_lone' hw hf hg hPf hPg hPf0 hPg0 (hwt x hx))
    · exact (ordGE_Jv_matched hk hf hg hfne hgne hwt hcert (iff_of_false hmf hmg)).mono (by omega)

private lemma ordGE_Jv_pole {k w m n : ℕ} {ι : Type*} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n) :
    RF.OrdGE τ (1 - (w : ℤ)) (Jv k s tm Cc f g) := by
  classical
  simp only [Jv]
  refine RF.OrdGE.sum fun x hx => ?_
  rcases eq_or_ne (Cc x) 0 with hc | hc
  · exact Or.inl (by simp [hc])
  · obtain ⟨hne, hord⟩ := ordAt_termV_pole hk hm hn hmn hf hg (tm x)
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    have h1 : 0 < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := hpos x hx hc
    have h2 : (tm x).wt = w := hwt x hx
    refine Or.inr ?_
    rw [RF.ordAt_mul τ (C_ne_zero'_EqBThmX hcK) hne, RF.ordAt_C τ hcK, hord, h2]
    linarith

private lemma Jv_inf {k w m n : ℕ} {ι : Type*} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {f g : RatFunc 𝕜}
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 → (tm x₀).slack k m n < (tm x).slack k m n) :
    RF.InfGE (w : ℤ) (Jv k s tm Cc f g) ∧ Jv k s tm Cc f g ≠ 0 := by
  classical
  have hterm : ∀ x : ι, termV k f g (tm x) ≠ 0 ∧
      RF.ordInf (termV k f g (tm x))
        = (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) + ((tm x).wt : ℤ) :=
    fun x => ordInf_termV hk hm hn hmn hf hg (tm x)
  have hCord : ∀ x : ι, Cc x ≠ 0 →
      RF.ordInf (RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x))
        = (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) + ((tm x).wt : ℤ) := by
    intro x hc
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    rw [RF.ordInf_mul (C_ne_zero'_EqBThmX hcK) (hterm x).1, ordInf_C'_EqBThmX, zero_add, (hterm x).2]
  have hne : ∀ x : ι, Cc x ≠ 0 → RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x) ≠ 0 := by
    intro x hc
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    exact mul_ne_zero (C_ne_zero'_EqBThmX hcK) (hterm x).1
  constructor
  · simp only [Jv]
    refine RF.InfGE.sum fun x hx => ?_
    rcases eq_or_ne (Cc x) 0 with hc | hc
    · exact Or.inl (by simp [hc])
    · refine Or.inr ?_
      have h1 : 0 < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := hpos x hx hc
      simp only [hCord x hc, hwt x hx]
      linarith
  · simp only [Jv]
    refine (ne_zero_of_unique_min_ordInf
      (fun x => RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x)) hx₀ (hne x₀ hc₀) ?_).1
    intro x hx hxne
    rcases eq_or_ne (Cc x) 0 with hc | hc
    · exact Or.inl (by simp [hc])
    · refine Or.inr ?_
      have h1 : (tm x₀).Iv k * (m : ℤ) + (tm x₀).Lv k * (n : ℤ)
          < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := huniq x hx hxne hc
      simp only [hCord x hc, hCord x₀ hc₀, hwt x hx, hwt x₀ hx₀]
      linarith

theorem exclusion_onePole {k w : ℕ} {ι : Type*} (hk : 4 ≤ k) (hw : 1 ≤ w)
    {F G : 𝕜[X]} (hmF : 1 ≤ F.natDegree) (hmG : 1 ≤ G.natDegree)
    (hmn : F.natDegree ≠ G.natDegree) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMark k (polyF F) τ ↔ IsMark k (polyF G) τ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k F.natDegree G.natDegree)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 →
      (tm x₀).slack k F.natDegree G.natDegree < (tm x).slack k F.natDegree G.natDegree) :
    False := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hfinf : RF.ordInf (polyF F : RatFunc 𝕜) = -(F.natDegree : ℤ) := RF.ordInf_ofPoly F
  have hginf : RF.ordInf (polyF G : RatFunc 𝕜) = -(G.natDegree : ℤ) := RF.ordInf_ofPoly G
  have hfne := sub_C_ne_zero_of_ordInf (k := k) hmF hfinf
  have hgne := sub_C_ne_zero_of_ordInf (k := k) hmG hginf
  have hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 (polyF F : RatFunc 𝕜) := fun τ => RF.OrdGE.ofPoly τ F
  have hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 (polyF G : RatFunc 𝕜) := fun τ => RF.OrdGE.ofPoly τ G
  obtain ⟨hinf, hJne⟩ :=
    Jv_inf (k := k) (s := s) (tm := tm) (Cc := Cc) hk2 hmF hmG hmn hfinf hginf hwt hpos hx₀ hc₀
      huniq
  refine hJne (RF.eq_zero_of_orders _ δ (w - 1) ?_ ?_ ?_)
  · intro τ hτ
    exact ordGE_Jv_matched hk2 (hfreg τ) (hgreg τ) hfne hgne hwt hcert (hmatch τ hτ)
  · exact (ordGE_Jv_away hk2 hw (hfreg δ) (hgreg δ) hfne hgne hwt hcert).mono (by omega)
  · exact hinf.mono (by omega)

theorem exclusion_twoPole {k w : ℕ} {ι : Type*} (hk : 4 ≤ k) (hw : 1 ≤ w)
    {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMark k (lauF F m) τ ↔ IsMark k (lauF G n) τ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 → (tm x₀).slack k m n < (tm x).slack k m n) :
    False := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  have hXm : ((X : 𝕜[X]) ^ m) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hXn : ((X : 𝕜[X]) ^ n) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero

  have hfinf : RF.ordInf (lauF F m : RatFunc 𝕜) = -(m : ℤ) := by
    have h : RF.ordInf (RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) : RatFunc 𝕜)
        = (((X : 𝕜[X]) ^ m).natDegree : ℤ) - (F.natDegree : ℤ) := RF.ordInf_div_poly hFne hXm
    rw [Polynomial.natDegree_X_pow, hdF] at h
    rw [show (lauF F m : RatFunc 𝕜) = RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) from rfl, h]
    push_cast
    ring
  have hginf : RF.ordInf (lauF G n : RatFunc 𝕜) = -(n : ℤ) := by
    have h : RF.ordInf (RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) : RatFunc 𝕜)
        = (((X : 𝕜[X]) ^ n).natDegree : ℤ) - (G.natDegree : ℤ) := RF.ordInf_div_poly hGne hXn
    rw [Polynomial.natDegree_X_pow, hdG] at h
    rw [show (lauF G n : RatFunc 𝕜) = RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) from rfl, h]
    push_cast
    ring

  have hrmX : ∀ e : ℕ, ((X : 𝕜[X]) ^ e).rootMultiplicity 0 = e := by
    intro e
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (R := 𝕜) 0 e
  have hf0 : RF.ordAt (0 : 𝕜) (lauF F m : RatFunc 𝕜) = -(m : ℤ) := by
    have h : RF.ordAt (0 : 𝕜) (RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) : RatFunc 𝕜)
        = (F.rootMultiplicity 0 : ℤ) - (((X : 𝕜[X]) ^ m).rootMultiplicity 0 : ℤ) :=
      RF.ordAt_div_poly 0 hFne hXm
    rw [Polynomial.rootMultiplicity_eq_zero hF0, hrmX m] at h
    rw [show (lauF F m : RatFunc 𝕜) = RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) from rfl, h]
    simp
  have hg0 : RF.ordAt (0 : 𝕜) (lauF G n : RatFunc 𝕜) = -(n : ℤ) := by
    have h : RF.ordAt (0 : 𝕜) (RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) : RatFunc 𝕜)
        = (G.rootMultiplicity 0 : ℤ) - (((X : 𝕜[X]) ^ n).rootMultiplicity 0 : ℤ) :=
      RF.ordAt_div_poly 0 hGne hXn
    rw [Polynomial.rootMultiplicity_eq_zero hG0, hrmX n] at h
    rw [show (lauF G n : RatFunc 𝕜) = RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) from rfl, h]
    simp

  have hreg : ∀ (H : 𝕜[X]), H ≠ 0 → ∀ (e : ℕ), ∀ τ : 𝕜, τ ≠ 0 →
      RF.OrdGE τ 0 (lauF H e : RatFunc 𝕜) := by
    intro H hH e τ hτ
    refine Or.inr ?_
    have h : RF.ordAt τ (RF.ofPoly H / RF.ofPoly ((X : 𝕜[X]) ^ e) : RatFunc 𝕜)
        = (H.rootMultiplicity τ : ℤ) - (((X : 𝕜[X]) ^ e).rootMultiplicity τ : ℤ) :=
      RF.ordAt_div_poly τ hH (pow_ne_zero _ Polynomial.X_ne_zero)
    have h2 : ((X : 𝕜[X]) ^ e).rootMultiplicity τ = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero ?_
      simpa using pow_ne_zero e hτ
    rw [h2] at h
    rw [show (lauF H e : RatFunc 𝕜) = RF.ofPoly H / RF.ofPoly ((X : 𝕜[X]) ^ e) from rfl, h]
    simp
  have hfne := sub_C_ne_zero_of_ordInf (k := k) hm hfinf
  have hgne := sub_C_ne_zero_of_ordInf (k := k) hn hginf
  obtain ⟨hinf, hJne⟩ :=
    Jv_inf (k := k) (s := s) (tm := tm) (Cc := Cc) hk2 hm hn hmn hfinf hginf hwt hpos hx₀ hc₀ huniq
  refine hJne (RF.eq_zero_of_orders_two _ ((w : ℤ) - 1) ?_ ?_ ?_)
  · intro τ hτ
    exact ordGE_Jv_matched hk2 (hreg F hFne m τ hτ) (hreg G hGne n τ hτ) hfne hgne hwt hcert
      (hmatch τ hτ)
  · exact (ordGE_Jv_pole hk2 hm hn hmn hf0 hg0 hwt hpos).mono (by omega)
  · exact hinf.mono (by omega)

end JSP773.EqB
end
end

/- EqBW3 -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def kapQ (k : ℕ) : ℚ := (-1) ^ (k - 1) / (2 ^ (k - 1) * (((k - 1).factorial : ℕ) : ℚ))

lemma kapQ_ne_zero (k : ℕ) : kapQ k ≠ 0 := by
  rw [kapQ]
  refine div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))

private lemma gv_sub_ne_zero' {k l m : ℕ} (h : l ≠ m) : gv ℚ k l - gv ℚ k m ≠ 0 := by
  simp only [gv]
  intro hc
  apply h
  have hlm : (l : ℚ) = (m : ℚ) := by linarith
  exact_mod_cast hlm

private lemma dgP_eval' {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i)
      = ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) := by
  classical
  have hsplit : gP ℚ k = (X - C (gv ℚ k i)) * ∏ l ∈ (range k).erase i, (X - C (gv ℚ k l)) := by
    rw [gP]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

lemma dP_gv_ne_zero {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i) ≠ 0 := by
  classical
  rw [dgP_eval' hi]
  exact Finset.prod_ne_zero_iff.mpr fun l hl =>
    gv_sub_ne_zero' (Finset.ne_of_mem_erase hl).symm

lemma phi_one {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) (a : ℕ) :
    phi k (gv ℚ k i) a 1 = (derivative (gP ℚ k)).eval (gv ℚ k i) * gv ℚ k i ^ a := by
  classical
  have hcoeff1 : ∀ Q : ℚ[X], Q.coeff 1 = (derivative Q).eval 0 := by
    intro Q
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    norm_num
  have hP0 : (gP ℚ k).eval (gv ℚ k i) = 0 := by
    rw [gP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)
  rw [phi, hcoeff1, derivative_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.derivative_comp,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
    one_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    Polynomial.eval_pow, hP0, zero_mul]

lemma rres_gv {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    rres k (gv ℚ k i) = kapQ k * gw ℚ k i := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hiK : i ≤ K := by omega
  have hpg : ∀ t : ℕ, gv ℚ (K + 1) t = DSec1.pg (𝕜 := ℚ) K t := by
    intro t
    rw [gv_pg (𝕜 := ℚ) (by omega : 1 ≤ K + 1) t]
    simp only [Nat.add_sub_cancel]
  have hdp : (derivative (gP ℚ (K + 1))).eval (gv ℚ (K + 1) i)
      = DSec1.dPg (DSec1.pg (𝕜 := ℚ) K) (K + 1) i := by
    rw [dgP_eval' hi, DSec1.dPg]
    exact Finset.prod_congr rfl fun l _ => by rw [hpg i, hpg l]
  have hgw : gw ℚ (K + 1) i
      = DSec1.cW (𝕜 := ℚ) K / DSec1.dPg (DSec1.pg (𝕜 := ℚ) K) (K + 1) i := by
    rw [gw_Wg (𝕜 := ℚ) (by omega : 1 ≤ K + 1) hi, DSec1.Wg]
    simp only [Nat.add_sub_cancel]
  have hkc : kapQ (K + 1) * DSec1.cW (𝕜 := ℚ) K = 1 := by
    have hd : (2 : ℚ) ^ K * ((K.factorial : ℕ) : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))
    have hsq : ((-1 : ℚ)) ^ K * (-1) ^ K = 1 := by rw [← mul_pow]; norm_num
    have hneg : ((-2 : ℚ)) ^ K = (-1) ^ K * 2 ^ K := by
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow]
    rw [kapQ, DSec1.cW]
    simp only [Nat.add_sub_cancel]
    rw [hneg]
    calc (-1 : ℚ) ^ K / (2 ^ K * ((K.factorial : ℕ) : ℚ))
          * ((-1) ^ K * 2 ^ K * ((K.factorial : ℕ) : ℚ))
        = ((-1 : ℚ) ^ K * (-1) ^ K)
            * ((2 ^ K * ((K.factorial : ℕ) : ℚ)) / (2 ^ K * ((K.factorial : ℕ) : ℚ))) := by ring
      _ = 1 * 1 := by rw [hsq, div_self hd]
      _ = 1 := one_mul 1
  rw [rres, hdp, hgw, ← mul_div_assoc, hkc]

theorem localCert_of_colVanish {k q p : ℕ} (hk : 4 ≤ k) (R : ColRel k q p) {i j : ℕ}
    (hi : i < k) (hj : j < k) (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    LocalCert k 3 R.Cols colTerm R.c (gv ℚ k i) (gv ℚ k j) P Q := by
  classical
  have hk1 : 1 ≤ k := by omega

  intro u v l h hu hv hlt
  obtain ⟨A, hA⟩ : ∃ A, P * u = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, Q * v = B := ⟨_, rfl⟩
  rw [hA, hB] at hlt
  have hA1 : 1 ≤ A := by rw [← hA]; simpa using Nat.mul_le_mul hP hu
  have hB1 : 1 ≤ B := by rw [← hB]; simpa using Nat.mul_le_mul hQ hv
  have hl : l = 0 := by omega
  have hh : h = 0 := by omega
  have hA' : A = 1 := by omega
  have hB' : B = 1 := by omega
  rw [hA'] at hA
  rw [hB'] at hB
  have hP1 : P = 1 := Nat.dvd_one.mp ⟨u, hA.symm⟩
  have hQ1 : Q = 1 := Nat.dvd_one.mp ⟨v, hB.symm⟩
  subst hP1
  subst hQ1
  have hu1 : u = 1 := by omega
  have hv1 : v = 1 := by omega
  subst hu1
  subst hv1
  subst hl
  subst hh

  have hbin : ∀ dd : ℕ, binTS dd 0 (1 : ℚ) 0 0 = 1 := by
    intro dd
    rw [binTS, if_pos (Nat.zero_le 0),
      Finset.sum_eq_single 0 (fun c _ hc => if_neg (by omega))
        (fun hc => absurd (Finset.mem_range.mpr (Nat.succ_pos dd)) hc)]
    simp

  have hterm : ∀ x ∈ R.Cols,
      R.c x * certTerm k (gv ℚ k i) (gv ℚ k j) 1 1 (colTerm x) 1 1 0 0
        = kapQ k ^ 3 * ((derivative (gP ℚ k)).eval (gv ℚ k i)
            * (derivative (gP ℚ k)).eval (gv ℚ k j)) * (R.c x * colCQ k x i j) := by
    intro x hx
    have hr3 : x.1 ≤ 3 := R.hr x hx
    obtain ⟨dd, hdd⟩ : ∃ dd, 3 - x.1 = dd := ⟨_, rfl⟩
    have hsum : x.1 + dd = 3 := by omega
    have hk3 : kapQ k ^ x.1 * kapQ k ^ dd = kapQ k ^ 3 := by rw [← pow_add, hsum]
    simp only [certTerm, colTerm, colCQ, hdd, Nat.add_zero, rres_gv hk1 hi, rres_gv hk1 hj,
      phi_one hk1 hi, phi_one hk1 hj, hbin, Nat.cast_one, mul_one, mul_pow]
    rw [← hk3]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, R.hvanish i hi j hj, mul_zero]

end JSP773.EqB
end
end

/- EqBBigTwo -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

open scoped Classical

theorem twoPole_ge7 {k : ℕ} (hk : 7 ≤ k) : IsEmpty (TwoPoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hmn⟩ := twoPole_orders (by omega) D
  have hn : 1 ≤ D.n := by omega
  have hub : (k - 1) * D.n < k * D.m := TwoPoleData.strict_degree_bound (by omega) le_rfl D
  obtain ⟨s, q, p, h, hs, hq1, hmq, hnp, hpq, hh, hcop, hqh⟩ := exists_reduction hk1 hm hmn hub
  obtain ⟨R⟩ := colRel_exists hk hh hpq hqh hcop
  obtain ⟨hF0, hdF⟩ := cenL_facts (𝕜 := K) (k := k) hm D.F0 D.degF
  obtain ⟨hG0, hdG⟩ := cenL_facts (𝕜 := K) (k := k) hn D.G0 D.degG
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  have hslk : ∀ x : Col, x.1 ≤ 3 → (colTerm x).slack k D.m D.n = (s : ℤ) * dslack k q p x := by
    intro x hx
    rw [slack_colTerm hk1 hx, hmq, hnp, slackT_eq_smul_dslack hk1]
  refine exclusion_twoPole (𝕜 := K) (k := k) (w := 3) (ι := Col) (by omega) (by norm_num)
    (F := cenL K k D.m D.F) (G := cenL K k D.n D.G) (m := D.m) (n := D.n)
    hm hn (by omega) hF0 hG0 hdF hdG ?_ (s := R.Cols) (tm := colTerm) (Cc := R.c) ?_ ?_ ?_
    (x₀ := R.x₀) R.hx₀ R.hc₀ ?_
  ·
    intro τ hτ
    rw [isMark_lauF hk1 hm D.F0 D.degF hτ, isMark_lauF hk1 hn D.G0 D.degG hτ]
    exact D.matching τ hτ
  ·
    intro x hx
    have hx3 := R.hr x hx
    simp only [colTerm, Term.wt]
    omega
  ·
    intro i hi j hj P Q hP hQ
    exact localCert_of_colVanish (by omega) R hi hj P Q hP hQ
  ·
    intro x hx hc
    rw [hslk x (R.hr x hx)]
    exact mul_pos hs0 (R.hpos x hx hc)
  ·
    intro x hx hne hc
    rw [hslk x (R.hr x hx), hslk R.x₀ (R.hr R.x₀ R.hx₀)]
    exact Int.mul_lt_mul_of_pos_left (R.huniq x hx hne hc) hs0

end JSP773.EqB
end
end

/- EqBCheck -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def gvI (k i : ℕ) : ℤ := 2 * (i : ℤ) - ((k : ℤ) - 1)

def dPZ (k i : ℕ) : ℤ :=
  (((List.range k).filter fun i' => decide (i' ≠ i)).map fun i' => gvI k i - gvI k i').prod

def convT (N : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range N).map fun i => ((List.range (i + 1)).map fun j => A.getD j 0 * B.getD (i - j) 0).sum

def phiList (k : ℕ) (ξ : ℤ) (a N : ℕ) : List ℤ :=
  (((List.range k).map fun i' => [ξ - gvI k i', 1]) ++ List.replicate a [ξ, 1]).foldl
    (convT N) (1 :: List.replicate (N - 1) 0)

def phiZ (k : ℕ) (ξ : ℤ) (a i : ℕ) : ℤ := (phiList k ξ a (i + 1)).getD i 0

def binTSZ (d e q l h : ℕ) : ℤ :=
  if h ≤ e then
    (((List.range (d + 1)).map fun t =>
      if t + (e - h) = l then (d.choose t : ℤ) * (q : ℤ) ^ (d - t) else 0).sum) * (e.choose h : ℤ)
  else 0

def dPTab (k : ℕ) : List ℤ := (List.range k).map (dPZ k)

def phiTab (k w A : ℕ) : List (List (List ℤ)) :=
  (List.range k).map fun i => (List.range (A + 1)).map fun a => phiList k (gvI k i) a w

def phiAt (P : List (List (List ℤ))) (i a d : ℕ) : ℤ := ((P.getD i []).getD a []).getD d 0

def maxAB (tb : List (Term × ℤ)) : ℕ := tb.foldl (fun r ex => max r (max ex.1.a ex.1.b)) 0

def certTermZ (w : ℕ) (D : List ℤ) (P : List (List (List ℤ))) (t : Term)
    (i j p q i' j' l h : ℕ) : ℤ :=
  (p : ℤ) ^ (t.c + t.e) * D.getD i 0 ^ (w - t.c - t.e) * D.getD j 0 ^ (w - t.d - t.e) *
    phiAt P i t.a i' * phiAt P j t.b j' * binTSZ t.d t.e q l h

def certRowZ (w : ℕ) (D : List ℤ) (P : List (List (List ℤ))) (tb : List (Term × ℤ))
    (i j p q i' j' l h : ℕ) : ℤ :=
  (tb.map fun ex => ex.2 * certTermZ w D P ex.1 i j p q i' j' l h).sum

def certOKAt (k w : ℕ) (tb : List (Term × ℤ)) (i j : ℕ) : Bool :=
  let D := dPTab k
  let P := phiTab k w (maxAB tb)
  (List.range' 1 w).all fun p => (List.range' 1 w).all fun q =>
    decide (w ≤ p + q) ||
    ((List.range' 1 ((w - 1) / p)).all fun i' =>
      (List.range' 1 ((w - 1) / q)).all fun j' =>
        (List.range (w - p * i' - q * j')).all fun l =>
          (List.range ((w - p * i' - q * j' - l + 1) / 2)).all fun h =>
            decide (w ≤ p * i' + q * j' + l + 2 * h) ||
            decide (certRowZ w D P tb i j p q i' j' l h = 0))

def certOK (k w : ℕ) (tb : List (Term × ℤ)) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j => certOKAt k w tb i j

def tblSupp (tb : List (Term × ℤ)) : Finset Term := (tb.map Prod.fst).toFinset

def tblCoef (tb : List (Term × ℤ)) (t : Term) : ℚ :=
  ((((tb.find? fun ex => decide (ex.1 = t)).map Prod.snd).getD 0 : ℤ) : ℚ)

private lemma getD_map_range {α : Type*} (N d : ℕ) (f : ℕ → α) (z : α) (h : d < N) :
    ((List.range N).map f).getD d z = f d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [h]

private lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma list_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private lemma list_prod_filter_range {M : Type*} [CommMonoid M] (P : ℕ → Bool) (f : ℕ → M) :
    ∀ n, (((List.range n).filter P).map f).prod
      = ∏ i ∈ (Finset.range n).filter (fun i => P i = true), f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih,
        Finset.range_add_one, Finset.filter_insert]
      by_cases hP : P n = true
      · rw [if_pos hP, Finset.prod_insert (by simp)]
        simp [hP, mul_comm]
      · rw [if_neg hP]; simp [hP]

private lemma gvI_cast (k i : ℕ) : ((gvI k i : ℤ) : ℚ) = gv ℚ k i := by
  simp only [gvI, gv]; push_cast; ring

private lemma gv_sub_ne_zero {k i j : ℕ} (h : i ≠ j) : gv ℚ k i - gv ℚ k j ≠ 0 := by
  simp only [gv]
  intro hc
  apply h
  have hij : (i : ℚ) = (j : ℚ) := by linarith
  exact_mod_cast hij

private lemma dPZ_cast {k i : ℕ} : ((dPZ k i : ℤ) : ℚ)
    = ∏ j ∈ (Finset.range k).erase i, (gv ℚ k i - gv ℚ k j) := by
  rw [dPZ]
  push_cast
  rw [List.map_map, list_prod_filter_range]
  have hfe : ((Finset.range k).filter (fun j => (decide (j ≠ i)) = true))
      = (Finset.range k).erase i := by
    ext j; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hfe]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  push_cast [gvI_cast]
  ring

private lemma eval_derivative_gP {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i) = ((dPZ k i : ℤ) : ℚ) := by
  classical
  rw [dPZ_cast, gP, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
    Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro b _ hb
    have hmem : i ∈ (Finset.range k).erase b := by
      simp [Finset.mem_erase, Finset.mem_range, hi, Ne.symm hb]
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero hmem (by ring)]
    ring
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

private lemma dPZ_ne_zero {k i : ℕ} (hi : i < k) : ((dPZ k i : ℤ) : ℚ) ≠ 0 := by
  rw [dPZ_cast, Finset.prod_ne_zero_iff]
  intro j hj
  exact gv_sub_ne_zero (Ne.symm (Finset.mem_erase.mp hj).1)

private lemma rres_eq_dPZ {k i : ℕ} (hi : i < k) : rres k (gv ℚ k i) = 1 / ((dPZ k i : ℤ) : ℚ) := by
  rw [rres, eval_derivative_gP hi]

private def ReprQ (N : ℕ) (L : List ℤ) (F : ℚ[X]) : Prop :=
  ∀ d, d < N → ((L.getD d 0 : ℤ) : ℚ) = F.coeff d

private lemma reprQ_one {N : ℕ} : ReprQ N (1 :: List.replicate (N - 1) 0) 1 := by
  intro d _
  match d with
  | 0 => simp
  | (d + 1) =>
      have hz : ((1 : ℤ) :: List.replicate (N - 1) (0 : ℤ)).getD (d + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]; simp
      rw [hz]; simp [Polynomial.coeff_one]

private lemma reprQ_lin {N : ℕ} (r : ℤ) : ReprQ N [r, 1] (C ((r : ℤ) : ℚ) + X) := by
  intro d _
  have hz : ∀ e : ℕ, ([r, 1] : List ℤ).getD (e + 2) 0 = 0 := by
    intro e; rw [List.getD_eq_getElem?_getD]; simp
  match d with
  | 0 => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp
  | 1 => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp
  | (d + 2) => rw [hz, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp

private lemma reprQ_convT {N : ℕ} {A B : List ℤ} {F G : ℚ[X]}
    (hA : ReprQ N A F) (hB : ReprQ N B G) : ReprQ N (convT N A B) (F * G) := by
  intro d hd
  rw [convT, getD_map_range _ _ _ _ hd, list_sum_range]
  push_cast
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hA j (by omega), hB (d - j) (by omega)]

private lemma reprQ_foldl {N : ℕ} : ∀ (rs : List ℤ) (L : List ℤ) (F : ℚ[X]), ReprQ N L F →
    ReprQ N (rs.foldl (fun acc r => convT N acc [r, 1]) L)
      (F * ((rs.map fun r => C ((r : ℤ) : ℚ) + X).prod)) := by
  intro rs
  induction rs with
  | nil => intro L F hL; simpa using hL
  | cons r rs ih =>
      intro L F hL
      have := ih (convT N L [r, 1]) (F * (C ((r : ℤ) : ℚ) + X)) (reprQ_convT hL (reprQ_lin r))
      simpa [List.foldl_cons, mul_assoc] using this

private lemma prod_lin_eq (k : ℕ) (ξ : ℤ) (a : ℕ) :
    (((((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ).map
        fun r => C ((r : ℤ) : ℚ) + X).prod)
      = (gP ℚ k).comp (X + C ((ξ : ℤ) : ℚ)) * (X + C ((ξ : ℤ) : ℚ)) ^ a := by
  rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate,
    list_prod_range]
  congr 1
  · rw [gP, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i' _ => ?_
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    push_cast [gvI_cast]
    rw [map_sub]
    ring
  · ring

private lemma phiList_repr (k : ℕ) (ξ : ℤ) (a N : ℕ) :
    ReprQ N (phiList k ξ a N)
      ((gP ℚ k).comp (X + C ((ξ : ℤ) : ℚ)) * (X + C ((ξ : ℤ) : ℚ)) ^ a) := by
  have hmap : (((List.range k).map fun i' => [ξ - gvI k i', 1]) ++ List.replicate a [ξ, 1])
      = (((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ).map
          fun r => [r, 1] := by
    rw [List.map_append, List.map_map, List.map_replicate]; rfl
  rw [phiList, hmap, List.foldl_map]
  have h := reprQ_foldl (N := N)
    (((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ)
    (1 :: List.replicate (N - 1) 0) 1 reprQ_one
  rwa [prod_lin_eq, one_mul] at h

private lemma phiList_getD_eq_phi {k i : ℕ} (a N d : ℕ) (hd : d < N) :
    (((phiList k (gvI k i) a N).getD d 0 : ℤ) : ℚ) = phi k (gv ℚ k i) a d := by
  have h := phiList_repr k (gvI k i) a N d hd
  rw [h, phi, gvI_cast]

private lemma dPTab_getD {k i : ℕ} (hi : i < k) : (dPTab k).getD i 0 = dPZ k i := by
  rw [dPTab, getD_map_range _ _ _ _ hi]

private lemma phiAt_phiTab {k w A i a d : ℕ} (hi : i < k) (ha : a ≤ A) :
    phiAt (phiTab k w A) i a d = (phiList k (gvI k i) a w).getD d 0 := by
  rw [phiAt, phiTab, getD_map_range _ _ _ _ hi, getD_map_range _ _ _ _ (by omega : a < A + 1)]

private lemma le_maxAB_aux (l : List (Term × ℤ)) :
    ∀ r : ℕ, r ≤ l.foldl (fun r ex => max r (max ex.1.a ex.1.b)) r := by
  induction l with
  | nil => intro r; simp
  | cons x xs ih =>
      intro r
      exact le_trans (le_max_left r _) (ih (max r (max x.1.a x.1.b)))

private lemma mem_le_maxAB_aux (l : List (Term × ℤ)) {ex : Term × ℤ} (hex : ex ∈ l) :
    ∀ r : ℕ, max ex.1.a ex.1.b ≤ l.foldl (fun r ex => max r (max ex.1.a ex.1.b)) r := by
  induction l with
  | nil => simp at hex
  | cons x xs ih =>
      intro r
      rcases List.mem_cons.mp hex with h | h
      · subst h
        exact le_trans (le_max_right r _) (le_maxAB_aux xs _)
      · exact ih h _

private lemma a_le_maxAB {tb : List (Term × ℤ)} {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.1.a ≤ maxAB tb := le_trans (le_max_left _ _) (mem_le_maxAB_aux tb hex 0)

private lemma b_le_maxAB {tb : List (Term × ℤ)} {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.1.b ≤ maxAB tb := le_trans (le_max_right _ _) (mem_le_maxAB_aux tb hex 0)

private lemma find?_key_eq {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup)
    {ex : Term × ℤ} (hex : ex ∈ tb) : tb.find? (fun e => decide (e.1 = ex.1)) = some ex := by
  induction tb with
  | nil => simp at hex
  | cons y ys ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hex with hh | hh
      · subst hh; simp only [List.find?_cons, decide_true, if_true]
      · have hne : ¬ (y.1 = ex.1) := by
          intro hc
          exact hnd.1 (hc ▸ List.mem_map.mpr ⟨ex, hh, rfl⟩)
        simp only [List.find?_cons, hne, decide_false, Bool.false_eq_true, if_false]
        exact ih hnd.2 hh

lemma tblCoef_of_mem {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) {ex : Term × ℤ}
    (hex : ex ∈ tb) : tblCoef tb ex.1 = ((ex.2 : ℤ) : ℚ) := by
  rw [tblCoef, find?_key_eq hnd hex]
  simp

lemma mem_tblSupp_iff {tb : List (Term × ℤ)} {t : Term} :
    t ∈ tblSupp tb ↔ ∃ ex ∈ tb, ex.1 = t := by
  rw [tblSupp, List.mem_toFinset, List.mem_map]

private lemma binTSZ_cast (d e q l h : ℕ) : ((binTSZ d e q l h : ℤ) : ℚ) = binTS d e (q : ℚ) l h := by
  rw [binTSZ, binTS]
  by_cases hh : h ≤ e
  · rw [if_pos hh, if_pos hh, list_sum_range]
    push_cast
    rfl
  · rw [if_neg hh, if_neg hh]; simp

private lemma certRowZ_eq_zero {k w : ℕ} {tb : List (Term × ℤ)} (hchk : certOK k w tb = true)
    {i j : ℕ} (hi : i < k) (hj : j < k) {p q i' j' l h : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hi' : 1 ≤ i') (hj' : 1 ≤ j')
    (hlt : p * i' + q * j' + l + 2 * h < w) :
    certRowZ w (dPTab k) (phiTab k w (maxAB tb)) tb i j p q i' j' l h = 0 := by
  have hple : p ≤ p * i' := Nat.le_mul_of_pos_right p hi'
  have hqle : q ≤ q * j' := Nat.le_mul_of_pos_right q hj'
  have hpi : p * i' < w := by omega
  have hqj : q * j' < w := by omega
  have hpw : p < w := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hi') hpi
  have hqw : q < w := lt_of_le_of_lt (Nat.le_mul_of_pos_right q hj') hqj

  have h2 : certOKAt k w tb i j = true := by
    simp only [certOK] at hchk
    exact List.all_eq_true.mp (List.all_eq_true.mp hchk i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
  simp only [certOKAt] at h2
  have hmp : p ∈ List.range' 1 w := List.mem_range'.mpr ⟨p - 1, by omega, by omega⟩
  have hmq : q ∈ List.range' 1 w := List.mem_range'.mpr ⟨q - 1, by omega, by omega⟩
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 p hmp) q hmq
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · rw [decide_eq_true_eq] at h3; omega

  have hmi' : i' ∈ List.range' 1 ((w - 1) / p) := by
    refine List.mem_range'.mpr ⟨i' - 1, ?_, by omega⟩
    have : i' ≤ (w - 1) / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hmj' : j' ∈ List.range' 1 ((w - 1) / q) := by
    refine List.mem_range'.mpr ⟨j' - 1, ?_, by omega⟩
    have : j' ≤ (w - 1) / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hml : l ∈ List.range (w - p * i' - q * j') := List.mem_range.mpr (by omega)
  have hmh : h ∈ List.range ((w - p * i' - q * j' - l + 1) / 2) := by
    refine List.mem_range.mpr ?_
    have : 2 * h + 2 ≤ w - p * i' - q * j' - l + 1 := by omega
    omega
  have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h3 i' hmi') j' hmj') l hml) h hmh
  rw [Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · rw [decide_eq_true_eq] at h4; omega
  · exact of_decide_eq_true h4

private lemma clear_pow (w u v ce de : ℕ) (Xq Yq : ℚ) (hX : Xq ≠ 0) (hY : Yq ≠ 0)
    (hu : w = u + ce) (hv : w = v + de) (pp A B Cc : ℚ) :
    Xq ^ w * Yq ^ w * ((1 / Xq * pp) ^ ce * (1 / Yq) ^ de * A * B * Cc)
      = pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc := by
  have hXw : Xq ^ w = Xq ^ u * Xq ^ ce := by rw [hu, pow_add]
  have hYw : Yq ^ w = Yq ^ v * Yq ^ de := by rw [hv, pow_add]
  have e1 : Xq ^ ce * (1 / Xq) ^ ce = 1 := by
    rw [← mul_pow, mul_one_div, div_self hX, one_pow]
  have e2 : Yq ^ de * (1 / Yq) ^ de = 1 := by
    rw [← mul_pow, mul_one_div, div_self hY, one_pow]
  calc Xq ^ w * Yq ^ w * ((1 / Xq * pp) ^ ce * (1 / Yq) ^ de * A * B * Cc)
      = (Xq ^ ce * (1 / Xq) ^ ce) * (Yq ^ de * (1 / Yq) ^ de) *
          (pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc) := by
        rw [hXw, hYw, mul_pow]; ring
    _ = pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc := by rw [e1, e2, one_mul, one_mul]

private lemma certTerm_cleared {k w : ℕ} {A : ℕ} {t : Term} (hwt : t.wt = w)
    (ha : t.a ≤ A) (hb : t.b ≤ A) {i j : ℕ} (hi : i < k) (hj : j < k)
    {p q i' j' l h : ℕ} (hi'w : i' < w) (hj'w : j' < w) :
    ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q t i' j' l h
      = ((certTermZ w (dPTab k) (phiTab k w A) t i j p q i' j' l h : ℤ) : ℚ) := by
  have hce : t.c + t.e ≤ w := by rw [← hwt]; simp only [Term.wt]; omega
  have hde : t.d + t.e ≤ w := by rw [← hwt]; simp only [Term.wt]; omega
  have hXd : ((dPZ k i : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hi
  have hYd : ((dPZ k j : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hj
  rw [certTermZ, dPTab_getD hi, dPTab_getD hj, phiAt_phiTab hi ha, phiAt_phiTab hj hb]
  push_cast
  rw [phiList_getD_eq_phi (k := k) (i := i) t.a w i' hi'w,
    phiList_getD_eq_phi (k := k) (i := j) t.b w j' hj'w, binTSZ_cast,
    certTerm, rres_eq_dPZ hi, rres_eq_dPZ hj]
  rw [show w - t.c - t.e = w - (t.c + t.e) by omega, show w - t.d - t.e = w - (t.d + t.e) by omega]
  exact clear_pow w (w - (t.c + t.e)) (w - (t.d + t.e)) (t.c + t.e) (t.d + t.e) _ _ hXd hYd
    (by omega) (by omega) _ _ _ _

theorem localCert_of_certOK {k w : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) {i j : ℕ} (hi : i < k) (hj : j < k) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    LocalCert k w (tblSupp tb) id (tblCoef tb) (gv ℚ k i) (gv ℚ k j) p q := by
  classical
  intro i' j' l h hi' hj' hlt
  have hi'w : i' < w := lt_of_le_of_lt (Nat.le_mul_of_pos_left i' hp) (by omega)
  have hj'w : j' < w := lt_of_le_of_lt (Nat.le_mul_of_pos_left j' hq) (by omega)

  have hsum : ∑ x ∈ tblSupp tb, tblCoef tb x *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q (id x) i' j' l h
      = (tb.map fun ex => ((ex.2 : ℤ) : ℚ) *
          certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h).sum := by
    rw [tblSupp, List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ex hex => ?_)
    simp only [Function.comp_apply, id_eq]
    rw [tblCoef_of_mem hnd hex]
  rw [hsum]

  have hXd : ((dPZ k i : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hi
  have hYd : ((dPZ k j : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hj
  have hmul : ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        (tb.map fun ex => ((ex.2 : ℤ) : ℚ) *
          certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h).sum
      = ((certRowZ w (dPTab k) (phiTab k w (maxAB tb)) tb i j p q i' j' l h : ℤ) : ℚ) := by
    rw [← List.sum_map_mul_left, certRowZ, Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ex hex => ?_)
    simp only [Function.comp_apply]
    push_cast
    rw [show ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        (((ex.2 : ℤ) : ℚ) * certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h)
      = ((ex.2 : ℤ) : ℚ) * (((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h) by ring]
    rw [certTerm_cleared (A := maxAB tb) (hwt ex hex) (a_le_maxAB hex) (b_le_maxAB hex)
      hi hj hi'w hj'w]

  have hrow := certRowZ_eq_zero (tb := tb) hchk hi hj hp hq hi' hj' hlt
  rw [hrow] at hmul
  simp only [Int.cast_zero] at hmul
  rcases mul_eq_zero.mp hmul with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hXd) (pow_ne_zero _ hYd))
  · exact hz

end JSP773.EqB
end
end

/- EqBSlack -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def endpointOK (k w beta : ℕ) (tb : List (Term × ℤ)) : Bool :=
  tb.all (fun ex => decide (ex.2 ≠ 0) && decide (ex.1.wt = w) &&
      decide (0 ≤ ex.1.Iv k + ex.1.Lv k) &&
      decide ((beta : ℤ) ≤ ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k)) &&
    decide ((tb.filter fun ex =>
      decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))).length = 1)

private lemma endpoint_entry {k w beta : ℕ} {tb : List (Term × ℤ)} (hchk : endpointOK k w beta tb = true)
    {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.2 ≠ 0 ∧ ex.1.wt = w ∧ 0 ≤ ex.1.Iv k + ex.1.Lv k ∧
      (beta : ℤ) ≤ ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k := by
  rw [endpointOK, Bool.and_eq_true] at hchk
  have h := List.all_eq_true.mp hchk.1 ex hex
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma endpoint_unique {k w beta : ℕ} {tb : List (Term × ℤ)} (hchk : endpointOK k w beta tb = true) :
    ∃ z ∈ tb, (z.1.Iv k = -(beta : ℤ) ∧ z.1.Lv k = (beta : ℤ)) ∧
      ∀ ex ∈ tb, ex.1.Iv k = -(beta : ℤ) → ex.1.Lv k = (beta : ℤ) → ex = z := by
  rw [endpointOK, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hchk.2
  have hzmem : z ∈ tb.filter
      (fun ex => decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))) := by
    rw [hz]; simp
  refine ⟨z, List.mem_of_mem_filter hzmem, ?_, ?_⟩
  · simpa using List.of_mem_filter hzmem
  · intro ex hex hI hL
    have : ex ∈ tb.filter
        (fun ex => decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))) := by
      rw [List.mem_filter]; exact ⟨hex, by simp [hI, hL]⟩
    rw [hz] at this
    simpa using this

private lemma slack_decomp (k m n : ℕ) (t : Term) :
    t.slack k m n = ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (t.Iv k + t.Lv k) +
      ((n : ℤ) - m) * (((k : ℤ) - 1) * t.Iv k + (k : ℤ) * t.Lv k) := by
  simp only [Term.slack]; ring

theorem slack_of_endpointOK {k w beta : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hbeta : 1 ≤ beta)
    (hchk : endpointOK k w beta tb = true) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hub : (k - 1) * n < k * m) :
    (∀ ex ∈ tb, 0 < ex.1.slack k m n) ∧
      ∃ ex₀ ∈ tb, ex₀.1.Iv k = -(beta : ℤ) ∧ ex₀.1.Lv k = (beta : ℤ) ∧
        ∀ ex ∈ tb, ex.1 ≠ ex₀.1 → ex₀.1.slack k m n < ex.1.slack k m n := by
  have hk1 : 1 ≤ k := by omega

  have hA : 0 < (k : ℤ) * m - ((k : ℤ) - 1) * n := by
    have := hub
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      push_cast [Nat.cast_sub hk1]; ring
    have h2 : ((k - 1 : ℕ) : ℤ) * (n : ℤ) < (k : ℤ) * (m : ℤ) := by exact_mod_cast this
    rw [hcast] at h2
    omega
  have hB : 0 < (n : ℤ) - (m : ℤ) := by
    have : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
    omega
  have hbeta' : (1 : ℤ) ≤ (beta : ℤ) := by exact_mod_cast hbeta

  have hpos : ∀ ex ∈ tb, 0 < ex.1.slack k m n := by
    intro ex hex
    obtain ⟨-, -, hIL, hbet⟩ := endpoint_entry hchk hex
    rw [slack_decomp]
    have h1 : 0 ≤ ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) :=
      mul_nonneg hA.le hIL
    have h2 : 0 < ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k) :=
      mul_pos hB (by linarith)
    linarith
  refine ⟨hpos, ?_⟩
  obtain ⟨z, hztb, ⟨hzI, hzL⟩, hzuniq⟩ := endpoint_unique hchk
  refine ⟨z, hztb, hzI, hzL, ?_⟩
  intro ex hex hne
  obtain ⟨-, -, hIL, hbet⟩ := endpoint_entry hchk hex

  have hzslack : z.1.slack k m n = ((n : ℤ) - m) * (beta : ℤ) := by
    rw [slack_decomp, hzI, hzL]; ring
  by_contra hcon
  push_neg at hcon
  rw [hzslack, slack_decomp] at hcon

  have h1 : 0 ≤ ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) :=
    mul_nonneg hA.le hIL
  have h2 : 0 ≤ ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) :=
    mul_nonneg hB.le (by linarith)
  have hsum : ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) +
      ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) ≤ 0 := by
    nlinarith [hcon]
  have hz1 : ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) = 0 := by linarith
  have hz2 : ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) = 0 := by
    linarith
  have hu0 : ex.1.Iv k + ex.1.Lv k = 0 := by
    rcases mul_eq_zero.mp hz1 with hc | hc
    · omega
    · exact hc
  have hv0 : ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ) = 0 := by
    rcases mul_eq_zero.mp hz2 with hc | hc
    · omega
    · exact hc

  have hL : ex.1.Lv k = - ex.1.Iv k := by linarith
  have hexp : ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * (- ex.1.Iv k) = - ex.1.Iv k := by ring
  rw [hL, hexp] at hv0
  have hI : ex.1.Iv k = -(beta : ℤ) := by linarith
  exact hne (congrArg Prod.fst (hzuniq ex hex hI (by rw [hL, hI]; ring)))

theorem thmX_slack_data {k w beta : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hbeta : 1 ≤ beta)
    (hnd : (tb.map Prod.fst).Nodup) (hchk : endpointOK k w beta tb = true) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (hub : (k - 1) * n < k * m) :
    ∃ t₀ ∈ tblSupp tb, tblCoef tb t₀ ≠ 0 ∧
      (∀ t ∈ tblSupp tb, tblCoef tb t ≠ 0 → 0 < t.slack k m n) ∧
      (∀ t ∈ tblSupp tb, t ≠ t₀ → tblCoef tb t ≠ 0 → t₀.slack k m n < t.slack k m n) := by
  obtain ⟨hpos, ex₀, hex₀, hI₀, hL₀, huniq⟩ :=
    slack_of_endpointOK hk hbeta hchk hm hmn hub
  refine ⟨ex₀.1, mem_tblSupp_iff.mpr ⟨ex₀, hex₀, rfl⟩, ?_, ?_, ?_⟩
  · rw [tblCoef_of_mem hnd hex₀]
    exact_mod_cast (endpoint_entry hchk hex₀).1
  · intro t ht _
    obtain ⟨ex, hex, rfl⟩ := mem_tblSupp_iff.mp ht
    exact hpos ex hex
  · intro t ht hne _
    obtain ⟨ex, hex, rfl⟩ := mem_tblSupp_iff.mp ht
    exact huniq ex hex hne

end JSP773.EqB
end
end

/- EqBGroups -/
section
noncomputable section
namespace JSP773.EqB

structure Column where
  a : ℕ
  vec : List (ℕ × ℤ)

structure Bundle where
  c : ℕ
  d : ℕ
  e : ℕ
  cols : List Column

def bundleRow (c d e : ℕ) (C : Column) : List (Term × ℤ) :=
  C.vec.map fun b => (⟨c,d,e,C.a,b.1⟩, b.2)

def unpack (g : List Bundle) : List (Term × ℤ) :=
  g.flatMap fun b => b.cols.flatMap (bundleRow b.c b.d b.e)

abbrev Tab := List (List (List ℤ))

def rightVal (P : Tab) (j v : ℕ) (l : List (ℕ × ℤ)) : ℤ :=
  (l.map fun b => b.2 * phiAt P j b.1 v).sum

def centerVal (P : Tab) (i j u v : ℕ) (cs : List Column) : ℤ :=
  (cs.map fun C => phiAt P i C.a u * rightVal P j v C.vec).sum

def outVal (w : ℕ) (D : List ℤ) (i j p q l h c d e : ℕ) : ℤ :=
  (p : ℤ) ^ (c + e) * D.getD i 0 ^ (w - c - e) * D.getD j 0 ^ (w - d - e) *
    binTSZ d e q l h

def groupedRow (w : ℕ) (D : List ℤ) (P : Tab) (g : List Bundle)
    (i j p q u v l h : ℕ) : ℤ :=
  (g.map fun b => outVal w D i j p q l h b.c b.d b.e * centerVal P i j u v b.cols).sum

def groupAt (w : ℕ) (D : List ℤ) (P : Tab) (g : List Bundle) (i j : ℕ) : Bool :=
  (List.range' 1 w).all fun p => (List.range' 1 w).all fun q =>
    decide (w ≤ p + q) ||
    ((List.range' 1 ((w - 1) / p)).all fun u =>
      (List.range' 1 ((w - 1) / q)).all fun v =>
        (List.range (w - p * u - q * v)).all fun l =>
          (List.range ((w - p * u - q * v - l + 1) / 2)).all fun h =>
            decide (w ≤ p * u + q * v + l + 2 * h) ||
            decide (groupedRow w D P g i j p q u v l h = 0))

def groupOK (k w max : ℕ) (g : List Bundle) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    groupAt w (dPTab k) (phiTab k w max) g i j

lemma certRowZ_append (w : ℕ) (D : List ℤ) (P : Tab) (a b : List (Term × ℤ))
    (i j p q u v l h : ℕ) :
    certRowZ w D P (a ++ b) i j p q u v l h =
      certRowZ w D P a i j p q u v l h + certRowZ w D P b i j p q u v l h := by
  simp [certRowZ]

lemma row_column (w : ℕ) (D : List ℤ) (P : Tab) (i j p q u v l h c d e : ℕ) (A : Column) :
    certRowZ w D P (bundleRow c d e A) i j p q u v l h =
      outVal w D i j p q l h c d e * (phiAt P i A.a u * rightVal P j v A.vec) := by
  rw [certRowZ,bundleRow,List.map_map,rightVal,←List.sum_map_mul_left,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply,certTermZ,outVal]
  ring

lemma row_center (w : ℕ) (D : List ℤ) (P : Tab) (i j p q u v l h c d e : ℕ) (cs : List Column) :
    certRowZ w D P (cs.flatMap (bundleRow c d e)) i j p q u v l h =
      outVal w D i j p q l h c d e * centerVal P i j u v cs := by
  rw [centerVal]
  induction cs with
  | nil => simp [certRowZ]
  | cons A cs ih =>
    rw [List.flatMap_cons,certRowZ_append,ih,row_column,List.map_cons,List.sum_cons,mul_add]

lemma row_group (w : ℕ) (D : List ℤ) (P : Tab) (g : List Bundle)
    (i j p q u v l h : ℕ) :
    certRowZ w D P (unpack g) i j p q u v l h = groupedRow w D P g i j p q u v l h := by
  rw [unpack,groupedRow]
  induction g with
  | nil => simp [certRowZ]
  | cons b g ih =>
    rw [List.flatMap_cons,certRowZ_append,ih,row_center,List.map_cons,List.sum_cons]

theorem groups_sound (k w a : ℕ) (g : List Bundle) (ha : maxAB (unpack g) = a)
    (hc : groupOK k w a g = true) : certOK k w (unpack g) = true := by
  simp only [certOK,certOKAt,ha,row_group]
  exact hc

end JSP773.EqB
end
end
