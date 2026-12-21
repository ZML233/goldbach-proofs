import Conjectures.Goldbach.DswCubic.Prop26Bridge

/- Adapted from Conjectures.Goldbach.DswCubic.Prop26Bridge in
   CGandGameEngineLearner/goldbach-proofs, revision d45676f54.
   Use the characteristic of F for the additive character. -/
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open Conjectures.Goldbach.DswProp26Bridge
open Conjectures.Goldbach.DswProp26Bridge02

namespace HalfDiagAux

noncomputable section

private theorem pow_eight_div_four_pow_le (m : ℕ) :
    ((m : ℝ) + 1) ^ 8 / (4 : ℝ) ^ m ≤ (4 * (Nat.factorial 9 : ℝ)) / ((m : ℝ) + 1) := by
  have hexp1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexpm : Real.exp (m : ℝ) ≤ (4 : ℝ) ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 m
  have hexp9 : ((m : ℝ) + 1) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp ((m : ℝ) + 1) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 9
  have hexpm1 : Real.exp ((m : ℝ) + 1) ≤ 4 * (4 : ℝ) ^ m := by
    rw [Real.exp_add]
    exact (mul_le_mul hexpm hexp1 (Real.exp_pos 1).le (by positivity)).trans_eq (mul_comm _ _)
  have h9 : ((m : ℝ) + 1) ^ 9 ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := by
    have h1 := hexp9.trans hexpm1
    have hfac : (0 : ℝ) < Nat.factorial 9 := by positivity
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h4_pos hm1_pos]
  calc
    ((m : ℝ) + 1) ^ 8 * ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ 9 := by ring
    _ ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := h9

private theorem poly_mul_q_neg_le_eventually {q : ℝ} (hq : 3 ≤ q) {A c : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ))) ≤ η := by
  have hq_pos : 0 < q := by linarith
  have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
  let C0 : ℝ := A * Real.exp c * (Nat.factorial (P + 1) : ℝ) / c ^ (P + 1)
  refine ⟨Nat.ceil (C0 / η) + 1, fun n hn => ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq_ge_exp : Real.exp (c * (n : ℝ)) ≤ q ^ (c * (n : ℝ)) := by
    have h1 : Real.exp (c * (n : ℝ)) = (Real.exp 1) ^ (c * (n : ℝ)) := by
      rw [← Real.exp_mul, one_mul]
    rw [h1]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 (by positivity)
  have hqneg : q ^ (-(c * (n : ℝ))) ≤ Real.exp (-(c * (n : ℝ))) := by
    rw [Real.rpow_neg hq_pos.le, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hq_ge_exp
  have hpow_exp : ((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ))) ≤
      Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1)) := by
    have hfact := Real.pow_div_factorial_le_exp (c * ((n : ℝ) + 1)) (by positivity) (P + 1)
    have hfac_pos : (0 : ℝ) < Nat.factorial (P + 1) := by positivity
    rw [div_le_iff₀ hfac_pos] at hfact
    have hprod_le : (c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1))) ≤ (Nat.factorial (P + 1) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(c * ((n : ℝ) + 1)))).le
      have h2 : Real.exp (c * ((n : ℝ) + 1)) * (Nat.factorial (P + 1) : ℝ) * Real.exp (-(c * ((n : ℝ) + 1))) =
          (Nat.factorial (P + 1) : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hexp_split : Real.exp (-(c * (n : ℝ))) = Real.exp c * Real.exp (-(c * ((n : ℝ) + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ (P + 1) * ((n : ℝ) + 1))]
    calc
      ((n : ℝ) + 1) ^ P * (Real.exp c * Real.exp (-(c * ((n : ℝ) + 1)))) * (c ^ (P + 1) * ((n : ℝ) + 1))
        = Real.exp c * ((c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1)))) := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ Real.exp c * (Nat.factorial (P + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos c).le
  have hC0_div : C0 / ((n : ℝ) + 1) ≤ η := by
    rw [div_le_iff₀ hn1_pos]
    have hceil : C0 / η ≤ (n : ℝ) + 1 := by
      have h1 : C0 / η ≤ (Nat.ceil (C0 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C0 / η) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show Nat.ceil (C0 / η) ≤ n + 1 by omega)
      linarith
    have := (div_le_iff₀ hη).mp hceil
    linarith
  calc
    A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ)))
      ≤ A * (((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqneg (by positivity)) hA
    _ ≤ A * (Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow_exp hA
    _ = C0 / ((n : ℝ) + 1) := by dsimp only [C0]; rw [div_div, ← mul_div_assoc, mul_assoc]
    _ ≤ η := hC0_div

/-- Equivalence between `DswCubicOT.AsymmetricRough.pairSum` roughness predicate and `dswRough`. -/
private theorem pairRough_iff_dswRough {K : Type} [Field K] [Fintype K] {n y : ℕ}
    {slope : Kˣ} {h : K[X]} (hh : h ∈ admissibleShift K n slope) (A : DswCubicOT.M K n) :
    let X : K[X] := A.1
    let Y := DswCubicOT.affine K slope h X
    (X ∈ DswCubicOT.Rough K n y ∧
      Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y)) ↔
      dswRough K y (X * Y) := by
  dsimp only
  have hYm : DswCubicOT.affine K slope h A.1 ∈ DswCubicOT.M K n :=
    (DswCubicOT.affine_mem_M_iff K hh).mpr A.2
  constructor
  · rintro ⟨hXr, hYr, hsq⟩
    refine ⟨hsq, fun P hPu hPi hdvd => ?_⟩
    obtain ⟨hPm, hPd⟩ := mem_dswUpto_iff.mp hPu
    rcases hPi.prime.dvd_mul.mp hdvd with hPX | hPY
    · exact not_lt.mpr hPd (hXr.2.2 P ⟨hPm, hPi⟩ hPX)
    · exact not_lt.mpr hPd (hYr.2.2 P ⟨hPm, hPi⟩ hPY)
  · rintro ⟨hsq, hav⟩
    have hXsq : Squarefree A.1 := hsq.squarefree_of_dvd (dvd_mul_right _ _)
    have hYsq : Squarefree (DswCubicOT.affine K slope h A.1) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
    refine ⟨⟨A.2, hXsq, fun P ⟨hPm, hPi⟩ hPX => lt_of_not_ge (fun hPd =>
        hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_left hPX _))⟩,
      ⟨hYm, hYsq, fun P ⟨hPm, hPi⟩ hPY => lt_of_not_ge (fun hPd =>
        hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_right hPY _))⟩,
      hsq⟩

/-- Singleton-degree slice identity obtained directly from `DswProp26Bridge.target_sum_eq_deg_slices`! -/
private theorem fixed_deg_slice_eq_triple {K : Type} [Field K] [Fintype K] {n y d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh : h - C (1 - a) * X ^ n ∈ dswV K n) :
    (∑ F ∈ dswM K n,
        let G := C a * F + h
        if dswRough K y (F * G) then
          (∑ D ∈ squarefreeMonicDivisors F,
              if D.natDegree = d₁ then ((-1 : ℝ) ^ (normalizedFactors (F / D)).card : ℂ) else 0) *
          (∑ E ∈ squarefreeMonicDivisors G,
              if E.natDegree = d₂ then ((-1 : ℝ) ^ (normalizedFactors (G / E)).card : ℂ) else 0)
        else 0) =
      ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
        if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
          (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
        else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hts := target_sum_eq_deg_slices (K := K) (n := n) (y := y)
    (u := (d₂ : ℝ) / (n : ℝ)) (U := (d₂ : ℝ) / (n : ℝ))
    (v := (d₁ : ℝ) / (n : ℝ)) (W := (d₁ : ℝ) / (n : ℝ)) ha hh
  have hfilt : ∀ d₀ : ℕ, d₀ ≤ n →
      (Finset.range (n + 1)).filter (fun d : ℕ => ((d₀ : ℝ) / (n : ℝ)) * (n : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ ((d₀ : ℝ) / (n : ℝ)) * (n : ℝ)) = {d₀} := fun d₀ hd₀ => by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, div_mul_cancel₀ _ hn_pos.ne']
    constructor
    · rintro ⟨_, h1, h2⟩
      exact_mod_cast le_antisymm h2 h1
    · rintro rfl
      exact ⟨Nat.lt_succ_of_le hd₀, le_rfl, le_rfl⟩
  rw [hfilt d₁ hd₁, hfilt d₂ hd₂, Finset.sum_singleton, Finset.sum_singleton] at hts
  let c₁ : ℂ := if 2 * d₁ = n then (1 / 2 : ℂ) else 1
  let c₂ : ℂ := if 2 * d₂ = n then (1 / 2 : ℂ) else 1
  have hc_ne : c₁ * c₂ ≠ 0 := by
    have h1 : c₁ ≠ 0 := by dsimp only [c₁]; split_ifs <;> norm_num
    have h2 : c₂ ≠ 0 := by dsimp only [c₂]; split_ifs <;> norm_num
    exact mul_ne_zero h1 h2
  have hdswZ_eq : ∀ (d₀ : ℕ) (hd₀ : d₀ ≤ n) (X : K[X]), X ∈ OddTwin.M K n → Squarefree X →
      dswZ K n ((d₀ : ℝ) / (n : ℝ)) ((d₀ : ℝ) / (n : ℝ)) X =
        (if 2 * d₀ = n then (1 / 2 : ℂ) else 1) *
          ∑ D ∈ squarefreeMonicDivisors X,
            if D.natDegree = d₀ then ((-1 : ℝ) ^ (normalizedFactors (X / D)).card : ℂ) else 0 := by
    intro d₀ hd₀ X hXm hXsq
    unfold dswZ
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hset : (dswUpto K n).filter (fun D => D ∣ X ∧ ((d₀ : ℝ) / (n : ℝ)) * (n : ℝ) ≤ (D.natDegree : ℝ) ∧
          (D.natDegree : ℝ) ≤ ((d₀ : ℝ) / (n : ℝ)) * (n : ℝ)) =
        (squarefreeMonicDivisors X).filter (fun D => D.natDegree = d₀) := by
      ext D
      simp only [Finset.mem_filter, mem_dswUpto_iff, mem_squarefreeMonicDivisors hXsq,
        div_mul_cancel₀ _ hn_pos.ne']
      constructor
      · rintro ⟨⟨hDm, _⟩, hDX, h1, h2⟩
        exact ⟨⟨hDm, hDX⟩, by exact_mod_cast le_antisymm h2 h1⟩
      · rintro ⟨⟨hDm, hDX⟩, hdeg⟩
        exact ⟨⟨hDm, hdeg ▸ hd₀⟩, hDX, by rw [hdeg], by rw [hdeg]⟩
    rw [hset]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hdeg : D.natDegree = d₀ := (Finset.mem_filter.mp hD).2
    rw [hdeg]
    unfold dswMu
    push_cast
    rfl
  have hlhs_eq :
      (∑ F ∈ dswM K n,
          let G := C a * F + h
          if dswRough K y (F * G) then
            dswZ K n ((d₁ : ℝ) / (n : ℝ)) ((d₁ : ℝ) / (n : ℝ)) F *
            dswZ K n ((d₂ : ℝ) / (n : ℝ)) ((d₂ : ℝ) / (n : ℝ)) G
          else 0) =
      (c₁ * c₂) *
        ∑ F ∈ dswM K n,
          let G := C a * F + h
          if dswRough K y (F * G) then
            (∑ D ∈ squarefreeMonicDivisors F,
                if D.natDegree = d₁ then ((-1 : ℝ) ^ (normalizedFactors (F / D)).card : ℂ) else 0) *
            (∑ E ∈ squarefreeMonicDivisors G,
                if E.natDegree = d₂ then ((-1 : ℝ) ^ (normalizedFactors (G / E)).card : ℂ) else 0)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    dsimp only
    by_cases hr : dswRough K y (F * (C a * F + h))
    · rw [ite_eq_left hr, ite_eq_left hr]
      have hFm : F ∈ OddTwin.M K n := mem_dswM_iff.mp hF
      have hGm : C a * F + h ∈ OddTwin.M K n := affine_mem_M hh hFm
      have hFsq : Squarefree F := hr.1.squarefree_of_dvd (dvd_mul_right _ _)
      have hGsq : Squarefree (C a * F + h) := hr.1.squarefree_of_dvd (dvd_mul_left _ _)
      rw [hdswZ_eq d₁ hd₁ F hFm hFsq, hdswZ_eq d₂ hd₂ (C a * F + h) hGm hGsq]
      dsimp only [c₁, c₂]
      ring
    · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]
  rw [hlhs_eq] at hts
  exact mul_left_cancel₀ hc_ne hts

set_option maxHeartbeats 4800000 in
/-- **Weighted Proposition 2.6 Reflection Engine** for `ZRawType n J g ⊗ ZRawType n I f`:
discharges Field #12 and every reflection cell of Field #13 (`uHi ≤ 3/4, vHi ≤ 3/4`). -/
theorem prop26_weighted_vanish {F : Type} [Field F] [Fintype F] (hq3_nat : 3 ≤ Fintype.card F)
    (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ)
    (hδ : 0 < δ) (huHi : uHi ≤ 3 / 4) (hvHi : vHi ≤ 3 / 4)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (hM : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      ReflectionMargins u v δ δ δ δ) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3_nat
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq2 : 2 < Fintype.card F := by omega
  -- 1. Model term vanishes via `ModelDecay.abs_modelMeasure_ZRawType_le` (`ζ = 1/4`).
  have hI_top : ∀ t ∈ I, t ≤ 1 - (1 / 4 : ℝ) := fun t ht => by
    have h1 := (hI t ht).2
    have h2 : (uHi : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast huHi
    norm_num at h2; linarith
  have hJ_top : ∀ t ∈ J, t ≤ 1 - (1 / 4 : ℝ) := fun t ht => by
    have h1 := (hJ t ht).2
    have h2 : (vHi : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast hvHi
    norm_num at h2; linarith
  obtain ⟨CI, hCI_pos, κI, hκI_pos, hmodI⟩ :=
    abs_modelMeasure_ZRawType_le (ζ := 1 / 4) (by norm_num) I f hI_top hf 1
  obtain ⟨CJ, hCJ_pos, κJ, hκJ_pos, hmodJ⟩ :=
    abs_modelMeasure_ZRawType_le (ζ := 1 / 4) (by norm_num) J g hJ_top hg 1
  -- 2. Main empirical vanishing bound.
  intro ε hε
  let C_dens : ℝ := 3 * (Real.exp (2 * q)) ^ 2
  have hCdens_pos : 0 < C_dens := by positivity
  let ε_emp : ℝ := (ε / 2) / C_dens
  have hε_emp : 0 < ε_emp := div_pos (by linarith) hCdens_pos
  -- Clamp `δ'` to `min (δ : ℝ) (1 / 10)` so `Δ ≤ n / 20`, `S_cut ≤ n / 160`.
  let δ' : ℝ := min (δ : ℝ) (1 / 10 : ℝ)
  have hδ'_pos : 0 < δ' := lt_min (by exact_mod_cast hδ) (by norm_num)
  have hδ'_le10 : δ' ≤ 1 / 10 := min_le_right _ _
  have hδ'_leδ : δ' ≤ (δ : ℝ) := min_le_left _ _
  obtain ⟨ψ, hψ⟩ := Conjectures.Goldbach.DswProp26Analytic.exists_nontrivial_addChar (F := F) (ringChar F)
  let K_hb : ℕ := Nat.ceil (120 / δ') + 1
  let ε₀ : ℝ := δ' / 2000
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig, hCsig_pos, hsig_main⟩ := fixed_deg_signed_upper_bound (K := F) hε₀_pos K_hb
  -- Sieve depth `K_sieve` & `κ₀`.
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  have hCtail_pos : 0 < C_tail := by positivity
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε_emp) + 12
  let γ : ℝ := min (δ' / 10000) (1 / 2000 : ℝ)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  let κ_mod : ℝ := min (min κI κJ) (min (1 / 2) ((ε / 2) / (CI * CJ + 1)))
  let κ_emp : ℝ := min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ)
  let κ₀ : ℝ := min κ_mod (κ_emp / 2)
  have hκ₀_pos : 0 < κ₀ := by
    have : 0 < κ_mod := lt_min (lt_min hκI_pos hκJ_pos) (lt_min (by norm_num) (by positivity))
    have : 0 < κ_emp := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    exact lt_min ‹_› (by positivity)
  refine ⟨κ₀, hκ₀_pos, fun κ hκ_pos hκ_le => ?_⟩
  have hκ_lt : κ < κ_emp := by
    have h1 : κ ≤ κ_emp / 2 := hκ_le.trans (min_le_right _ _)
    have h2 : 0 < κ_emp := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    linarith
  have hκ_mod : κ ≤ κ_mod := hκ_le.trans (min_le_left _ _)
  have hκ_leI : κ ≤ κI := hκ_mod.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_leJ : κ ≤ κJ := hκ_mod.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_half : κ ≤ 1 / 2 := hκ_mod.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_modε : κ ≤ (ε / 2) / (CI * CJ + 1) := hκ_mod.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ_le1 : κ < 1 / 1000 := hκ_lt.trans_le (min_le_right _ _)
  have hκ_M : κ < 1 / ((M_tail : ℝ) + 1) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_γ : κ < (γ / 20) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqrtκ_lt_γ : Real.sqrt κ < γ / 20 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hκ_γ
  let K_sieve : ℕ := max 10 ⌊1 / Real.sqrt κ⌋₊
  have hK10 : 10 ≤ K_sieve := le_max_left _ _
  have hK_ge_M : M_tail ≤ K_sieve := by
    have hinv_gt : (M_tail : ℝ) + 1 < 1 / Real.sqrt κ := by
      rw [lt_div_iff₀ hsqrtκ_pos]
      have h1 : Real.sqrt κ < 1 / ((M_tail : ℝ) + 1) := by
        rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]; exact hκ_M
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_tail : ℝ) + 1)).mp h1
      linarith
    exact (Nat.le_floor (by linarith)).trans (le_max_right _ _)
  have hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ := by
    have hinv_ge10 : (10 : ℝ) ≤ 1 / Real.sqrt κ := by
      have : Real.sqrt κ < 1 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
      rw [le_div_iff₀ hsqrtκ_pos]; linarith
    dsimp only [K_sieve]
    rw [Nat.cast_max]
    exact max_le (by exact_mod_cast hinv_ge10) (Nat.floor_le (by positivity))
  have hinv_le_K1 : 1 / Real.sqrt κ ≤ (K_sieve : ℝ) + 1 := by
    have h1 : 1 / Real.sqrt κ < (⌊1 / Real.sqrt κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ (K_sieve : ℝ) := by exact_mod_cast le_max_right 10 ⌊1 / Real.sqrt κ⌋₊
    linarith
  have h4K_tail : 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4) ≤ ε_emp / 4 := by
    have hκ4 : 1 / κ ^ 4 ≤ ((K_sieve : ℝ) + 1) ^ 8 := by
      have hsq : 1 / κ = (1 / Real.sqrt κ) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hκ_pos.le]
      have hle : 1 / κ ≤ ((K_sieve : ℝ) + 1) ^ 2 := by
        rw [hsq]; exact pow_le_pow_left₀ (by positivity) hinv_le_K1 2
      calc
        1 / κ ^ 4 = (1 / κ) ^ 4 := by rw [div_pow, one_pow]
        _ ≤ (((K_sieve : ℝ) + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
        _ = ((K_sieve : ℝ) + 1) ^ 8 := by ring
    have hpow8 := pow_eight_div_four_pow_le K_sieve
    have hM_gt : 4 * C_tail / ε_emp ≤ (M_tail : ℝ) := by
      have h1 : 4 * C_tail / ε_emp ≤ (Nat.ceil (4 * C_tail / ε_emp) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * C_tail / ε_emp) : ℝ) ≤ (M_tail : ℝ) := by exact_mod_cast (show Nat.ceil (4 * C_tail / ε_emp) ≤ M_tail by omega)
      linarith
    have hC_div : C_tail / ((K_sieve : ℝ) + 1) ≤ ε_emp / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_sieve : ℝ) + 1)]
      have h1 := (div_le_iff₀ hε_emp).mp hM_gt
      have h2 : (M_tail : ℝ) ≤ (K_sieve : ℝ) + 1 := by exact_mod_cast (show M_tail ≤ K_sieve + 1 by omega)
      nlinarith
    calc
      2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)
        = 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((1 / κ ^ 4) / (4 : ℝ) ^ K_sieve) := by ring
      _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (((K_sieve : ℝ) + 1) ^ 8 / (4 : ℝ) ^ K_sieve) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hκ4 (by positivity)) (by positivity)
      _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow8 (by positivity)
      _ ≤ C_tail / ((K_sieve : ℝ) + 1) := by
          dsimp only [C_tail]
          rw [← mul_div_assoc]
          have hpos : (0 : ℝ) ≤ Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) := by positivity
          have heq : 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) =
              8 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
          have heq2 : 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) =
              32 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
          linarith
      _ ≤ ε_emp / 4 := hC_div
  -- Divisor constant `Cdiv` for `ε₁ := min (κ / 8) (1 / 4000)`.
  let ε₁ : ℝ := min (κ / 8) (1 / 4000 : ℝ)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨Cdiv0, _, hdiv0⟩ := OddTwin.Char3Prop26Closure.card_monicDivisors_le_rpow (F := F) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ P : F[X], P ≠ 0 →
      ((OddTwin.Char3ReflectionEngine.monicDivisors P).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (P.natDegree : ℝ)) :=
    fun P hP => (hdiv0 P hP).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Thresholds `N1, N2, N3, N_small, N_lin`.
  let η_target : ℝ := (ε_emp / 4) * (1 / 3 : ℝ) ^ (Fintype.card F + 3)
  have hη_pos : 0 < η_target := by positivity
  obtain ⟨N1, hN1⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := κ / 2) (by positivity) 8 hη_pos
  obtain ⟨N2, hN2⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := (1 / 800 : ℝ)) (by norm_num) 8 hη_pos
  obtain ⟨N3, hN3⟩ := poly_mul_q_neg_le_eventually hq3 (A := Csig * q) (by positivity)
    (c := δ' / 800) (by positivity) (2 * K_hb + 8) hη_pos
  -- Ensure `(16 + 2 / κ) / q^(y + 1) ≤ 1` for `roughDensity_le_const_mul_singularSeries`.
  obtain ⟨N_sm, hN_sm⟩ := poly_mul_q_neg_le_eventually hq3 (A := 16 + 2 / κ) (by positivity)
    (c := κ) hκ_pos 0 zero_lt_one
  let N_lin : ℕ := max (max (Nat.ceil (40000 * (q + 10) / δ')) (Nat.ceil (20000 / κ)))
    (max (40000 * (Fintype.card F + 10)) 10000)
  let N_tot : ℕ := max (max (max N1 N2) (max N3 N_sm)) N_lin
  filter_upwards [hmodI κ hκ_pos hκ_leI, hmodJ κ hκ_pos hκ_leJ,
    Filter.eventually_atTop.mpr ⟨N_tot, fun _ h => h⟩] with n hMI hMJ hn
  have hn_N1 : N1 ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn_N2 : N2 ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn_N3 : N3 ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_sm : N_sm ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_lin : N_lin ≤ n := (le_max_right _ _).trans hn
  have hn_10k : 10000 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_lin
  have hn_pos : 0 < n := by omega
  have hn_q : 40000 * (Fintype.card F + 10) ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_lin
  have hδn_ge : 40000 * (q + 10) ≤ δ' * (n : ℝ) := by
    have h1 : 40000 * (q + 10) / δ' ≤ (Nat.ceil (40000 * (q + 10) / δ') : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (40000 * (q + 10) / δ') ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_lin
    have h3 : 40000 * (q + 10) / δ' ≤ (n : ℝ) := h1.trans (by exact_mod_cast h2)
    have := (div_le_iff₀ hδ'_pos).mp h3
    linarith
  have hκn_ge : (20000 : ℝ) ≤ κ * (n : ℝ) := by
    have h1 : 20000 / κ ≤ (Nat.ceil (20000 / κ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (20000 / κ) ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn_lin
    have h3 : 20000 / κ ≤ (n : ℝ) := h1.trans (by exact_mod_cast h2)
    have := (div_le_iff₀ hκ_pos).mp h3
    linarith
  set y : ℕ := roughCutoff κ n
  have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) hn_pos
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := by rw [hy_eq]; exact Nat.sub_one_lt_floor _
  have hy_le_n : y ≤ n := by
    have h1 : κ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith)
    exact_mod_cast hy_le.trans h1
  have hsmall : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) ≤ 1 := by
    have hsm0 := hN_sm n hn_sm
    simp only [pow_zero, mul_one] at hsm0
    have hy1_ge : κ * (n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hqpow : q ^ (κ * (n : ℝ)) ≤ q ^ (y + 1) := by
      rw [← Real.rpow_natCast q (y + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hy1_ge
    have hinv : (q ^ (y + 1))⁻¹ ≤ q ^ (-(κ * (n : ℝ))) := by
      rw [Real.rpow_neg hq_pos.le]
      exact inv_anti₀ (by positivity) hqpow
    calc
      (16 + 2 / κ) / q ^ (y + 1)
        = (16 + 2 / κ) * (q ^ (y + 1))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (16 + 2 / κ) * q ^ (-(κ * (n : ℝ))) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 1 := hsm0
  intro slope h hh
  -- Split `|directedRoughDiscrepancy| ≤ |empirical| + |modelJ * modelI|`.
  unfold directedRoughDiscrepancy
  refine (abs_sub _ _).trans ?_
  have hmod_prod : |modelMeasure κ n (ZRawType n J g) * modelMeasure κ n (ZRawType n I f)| ≤ ε / 2 := by
    rw [abs_mul, pow_one] at *
    have h1 : |modelMeasure κ n (ZRawType n J g)| * |modelMeasure κ n (ZRawType n I f)| ≤
        (CJ * κ) * (CI * κ) :=
      mul_le_mul hMJ hMI (abs_nonneg _) (by positivity)
    have hκsq : κ * κ ≤ κ := by nlinarith
    have h2 : (CJ * κ) * (CI * κ) = (CI * CJ) * (κ * κ) := by ring
    have h3 : (CI * CJ) * κ ≤ ε / 2 := by
      have h4 : κ * (CI * CJ + 1) ≤ ε / 2 := (le_div_iff₀ (by positivity)).mp hκ_modε
      nlinarith
    nlinarith
  suffices hemp : |empiricalPairMeasure F κ n slope h (ZRawType n J g) (ZRawType n I f)| ≤ ε / 2 by
    linarith
  -- Now bound `|empiricalPairMeasure|` via fixed-degree slices `(d₁, d₂)`!
  have hh_dswV : h - C (1 - (slope : F)) * X ^ n ∈ dswV F n := mem_dswV_iff.mpr hh.2
  have ha_ne : (slope : F) ≠ 0 := slope.ne_zero
  -- Rewrite `pairSum` as a sum over `(d₁, d₂)` with `d₁ / n ∈ J`, `d₂ / n ∈ I`.
  let D1 : Finset ℕ := (Finset.range (n + 1)).filter fun d => ((d : ℝ) / (n : ℝ)) ∈ J
  let D2 : Finset ℕ := (Finset.range (n + 1)).filter fun d => ((d : ℝ) / (n : ℝ)) ∈ I
  have hpair_eq :
      (AsymmetricRough.pairSum n y y slope h
        (fun X Y => ZRawType n J g (AsymmetricRough.factorDegreeType X) *
          ZRawType n I f (AsymmetricRough.factorDegreeType Y)) : ℂ) =
      ∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
        ((g ((d₁ : ℝ) / (n : ℝ)) * f ((d₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          ∑ A₀ : OddTwin.M F (n - d₁), ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F (n - d₂),
            if A₀.val ∣ J'.val * C'.val - h ∧ dswRough F y ((J'.val * C'.val - h) * (J'.val * C'.val)) then
              (OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ)
            else 0 := by
    unfold AsymmetricRough.pairSum
    rw [Complex.ofReal_sum]
    have hM_bij :
        (∑ A : DswCubicOT.M F n,
            ((if (A.1 : F[X]) ∈ DswCubicOT.Rough F n y ∧
                DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
                Squarefree (A.1 * DswCubicOT.affine F slope h A.1) then
              ZRawType n J g (AsymmetricRough.factorDegreeType A.1) *
                ZRawType n I f (AsymmetricRough.factorDegreeType (DswCubicOT.affine F slope h A.1))
            else 0 : ℝ) : ℂ)) =
        ∑ P ∈ dswM F n,
          let G := C (slope : F) * P + h
          if dswRough F y (P * G) then
            (ZRawType n J g (AsymmetricRough.factorDegreeType P) : ℂ) *
              (ZRawType n I f (AsymmetricRough.factorDegreeType G) : ℂ)
          else 0 := by
      refine Finset.sum_bij (fun (A : DswCubicOT.M F n) _ => A.1)
        (fun A _ => mem_dswM_iff.mpr A.2) (fun _ _ _ _ heq => Subtype.ext heq)
        (fun P hP => ⟨⟨P, mem_dswM_iff.mp hP⟩, Finset.mem_univ _, rfl⟩) (fun A _ => ?_)
      have hriff := pairRough_iff_dswRough (y := y) hh A
      dsimp only at hriff ⊢
      change ((if _ then _ else 0 : ℝ) : ℂ) = if dswRough F y (A.1 * (C (slope : F) * A.1 + h)) then _ else 0
      by_cases hr : dswRough F y (A.1 * (C (slope : F) * A.1 + h))
      · have hr' : A.1 ∈ DswCubicOT.Rough F n y ∧
            DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
            Squarefree (A.1 * DswCubicOT.affine F slope h A.1) := hriff.mpr hr
        rw [ite_eq_left hr', ite_eq_left hr, Complex.ofReal_mul]
        rfl
      · have hr' : ¬ (A.1 ∈ DswCubicOT.Rough F n y ∧
            DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
            Squarefree (A.1 * DswCubicOT.affine F slope h A.1)) := fun h' => hr (hriff.mp h')
        rw [ite_eq_right hr', ite_eq_right hr, Complex.ofReal_zero]
    rw [hM_bij]
    -- Expand `ZRawType` by degree fibers `d₁ ∈ D1`, `d₂ ∈ D2` and swap sums!
    have hZ_fiber : ∀ (X : F[X]) (hXm : X ∈ OddTwin.M F n) (hXsq : Squarefree X)
        (S : Set ℝ) (w : ℝ → ℝ),
        (ZRawType n S w (AsymmetricRough.factorDegreeType X) : ℂ) =
          ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ S),
            (w ((d : ℝ) / (n : ℝ)) : ℂ) *
              ∑ D ∈ squarefreeMonicDivisors X,
                if D.natDegree = d then ((-1 : ℝ) ^ (normalizedFactors (X / D)).card : ℂ) else 0 := by
      intro X hXm hXsq S w
      rw [ZRawType_factorDegreeType_eq hXm.1 hXsq S w, Complex.ofReal_sum]
      have hmaps : ∀ D ∈ (squarefreeMonicDivisors X).filter (fun D => ((D.natDegree : ℝ) / (n : ℝ)) ∈ S),
          D.natDegree ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ S) := by
        intro D hD
        obtain ⟨hDm, hS⟩ := Finset.mem_filter.mp hD
        have hDX := ((mem_squarefreeMonicDivisors hXsq).mp hDm).2
        have hdeg_le : D.natDegree ≤ n := (Polynomial.natDegree_le_of_dvd hDX hXm.1.ne_zero).trans_eq hXm.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg_le), hS⟩
      simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
      rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      have hfilt_eq :
          ((squarefreeMonicDivisors X).filter (fun D => ((D.natDegree : ℝ) / (n : ℝ)) ∈ S)).filter
            (fun D => D.natDegree = d) =
          (squarefreeMonicDivisors X).filter (fun D => D.natDegree = d) := by
        ext D
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ (Finset.mem_filter.mp hd).2⟩, h2⟩⟩
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hdeg : D.natDegree = d := (Finset.mem_filter.mp hD).2
      rw [hdeg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    have hswap :
        (∑ P ∈ dswM F n,
            let G := C (slope : F) * P + h
            if dswRough F y (P * G) then
              (ZRawType n J g (AsymmetricRough.factorDegreeType P) : ℂ) *
                (ZRawType n I f (AsymmetricRough.factorDegreeType G) : ℂ)
            else 0) =
        ∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
          ((g ((d₁ : ℝ) / (n : ℝ)) * f ((d₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            ∑ P ∈ dswM F n,
              let G := C (slope : F) * P + h
              if dswRough F y (P * G) then
                (∑ D ∈ squarefreeMonicDivisors P,
                    if D.natDegree = d₁ then ((-1 : ℝ) ^ (normalizedFactors (P / D)).card : ℂ) else 0) *
                (∑ E ∈ squarefreeMonicDivisors G,
                    if E.natDegree = d₂ then ((-1 : ℝ) ^ (normalizedFactors (G / E)).card : ℂ) else 0)
              else 0 := by
      have hpt : ∀ P ∈ dswM F n,
          (if dswRough F y (P * (C (slope : F) * P + h)) then
              (ZRawType n J g (AsymmetricRough.factorDegreeType P) : ℂ) *
                (ZRawType n I f (AsymmetricRough.factorDegreeType (C (slope : F) * P + h)) : ℂ)
            else 0) =
          ∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
            ((g ((d₁ : ℝ) / (n : ℝ)) * f ((d₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
              if dswRough F y (P * (C (slope : F) * P + h)) then
                (∑ D ∈ squarefreeMonicDivisors P,
                    if D.natDegree = d₁ then ((-1 : ℝ) ^ (normalizedFactors (P / D)).card : ℂ) else 0) *
                (∑ E ∈ squarefreeMonicDivisors (C (slope : F) * P + h),
                    if E.natDegree = d₂ then ((-1 : ℝ) ^ (normalizedFactors ((C (slope : F) * P + h) / E)).card : ℂ) else 0)
              else 0 := fun P hP => by
        by_cases hr : dswRough F y (P * (C (slope : F) * P + h))
        · rw [ite_eq_left hr]
          have hPm : P ∈ OddTwin.M F n := mem_dswM_iff.mp hP
          have hGm : C (slope : F) * P + h ∈ OddTwin.M F n := affine_mem_M hh_dswV hPm
          have hPsq : Squarefree P := hr.1.squarefree_of_dvd (dvd_mul_right _ _)
          have hGsq : Squarefree (C (slope : F) * P + h) := hr.1.squarefree_of_dvd (dvd_mul_left _ _)
          rw [hZ_fiber P hPm hPsq J g, hZ_fiber (C (slope : F) * P + h) hGm hGsq I f, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [ite_eq_left hr, Complex.ofReal_mul]; ring
        · rw [ite_eq_right hr]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hr, mul_zero]).symm
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum ..).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁n : d₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₁).1)
    have hd₂n : d₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₂).1)
    rw [fixed_deg_slice_eq_triple hn_pos hd₁n hd₂n ha_ne hh_dswV]
  -- Now bound each slice `(d₁, d₂) ∈ D1 × D2` using `drop_squareful_error`, `fixed_deg_unsigned_tail_bound`, `hsig_main`!
  let D_max : ℕ := Fintype.card F + (4 * K_sieve + 6) * y
  let Δ : ℕ := Nat.floor ((δ' / 2) * (n : ℝ))
  let S_cut : ℕ := Nat.floor ((δ' / 16) * (n : ℝ))
  let gap : ℕ := n / 400
  have hDmax_real : (D_max : ℝ) ≤ (γ / 2) * (n : ℝ) := by
    have hq_le : q ≤ (γ / 4) * (n : ℝ) := by
      have h1 : q ≤ (δ' / 40000) * (n : ℝ) := by linarith
      have h2 : q ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have : (40000 : ℝ) * q ≤ (n : ℝ) := by dsimp only [q]; exact_mod_cast (show 40000 * Fintype.card F ≤ n by omega)
        linarith
      dsimp only [γ]
      rcases min_cases (δ' / 10000) (1 / 2000 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith
    have hKy_le : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (γ / 4) * (n : ℝ) := by
      have hK_mul_κ : (K_sieve : ℝ) * κ ≤ Real.sqrt κ := by
        have h1 := mul_le_mul_of_nonneg_right hK_le_inv hκ_pos.le
        have h2 : 1 / Real.sqrt κ * κ = Real.sqrt κ := by
          rw [one_div, inv_mul_eq_div, div_eq_iff hsqrtκ_pos.ne', Real.mul_self_sqrt hκ_pos.le]
        linarith
      have h1 : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (4 * (K_sieve : ℝ) + 6) * (κ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hy_le (by positivity)
      have h6κ : 6 * κ ≤ γ / 40 := by
        have hγ1 : γ ≤ 1 / 2000 := min_le_right _ _
        have hsq : (γ / 20) * (γ / 20) ≤ (1 / 40000 : ℝ) * (γ / 20) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (by positivity)
        have hsq2 : (γ / 20) ^ 2 ≤ γ / 800000 := by rw [pow_two]; linarith only [hsq]
        linarith only [hκ_γ, hsq2, hγ_pos]
      have hcoef : (4 * (K_sieve : ℝ) + 6) * κ ≤ γ / 4 := by
        have heq : (4 * (K_sieve : ℝ) + 6) * κ = 4 * ((K_sieve : ℝ) * κ) + 6 * κ := by ring
        linarith only [heq, hK_mul_κ, hsqrtκ_lt_γ, h6κ, hγ_pos]
      have h4 : (4 * (K_sieve : ℝ) + 6) * (κ * (n : ℝ)) ≤ (γ / 4) * (n : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)
      exact h1.trans h4
    have hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by
      dsimp only [D_max, q]; push_cast; rfl
    linarith
  have hDmax_δ : (D_max : ℝ) ≤ (δ' / 20000) * (n : ℝ) :=
    hDmax_real.trans (mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith [min_le_left (δ' / 10000) (1 / 2000 : ℝ)]) (Nat.cast_nonneg n))
  have hDmax_4k : (D_max : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) :=
    hDmax_real.trans (mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith [min_le_right (δ' / 10000) (1 / 2000 : ℝ)]) (Nat.cast_nonneg n))
  have hΔ_le : (Δ : ℝ) ≤ (δ' / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hΔ_ge : (δ' / 2) * (n : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
  have hS_le : (S_cut : ℝ) ≤ (δ' / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hΔ100 : 100 ≤ Δ := by
    have : (100 : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hSΔ : 4 * S_cut + 100 ≤ Δ := by
    have : (4 * (S_cut : ℝ) + 100) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hK_hb_ok : n < K_hb * ((Δ - 4 * S_cut) / 12) := by
    have hdiff_ge : (δ' / 5) * (n : ℝ) ≤ ((Δ - 4 * S_cut : ℕ) : ℝ) := by
      have h1 : (δ' / 4) * (n : ℝ) - 1 ≤ (Δ : ℝ) - 4 * (S_cut : ℝ) := by linarith
      have h2 : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h2]; linarith
    have hdiv12 : (δ' / 70) * (n : ℝ) ≤ (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
      have hnat : ((Δ - 4 * S_cut) / 12) * 12 + 11 ≥ Δ - 4 * S_cut := by omega
      have hR : (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) * 12 + 11 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hK_ge : 120 / δ' ≤ (K_hb : ℝ) := by
      have h1 : 120 / δ' ≤ (Nat.ceil (120 / δ') : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (120 / δ') : ℝ) ≤ (K_hb : ℝ) := by exact_mod_cast (show Nat.ceil (120 / δ') ≤ K_hb by omega)
      linarith
    have hprod : (n : ℝ) < (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
      have h1 : (120 / δ') * ((δ' / 70) * (n : ℝ)) = (12 / 7 : ℝ) * (n : ℝ) := by field_simp [hδ'_pos.ne']; ring
      have h2 : (120 / δ') * ((δ' / 70) * (n : ℝ)) ≤ (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) :=
        mul_le_mul hK_ge hdiv12 (by positivity) (by positivity)
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      linarith
    exact_mod_cast hprod
  let B_slice : ℝ :=
    ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity F y h / ((y : ℝ) + 1) ^ 2 +
    4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
    Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
      q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))
  have hB_nn : 0 ≤ B_slice := by
    have hdens_nn : 0 ≤ dswDensity F y h := by
      rw [dswDensity_eq_smallPrimes]
      refine Finset.prod_nonneg fun P hP => ?_
      have hP' := OddTwin.AsymmetricRough.mem_smallPrimes.mp hP
      have hqP : (3 : ℝ) ≤ q ^ P.natDegree := hq3.trans (le_self_pow₀ (by linarith) hP'.2.1.natDegree_pos.ne')
      rw [sub_nonneg, div_le_one (by linarith)]
      split_ifs <;> linarith
    positivity
  have hslice_bd : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2,
      ‖((g ((d₁ : ℝ) / (n : ℝ)) * f ((d₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          ∑ A₀ : OddTwin.M F (n - d₁), ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F (n - d₂),
            if A₀.val ∣ J'.val * C'.val - h ∧ dswRough F y ((J'.val * C'.val - h) * (J'.val * C'.val)) then
              (OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ)
            else 0‖ ≤ B_slice := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨hd₁r, hd₁J⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨hd₂r, hd₂I⟩ := Finset.mem_filter.mp hd₂
    have hd₁_le : d₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁r)
    have hd₂_le : d₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂r)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hgf1 : |g ((d₁ : ℝ) / (n : ℝ))| * |f ((d₂ : ℝ) / (n : ℝ))| ≤ 1 :=
      (mul_le_mul (hg _ hd₁J) (hf _ hd₂I) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hgf1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    -- Apply rational `hM` directly at `u = d₂/n`, `v = d₁/n`!
    have hRat_u : uLo ≤ (d₂ : ℚ) / (n : ℚ) ∧ (d₂ : ℚ) / (n : ℚ) ≤ uHi := by
      have ⟨h1, h2⟩ := hI _ hd₂I
      constructor
      · rw [← Rat.cast_le (K := ℝ)]; push_cast; exact h1
      · rw [← Rat.cast_le (K := ℝ)]; push_cast; exact h2
    have hRat_v : vLo ≤ (d₁ : ℚ) / (n : ℚ) ∧ (d₁ : ℚ) / (n : ℚ) ≤ vHi := by
      have ⟨h1, h2⟩ := hJ _ hd₁J
      constructor
      · rw [← Rat.cast_le (K := ℝ)]; push_cast; exact h1
      · rw [← Rat.cast_le (K := ℝ)]; push_cast; exact h2
    obtain ⟨hm1Q, hm2Q, hm3Q, hm4Q⟩ := hM _ _ hRat_u.1 hRat_u.2 hRat_v.1 hRat_v.2
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hm1R : δ' * (n : ℝ) ≤ 2 * (d₁ : ℝ) + 3 * (d₂ : ℝ) - 2 * (n : ℝ) := by
      have h1 : (δ : ℝ) ≤ 2 * ((d₁ : ℝ) / (n : ℝ)) + 3 * ((d₂ : ℝ) / (n : ℝ)) - 2 := by
        have hq := (Rat.cast_le (K := ℝ)).mpr hm1Q; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right (hδ'_leδ.trans h1) hnR_pos.le
      have h3 : (2 * ((d₁ : ℝ) / (n : ℝ)) + 3 * ((d₂ : ℝ) / (n : ℝ)) - 2) * (n : ℝ) =
          2 * (d₁ : ℝ) + 3 * (d₂ : ℝ) - 2 * (n : ℝ) := by field_simp
      linarith
    have hm2R : δ' * (n : ℝ) ≤ 4 * (d₁ : ℝ) + 3 * (d₂ : ℝ) - 3 * (n : ℝ) := by
      have h1 : (δ : ℝ) ≤ 4 * ((d₁ : ℝ) / (n : ℝ)) + 3 * ((d₂ : ℝ) / (n : ℝ)) - 3 := by
        have hq := (Rat.cast_le (K := ℝ)).mpr hm2Q; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right (hδ'_leδ.trans h1) hnR_pos.le
      have h3 : (4 * ((d₁ : ℝ) / (n : ℝ)) + 3 * ((d₂ : ℝ) / (n : ℝ)) - 3) * (n : ℝ) =
          4 * (d₁ : ℝ) + 3 * (d₂ : ℝ) - 3 * (n : ℝ) := by field_simp
      linarith
    have hm3R : δ' * (n : ℝ) ≤ 9 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - 5 * (n : ℝ) := by
      have h1 : (δ : ℝ) ≤ 9 * ((d₁ : ℝ) / (n : ℝ)) + 2 * ((d₂ : ℝ) / (n : ℝ)) - 5 := by
        have hq := (Rat.cast_le (K := ℝ)).mpr hm3Q; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right (hδ'_leδ.trans h1) hnR_pos.le
      have h3 : (9 * ((d₁ : ℝ) / (n : ℝ)) + 2 * ((d₂ : ℝ) / (n : ℝ)) - 5) * (n : ℝ) =
          9 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - 5 * (n : ℝ) := by field_simp
      linarith
    have hm4R : δ' * (n : ℝ) ≤ (n : ℝ) - 3 * (d₁ : ℝ) + 2 * (d₂ : ℝ) := by
      have h1 : (δ : ℝ) ≤ 1 - 3 * ((d₁ : ℝ) / (n : ℝ)) + 2 * ((d₂ : ℝ) / (n : ℝ)) := by
        have hq := (Rat.cast_le (K := ℝ)).mpr hm4Q; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right (hδ'_leδ.trans h1) hnR_pos.le
      have h3 : (1 - 3 * ((d₁ : ℝ) / (n : ℝ)) + 2 * ((d₂ : ℝ) / (n : ℝ))) * (n : ℝ) =
          (n : ℝ) - 3 * (d₁ : ℝ) + 2 * (d₂ : ℝ) := by field_simp
      linarith
    have hd₁_hi : (d₁ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
      have hv34 : (vHi : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast hvHi
      norm_num at hv34
      have h1 : (d₁ : ℝ) / (n : ℝ) ≤ (3 / 4 : ℝ) := (hJ _ hd₁J).2.trans hv34
      exact (div_le_iff₀ hnR_pos).mp h1
    have hd₂_hi : (d₂ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
      have hu34 : (uHi : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast huHi
      norm_num at hu34
      have h1 : (d₂ : ℝ) / (n : ℝ) ≤ (3 / 4 : ℝ) := (hI _ hd₂I).2.trans hu34
      exact (div_le_iff₀ hnR_pos).mp h1
    have hd₁_lo : (7 / 18 : ℝ) * (n : ℝ) ≤ (d₁ : ℝ) := by linarith
    have hd₂_lo : (1 / 6 : ℝ) * (n : ℝ) ≤ (d₂ : ℝ) := by linarith
    -- Decompose `S_orig` into the 3 pieces: `drop_squareful_error`, `fixed_deg_unsigned_tail_bound`, `hsig_main`!
    let R₀ := n - d₁
    let c₀ := n - d₂
    let S_orig : ℂ := ∑ A₀ : OddTwin.M F R₀, ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F c₀,
      if A₀.val ∣ J'.val * C'.val - h ∧ dswRough F y ((J'.val * C'.val - h) * (J'.val * C'.val)) then
        (OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ) else 0
    let S_good : ℂ := ∑ A₀ ∈ A0Good F R₀ y h, ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F c₀,
      if A₀.val ∣ J'.val * C'.val - h ∧ (∀ P ∈ OddTwin.AsymmetricRough.smallPrimes (F := F) y, ¬ badAt h (J', C') P) then
        (OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good F R₀ y h, ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F c₀,
      if A₀.val ∣ J'.val * C'.val - h then
        ((OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ)) *
          (Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C') : ℂ) else 0
    have htri : ‖S_orig‖ ≤ ‖S_orig - S_good‖ + ‖S_good - S_upper‖ + ‖S_upper‖ := by
      have h1 : S_orig = (S_orig - S_good) + (S_good - S_upper) + S_upper := by ring
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      drop_squareful_error hd₁_le hd₂_le ha_ne hh.1 hh_dswV hCdiv hε₁_pos.le hdiv
    have hP2_le : ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good F R₀ y h, ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F c₀,
          if A₀.val ∣ J'.val * C'.val - h then
            Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C') -
              Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd (F := F) y (badAt h) (J', C')
          else 0 := by
      have hdiff_eq : S_good - S_upper =
          ∑ A₀ ∈ A0Good F R₀ y h, ∑ J' : OddTwin.M F d₂, ∑ C' : OddTwin.M F c₀,
            if A₀.val ∣ J'.val * C'.val - h then
              ((OddTwin.moebius F A₀.val : ℂ) * (OddTwin.moebius F C'.val : ℂ)) *
                ((Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd (F := F) y (badAt h) (J', C') -
                  Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C') : ℝ) : ℂ)
            else 0 := by
        dsimp only [S_good, S_upper]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A₀ _ => Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun C' _ => ?_
        by_cases hA : A₀.val ∣ J'.val * C'.val - h
        · unfold Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd
          by_cases hno : ∀ P ∈ OddTwin.AsymmetricRough.smallPrimes (F := F) y, ¬ badAt h (J', C') P
          · rw [ite_eq_left ⟨hA, hno⟩, ite_eq_left hA, ite_eq_left hA, ite_eq_left hno,
              Complex.ofReal_sub, Complex.ofReal_one]; ring
          · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_left hA, ite_eq_left hA, ite_eq_right hno,
              Complex.ofReal_sub, Complex.ofReal_zero]; ring
        · rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hA, ite_eq_right hA, sub_zero]
      rw [hdiff_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J' _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun C' _ => ?_)))
      by_cases hA : A₀.val ∣ J'.val * C'.val - h
      · rw [ite_eq_left hA, ite_eq_left hA, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hmuA : ‖(OddTwin.moebius F A₀.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree A₀.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        have hmuC : ‖(OddTwin.moebius F C'.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree C'.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        have hnn : 0 ≤ Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C') -
            Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd (F := F) y (badAt h) (J', C') :=
          (Conjectures.Goldbach.DswProp26Sieve.eventUpperInd_bounds (F := F) y K_sieve (badAt h) (J', C')).1
        have habs : |Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd (F := F) y (badAt h) (J', C') -
              Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C')| =
            Conjectures.Goldbach.DswProp26Sieve.eventUpperInd (F := F) y K_sieve (badAt h) (J', C') -
              Conjectures.Goldbach.DswProp26Sieve.eventAvoidInd (F := F) y (badAt h) (J', C') := by
          rw [abs_sub_comm, abs_of_nonneg hnn]
        rw [habs]
        have hmu1 : ‖(OddTwin.moebius F A₀.val : ℂ)‖ * ‖(OddTwin.moebius F C'.val : ℂ)‖ ≤ 1 :=
          (mul_le_mul hmuA hmuC (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
        exact (mul_le_mul_of_nonneg_right hmu1 hnn).trans_eq (one_mul _)
      · rw [ite_eq_right hA, ite_eq_right hA, norm_zero]
    have hR₀_y : Fintype.card F + 46 * y ≤ n - d₁ := by
      have hqR : (Fintype.card F : ℝ) ≤ (n : ℝ) / 40000 := by
        have : (40000 : ℝ) * (Fintype.card F : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 40000 * Fintype.card F ≤ n by omega)
        linarith
      have hκn : κ * (n : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hκ_le1.le hnR_pos.le
      have hcast : ((n - d₁ : ℕ) : ℝ) = (n : ℝ) - (d₁ : ℝ) := Nat.cast_sub hd₁_le
      exact_mod_cast (show ((Fintype.card F + 46 * y : ℕ) : ℝ) ≤ ((n - d₁ : ℕ) : ℝ) by push_cast; linarith)
    have hD_d₁ : D_max ≤ d₁ := by exact_mod_cast (show (D_max : ℝ) ≤ (d₁ : ℝ) by linarith)
    have hD_d₂ : D_max ≤ d₂ := by exact_mod_cast (show (D_max : ℝ) ≤ (d₂ : ℝ) by linarith)
    have hD_c₀ : D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      exact_mod_cast (show (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by linarith)
    have hgap_le_n : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
    have hgap_c₀ : gap ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      exact_mod_cast (show (gap : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by linarith)
    have hgap_d₂ : gap ≤ d₂ := by exact_mod_cast (show (gap : ℝ) ≤ (d₂ : ℝ) by linarith)
    have hgap_d₁ : gap ≤ d₁ := by exact_mod_cast (show (gap : ℝ) ≤ (d₁ : ℝ) by linarith)
    have hgap_R₀ : (n - d₁) + gap ≤ n := by omega
    have hgap_half : (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap) := by
      rw [Nat.sub_sub_self hd₁_le]
      have hR : ((n - d₁ : ℕ) : ℝ) + (D_max : ℝ) ≤ 2 * ((d₁ : ℝ) - (gap : ℝ)) := by
        rw [Nat.cast_sub hd₁_le]; linarith
      exact_mod_cast (show (((n - d₁) + D_max : ℕ) : ℝ) ≤ ((2 * (d₁ - gap) : ℕ) : ℝ) by
        push_cast [Nat.cast_sub hgap_d₁]; linarith)
    have hP2 : ‖S_good - S_upper‖ ≤
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity F y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) :=
      hP2_le.trans (fixed_deg_unsigned_tail_bound hq3_nat hψ hd₁_le hd₂_le hK10 (le_refl _) hR₀_y
        hD_d₂ hD_c₀ hD_d₁ hgap_c₀ hgap_d₂ hgap_R₀ hgap_half hCdiv hε₁_pos.le hdiv)
    have hδn_10 : δ' * (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ'_le10 hnR_pos.le
    have hSc : S_cut + D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      exact_mod_cast (show ((S_cut + D_max : ℕ) : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hM1 : 2 * n + 5 * D_max + Δ ≤ 2 * d₁ + 3 * d₂ := by
      exact_mod_cast (show ((2 * n + 5 * D_max + Δ : ℕ) : ℝ) ≤ ((2 * d₁ + 3 * d₂ : ℕ) : ℝ) by
        push_cast; linarith [hDmax_δ, hΔ_le, hm1R])
    have hM2 : 3 * n + 9 * D_max + Δ ≤ 4 * d₁ + 3 * d₂ := by
      exact_mod_cast (show ((3 * n + 9 * D_max + Δ : ℕ) : ℝ) ≤ ((4 * d₁ + 3 * d₂ : ℕ) : ℝ) by
        push_cast; linarith [hDmax_δ, hΔ_le, hm2R])
    have hM3 : 5 * n + 19 * D_max + Δ ≤ 9 * d₁ + 2 * d₂ := by
      exact_mod_cast (show ((5 * n + 19 * D_max + Δ : ℕ) : ℝ) ≤ ((9 * d₁ + 2 * d₂ : ℕ) : ℝ) by
        push_cast; linarith [hDmax_δ, hΔ_le, hm3R])
    have hM4 : 3 * d₁ + Δ ≤ n + 2 * d₂ := by
      exact_mod_cast (show ((3 * d₁ + Δ : ℕ) : ℝ) ≤ ((n + 2 * d₂ : ℕ) : ℝ) by
        push_cast; linarith [hΔ_le, hm4R])
    have hΔ_c₀ : Δ + D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      exact_mod_cast (show ((Δ + D_max : ℕ) : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
      hsig_main hq3_nat hψ hd₁_le hd₂_le (le_refl _) hD_d₁ hD_d₂ hD_c₀ hΔ100 hSΔ hSc hM1 hM2 hM3 hM4 hΔ_c₀ hK_hb_ok ha_ne hh_dswV
    change ‖S_orig‖ ≤ B_slice
    dsimp only [B_slice]
    linarith only [htri, hP1, hP2, hP3]
  -- Sum over `D1 × D2` (`≤ (n + 1)^2 * B_slice ≤ ε_emp * q^n * (y + 1)^2 * dswDensity / n^2`)!
  have hD1_card : (D1.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
  have hD2_card : (D2.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
  have hsum_le :
      |AsymmetricRough.pairSum n y y slope h
        (fun X Y => ZRawType n J g (AsymmetricRough.factorDegreeType X) *
          ZRawType n I f (AsymmetricRough.factorDegreeType Y))| ≤
        ((n : ℝ) + 1) ^ 2 * B_slice := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hpair_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d₁ ∈ D1, ‖∑ d₂ ∈ D2, _‖
        ≤ ∑ d₁ ∈ D1, ∑ d₂ ∈ D2, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ D1, ∑ _d₂ ∈ D2, B_slice := Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hslice_bd d₁ hd₁ d₂ hd₂
      _ = (D1.card : ℝ) * ((D2.card : ℝ) * B_slice) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * B_slice) :=
          mul_le_mul hD1_card (mul_le_mul_of_nonneg_right hD2_card hB_nn) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * B_slice := by ring
  -- Lower bound on RHS (`dswDensity ≥ (1/3)^(q+3) / (y+1)^3` via `dswDensity_ge_inv_three_pow`!)
  have hRHS_lb : η_target * q ^ n / ((n : ℝ) + 1) ^ 5 ≤
      (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    have hdens_lb : (1 / 3 : ℝ) ^ (Fintype.card F + 3) / ((y : ℝ) + 1) ^ 3 ≤ dswDensity F y h := by
      rw [dswDensity_eq_smallPrimes]; exact Conjectures.Goldbach.DswProp26Sieve.density_lower_bound hq3_nat y h
    have hy1_le : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show y + 1 ≤ n + 1 by omega)
    have hn_le1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hden : (n : ℝ) ^ 2 * ((y : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 5 := by
      have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le1 2
      have h2 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 5 :=
        pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 5)
      calc
        (n : ℝ) ^ 2 * ((y : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) :=
          mul_le_mul h1 hy1_le (by positivity) (by positivity)
        _ = ((n : ℝ) + 1) ^ 3 := by ring
        _ ≤ ((n : ℝ) + 1) ^ 5 := h2
    calc
      η_target * q ^ n / ((n : ℝ) + 1) ^ 5
        = ((ε_emp / 4) * q ^ n * (1 / 3 : ℝ) ^ (Fintype.card F + 3)) / ((n : ℝ) + 1) ^ 5 := by
          dsimp only [η_target]; ring
      _ ≤ ((ε_emp / 4) * q ^ n * (1 / 3 : ℝ) ^ (Fintype.card F + 3)) / ((n : ℝ) ^ 2 * ((y : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * ((1 / 3 : ℝ) ^ (Fintype.card F + 3) / ((y : ℝ) + 1) ^ 3) / (n : ℝ) ^ 2 := by
          have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hy1, hn0]
      _ ≤ (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
          gcongr
  -- Bound the 4 quarters of `((n + 1)^2 * B_slice)` each by `(ε_emp / 4) * ...`!
  have hQ1 : ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) ≤
      (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) ≤ q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ)))) := by
      have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy_le_n
      have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) = q ^ (2 * ε₁ * (n : ℝ) + ((n : ℝ) - (y : ℝ))) := by
        rw [← Real.rpow_natCast q (n - y), hcast, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((κ / 2) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((κ / 2) * (n : ℝ))) = q ^ (1 + -((κ / 2) * (n : ℝ))) := by
          rw [show q * q ^ (-((κ / 2) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((κ / 2) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hε1 : ε₁ * (n : ℝ) ≤ (κ / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
      linarith only [hε1, hy_ge]
    have hn4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith
    have hdecay := hN1 n hn_N1
    calc
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) * ((n : ℝ) + 1) ^ 5
        = Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 4) * (q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) := by ring
      _ ≤ Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * (4 * ((n : ℝ) + 1)) * (q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn4 (by positivity)) hpow (by positivity) (by positivity)
      _ = (4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((κ / 2) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hQ2 : ((n : ℝ) + 1) ^ 2 *
        (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity F y h / ((y : ℝ) + 1) ^ 2) ≤
      (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    have hdens_nn : 0 ≤ dswDensity F y h := by
      rw [dswDensity_eq_smallPrimes]
      refine Finset.prod_nonneg fun P hP => ?_
      have hP' := OddTwin.AsymmetricRough.mem_smallPrimes.mp hP
      have hqP : (3 : ℝ) ≤ q ^ P.natDegree := hq3.trans (le_self_pow₀ (by linarith) hP'.2.1.natDegree_pos.ne')
      rw [sub_nonneg, div_le_one (by linarith)]; split_ifs <;> linarith
    have hratio : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4 ≤ 4 / κ ^ 4 := by
      have hy1_ge : κ * (n : ℝ) ≤ (y : ℝ) + 1 := by linarith
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        linarith
      have hnum : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by
        have h1 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn1_le 2
        calc ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = 4 * (n : ℝ) ^ 4 := by ring
      have hden : (κ * (n : ℝ)) ^ 4 ≤ ((y : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hy1_ge 4
      calc
        ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4
          ≤ (4 * (n : ℝ) ^ 4) / (κ * (n : ℝ)) ^ 4 := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 / κ ^ 4 := by
            have hκ4 : κ ^ 4 ≠ 0 := by positivity
            have hn4 : (n : ℝ) ^ 4 ≠ 0 := by positivity
            rw [mul_pow, div_eq_div_iff (mul_ne_zero hκ4 hn4) hκ4]; ring
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    calc
      ((n : ℝ) + 1) ^ 2 *
          (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity F y h / ((y : ℝ) + 1) ^ 2) *
          (n : ℝ) ^ 2
        = (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4)) *
            (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h) := by
              have hy2 : ((y : ℝ) + 1) ^ 2 ≠ 0 := by positivity
              have hdiv : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4 * ((y : ℝ) + 1) ^ 2 =
                  ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 2 := by
                rw [show ((y : ℝ) + 1) ^ 4 = ((y : ℝ) + 1) ^ 2 * ((y : ℝ) + 1) ^ 2 by ring,
                  div_mul_eq_mul_div, mul_div_mul_right _ _ hy2]
              calc
                _ = (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) *
                      (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 2) *
                      (q ^ n * dswDensity F y h) := by ring
                _ = (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) *
                      (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4 * ((y : ℝ) + 1) ^ 2) *
                      (q ^ n * dswDensity F y h) := by rw [hdiv]
                _ = _ := by ring
      _ ≤ (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)) *
            (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
      _ ≤ (ε_emp / 4) * (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h) :=
          mul_le_mul_of_nonneg_right h4K_tail (by positivity)
      _ = (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h := by ring
  have hQ3 : ((n : ℝ) + 1) ^ 2 *
        (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) ≤
      (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) ≤
        q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) := by
      have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) =
          q ^ (2 * ε₁ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (gap : ℤ) : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast q _, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((1 / 800 : ℝ) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) = q ^ (1 + -((1 / 800 : ℝ) * (n : ℝ))) := by
          rw [show q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hε1 : ε₁ * (n : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
      have hgap_ge : (n : ℝ) / 400 - 1 ≤ (gap : ℝ) := by
        have h1 : n < (gap + 1) * 400 := by dsimp only [gap]; omega
        have h2 : (n : ℝ) < ((gap : ℝ) + 1) * 400 := by exact_mod_cast h1
        linarith
      push_cast; linarith only [hε1, hDmax_4k, hgap_ge]
    have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show y + 1 ≤ n + 1 by omega)
    have hdecay := hN2 n hn_N2
    calc
      ((n : ℝ) + 1) ^ 2 * (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) * ((n : ℝ) + 1) ^ 5
        = 4 * Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * ((y : ℝ) + 1) *
            (q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) := by ring
      _ ≤ 4 * Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 1) *
            (q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hyn (by positivity)) hpow (by positivity) (by positivity)
      _ = (4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hQ4 : ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) ≤
      (ε_emp / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) ≤
        q ^ n * (q * q ^ (-((δ' / 800) * (n : ℝ)))) := by
      have h1 : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) =
          q ^ (ε₀ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ) : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast q _, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((δ' / 800) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((δ' / 800) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((δ' / 800) * (n : ℝ))) = q ^ (1 + -((δ' / 800) * (n : ℝ))) := by
          rw [show q * q ^ (-((δ' / 800) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((δ' / 800) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hS_ge : (δ' / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
      have hmin_ge : (δ' / 400) * (n : ℝ) - 1 ≤ ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
        rw [Nat.cast_min]
        refine le_min (by linarith) ?_
        have hnat : ((Δ - 4 * S_cut) / 96) * 96 + 95 ≥ Δ - 4 * S_cut := by omega
        have hR : (((Δ - 4 * S_cut) / 96 : ℕ) : ℝ) * 96 + 95 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
        have hcast : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hcast] at hR
        linarith only [hR, hΔ_ge, hS_le, hδn_ge, hq3]
      have hmin_int : ((min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) : ℤ) : ℝ) =
          ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
        have hZ : min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) =
            ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℤ) := by omega
        rw [hZ, Int.cast_natCast]
      rw [Int.cast_sub, hmin_int, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      dsimp only [ε₀]
      linarith only [hDmax_δ, hmin_ge, hδn_ge, hq3]
    have hdecay := hN3 n hn_N3
    calc
      ((n : ℝ) + 1) ^ 2 *
          (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) * ((n : ℝ) + 1) ^ 5
        = Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) *
            (q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by
              rw [show 2 * K_hb + 8 = 2 + (2 * K_hb + 1) + 5 by omega, pow_add, pow_add]; ring
      _ ≤ Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * (q ^ n * (q * q ^ (-((δ' / 800) * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Csig * q * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * q ^ (-((δ' / 800) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hpair_bd :
      |AsymmetricRough.pairSum n y y slope h
        (fun X Y => ZRawType n J g (AsymmetricRough.factorDegreeType X) *
          ZRawType n I f (AsymmetricRough.factorDegreeType Y))| ≤
        ε_emp * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by
    refine hsum_le.trans ?_
    dsimp only [B_slice]
    rw [mul_add, mul_add, mul_add]
    have h4 : 4 * (ε_emp / 4 * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2) =
        ε_emp * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity F y h / (n : ℝ) ^ 2 := by ring
    linarith only [hQ1, hQ2, hQ3, hQ4, h4]
  -- Convert `dswDensity F y h` to `roughDensity F y h` and cancel `n^2 / (q^n * singularSeries F h)`!
  have hdens_eq : dswDensity F y h = roughDensity F y h := by
    rw [dswDensity_eq_smallPrimes]
    unfold roughDensity
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext P
    simp only [OddTwin.AsymmetricRough.mem_smallPrimes, DswCubicOT.AsymmetricRough.mem_smallPrimes]
  have hdens_bd := roughDensity_le_const_mul_singularSeries hq3_nat hκ_pos (by linarith) hn_pos hh hsmall
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  unfold empiricalPairMeasure
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F h))]
  calc
    (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) *
        |AsymmetricRough.pairSum n y y slope h _|
      ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) *
          (ε_emp * q ^ n * ((y : ℝ) + 1) ^ 2 * roughDensity F y h / (n : ℝ) ^ 2) := by
        rw [← hdens_eq]
        exact mul_le_mul_of_nonneg_left hpair_bd (by positivity)
    _ ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) *
          (ε_emp * q ^ n * ((y : ℝ) + 1) ^ 2 *
            (C_dens * singularSeries F h / ((y : ℝ) + 1) ^ 2) / (n : ℝ) ^ 2) := by
        gcongr
    _ = ε_emp * C_dens := by
        have hq0 : q ^ n ≠ 0 := by positivity
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hy0 : (y : ℝ) + 1 ≠ 0 := by positivity
        have hS0 : singularSeries F h ≠ 0 := hSh_pos.ne'
        field_simp [hq0, hn0, hy0, hS0]
    _ = ε / 2 := div_mul_cancel₀ (ε / 2) hCdens_pos.ne'

end

end HalfDiagAux
