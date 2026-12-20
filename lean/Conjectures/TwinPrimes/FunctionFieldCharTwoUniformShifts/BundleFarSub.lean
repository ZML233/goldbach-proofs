import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCosets
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibre

/- FarSub -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- Coprimality criterion for `r + M * fourPowComp w` against a squarefree monic polynomial `g`
when `IsCoprime r M`: reduces to non-vanishing on roots of `g` where `M ≠ 0`. -/
lemma sum3_coprime_factor_iff {F L : Type*} [Field F] [Finite F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L]
    {r M g w : F[X]} (hcop : IsCoprime r M) (hg_mon : g.Monic) (hg_sqf : Squarefree g) :
    let ι : F →+* L := algebraMap F L
    let rootsG := (g.map ι).roots.toFinset
    let rootsG_act := rootsG.filter fun α ↦ M.eval₂ ι α ≠ 0
    IsCoprime (r + M * fourPowComp w) g ↔
      ∀ α ∈ rootsG_act, w.eval₂ ι (α ^ 2) + sqrtL (r.eval₂ ι α / M.eval₂ ι α) ≠ 0 := by
  have : CharP L 2 := charP_two_of_algebra' F
  dsimp only
  let ι : F →+* L := algebraMap F L
  obtain ⟨hsplitG, _⟩ := monic_squarefree_splits_finset (L := L) hg_mon hg_sqf
  conv_lhs => rw [isCoprime_iff_map (L := L), hsplitG, IsCoprime.prod_right_iff]
  constructor
  · intro hall α hα
    obtain ⟨hαG, hMne⟩ := Finset.mem_filter.mp hα
    have hcop_α := hall α hαG
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, eval₂_fourPowComp] at hcop_α
    intro h0; apply hcop_α
    have hsq := congrArg (· ^ 2) h0
    rw [CharTwo.add_sq, sqrtL_sq, zero_pow (by decide : 2 ≠ 0)] at hsq
    have hmul := congrArg (M.eval₂ ι α * ·) hsq
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hMne, add_comm] at hmul
    exact hmul
  · intro hall α hαG
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, eval₂_fourPowComp]
    by_cases hM0 : M.eval₂ ι α = 0
    · rw [hM0, zero_mul, add_zero]
      intro hr0
      obtain ⟨u, v, huv⟩ := hcop
      have hev := congrArg (Polynomial.eval₂ ι α) huv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hr0, hM0,
        mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
      exact zero_ne_one hev
    · have hne := hall α (Finset.mem_filter.mpr ⟨hαG, hM0⟩)
      have heq : r.eval₂ ι α + M.eval₂ ι α * (w.eval₂ ι (α ^ 2)) ^ 2 =
          M.eval₂ ι α * (w.eval₂ ι (α ^ 2) + sqrtL (r.eval₂ ι α / M.eval₂ ι α)) ^ 2 := by
        rw [CharTwo.add_sq, sqrtL_sq, mul_add, mul_div_cancel₀ _ hM0, add_comm]
      rw [heq]; exact mul_ne_zero hM0 (pow_ne_zero 2 hne)

set_option maxHeartbeats 4000000 in
/-- **Single-coset Artin–Schreier cancellation bound for Sum 3** (simultaneous `M`-twisted
freezing on `a' = r_a + d' * fourPowComp w` and `c' = r_c + b' * fourPowComp w` with
coprimality constraints `IsCoprime a' g_ad` and `IsCoprime c' g_cb`!). -/
lemma sum3_single_coset_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {m : ℕ} (hm : 1 ≤ m)
    {r_a r_c d' b' g_ad g_cb h' w0 : (GaloisField 2 a)[X]}
    (hra_mon : r_a.Monic) (hra_deg : r_a.natDegree = d'.natDegree + m)
    (hrc_mon : r_c.Monic) (hrc_deg : r_c.natDegree = b'.natDegree + m)
    (hd'_mon : d'.Monic) (hb'_mon : b'.Monic)
    (hcop_ad : IsCoprime r_a d') (hcop_cb : IsCoprime r_c b')
    (hgad_mon : g_ad.Monic) (hgad_sqf : Squarefree g_ad)
    (hgcb_mon : g_cb.Monic) (hgcb_sqf : Squarefree g_cb)
    (hcross : r_a * b' + r_c * d' = h')
    (hQu_a_ne : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0)
    (hQu_c_ne : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0)
    {e_inf D' : ℕ}
    (heinf_a : (if Even (r_a.natDegree - d'.natDegree) then
        (r_a.natDegree + d'.natDegree) / 2 - 1 -
          (evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)).natDegree + 1
        else 0) ≤ e_inf)
    (heinf_c : (if Even (r_c.natDegree - b'.natDegree) then
        (r_c.natDegree + b'.natDegree) / 2 - 1 -
          (evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)).natDegree + 1
        else 0) ≤ e_inf)
    (hD'_pos : 1 ≤ D')
    (hw0 : w0.degree < (((m + 3) / 4 : ℕ) : WithBot ℕ))
    (hsum_D :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_a := Q_sqf_a / g_a
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      let Q_fr := Q_bad_a * Q_bad_c
      let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
      D' - 1 ≤ (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) :
    let F := GaloisField 2 a
    let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
    let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
    let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
    let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
    let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
    let g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
    let Q_good_a := Q_sqf_a / g_a
    let Q_good_c := Q_sqf_c / g_c
    let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
    let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
    let Q_fr := Q_bad_a * Q_bad_c
    ∃ K : ℕ, K ≤ Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ∧
      |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then
            (moebius a' : ℝ) * (moebius c' : ℝ)
          else 0)| ≤
        (∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D' : ℝ) + 1) / 2) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_good_a := Q_sqf_a / g_a
  set Q_good_c := Q_sqf_c / g_c
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  have hQfr_mon : Q_fr.Monic := by
    have h1 : Q_bad_a.Monic := (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.2.1
    have h2 : Q_bad_c.Monic := (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.2.1
    exact h1.mul h2
  have hQgood_a_mon : Q_good_a.Monic := (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.1
  have hQgood_c_mon : Q_good_c.Monic := (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.1
  have hd_sub_a : r_a.natDegree - d'.natDegree = m := by omega
  have hd_sub_c : r_c.natDegree - b'.natDegree = m := by omega
  -- Case 1: coprimality with `Q_bad_a(X^2)` or `Q_bad_c(X^2)` fails at `w0` -> entire coset sum is 0!
  by_cases hcop0_a : IsCoprime (r_a + d' * fourPowComp w0) (Q_bad_a.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only; split_ifs
      · rw [moebius_M_twisted_eq_zero_of_not_coprime_Qbad hd'_mon hcop_ad hQu_a_ne (dvd_mul_right _ _) hcop0_a]
        simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  by_cases hcop0_c : IsCoprime (r_c + b' * fourPowComp w0) (Q_bad_c.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only; split_ifs
      · rw [moebius_M_twisted_eq_zero_of_not_coprime_Qbad hb'_mon hcop_cb hQu_c_ne (dvd_mul_left _ _) hcop0_c]
        simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  -- Apply equivariant `M`-twisted freezing to BOTH `a'` and `c'`!
  have hfr_a := moebius_M_twisted_subfibre_eq_psi2_equivariant (L := L) hcard hra_mon hd'_mon hcop_ad
    (by omega) hQu_a_ne (dvd_mul_right Q_bad_a Q_bad_c) (by rwa [hd_sub_a]) hcop0_a
  have hfr_c := moebius_M_twisted_subfibre_eq_psi2_equivariant (L := L) hcard hrc_mon hb'_mon hcop_cb
    (by omega) hQu_c_ne (dvd_mul_left Q_bad_c Q_bad_a) (by rwa [hd_sub_c]) hcop0_c
  rcases hfr_a with ⟨ε_a, γ_a, u_a, hε_a, ⟨hsplitGa, hGacard⟩, hd'_ne_Ga, hu_a_sq, hγ_a_iff, hu_a_frob, hγ_a_frob, hsub_a⟩
  rcases hfr_c with ⟨ε_c, γ_c, u_c, hε_c, ⟨hsplitGc, hGccard⟩, hb'_ne_Gc, hu_c_sq, _, hu_c_frob, hγ_c_frob, hsub_c⟩
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGc := (Q_good_c.map ι).roots.toFinset
  set rootsGad := (g_ad.map ι).roots.toFinset
  set rootsGcb := (g_cb.map ι).roots.toFinset
  have hGad_card : rootsGad.card = g_ad.natDegree :=
    (monic_squarefree_splits_finset (L := L) hgad_mon hgad_sqf).2
  have hGcb_card : rootsGcb.card = g_cb.natDegree :=
    (monic_squarefree_splits_finset (L := L) hgcb_mon hgcb_sqf).2
  set rootsGad_act := rootsGad.filter fun α ↦ d'.eval₂ ι α ≠ 0
  set rootsGcb_act := rootsGcb.filter fun α ↦ b'.eval₂ ι α ≠ 0
  let u_ad : L → L := fun α ↦ sqrtL (r_a.eval₂ ι α / d'.eval₂ ι α)
  let u_cb : L → L := fun α ↦ sqrtL (r_c.eval₂ ι α / b'.eval₂ ι α)
  have hu_ad_frob : ∀ α : L, (u_ad α) ^ (2 ^ a) = u_ad (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq, div_pow,
      eval₂_pow_two_pow hcard, eval₂_pow_two_pow hcard]
  have hu_cb_frob : ∀ α : L, (u_cb α) ^ (2 ^ a) = u_cb (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq, div_pow,
      eval₂_pow_two_pow hcard, eval₂_pow_two_pow hcard]
  -- Split all 4 root sets into fixed (`Q_fr = 0`) vs free (`Q_fr ≠ 0`)!
  set rootsGa_fix := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0
  set rootsGa_free := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  set rootsGc_fix := rootsGc.filter fun β ↦ Q_fr.eval₂ ι β = 0
  set rootsGc_free := rootsGc.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  set rootsGad_fix := rootsGad_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) = 0
  set rootsGad_free := rootsGad_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) ≠ 0
  set rootsGcb_fix := rootsGcb_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) = 0
  set rootsGcb_free := rootsGcb_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) ≠ 0
  have hsum_D' : Q_fr.natDegree + e_inf + D' = (m + 3) / 4 := hsum_D
  have hV_deg_a : ∀ v : F[X], v.degree < (D' : ℕ) →
      (Q_fr * v).degree < ((((r_a.natDegree - d'.natDegree + 3) / 4 -
        (if Even (r_a.natDegree - d'.natDegree) then
          (r_a.natDegree + d'.natDegree) / 2 - 1 - Q_u_a.natDegree + 1 else 0) : ℕ) : WithBot ℕ)) := by
    intro v hv
    rw [← hd_sub_a] at hsum_D'
    exact lt_of_lt_of_le (degree_mul_lt_of_monic' hQfr_mon hv) (Nat.cast_le.mpr (by omega))
  have hV_deg_c : ∀ v : F[X], v.degree < (D' : ℕ) →
      (Q_fr * v).degree < ((((r_c.natDegree - b'.natDegree + 3) / 4 -
        (if Even (r_c.natDegree - b'.natDegree) then
          (r_c.natDegree + b'.natDegree) / 2 - 1 - Q_u_c.natDegree + 1 else 0) : ℕ) : WithBot ℕ)) := by
    intro v hv
    rw [← hd_sub_c] at hsum_D'
    exact lt_of_lt_of_le (degree_mul_lt_of_monic' hQfr_mon hv) (Nat.cast_le.mpr (by omega))
  -- Case 2: some fixed pole vanishes at `w0` -> entire coset sum is 0!
  by_cases hfix_ne :
      (∀ β ∈ rootsGa_fix, w0.eval₂ ι β + u_a β ≠ 0) ∧
      (∀ β ∈ rootsGc_fix, w0.eval₂ ι β + u_c β ≠ 0) ∧
      (∀ α ∈ rootsGad_fix, w0.eval₂ ι (α ^ 2) + u_ad α ≠ 0) ∧
      (∀ α ∈ rootsGcb_fix, w0.eval₂ ι (α ^ 2) + u_cb α ≠ 0)
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_deg : v.degree < (D' : ℕ) := (finite_degree_lt (F := F) D').mem_toFinset.mp hv
      dsimp only
      split_ifs with hcop_ac
      · have hnotboth : ¬ ((r_a + d' * fourPowComp (w0 + Q_fr * v)).Separable ∧
            (r_c + b' * fourPowComp (w0 + Q_fr * v)).Separable) := by
          rintro ⟨hsa, hsc⟩
          apply hfix_ne
          refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
          · obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
            have hne := (hsub_a v (hV_deg_a v hv_deg)).2.1.mp hsa β hβG
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
            have hne := (hsub_c v (hV_deg_c v hv_deg)).2.1.mp hsc β hβG
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hαA, hQ0⟩ := Finset.mem_filter.mp hα
            have hne := (sum3_coprime_factor_iff (L := L) hcop_ad hgad_mon hgad_sqf).mp hcop_ac.1 α hαA
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hαB, hQ0⟩ := Finset.mem_filter.mp hα
            have hne := (sum3_coprime_factor_iff (L := L) hcop_cb hgcb_mon hgcb_sqf).mp hcop_ac.2 α hαB
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
        by_cases hsa : (r_a + d' * fourPowComp (w0 + Q_fr * v)).Separable
        · have hnotc : ¬ (r_c + b' * fourPowComp (w0 + Q_fr * v)).Separable := fun hsc ↦ hnotboth ⟨hsa, hsc⟩
          rw [moebius_eq_zero_of_not_separable hnotc]; simp
        · rw [moebius_eq_zero_of_not_separable hsa]; simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  -- Pull fixed-pole sums `fixedSum_a, fixedSum_c` into `F`!
  set fixedSum_a : L := ∑ β ∈ rootsGa_fix, γ_a β / (w0.eval₂ ι β + u_a β)
  set fixedSum_c : L := ∑ β ∈ rootsGc_fix, γ_c β / (w0.eval₂ ι β + u_c β)
  have hfix_a_inF : ∃ c_fa : F, ι c_fa = fixedSum_a := by
    apply exists_algebraMap_of_pow_two_pow_eq' hcard
    rw [show fixedSum_a = ∑ β ∈ rootsGa_fix, γ_a β / (w0.eval₂ ι β + u_a β) from rfl,
      sum_pow_two_pow]
    refine Finset.sum_bij (fun β _ ↦ β ^ (2 ^ a)) ?_ ?_ ?_ ?_
    · intro β hβ
      obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard, hQ0, zero_pow (by positivity)]
    · intro _ _ _ _ he; exact pow_two_pow_injective_of_charTwo (F := F) (L := L) a he
    · intro β hβ
      have hbij := Finite.injective_iff_bijective.mp
        (show Function.Injective (fun x : {x // x ∈ rootsGa_fix} ↦
          (⟨x.1 ^ (2 ^ a), Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero
            (Finset.mem_filter.mp x.2).1, by rw [eval₂_pow_two_pow hcard, (Finset.mem_filter.mp x.2).2,
              zero_pow (by positivity)]⟩⟩ : {x // x ∈ rootsGa_fix})) from
          fun x y hxy ↦ Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy)))
      obtain ⟨⟨γ, hγ⟩, hγeq⟩ := hbij.2 ⟨β, hβ⟩
      exact ⟨γ, hγ, congrArg Subtype.val hγeq⟩
    · intro β hβ
      have hβG := (Finset.mem_filter.mp hβ).1
      rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, hu_a_frob β hβG, hγ_a_frob β hβG]
  have hfix_c_inF : ∃ c_fc : F, ι c_fc = fixedSum_c := by
    apply exists_algebraMap_of_pow_two_pow_eq' hcard
    rw [show fixedSum_c = ∑ β ∈ rootsGc_fix, γ_c β / (w0.eval₂ ι β + u_c β) from rfl,
      sum_pow_two_pow]
    refine Finset.sum_bij (fun β _ ↦ β ^ (2 ^ a)) ?_ ?_ ?_ ?_
    · intro β hβ
      obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard, hQ0, zero_pow (by positivity)]
    · intro _ _ _ _ he; exact pow_two_pow_injective_of_charTwo (F := F) (L := L) a he
    · intro β hβ
      have hbij := Finite.injective_iff_bijective.mp
        (show Function.Injective (fun x : {x // x ∈ rootsGc_fix} ↦
          (⟨x.1 ^ (2 ^ a), Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero
            (Finset.mem_filter.mp x.2).1, by rw [eval₂_pow_two_pow hcard, (Finset.mem_filter.mp x.2).2,
              zero_pow (by positivity)]⟩⟩ : {x // x ∈ rootsGc_fix})) from
          fun x y hxy ↦ Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy)))
      obtain ⟨⟨γ, hγ⟩, hγeq⟩ := hbij.2 ⟨β, hβ⟩
      exact ⟨γ, hγ, congrArg Subtype.val hγeq⟩
    · intro β hβ
      have hβG := (Finset.mem_filter.mp hβ).1
      rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, hu_c_frob β hβG, hγ_c_frob β hβG]
  obtain ⟨c_fa, hc_fa⟩ := hfix_a_inF
  obtain ⟨c_fc, hc_fc⟩ := hfix_c_inF
  -- Build the 4-tag free-pole index `IdxFin ⊆ Fin 4 × L`!
  let IdxFin : Finset (Fin 4 × L) :=
    (rootsGa_free.image fun β ↦ ((0 : Fin 4), β)) ∪
    ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
    ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪
     (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))))
  set K : ℕ := IdxFin.card
  let eIdx : Fin K ≃ {p : Fin 4 × L // p ∈ IdxFin} := (Fintype.equivFinOfCardEq (Fintype.card_coe IdxFin)).symm
  have hK_le : K ≤ Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree := by
    have h1 : rootsGa_free.card ≤ Q_good_a.natDegree := (Finset.card_filter_le _ _).trans_eq hGacard
    have h2 : rootsGc_free.card ≤ Q_good_c.natDegree := (Finset.card_filter_le _ _).trans_eq hGccard
    have h3 : rootsGad_free.card ≤ g_ad.natDegree :=
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq hGad_card
    have h4 : rootsGcb_free.card ≤ g_cb.natDegree :=
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq hGcb_card
    have hu1 := Finset.card_union_le (rootsGa_free.image fun β ↦ ((0 : Fin 4), β))
      ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
       ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))))
    have hu2 := Finset.card_union_le (rootsGc_free.image fun β ↦ ((1 : Fin 4), β))
      ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)))
    have hu3 := Finset.card_union_le (rootsGad_free.image fun α ↦ ((2 : Fin 4), α))
      (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))
    have hi1 : (rootsGa_free.image fun β ↦ ((0 : Fin 4), β)).card ≤ rootsGa_free.card := Finset.card_image_le
    have hi2 : (rootsGc_free.image fun β ↦ ((1 : Fin 4), β)).card ≤ rootsGc_free.card := Finset.card_image_le
    have hi3 : (rootsGad_free.image fun α ↦ ((2 : Fin 4), α)).card ≤ rootsGad_free.card := Finset.card_image_le
    have hi4 : (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)).card ≤ rootsGcb_free.card := Finset.card_image_le
    dsimp only [K, IdxFin] at hu1 ⊢; omega
  have hmem_Idx : ∀ p : Fin 4 × L, p ∈ IdxFin ↔
      (p.1 = 0 ∧ p.2 ∈ rootsGa_free) ∨ (p.1 = 1 ∧ p.2 ∈ rootsGc_free) ∨
      (p.1 = 2 ∧ p.2 ∈ rootsGad_free) ∨ (p.1 = 3 ∧ p.2 ∈ rootsGcb_free) := by
    rintro ⟨tag, x⟩
    simp only [IdxFin, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2 ▸ hy⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2 ▸ hy⟩))
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩))
  let β_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 ∨ (eIdx j).1.1 = 1 then (eIdx j).1.2 else ((eIdx j).1.2) ^ 2
  let u_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (w0.eval₂ ι (eIdx j).1.2 + u_a (eIdx j).1.2) / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then (w0.eval₂ ι (eIdx j).1.2 + u_c (eIdx j).1.2) / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 2 then (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_ad (eIdx j).1.2) / Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)
    else (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_cb (eIdx j).1.2) / Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)
  let γ_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then γ_a (eIdx j).1.2 / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then γ_c (eIdx j).1.2 / Q_fr.eval₂ ι (eIdx j).1.2
    else 0
  -- Hypothesis 1: Frobenius equivariance
  have hFrob : ∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    have hGa_frob : ∀ β ∈ rootsGa_free, β ^ (2 ^ a) ∈ rootsGa_free := fun β hβ ↦ by
      obtain ⟨hβG, hQne⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGc_frob : ∀ β ∈ rootsGc_free, β ^ (2 ^ a) ∈ rootsGc_free := fun β hβ ↦ by
      obtain ⟨hβG, hQne⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGad_frob : ∀ α ∈ rootsGad_free, α ^ (2 ^ a) ∈ rootsGad_free := fun α hα ↦ by
      obtain ⟨hαA, hQne⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαG, hdne⟩ := Finset.mem_filter.mp hαA
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hgad_mon.ne_zero hαG, ?_⟩, ?_⟩
      · rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hdne
      · rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGcb_frob : ∀ α ∈ rootsGcb_free, α ^ (2 ^ a) ∈ rootsGcb_free := fun α hα ↦ by
      obtain ⟨hαB, hQne⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαG, hbne⟩ := Finset.mem_filter.mp hαB
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hgcb_mon.ne_zero hαG, ?_⟩, ?_⟩
      · rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hbne
      · rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    let frobSub : {p : Fin 4 × L // p ∈ IdxFin} → {p : Fin 4 × L // p ∈ IdxFin} := fun x ↦
      ⟨(x.1.1, x.1.2 ^ (2 ^ a)), by
        rw [hmem_Idx]
        rcases (hmem_Idx x.1).mp x.2 with ⟨h0, hx⟩ | ⟨h1, hx⟩ | ⟨h2, hx⟩ | ⟨h3, hx⟩
        · exact Or.inl ⟨h0, hGa_frob _ hx⟩
        · exact Or.inr (Or.inl ⟨h1, hGc_frob _ hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, hGad_frob _ hx⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, hGcb_frob _ hx⟩))⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦ Subtype.ext (Prod.ext
      (congrArg (fun z ↦ z.1.1) hxy)
      (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg (fun z ↦ z.1.2) hxy)))
    let σ_sub : Equiv.Perm {p : Fin 4 × L // p ∈ IdxFin} :=
      Equiv.ofBijective frobSub (Finite.injective_iff_bijective.mp hfrob_inj)
    let σ : Equiv.Perm (Fin K) := (eIdx.trans σ_sub).trans eIdx.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eIdx (σ j) = frobSub (eIdx j) := by simp [σ, σ_sub]
    have hpow2 : ∀ z : L, (z ^ (2 ^ a)) ^ 2 = (z ^ 2) ^ (2 ^ a) := fun z ↦ by
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul]
    rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, true_or, ↓reduceIte]
      have hxG := (Finset.mem_filter.mp hx).1
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_a_frob _ hxG]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_a_frob _ hxG]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      have hxG := (Finset.mem_filter.mp hx).1
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_c_frob _ hxG]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_c_frob _ hxG]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, or_self, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_ad_frob]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_cb_frob]
  -- Hypothesis 2: Active clusters ≥ `D' - 1` (singleton `{j0}` via cross-identity `r_a * b' + r_c * d' = h'`!)
  have hAct : D' - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    refine ha₁_good.trans (Finset.card_le_card ?_)
    intro β hβ
    obtain ⟨hβ_free, hh'ne, hW2ne⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hβGa, hQne⟩ := Finset.mem_filter.mp hβ_free
    have hmem0 : ((0 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβ_free⟩)
    let j0 : Fin K := eIdx.symm ⟨((0 : Fin 4), β), hmem0⟩
    have hj0_eq : eIdx j0 = ⟨((0 : Fin 4), β), hmem0⟩ := eIdx.apply_symm_apply _
    have hj0_β : β_fn j0 = β := by simp [β_fn, hj0_eq]
    have hj0_u : u_fn j0 = (w0.eval₂ ι β + u_a β) / Q_fr.eval₂ ι β := by simp [u_fn, hj0_eq]
    have hj0_γ : γ_fn j0 = γ_a β / Q_fr.eval₂ ι β := by simp [γ_fn, hj0_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
    set clus := Finset.univ.filter (fun j : Fin K ↦ β_fn j = β ∧ u_fn j = u_fn j0)
    have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
    have hsum_single : ∑ j ∈ clus, γ_fn j = γ_fn j0 := by
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hj0_mem), Finset.sum_singleton]
      intro j hj_cl hj_not
      obtain ⟨_, hj_β, hj_u⟩ := Finset.mem_filter.mp hj_cl
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
      · exfalso; apply hj_not
        have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
        have hj_eq : j = j0 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
        exact Finset.mem_singleton.mpr hj_eq
      · exfalso
        have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
        have hβGc : β ∈ rootsGc := hval ▸ (Finset.mem_filter.mp hx).1
        have hu_eq : (w0.eval₂ ι β + u_c β) / Q_fr.eval₂ ι β = (w0.eval₂ ι β + u_a β) / Q_fr.eval₂ ι β := by
          simpa [u_fn, htag, hval, hj0_u] using hj_u
        have huc_ua : u_c β = u_a β := add_left_cancel (div_left_inj₀ hQne |>.mp hu_eq)
        have hsq_eq : r_a.eval₂ ι (sqrtL β) / d'.eval₂ ι (sqrtL β) =
            r_c.eval₂ ι (sqrtL β) / b'.eval₂ ι (sqrtL β) := by
          rw [← hu_a_sq β hβGa, ← hu_c_sq β hβGc, huc_ua]
        have hd'_ne := hd'_ne_Ga β hβGa
        have hb'_ne := hb'_ne_Gc β hβGc
        have hcross_ev := congrArg (Polynomial.eval₂ ι (sqrtL β)) hcross
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul] at hcross_ev
        have hmul_eq : r_a.eval₂ ι (sqrtL β) * b'.eval₂ ι (sqrtL β) =
            r_c.eval₂ ι (sqrtL β) * d'.eval₂ ι (sqrtL β) := by
          have := (div_eq_div_iff hd'_ne hb'_ne).mp hsq_eq
          exact this
        rw [hmul_eq, CharTwo.add_self_eq_zero] at hcross_ev
        exact hh'ne hcross_ev.symm
      · simp [γ_fn, htag]
      · simp [γ_fn, htag]
    rw [hsum_single, hj0_γ]
    have hγa_ne : γ_a β ≠ 0 := fun h0 ↦ hW2ne ((hγ_a_iff β hβGa).mp h0)
    exact div_ne_zero hγa_ne hQne
  -- PolyOf equivalence `Fin D' → F` ↔ `degree < D'`
  let polyOf : (Fin D' → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D').symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D' → F, (polyOf v).degree < (D' : ℕ) :=
    fun v ↦ Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D').symm v).2
  have hpolyOf_eval : ∀ (v : Fin D' → F) (z : L),
      (polyOf v).eval₂ ι z = ∑ i : Fin D', ι (v i) * z ^ (i : ℕ) :=
    fun v z ↦ eval₂_degreeLTEquiv_symm ι v z
  -- Good-`v` equivalence
  have hgood_iff : ∀ v : Fin D' → F,
      ((r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
       (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
       IsCoprime (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)) g_ad ∧
       IsCoprime (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)) g_cb) ↔
      (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) := fun v ↦ by
    have hc1 := sum3_coprime_factor_iff (L := L) hcop_ad hgad_mon hgad_sqf (w := w0 + Q_fr * polyOf v)
    have hc2 := sum3_coprime_factor_iff (L := L) hcop_cb hgcb_mon hgcb_sqf (w := w0 + Q_fr * polyOf v)
    dsimp only at hc1 hc2
    rw [(hsub_a (polyOf v) (hV_deg_a (polyOf v) (hpolyOf_deg v))).2.1,
      (hsub_c (polyOf v) (hV_deg_c (polyOf v) (hpolyOf_deg v))).2.1, hc1, hc2]
    constructor
    · rintro ⟨hA, hC, hGad, hGcb⟩ j
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
      · simp only [β_fn, u_fn, htag, true_or, ↓reduceIte]
        obtain ⟨hxG, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hA _ hxG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hxG, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hC _ hxG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          or_self, ↓reduceIte]
        obtain ⟨hxA, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hGad _ hxA
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte]
        obtain ⟨hxB, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hGcb _ hxB
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
    · intro hall
      refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
      · by_cases hQ0 : Q_fr.eval₂ ι β = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.1 β (Finset.mem_filter.mpr ⟨hβ, hQ0⟩)
        · have hmem : ((0 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hβ, hQ0⟩⟩)
          let j : Fin K := eIdx.symm ⟨((0 : Fin 4), β), hmem⟩
          have hj_eq : eIdx j = ⟨((0 : Fin 4), β), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, true_or, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι β = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.1 β (Finset.mem_filter.mpr ⟨hβ, hQ0⟩)
        · have hmem : ((1 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hβ, hQ0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((1 : Fin 4), β), hmem⟩
          have hj_eq : eIdx j = ⟨((1 : Fin 4), β), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.2.1 α (Finset.mem_filter.mpr ⟨hα, hQ0⟩)
        · have hmem : ((2 : Fin 4), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hα, hQ0⟩⟩)))
          let j : Fin K := eIdx.symm ⟨((2 : Fin 4), α), hmem⟩
          have hj_eq : eIdx j = ⟨((2 : Fin 4), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j
          simp only [β_fn, u_fn, hj_eq, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            or_self, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.2.2 α (Finset.mem_filter.mpr ⟨hα, hQ0⟩)
        · have hmem : ((3 : Fin 4), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨hα, hQ0⟩⟩)))
          let j : Fin K := eIdx.symm ⟨((3 : Fin 4), α), hmem⟩
          have hj_eq : eIdx j = ⟨((3 : Fin 4), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j
          simp only [β_fn, u_fn, hj_eq, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
  -- Phase matching `phaseF`
  have hphase_ex : ∀ v : Fin D' → F,
      ∃ ph : F, (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
        let w := w0 + Q_fr * polyOf v
        ι ph = ∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) ∧
        (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ) =
          ((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ) * (psi2 a ph : ℝ) := by
    intro v
    by_cases hv : ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0
    · obtain ⟨hsa, hsc, _, _⟩ := (hgood_iff v).mpr hv
      obtain ⟨sum_a, hsum_a, hmoeb_a⟩ := (hsub_a (polyOf v) (hV_deg_a (polyOf v) (hpolyOf_deg v))).2.2 hsa
      obtain ⟨sum_c, hsum_c, hmoeb_c⟩ := (hsub_c (polyOf v) (hV_deg_c (polyOf v) (hpolyOf_deg v))).2.2 hsc
      set w := w0 + Q_fr * polyOf v
      have hsplit_a : ι (sum_a + c_fa) = ∑ β ∈ rootsGa_free, γ_a β / (w.eval₂ ι β + u_a β) := by
        have hdisj : Disjoint rootsGa_fix rootsGa_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsGa = rootsGa_fix ∪ rootsGa_free := by
          ext β; simp only [rootsGa_fix, rootsGa_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : Q_fr.eval₂ ι β = 0 <;> simp [h0]
        have hfix : ∑ β ∈ rootsGa_fix, γ_a β / (w.eval₂ ι β + u_a β) = fixedSum_a :=
          Finset.sum_congr rfl fun β hβ ↦ by
            rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              (Finset.mem_filter.mp hβ).2, zero_mul, add_zero]
        rw [map_add, hsum_a, hc_fa, hunion, Finset.sum_union hdisj, hfix, add_comm fixedSum_a, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      have hsplit_c : ι (sum_c + c_fc) = ∑ β ∈ rootsGc_free, γ_c β / (w.eval₂ ι β + u_c β) := by
        have hdisj : Disjoint rootsGc_fix rootsGc_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsGc = rootsGc_fix ∪ rootsGc_free := by
          ext β; simp only [rootsGc_fix, rootsGc_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : Q_fr.eval₂ ι β = 0 <;> simp [h0]
        have hfix : ∑ β ∈ rootsGc_fix, γ_c β / (w.eval₂ ι β + u_c β) = fixedSum_c :=
          Finset.sum_congr rfl fun β hβ ↦ by
            rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              (Finset.mem_filter.mp hβ).2, zero_mul, add_zero]
        rw [map_add, hsum_c, hc_fc, hunion, Finset.sum_union hdisj, hfix, add_comm fixedSum_c, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      refine ⟨(sum_a + c_fa) + (sum_c + c_fc), fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [map_add, hsplit_a, hsplit_c]
        have hsum_K : (∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j)) =
            ∑ p ∈ IdxFin,
              if p.1 = 0 then γ_a p.2 / (w.eval₂ ι p.2 + u_a p.2)
              else if p.1 = 1 then γ_c p.2 / (w.eval₂ ι p.2 + u_c p.2)
              else 0 := by
          rw [← Finset.sum_coe_sort IdxFin]
          refine Fintype.sum_equiv eIdx _ _ fun j ↦ ?_
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
          · simp only [β_fn, u_fn, γ_fn, htag, true_or, ↓reduceIte]
            have hQne : Q_fr.eval₂ ι (eIdx j).1.2 ≠ 0 := (Finset.mem_filter.mp hx).2
            have hw_ev : w.eval₂ ι (eIdx j).1.2 = w0.eval₂ ι (eIdx j).1.2 +
                Q_fr.eval₂ ι (eIdx j).1.2 * ∑ i : Fin D', ι (v i) * (eIdx j).1.2 ^ (i : ℕ) := by
              rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
            rw [hw_ev, div_div]
            congr 1; rw [mul_add, mul_div_cancel₀ _ hQne]; ring
          · simp only [β_fn, u_fn, γ_fn, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
            have hQne : Q_fr.eval₂ ι (eIdx j).1.2 ≠ 0 := (Finset.mem_filter.mp hx).2
            have hw_ev : w.eval₂ ι (eIdx j).1.2 = w0.eval₂ ι (eIdx j).1.2 +
                Q_fr.eval₂ ι (eIdx j).1.2 * ∑ i : Fin D', ι (v i) * (eIdx j).1.2 ^ (i : ℕ) := by
              rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
            rw [hw_ev, div_div]
            congr 1; rw [mul_add, mul_div_cancel₀ _ hQne]; ring
          · simp only [γ_fn, htag, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
              ↓reduceIte, zero_div]
          · simp only [γ_fn, htag, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
              ↓reduceIte, zero_div]
        rw [hsum_K]
        have hd0 : Disjoint (rootsGa_free.image fun β ↦ ((0 : Fin 4), β))
            ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
             ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.fst he)
          · rcases Finset.mem_union.mp h2 with h2 | h2
            · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
              exact (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.fst he)
            · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
              exact (by decide : (3 : Fin 4) ≠ 0) (congrArg Prod.fst he)
        have hd1 : Disjoint (rootsGc_free.image fun β ↦ ((1 : Fin 4), β))
            ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.fst he)
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.fst he)
        have hd2 : Disjoint (rootsGad_free.image fun α ↦ ((2 : Fin 4), α))
            (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
          exact (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.fst he)
        dsimp only [IdxFin]
        rw [Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        simp [ι]
      · rw [hmoeb_a, hmoeb_c]
        have hfrobF : ∀ x : F, x ^ (2 ^ a) = x := pow_two_pow_eq_self_of_card hcard
        have hpsi_eq : psi2 a ((sum_a + c_fa) + (sum_c + c_fc)) =
            psi2 a sum_a * psi2 a sum_c * psi2 a (c_fa + c_fc) := by
          have hrearr : (sum_a + c_fa) + (sum_c + c_fc) = (sum_a + sum_c) + (c_fa + c_fc) := by ring
          rw [hrearr, psi2_add a _ _ (hfrobF _) (hfrobF _), psi2_add a _ _ (hfrobF _) (hfrobF _)]
        have hcf_sq : (psi2 a (c_fa + c_fc) : ℝ) * (psi2 a (c_fa + c_fc) : ℝ) = 1 := by
          rcases psi2_eq_one_or_neg_one a (c_fa + c_fc) with h | h <;> simp [h]
        push_cast [hpsi_eq]
        calc ((ε_a : ℝ) * (psi2 a sum_a : ℝ)) * ((ε_c : ℝ) * (psi2 a sum_c : ℝ))
            = ((ε_a : ℝ) * (psi2 a sum_a : ℝ)) * ((ε_c : ℝ) * (psi2 a sum_c : ℝ)) *
                ((psi2 a (c_fa + c_fc) : ℝ) * (psi2 a (c_fa + c_fc) : ℝ)) := by rw [hcf_sq, mul_one]
          _ = (ε_a : ℝ) * (ε_c : ℝ) * (psi2 a (c_fa + c_fc) : ℝ) *
                ((psi2 a sum_a : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a (c_fa + c_fc) : ℝ)) := by ring
    · exact ⟨0, fun hv' ↦ absurd hv' hv⟩
  choose phaseF hphaseF using hphase_ex
  have hε_tot : |((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul, abs_mul, abs_psi2_eq_one, mul_one]
    rcases hε_a with h1 | h1 <;> rcases hε_c with h2 | h2 <;> simp [h1, h2]
  refine ⟨K, hK_le, ?_⟩
  have hsum_eq :
      (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) =
      ((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
            ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
          (psi2 a (phaseF v) : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) =
        ∑ v : Fin D' → F,
          let w := w0 + Q_fr * polyOf v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0 := by
      symm
      refine Finset.sum_bij (fun v _ ↦ polyOf v)
        (fun v _ ↦ (finite_degree_lt (F := F) D').mem_toFinset.mpr (hpolyOf_deg v))
        (fun _ _ _ _ he ↦ (Polynomial.degreeLTEquiv F D').symm.injective (Subtype.ext he))
        (fun w hw ↦ ⟨Polynomial.degreeLTEquiv F D' ⟨w, Polynomial.mem_degreeLT.mpr
            ((finite_degree_lt (F := F) D').mem_toFinset.mp hw)⟩, Finset.mem_univ _,
          by change ((Polynomial.degreeLTEquiv F D').symm (Polynomial.degreeLTEquiv F D' _) : F[X]) = w
             rw [(Polynomial.degreeLTEquiv F D').symm_apply_apply]⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin D' → F ↦ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0)]
    have hzero_bad : ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
          ¬ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (let w := w0 + Q_fr * polyOf v
         let a' := r_a + d' * fourPowComp w
         let c' := r_c + b' * fourPowComp w
         if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot := (Finset.mem_filter.mp hv).2
      dsimp only; split_ifs with hcop_v
      · have hnotboth : ¬ ((r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
            (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable) :=
          fun ⟨hsa, hsc⟩ ↦ hnot ((hgood_iff v).mp ⟨hsa, hsc, hcop_v.1, hcop_v.2⟩)
        by_cases hsa : (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable
        · have hnotc : ¬ (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable := fun hsc ↦ hnotboth ⟨hsa, hsc⟩
          simp [moebius_eq_zero_of_not_separable hnotc]
        · simp [moebius_eq_zero_of_not_separable hsa]
      · rfl
    rw [hzero_bad, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hgood := (Finset.mem_filter.mp hv).2
    have hcop_v : IsCoprime (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)) g_ad ∧
        IsCoprime (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)) g_cb :=
      ⟨((hgood_iff v).mpr hgood).2.2.1, ((hgood_iff v).mpr hgood).2.2.2⟩
    dsimp only; simp only [hcop_v, and_self, ↓reduceIte]
    exact (hphaseF v hgood).2
  rw [hsum_eq, abs_mul, hε_tot, one_mul]
  exact hAS D' K hD'_pos β_fn u_fn γ_fn hFrob hAct phaseF (fun v hv ↦ (hphaseF v hv).1)

end ChowlaAndTwinPrimeOverFqT
end
