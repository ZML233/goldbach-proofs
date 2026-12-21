import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure04
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3UnsignedAndGrid DswCubicOT.Char3SingleRowAndReflection
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.PolynomialPrimeLower
open DswCubicOT.ExactIdentities (factorProduct)
open DswCubicOT.PrimeJetRayLabels DswCubicOT.PrimeJetRayMoments
open DswCubicOT.PrimeJetFixedClass DswCubicOT.PrimeJetProgressionLower
open DswCubicOT.DoubleEmptyDyadicRoughSieve DswCubicOT.DoubleEmptyBoundedRoughCRT
open DswCubicOT.DoubleEmptyUnsharedPrime DswCubicOT.DoubleEmptyShortProductSieve
open DswCubicOT.DoubleEmptyShortBlockProfile
open DswCubicOT.HayesBridge

namespace DswCubicOT.Char3UnsignedClosure


noncomputable section

section UnsignedModelBridgeAndShiftedSieve

variable {F : Type} [Field F] [Fintype F]

set_option maxHeartbeats 2400000 in
/-- **Instantiation 2 — Quantitative Bound on `directedRoughDiscrepancy` for ANY Unsigned Mark
Paired Against ANY Nonnegative Degree-Type Functional `g ≥ 0`**. -/
theorem abs_directedRoughDiscrepancy_unsignedMark_nonneg_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K : ℕ} (hn : 0 < n) (hK : 8 ≤ K)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ∀ t, |φ t| ≤ M_φ)
    {g : Multiset ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m)
    {M_g : ℝ} (hMg0 : 0 ≤ M_g) (hgB : ∀ m ∈ roughPartitions n (roughCutoff κ n), g m.parts ≤ M_g)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1)
    (hS_small : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1)
    (hR_small : ((Nat.floor (1 / κ) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1 / 2) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    let D₀ : ℕ := Nat.floor (c * (n : ℝ))
    let D_max : ℕ := (4 * K + 6) * y
    let M_g_mod : ℝ := modelMeasure κ n g
    |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) g| ≤
      -- (1) Fundamental Lemma exponential tail (2-var `18` + 1-var `3` = `21`)
      (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      -- (2) AP fiber-count + 1-var fiber-count `δ₀` error
      M_φ * M_g_mod *
        ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
      -- (3) Non-squarefree / shared-factor + singular truncation + Euler-totient + non-coprime `q^{-(y+1)}` tail
      (M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) +
        M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) +
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1))) +
      -- (4) Hayes Weil-RH character-sum error
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  set D₀ := Nat.floor (c * (n : ℝ))
  set D_max := (4 * K + 6) * y
  let M_g_mod : ℝ := modelMeasure κ n g
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  have hS1 := singularSeries_one_le hq hh.1
  have hSh_pos : 0 < singularSeries F h := hS1.1.trans_le hS1.2
  have hMg_mod0 : 0 ≤ M_g_mod :=
    Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (hg0 m.parts)
  let ESet := squarefreeRoughDivisors F y D₀
  let E_cop := ESet.filter fun E => IsCoprime E h
  let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ))
  have hcoeff_abs : ∀ E ∈ ESet, |coeffE E| ≤ M_φ := fun E hE => by
    dsimp only [coeffE]
    rw [abs_mul]
    have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
    have hmob1 : |(moebius F E : ℝ)| = 1 := by
      unfold moebius; rw [hsq.moebius_eq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hmob1, one_mul]; exact hφ _
  -- Exact factor identity on `smallPrimes F y`.
  let u₁ (π : F[X]) : ℝ := if π ∣ h then 0 else (q ^ π.natDegree - 1)⁻¹
  have hu1_0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₁ π := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · exact le_rfl
    · have h3 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by dsimp only [q]; exact_mod_cast h3
      exact inv_nonneg.mpr (by linarith)
  have hu1_bd : ∀ π ∈ smallPrimes (F := F) y, u₁ π ≤ 2 / q ^ π.natDegree := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · positivity
    · have h3 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by dsimp only [q]; exact_mod_cast h3
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
  have hprod_u1_eq :
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) =
      (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) *
        (∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by
    have hSmp_eq : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) =
        ∏ π ∈ smallPrimes (F := F) y,
          if hp : π.Monic ∧ Irreducible π then singularLocalFactor F h ⟨π, hp⟩ else 1 := by
      unfold smallMonicPrimes
      rw [Finset.prod_image (by
        intro a _ b _ h
        exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
      rw [← Finset.prod_attach (smallPrimes (F := F) y)
        (fun p => if hp : p.Monic ∧ Irreducible p then singularLocalFactor F h ⟨p, hp⟩ else 1)]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp' := mem_smallPrimes.mp p.2
      rw [dite_eq_left ⟨hp'.1, hp'.2.1⟩]
    rw [hSmp_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have hp := mem_smallPrimes.mp hπ
    rw [dite_eq_left ⟨hp.1, hp.2.1⟩]
    exact shifted_local_avoid_eq_singular_mul hq h ⟨π, hp.1, hp.2.1⟩
  have htrunc_ratio := singularSeries_trunc_ratio_sub_one_le hq hκ0 hκ1 hn hh hS_small
  have htrunc_le3 : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h ≤ 3 := by
    have h1 := (abs_le.mp htrunc_ratio).2
    have h2 : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) ≤ 2 := by
      have : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) =
          2 * ((16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1)) := by ring
      linarith
    change (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h - 1 ≤
      2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) at h1
    linarith
  have htrunc_nonneg : 0 ≤ (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h :=
    div_nonneg (Finset.prod_nonneg fun π _ => (singularLocalFactor_pos F (by omega) h π).le) hSh_pos.le
  -- Define intermediate approximations:
  -- `Emp := empiricalPairMeasure F κ n slope h (unsignedMarkType n c φ) g`
  -- `EmpRelax` (drops `Squarefree A.1` & `Squarefree (A.1 * Y)` after expanding on `E_cop`)
  -- `ModCop` (replaces each `E ∈ E_cop` sum by its dyadic sieve main term)
  -- `ModFull := unsignedMarkM1 F κ n c φ * M_g_mod`
  let normC : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hnormC0 : 0 ≤ normC := by positivity
  let Emp : ℝ := empiricalPairMeasure F κ n slope h (unsignedMarkType n c φ) g
  let EmpRelax : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
      then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
  let ModCop : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))
  let ModFull : ℝ := unsignedMarkM1 F κ n c φ * M_g_mod
  -- STEP A: `|Emp - EmpRelax| ≤ M_φ * M_g * 2^R * (2 * n^3) / (singularSeries F 1 * q^(y+1))`.
  have hStepA : |Emp - EmpRelax| ≤
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) := by
    -- Expand `Emp` over `E ∈ E_cop` (exact because `Squarefree (A.1 * Y)` forces `IsCoprime E h`).
    have hEmp_eq : Emp = normC * ∑ E ∈ E_cop, coeffE E *
        ∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      dsimp only [Emp, normC, empiricalPairMeasure, AsymmetricRough.pairSum]
      congr 1
      calc
        _ = ∑ A : M F n, ∑ E ∈ E_cop,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then coeffE E * g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hc : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1)
            · rw [ite_eq_left hc, unsignedMarkType_eq_divisor_sum hn hc0 φ hc.1, Finset.sum_mul]
              rw [show E_cop = ESet.filter (fun E => IsCoprime E h) from rfl, Finset.sum_filter]
              refine Finset.sum_congr rfl fun E hE => ?_
              by_cases hEA : E ∣ A.1
              · have hEh : IsCoprime E h := by
                  have hcopXY : IsCoprime A.1 (affine F slope h A.1) :=
                    isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hc.2.2).1
                  have hcopEY : IsCoprime E (affine F slope h A.1) :=
                    IsCoprime.mono hEA dvd_rfl hcopXY
                  obtain ⟨a, b, hab⟩ := hcopEY
                  obtain ⟨k, hk⟩ := hEA
                  refine ⟨a + b * C (slope : F) * k, b, ?_⟩
                  have haff : affine F slope h A.1 = C (slope : F) * A.1 + h := rfl
                  rw [haff, hk] at hab
                  linear_combination hab
                dsimp only [coeffE]
                simp [hc.1, hc.2.1, hc.2.2, hEA, hEh]
              · simp [hEA]
            · rw [ite_eq_right hc]
              symm
              refine Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
        _ = ∑ E ∈ E_cop, ∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then coeffE E * g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := Finset.sum_comm
        _ = ∑ E ∈ E_cop, coeffE E * ∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            refine Finset.sum_congr rfl fun E _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    rw [hEmp_eq]
    dsimp only [EmpRelax]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hnormC0]
    -- Bound the sum over `E ∈ E_cop` by swapping to `A : M F n` and counting bad `A`.
    have hinner : ∀ E ∈ E_cop,
        |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
         (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)| =
        ∑ A : M F n,
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      intro E _
      rw [abs_sub_comm, ← Finset.sum_sub_distrib]
      have hpt : ∀ A : M F n,
          (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          (if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
        intro A
        have hR_iff : A.1 ∈ Rough F n y ↔ Squarefree A.1 ∧ ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := by
          rw [AsymmetricRough.mem_rough_iff_factors]
          constructor
          · rintro ⟨_, hsq, hgt⟩
            refine ⟨hsq, fun π hπ hdvd => ?_⟩
            have hπ' := mem_smallPrimes.mp hπ
            have hmem := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩
            have := hgt π hmem; omega
          · rintro ⟨hsq, hav⟩
            refine ⟨A.2, hsq, fun p hp => ?_⟩
            have hf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hp
            by_contra hle
            exact hav p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
        rw [hR_iff]
        by_cases h1 : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 <;>
          by_cases h2 : affine F slope h A.1 ∈ Rough F n y <;>
          by_cases h3 : Squarefree A.1 <;>
          by_cases h4 : Squarefree (A.1 * affine F slope h A.1) <;>
          by_cases h5 : E ∣ A.1 <;>
          simp [h1, h2, h3, h4, h5]
      rw [Finset.sum_congr rfl fun A _ => hpt A,
        abs_of_nonneg (Finset.sum_nonneg fun A _ => by split_ifs; exact hg0 _; exact le_rfl)]
    let Bad1 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1
    let Bad2 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ∣ A.1 ∧ P ∣ affine F slope h A.1
    have hbad_sum :
        (∑ E ∈ E_cop, |coeffE E| *
          ∑ A : M F n,
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) ≤
        M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by
      calc
        _ ≤ ∑ E ∈ E_cop, M_φ *
              ∑ A : M F n,
                if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 :=
            Finset.sum_le_sum fun E hE =>
              mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (Finset.sum_nonneg fun _ _ => by split_ifs; exact hg0 _; exact le_rfl)
        _ = M_φ * ∑ A : M F n, ∑ E ∈ E_cop,
              if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ M_φ * ∑ A : M F n, if A ∈ Bad1 ∪ Bad2 then M_g * (2 : ℝ) ^ R else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) hM
            by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1))
            · have hmemB : A ∈ Bad1 ∪ Bad2 := by
                by_cases hsqA : Squarefree A.1
                · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnot_sq : ¬ Squarefree (A.1 * affine F slope h A.1) := fun h => hcond.2.2 ⟨hsqA, h⟩
                  have hnot_cop : ¬ IsCoprime A.1 (affine F slope h A.1) := fun hcop =>
                    hnot_sq (squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop, hsqA, hcond.2.1.2.1⟩)
                  have hex : ∃ P ∈ AsymmetricRough.factorSet A.1, P ∣ affine F slope h A.1 := by
                    by_contra hall; push Not at hall; apply hnot_cop
                    conv_lhs => rw [← prod_factorSet_eq A.2.1 hsqA]
                    refine IsCoprime.prod_left fun P hP => ?_
                    by_contra hnc
                    exact hall P hP (((AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hP).1.dvd_iff_not_isCoprime.mpr hnc)
                  obtain ⟨P, hPA, hPY⟩ := hex
                  have hPf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hPA
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hPf.2.1, hPf.1, by omega⟩) hPf.2.2
                  exact ⟨P, hPf.2.1, hPf.1, hPgt, hPf.2.2, hPY⟩
                · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hsqA
                  rw [Multiset.nodup_iff_count_le_one] at hnotnd
                  push Not at hnotnd
                  obtain ⟨P, hPcnt⟩ := hnotnd
                  have hPmem : P ∈ normalizedFactors A.1 := Multiset.count_pos.mp (by omega)
                  have hP' := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hPmem
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hP'.2.1, hP'.1, by omega⟩) hP'.2.2
                  have hP2 : P ^ 2 ∣ A.1 := by
                    have hle : Multiset.replicate 2 P ≤ normalizedFactors A.1 :=
                      Multiset.le_iff_count.mpr fun x => by
                        by_cases hx : x = P
                        · subst hx; simp; omega
                        · simp [hx]
                    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                    have hprod := congrArg Multiset.prod ht
                    rw [prod_normalizedFactors_eq A.2.1.ne_zero, A.2.1.normalize_eq_self,
                      Multiset.prod_add, Multiset.prod_replicate] at hprod
                    exact ⟨t.prod, hprod⟩
                  exact ⟨P, hP'.2.1, hP'.1, hPgt, hP2⟩
              rw [ite_eq_left hmemB]
              have hgY : g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) ≤ M_g := by
                let mY : Nat.Partition n :=
                  ⟨AsymmetricRough.factorDegreeType (affine F slope h A.1),
                    fun hi => factorDegreeType_pos_of_rough hcond.2.1 _ hi,
                    factorDegreeType_sum_of_rough hcond.2.1⟩
                exact hgB mY (mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hcond.2.1))
              have hcardE : ((E_cop.filter fun E => E ∣ A.1).card : ℝ) ≤ (2 : ℝ) ^ R := by
                have hc0' : (E_cop.filter fun E => E ∣ A.1).card ≤ (ESet.filter fun E => E ∣ A.1).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
                have hc1 := card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2
                have hc2 := card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1
                exact_mod_cast hc0'.trans (hc1.trans (Nat.pow_le_pow_right (by omega) hc2))
              have hEqSum :
                  (∑ E ∈ E_cop,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                        ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                    then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
                  ((E_cop.filter fun E => E ∣ A.1).card : ℝ) *
                    g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hfeq : (E_cop.filter fun E => (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                    affine F slope h A.1 ∈ Rough F n y ∧
                    ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1) =
                    E_cop.filter fun E => E ∣ A.1 := by
                  ext E; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨h1, _, _, _, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2.1, hcond.2.2, h2⟩⟩
                rw [hfeq]
              rw [hEqSum, mul_comm M_g]
              exact mul_le_mul hcardE hgY (hg0 _) (by positivity)
            · have hzero : (∑ E ∈ E_cop,
                  if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                      ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                  then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) = 0 :=
                Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
              rw [hzero]
              split_ifs <;> positivity
        _ = M_φ * (((Bad1 ∪ Bad2).card : ℝ) * (M_g * (2 : ℝ) ^ R)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ M_φ * ((2 * (n : ℝ) * q ^ (n - y - 1)) * (M_g * (2 : ℝ) ^ R)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM
            have h1 : Bad1.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_prime_sq_dvd_le (F := F) n y
            have h2 : Bad2.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_shared_prime_le (F := F) (y := y) hh
            have hU : (Bad1 ∪ Bad2).card ≤ 2 * n * Fintype.card F ^ (n - y - 1) := by
              have h3 := Finset.card_union_le Bad1 Bad2
              calc
                (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := h3
                _ ≤ n * Fintype.card F ^ (n - y - 1) + n * Fintype.card F ^ (n - y - 1) := Nat.add_le_add h1 h2
                _ = 2 * n * Fintype.card F ^ (n - y - 1) := by ring
            dsimp only [q]; exact_mod_cast hU
        _ = M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by ring
    have hq_cancel : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) ≤
        2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1)) := by
      have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by rw [← pow_add]; congr 1; omega
      have hEq : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) =
          2 * (n : ℝ) ^ 3 / (singularSeries F h * q ^ (y + 1)) := by
        dsimp only [normC]; rw [hsplit]; field_simp [(pow_pos hqpos _).ne', hSh_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hS1.1 (pow_pos hqpos _))
        (mul_le_mul_of_nonneg_right hS1.2 (pow_nonneg hqpos.le _))
    have hfactor_sub :
        (∑ E ∈ E_cop,
          (coeffE E * (∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
           coeffE E * (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0))) =
        ∑ E ∈ E_cop, coeffE E *
          ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
           (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)) :=
      Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm
    rw [hfactor_sub]
    calc
      normC * |∑ E ∈ E_cop, coeffE E * _|
        ≤ normC * ∑ E ∈ E_cop, |coeffE E| *
            |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
             (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)| := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun E _ => abs_mul _ _
      _ = normC * ∑ E ∈ E_cop, |coeffE E| *
            ∑ A : M F n,
              if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
          congr 1; refine Finset.sum_congr rfl fun E hE => by rw [hinner E hE]
      _ ≤ normC * (M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1))) :=
          mul_le_mul_of_nonneg_left hbad_sum hnormC0
      _ = M_φ * M_g * (2 : ℝ) ^ R * (normC * (2 * (n : ℝ) * q ^ (n - y - 1))) := by ring
      _ ≤ M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1))) :=
          mul_le_mul_of_nonneg_left hq_cancel (by positivity)
      _ = M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) := by ring
  -- STEP B: `|EmpRelax - ModCop|` via `dyadic_sieve_weighted_bound` + `abs_ap_roughType_sum_sub_main_le` on each `E ∈ E_cop`.
  have hStepB : |EmpRelax - ModCop| ≤
      (18 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) +
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
    let ε_rel : ℝ := (R : ℝ) * δ₀
    let ε_abs : ℝ := M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)
    have hE_sieve : ∀ E ∈ E_cop,
        let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
        |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π))| ≤
        M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
        ε_rel * M_W * (18 * ((y : ℝ) + 1) ^ 2) +
        4 * q ^ D_max * ε_abs := by
      intro E hE
      dsimp only
      obtain ⟨hEmem, hEh⟩ := Finset.mem_filter.mp hE
      obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hEmem
      let W (A : M F n) : ℝ :=
        if E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
        then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
      let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
      have hsum_eq :
          (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 := by
        refine Finset.sum_congr rfl fun A _ => by dsimp only [W]; split_ifs <;> simp_all
      rw [hsum_eq]
      refine dyadic_sieve_weighted_bound hq hK le_rfl W
        (fun A => by dsimp only [W]; split_ifs; exact hg0 _; exact le_rfl)
        u₁ hu1_0 hu1_bd (by positivity) (by positivity) (by positivity) ?_
      intro S hST hSdeg
      let D : F[X] := ∏ π ∈ S, π
      by_cases hbad : ∃ π ∈ S, π ∣ h
      · obtain ⟨π, hπS, hπh⟩ := hbad
        have hprod0 : (∏ p ∈ S, u₁ p) = 0 :=
          Finset.prod_eq_zero hπS (by dsimp only [u₁]; rw [ite_eq_left hπh])
        have hsum0 : (∑ A : M F n, if D ∣ A.1 then W A else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          by_cases hDA : D ∣ A.1
          · rw [ite_eq_left hDA]; dsimp only [W]
            refine ite_eq_right fun ⟨_, hYR⟩ => ?_
            have hπA : π ∣ A.1 := (Finset.dvd_prod_of_mem _ hπS).trans hDA
            have hπY : π ∣ affine F slope h A.1 :=
              (dvd_affine_iff_dvd_shift slope hπA).mpr hπh
            have hπ' := mem_smallPrimes.mp (hST hπS)
            have hgt := (AsymmetricRough.mem_rough_iff_factors n y).mp hYR |>.2.2 π
              ((AsymmetricRough.mem_factorSet hYR.1.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hπY⟩)
            omega
          · exact ite_eq_right hDA
        rw [hsum0, hprod0, mul_zero, sub_zero, abs_zero, mul_zero, zero_add]
        positivity
      · push Not at hbad
        have hDm : D.Monic := monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
        have hDh : IsCoprime D h := IsCoprime.prod_left fun π hπ => by
          by_contra hnc
          exact hbad π hπ ((mem_smallPrimes.mp (hST hπ)).2.1.dvd_iff_not_isCoprime.mpr hnc)
        have hEDcop : IsCoprime E D := IsCoprime.prod_right fun π hπ => by
          have hπ' := mem_smallPrimes.mp (hST hπ)
          by_contra hnc
          have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
          have hgt := hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
          omega
        let Q : F[X] := E * D
        have hQm : Q.Monic := hEm.mul hDm
        have hDdeg : D.natDegree ≤ (4 * K + 6) * y := hSdeg
        have hQdeg : Q.natDegree ≤ n := by
          dsimp only [Q]; rw [hEm.natDegree_mul hDm]; omega
        have hQh : IsCoprime Q h := hEh.mul_left hDh
        -- Transfer sum over `A : M F n` to `Y : M F n` via `affineMonicEquiv F hh`.
        have hsum_Y :
            (∑ A : M F n, if D ∣ A.1 then W A else 0) =
            ∑ Y : M F n, if Y.1 ∈ Rough F n y ∧ Q ∣ Y.1 - h then g (AsymmetricRough.factorDegreeType Y.1) else 0 := by
          let e := affineMonicEquiv F hh
          conv_rhs => rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun A _ => ?_
          have heA : (e A).1 = affine F slope h A.1 := rfl
          have hdiv_iff : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ (e A).1 - h := by
            have h1 : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ A.1 :=
              ⟨fun ⟨h1', h2'⟩ => hEDcop.mul_dvd h2' h1',
               fun h' => ⟨(dvd_mul_left _ _).trans h', (dvd_mul_right _ _).trans h'⟩⟩
            have h2 : Q ∣ A.1 ↔ Q ∣ (e A).1 - h := by
              rw [heA, show affine F slope h A.1 - h = C (slope : F) * A.1 by unfold affine; ring]
              constructor
              · intro hd; exact hd.mul_left _
              · intro hd
                have hinv := hd.mul_left (C ((slope⁻¹ : Fˣ) : F))
                rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at hinv
                exact hinv
            exact h1.trans h2
          rw [heA]
          dsimp only [W]
          by_cases hD : D ∣ A.1
          · by_cases hEa : E ∣ A.1
            · have hQ : Q ∣ affine F slope h A.1 - h := hdiv_iff.mp ⟨hD, hEa⟩
              by_cases hY : affine F slope h A.1 ∈ Rough F n y
              · rw [ite_eq_left hD, ite_eq_left ⟨hEa, hY⟩, ite_eq_left ⟨hY, hQ⟩]
              · rw [ite_eq_left hD, ite_eq_right (fun h' => hY h'.2), ite_eq_right (fun h' => hY h'.1)]
            · have hQ : ¬ Q ∣ affine F slope h A.1 - h := fun h' => hEa (hdiv_iff.mpr h').2
              rw [ite_eq_left hD, ite_eq_right (fun h' => hEa h'.1), ite_eq_right (fun h' => hQ h'.2)]
          · have hQ : ¬ Q ∣ affine F slope h A.1 - h := fun h' => hD (hdiv_iff.mpr h').1
            rw [ite_eq_right hD, ite_eq_right (fun h' => hQ h'.2)]
        -- Multiplicative RayGroup cardinality: `φ(E * D)⁻¹ = φ(E)⁻¹ * ∏_{π ∈ S} u₁ π`.
        have hphi_prod : (Nat.card (RayGroup Q 0) : ℝ)⁻¹ =
            (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ∏ π ∈ S, u₁ π := by
          have hDcard : (Nat.card (RayGroup D 0) : ℝ) = ∏ π ∈ S, (q ^ π.natDegree - 1) := by
            have hind : ∀ U : Finset F[X], U ⊆ smallPrimes (F := F) y →
                (Nat.card (RayGroup (∏ π ∈ U, π) 0) : ℝ) = ∏ π ∈ U, (q ^ π.natDegree - 1) := by
              intro U
              induction U using Finset.induction_on with
              | empty =>
                intro _
                simp only [Finset.prod_empty]
                have h1 := card_rayGroup_zero_eq_mul_prod (F := F) 1 monic_one
                have hemp : DswCubicOT.DiagonalPrimeSieveMass.labelledFactors (1 : F[X]) one_ne_zero = ∅ := by
                  ext P
                  simp [DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors]
                rw [hemp, Finset.prod_empty, natDegree_one, pow_zero, mul_one] at h1
                exact h1
              | @insert a U ha ih =>
                intro hU
                have ha' := mem_smallPrimes.mp (hU (Finset.mem_insert_self a U))
                have hU' : U ⊆ smallPrimes (F := F) y := fun x hx => hU (Finset.mem_insert_of_mem hx)
                have hUm : (∏ π ∈ U, π).Monic :=
                  monic_prod_of_monic U id fun π hπ => (mem_smallPrimes.mp (hU' hπ)).1
                have hcopU : IsCoprime a (∏ π ∈ U, π) := IsCoprime.prod_right fun π hπ =>
                  DswCubicOT.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
                    ha'.1 ha'.2.1 (mem_smallPrimes.mp (hU' hπ)).1 (mem_smallPrimes.mp (hU' hπ)).2.1
                    (fun hEq => ha (hEq ▸ hπ))
                rw [Finset.prod_insert ha, Finset.prod_insert ha,
                  card_rayGroup_zero_mul ha'.1 hUm hcopU,
                  card_rayGroup_zero_prime ha'.1 ha'.2.1, ih hU']
            exact hind S hST
          have hprod_u : (∏ π ∈ S, u₁ π) = (∏ π ∈ S, (q ^ π.natDegree - 1))⁻¹ := by
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun π hπ => ?_
            dsimp only [u₁]; rw [ite_eq_right (hbad π hπ)]
          dsimp only [Q]
          rw [card_rayGroup_zero_mul hEm hDm hEDcop, mul_inv, hDcard, hprod_u]
        have hg_abs_eq : modelMeasure κ n (fun m => |g m|) = M_g_mod := by
          unfold modelMeasure M_g_mod
          refine Finset.sum_congr rfl fun m _ => by dsimp only; rw [abs_of_nonneg (hg0 m.parts)]
        have hgB_abs : ∀ m ∈ roughPartitions n y, |g m.parts| ≤ M_g := fun m hm => by
          rw [abs_of_nonneg (hg0 m.parts)]; exact hgB m hm
        have hAP_Q := abs_ap_roughType_sum_sub_main_le hq hκ0 hκ1 hn hQm hQdeg hQh g hMg0 hgB_abs hδ1
        rw [hsum_Y]
        dsimp only [M_W, ε_rel, ε_abs, δ₀, M_g_mod]
        have hAP_Q' :
            |(∑ Y : M F n, if Y.1 ∈ Rough F n y ∧ Q ∣ Y.1 - h then g (AsymmetricRough.factorDegreeType Y.1) else 0) -
              (Nat.card (RayGroup E 0) : ℝ)⁻¹ * (∏ π ∈ S, u₁ π) * ((q ^ n / (n : ℝ)) * modelMeasure κ n g)| ≤
            (Nat.card (RayGroup E 0) : ℝ)⁻¹ * (∏ π ∈ S, u₁ π) * ((q ^ n / (n : ℝ)) * modelMeasure κ n g) *
                ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1))) +
              M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
          dsimp only at hAP_Q
          rw [hphi_prod, hg_abs_eq] at hAP_Q
          exact hAP_Q
        refine (le_of_eq ?_).trans (hAP_Q'.trans (le_of_eq ?_))
        · congr 1; ring
        · ring
    -- Sum `hE_sieve` over `E ∈ E_cop` and bound the 3 error sums.
    have hdiff : EmpRelax - ModCop = normC * ∑ E ∈ E_cop, coeffE E *
        ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))) := by
      dsimp only [EmpRelax, ModCop]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun E _ => by ring
    rw [hdiff, abs_mul, abs_of_nonneg hnormC0]
    have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    -- Bound `∑_{E ∈ E_cop} φ(E)⁻¹ ≤ 2 * (3 / κ) = 6 / κ`.
    have hsum_phi_inv : (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 6 / κ := by
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      calc
        (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹)
          ≤ ∑ E ∈ ESet, (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∑ E ∈ ESet, 2 * (q ^ E.natDegree)⁻¹ := by
            refine Finset.sum_le_sum fun E hE => ?_
            have hEn : E ∈ squarefreeRoughDivisors F y n := by
              obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp hE
              exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
            have hr := (rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small).2
            have h1 : 2 * (R : ℝ) / q ^ (y + 1) ≤ 1 := by
              have hRs : (R : ℝ) / q ^ (y + 1) ≤ 1 / 2 := hR_small
              have hEq2 : 2 * (R : ℝ) / q ^ (y + 1) = 2 * ((R : ℝ) / q ^ (y + 1)) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le E.natDegree))
            have hr' : (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ≤
                (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) := hr
            linarith
        _ = 2 * ∑ E ∈ ESet, (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 2 * (3 / κ) := mul_le_mul_of_nonneg_left hsumE (by norm_num)
        _ = 6 / κ := by ring
    -- Bound `E_cop.card ≤ 2 * q ^ D₀`.
    have hEcop_card : (E_cop.card : ℝ) ≤ 2 * q ^ D₀ := by
      let MonD : Finset F[X] :=
        (Finset.range (D₀ + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
      have hsub : E_cop ⊆ MonD := fun E hE => by
        obtain ⟨hEm, _, hEdeg, _⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
        exact Finset.mem_biUnion.mpr ⟨E.natDegree, Finset.mem_range.mpr (by omega),
          Finset.mem_image.mpr ⟨⟨E, hEm, rfl⟩, Finset.mem_univ _, rfl⟩⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_monic_deg_le hq D₀)
    -- Bound `n * ∏_{π ≤ y} (1 - u₁ π) / singularSeries F h ≤ 3 * exp(2q) / κ`.
    have hprod_norm_le :
        ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h ≤
        3 * Real.exp (2 * q) / κ := by
      rw [hprod_u1_eq]
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          linarith
      calc
        ((n : ℝ) * ((∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) *
            ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹))) / singularSeries F h
          = ((∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h) *
              ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by ring
        _ ≤ 3 * (Real.exp (2 * q) / κ) :=
            mul_le_mul htrunc_le3 hpre (mul_nonneg hnpos.le hprod0) (by norm_num)
        _ = 3 * Real.exp (2 * q) / κ := by ring
    -- Bound the 3 summed terms cleanly.
    have hT1 : normC * ∑ E ∈ E_cop, M_φ *
        (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
          (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤
        (18 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      have hEq : normC * ∑ E ∈ E_cop, M_φ *
          (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) =
          (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
            (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        dsimp only [normC]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have h12 : (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
          (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 18 * Real.exp (2 * q) / κ ^ 2 := by
        calc
          _ ≤ (3 * Real.exp (2 * q) / κ) * (6 / κ) :=
              mul_le_mul hprod_norm_le hsum_phi_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 18 * Real.exp (2 * q) / κ ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hM) hMg_mod0) (by positivity)
    have hT2 : normC * ∑ E ∈ E_cop, M_φ *
        (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2)) ≤
        M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) := by
      have hEq : normC * ∑ E ∈ E_cop, M_φ *
          (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2)) =
          ((n : ℝ) / singularSeries F h) * (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) *
            M_φ * M_g_mod * (18 * ((y : ℝ) + 1) ^ 2 * ε_rel) := by
        dsimp only [normC]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have hnS : (n : ℝ) / singularSeries F h ≤ (n : ℝ) / singularSeries F 1 :=
        div_le_div_of_nonneg_left hnpos.le hS1.1 hS1.2
      have h12 : ((n : ℝ) / singularSeries F h) * (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤
          6 * (n : ℝ) / (κ * singularSeries F 1) := by
        calc
          _ ≤ ((n : ℝ) / singularSeries F 1) * (6 / κ) :=
              mul_le_mul hnS hsum_phi_inv (Finset.sum_nonneg fun _ _ => by positivity)
                (div_nonneg hnpos.le hS1.1.le)
          _ = 6 * (n : ℝ) / (κ * singularSeries F 1) := by ring
      calc
        _ ≤ (6 * (n : ℝ) / (κ * singularSeries F 1)) * M_φ * M_g_mod * (18 * ((y : ℝ) + 1) ^ 2 * ε_rel) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hM) hMg_mod0) (by positivity)
        _ = M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) := by
            dsimp only [ε_rel]; ring
    have hT3 : normC * ∑ _E ∈ E_cop, M_φ * (4 * q ^ D_max * ε_abs) ≤
        (8 * M_φ * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnormS : normC ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F 1) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hqpos n) hS1.1)
          (mul_le_mul_of_nonneg_left hS1.2 (pow_nonneg hqpos.le n))
      calc
        normC * ((E_cop.card : ℝ) * (M_φ * (4 * q ^ D_max * ε_abs)))
          ≤ ((n : ℝ) ^ 2 / (q ^ n * singularSeries F 1)) * ((2 * q ^ D₀) * (M_φ * (4 * q ^ D_max * ε_abs))) :=
            mul_le_mul hnormS (mul_le_mul_of_nonneg_right hEcop_card (by positivity))
              (by positivity) (div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hqpos.le n) hS1.1.le))
        _ = (8 * M_φ * M_g / singularSeries F 1) *
              ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
            dsimp only [ε_abs]; ring
    calc
      normC * |∑ E ∈ E_cop, coeffE E * _|
        ≤ normC * ∑ E ∈ E_cop, |coeffE E| *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs) := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hE_sieve E hE) (abs_nonneg _)
      _ ≤ normC * ∑ E ∈ E_cop, M_φ *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => ?_) hnormC0
          have hpos : 0 ≤ ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs := by
            have hp0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π) :=
              Finset.prod_nonneg fun π hπ => by
                have h1 := hu1_bd π hπ
                have h3 : (3 : ℝ) ≤ q ^ π.natDegree := by
                  have hnat : 3 ≤ Fintype.card F ^ π.natDegree :=
                    hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
                  dsimp only [q]; exact_mod_cast hnat
                have h23 : u₁ π ≤ 2 / 3 := h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3)
                linarith
            positivity
          exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1) hpos
      _ = normC * (∑ E ∈ E_cop, M_φ *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K))) +
          normC * (∑ E ∈ E_cop, M_φ *
            (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2))) +
          normC * (∑ _E ∈ E_cop, M_φ * (4 * q ^ D_max * ε_abs)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by linarith
  -- STEP C: `|ModCop - ModFull| ≤ M_φ * M_g_mod * ((12 * exp(2q) / κ^2) * ((16 + 2/κ) + R + 1/κ) / q^(y+1))`.
  have hStepC : |ModCop - ModFull| ≤
      M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1)) := by
    have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    let P_sieve : ℝ := (n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)
    have hP_sieve0 : 0 ≤ P_sieve := mul_nonneg hnpos.le (Finset.prod_nonneg fun π _ => by
      have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith)
    have hP_sieve_le : P_sieve ≤ Real.exp (2 * q) / κ := mul_prod_one_sub_inv_le hq hκ0 hκ1 hn
    let S_ratio : ℝ := (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h
    have hModCop_eq : ModCop = S_ratio * P_sieve * M_g_mod *
        ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
      dsimp only [ModCop, normC, S_ratio, P_sieve]
      rw [hprod_u1_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
    let ModCop1 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹
    let ModCop2 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹
    have hModFull_eq : ModFull = P_sieve * M_g_mod * ∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹ := by
      dsimp only [ModFull, unsignedMarkM1, P_sieve, ESet, D₀, coeffE]; ring
    have hsum_phi_inv : (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 6 / κ := by
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      calc
        (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹)
          ≤ ∑ E ∈ ESet, (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∑ E ∈ ESet, 2 * (q ^ E.natDegree)⁻¹ := by
            refine Finset.sum_le_sum fun E hE => ?_
            have hEn : E ∈ squarefreeRoughDivisors F y n := by
              obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp hE
              exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
            have hr := (rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small).2
            have h1 : 2 * (R : ℝ) / q ^ (y + 1) ≤ 1 := by
              have hRs : (R : ℝ) / q ^ (y + 1) ≤ 1 / 2 := hR_small
              have hEq2 : 2 * (R : ℝ) / q ^ (y + 1) = 2 * ((R : ℝ) / q ^ (y + 1)) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le E.natDegree))
            have hr' : (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ≤
                (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) := hr
            linarith
        _ = 2 * ∑ E ∈ ESet, (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 2 * (3 / κ) := mul_le_mul_of_nonneg_left hsumE (by norm_num)
        _ = 6 / κ := by ring
    -- C1: `|ModCop - ModCop1| ≤ (12 * exp(2q) / κ^2) * M_φ * M_g_mod * (16 + 2/κ) / q^(y+1)`.
    have hC1 : |ModCop - ModCop1| ≤
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) := by
      have hdiff : ModCop - ModCop1 =
          (S_ratio - 1) * (P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) := by
        rw [hModCop_eq]; dsimp only [ModCop1]; ring
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hS_bd : |∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹| ≤ M_φ * (6 / κ) := by
        calc
          _ ≤ ∑ E ∈ E_cop, |coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ E_cop, M_φ * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun E hE => ?_
              rw [abs_mul, abs_of_nonneg (a := (Nat.card (RayGroup E 0) : ℝ)⁻¹)
                (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = M_φ * ∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ M_φ * (6 / κ) := mul_le_mul_of_nonneg_left hsum_phi_inv hM
      calc
        |S_ratio - 1| * (P_sieve * M_g_mod * |∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹|)
          ≤ (2 * (16 + 2 / κ) / q ^ (y + 1)) * ((Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (6 / κ))) :=
            mul_le_mul htrunc_ratio
              (mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) := by ring
    -- C2: `|ModCop1 - ModCop2| ≤ (6 * exp(2q) / κ^2) * M_φ * M_g_mod * R / q^(y+1)`.
    have hC2 : |ModCop1 - ModCop2| ≤
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by
      have hdiff : ModCop1 - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹) := by
        dsimp only [ModCop1, ModCop2]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun E _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      have hS_bd : |∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹)| ≤
          M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1)) := by
        calc
          _ ≤ ∑ E ∈ E_cop, |coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ E_cop, M_φ * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) := by
              refine Finset.sum_le_sum fun E hE => ?_
              have hEn : E ∈ squarefreeRoughDivisors F y n := by
                obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
                exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
              have hr := rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small
              rw [abs_mul, abs_of_nonneg hr.1]
              exact mul_le_mul (hcoeff_abs E (Finset.mem_filter.mp hE).1) hr.2 hr.1 hM
          _ ≤ ∑ E ∈ ESet, M_φ * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = M_φ * (∑ E ∈ ESet, (q ^ E.natDegree)⁻¹) * (2 * (R : ℝ) / q ^ (y + 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumE hM) (by positivity)
      calc
        P_sieve * M_g_mod * |∑ E ∈ E_cop, coeffE E * _|
          ≤ (Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity)
        _ = M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by ring
    -- C3: `|ModCop2 - ModFull| ≤ (3 * exp(2q) / κ^2) * M_φ * M_g_mod * (1 / κ) / q^(y+1)`.
    have hC3 : |ModCop2 - ModFull| ≤
        M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by
      have hsplit_E : (∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹) -
          (∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹) =
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ := by
        have hpart := Finset.sum_filter_add_sum_filter_not ESet (fun E => IsCoprime E h)
          (fun E => coeffE E * (q ^ E.natDegree)⁻¹)
        change (∑ E ∈ E_cop, _) + _ = _ at hpart
        linarith
      have hdiff : ModFull - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ := by
        rw [hModFull_eq]; dsimp only [ModCop2]; rw [← mul_sub, hsplit_E]
      rw [abs_sub_comm, hdiff, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hnc := sum_squarefreeRoughDivisors_not_coprime_inv_le (F := F) hq hκ0 hκ1 hn hD_le hh
      have hS_bd : |∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹| ≤
          M_φ * (3 / (κ ^ 2 * q ^ (y + 1))) := by
        calc
          _ ≤ ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), |coeffE E * (q ^ E.natDegree)⁻¹| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), M_φ * (q ^ E.natDegree)⁻¹ := by
              refine Finset.sum_le_sum fun E hE => ?_
              rw [abs_mul, abs_of_nonneg (a := (q ^ E.natDegree)⁻¹) (inv_nonneg.mpr (pow_nonneg hqpos.le _))]
              exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (inv_nonneg.mpr (pow_nonneg hqpos.le _))
          _ = M_φ * ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ M_φ * (3 / (κ ^ 2 * q ^ (y + 1))) := mul_le_mul_of_nonneg_left hnc hM
      calc
        P_sieve * M_g_mod * |∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), _|
          ≤ (Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (3 / (κ ^ 2 * q ^ (y + 1)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity)
        _ = M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by ring
    have htri1 := abs_sub_le ModCop ModCop1 ModFull
    have htri2 := abs_sub_le ModCop1 ModCop2 ModFull
    have hnon1 : 0 ≤ M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by positivity
    have hnon2 : 0 ≤ M_φ * M_g_mod * ((9 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by positivity
    have halg :
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((9 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) =
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1)) := by
      ring
    linarith
  -- STEP D: `|ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod|` via `abs_modelMeasure_unsignedMark_sub_M1_le`.
  have hStepD : |ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
      M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by
    dsimp only [ModFull]
    rw [← sub_mul, abs_mul, abs_of_nonneg hMg_mod0, abs_sub_comm]
    have hM1 := abs_modelMeasure_unsignedMark_sub_M1_le hq hκ0 hκ1 hn hK hc0 hc1 hM hφ hdeg_room hδ1
    calc
      |modelMeasure κ n (unsignedMarkType n c φ) - unsignedMarkM1 F κ n c φ| * M_g_mod
        ≤ ((3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
            (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) +
            M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) * M_g_mod :=
          mul_le_mul_of_nonneg_right hM1 hMg_mod0
      _ = (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
          M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
          M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by ring
  -- Combine Steps A + B + C + D by triangle inequality!
  change |Emp - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤ _
  have h1 := abs_sub_le Emp EmpRelax (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have h2 := abs_sub_le EmpRelax ModCop (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have h3 := abs_sub_le ModCop ModFull (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have htri : |Emp - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤
      |Emp - EmpRelax| + |EmpRelax - ModCop| + |ModCop - ModFull| +
        |ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| := by linarith
  have hsum := add_le_add (add_le_add (add_le_add hStepA hStepB) hStepC) hStepD
  refine htri.trans (hsum.trans (le_of_eq ?_))
  dsimp only [q, R, δ₀, M_g_mod]
  ring

end UnsignedModelBridgeAndShiftedSieve

/-! ## Section 4: Unconditional Field #8 Closure, Peeling Obstructions & Reduced Closure Assembly -/

section UnconditionalField8AndPeelingObstructions

variable {F : Type} [Field F] [Fintype F]

/-- Elementary exponential-crushing-polynomial decay: for any `a > 1`, `r > 0`, `C ≥ 0`, `m : ℕ`,
and `ε > 0`, eventually `C * (n : ℝ)^m / a^(r * n) ≤ ε`. -/
theorem eventually_poly_div_rpow_le {a r C ε : ℝ} (ha : 1 < a) (hr : 0 < r)
    (_hC : 0 ≤ C) (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ m / a ^ (r * (n : ℝ))) ≤ ε := by
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hb : 0 < r * Real.log a := mul_pos hr hlog
  have h1 : Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun n : ℕ => (r * Real.log a) * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => ((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ))))
      atTop (nhds 0) := h1.comp h2
  have h4 : Tendsto (fun n : ℕ => (C / (r * Real.log a) ^ m) *
      (((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ)))))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h3.const_mul (C / (r * Real.log a) ^ m)
  filter_upwards [(tendsto_order.mp h4).2 ε hε] with n hn
  have hEq : (C / (r * Real.log a) ^ m) *
      (((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ)))) =
      C * ((n : ℝ) ^ m / a ^ (r * (n : ℝ))) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < a), Real.exp_neg, mul_pow]
    have hbm : (r * Real.log a) ^ m ≠ 0 := (pow_pos hb m).ne'
    have hexp : Real.exp (Real.log a * (r * (n : ℝ))) = Real.exp ((r * Real.log a) * (n : ℝ)) := by
      congr 1; ring
    rw [hexp, div_eq_mul_inv]
    field_simp [hbm]
    rw [mul_pow]; ring
  linarith

/-- Elementary `κ → 0⁺` decay of `C * κ⁻⁴ * (3^11 / 4^⌊r / κ⌋)`. -/
theorem exists_kappa_inv_pow_mul_four_pow_le {C r ε : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      C / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have h2 : Tendsto (fun x : ℝ => (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * (x ^ 4 * Real.exp (-x)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h1.const_mul (C * 4 * (3 : ℝ) ^ 11 / r ^ 4)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2).2 ε hε)
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨r / M', div_pos hr hM'pos, fun κ hκ0 hκle => ?_⟩
  have hgeM : M ≤ r / κ := by
    have h1' : M' ≤ r / κ := (le_div_iff₀ hκ0).mpr (by
      have := (le_div_iff₀ hM'pos).mp hκle; linarith)
    exact (le_max_left M 1).trans h1'
  have hboundM := hM (r / κ) hgeM
  -- Show `1 / 4^⌊r/κ⌋ ≤ 4 * exp(-(r/κ))` via `exp 1 ≤ 3 < 4`.
  have hfour_inv : ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹ ≤ 4 * Real.exp (-(r / κ)) := by
    have hlt : r / κ - 1 < (Nat.floor (r / κ) : ℝ) := by
      have := Nat.lt_floor_add_one (r / κ); linarith
    have hexp_le : Real.exp (r / κ) ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) := by
      calc
        Real.exp (r / κ) = Real.exp 1 * Real.exp (r / κ - 1) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 4 * Real.exp ((Nat.floor (r / κ) : ℕ) : ℝ) :=
            mul_le_mul (by linarith [Real.exp_one_lt_three])
              (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le (by norm_num)
        _ = 4 * (Real.exp 1) ^ Nat.floor (r / κ) := by
            rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hEq : (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * ((r / κ) ^ 4 * Real.exp (-(r / κ))) =
      C / κ ^ 4 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) := by
    rw [div_pow]; field_simp [hr.ne', hκ0.ne']
  calc
    C / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ))
      = C / κ ^ 4 * ((3 : ℝ) ^ 11 * ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹) := by ring
    _ ≤ C / κ ^ 4 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour_inv (by positivity)) (by positivity)
    _ = (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * ((r / κ) ^ 4 * Real.exp (-(r / κ))) := hEq.symm
    _ ≤ ε := hboundM.le

set_option maxHeartbeats 2400000 in
/-- **Master Unconditional Unsigned Vanishing Theorem**:
For EVERY finite field `F` with `3 ≤ |F|`, ANY unsigned mark `unsignedMarkType n c φ` with
`0 ≤ c < 1 / 2` and globally bounded `|φ t| ≤ M_φ`, and ANY family of degree-type functionals
`g : ℕ → Multiset ℕ → ℝ` with `|g n m| ≤ C₁ + C₂ * 2^{m.card}` (for `0 < n`), the concrete
directed rough-pair discrepancy `directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n)`
vanishes uniformly (`VanishesUniformly`). -/
theorem vanishesUniformly_unsignedMark_of_bounded (hq : 3 ≤ Fintype.card F)
    {c M_φ C₁ C₂ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMφ : 0 ≤ M_φ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_gt1 : 1 < Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 < q := by norm_num; linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  intro ε hε
  let γ : ℝ := 1 / 2 - c
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C_lead : ℝ := 42 * Real.exp (2 * q) * M_φ * (C₁ + 3 * C₂)
  obtain ⟨κ_lead, hκ_lead_pos, hκ_lead⟩ :=
    exists_kappa_inv_pow_mul_four_pow_le (show 0 ≤ C_lead by positivity)
      (show 0 < γ / 16 by positivity) (show 0 < ε / 2 by linarith)
  let κ₀ : ℝ := min (min (1 / 2) (γ / 144)) κ_lead
  have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) (by positivity)) hκ_lead_pos
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ < 1 := by linarith
  have hκ_γ : κ ≤ γ / 144 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_ld : κ ≤ κ_lead := hκle.trans (min_le_right _ _)
  set K : ℕ := Nat.floor (γ / (16 * κ))
  set R : ℕ := Nat.floor (1 / κ)
  have hK8 : 8 ≤ K := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h4K6_le : ((4 * K + 6 : ℕ) : ℝ) * κ ≤ (7 / 24 : ℝ) * γ := by
    have hKle : (K : ℝ) ≤ γ / (16 * κ) := Nat.floor_le (by positivity)
    have h1 : (4 * (K : ℝ)) * κ ≤ γ / 4 := by
      have := mul_le_mul_of_nonneg_right hKle (show 0 ≤ 4 * κ by positivity)
      calc
        4 * (K : ℝ) * κ = (K : ℝ) * (4 * κ) := by ring
        _ ≤ (γ / (16 * κ)) * (4 * κ) := this
        _ = γ / 4 := by field_simp [hκ0.ne']; ring
    push_cast
    nlinarith
  -- Bound the leading Fundamental-Lemma term by `ε / 2` (summed over `g⁺` and `g⁻`).
  have hlead_bd : 2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤ ε / 2 := by
    have hKeq : K = Nat.floor ((γ / 16) / κ) := by
      dsimp only [K]; congr 1; ring
    rw [hKeq]
    have h := hκ_lead κ hκ0 hκ_ld
    calc
      2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
          ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)))
        = C_lead / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)) := by
            dsimp only [C_lead]; ring
      _ ≤ ε / 2 := h
  -- Prepare the `n → ∞` decay thresholds at fixed `κ`.
  let M_g : ℝ := C₁ + C₂ * (2 : ℝ) ^ R
  have hMg0 : 0 ≤ M_g := by positivity
  let M_mod_bd : ℝ := (C₁ + 3 * C₂) / κ ^ 2
  have hMmod0 : 0 ≤ M_mod_bd := by positivity
  -- Thresholds for `hδ1`, `hS_small`, `hR_small`, and each of the 3 vanishing error buckets.
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_δ1 : ∀ᶠ n : ℕ in atTop,
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ q + 2 by positivity)
      zero_lt_one 2
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have hn2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      nlinarith
    calc
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)
        ≤ (q + 2) * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hn2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow
      _ = (q + 2) * ((n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by ring
      _ ≤ 1 := hdn
  have hev_S_small : ∀ᶠ n : ℕ in atTop,
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ 16 + 2 / κ by positivity) zero_lt_one 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1)
        ≤ (16 + 2 / κ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (16 + 2 / κ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 := hdn
  have hev_R_small : ∀ᶠ n : ℕ in atTop,
      (R : ℝ) / q ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (Nat.cast_nonneg R) (by norm_num : (0 : ℝ) < 1 / 2) 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (R : ℝ) / q ^ (roughCutoff κ n + 1)
        ≤ (R : ℝ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg R) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (R : ℝ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := hdn
  -- Vanishing bucket (2): `δ₀` error ≤ `ε / 12` (each of `g⁺, g⁻`, so `2 * (ε/12) = ε/6`).
  have hev_err2 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_mod_bd *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 := by
    let C_b2 : ℝ := M_φ * M_mod_bd * (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (R : ℝ) * (q + 2)
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ C_b2 by positivity)
      (show 0 < ε / 12 by linarith) 5
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy_le : (roughCutoff κ n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (roughCutoff κ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (roughCutoff_lt hn).le
      linarith
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have h1 : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2 ≤
        (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by
      have hsq : ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hA : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) ≤
          (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by
        have hnum : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 108 * 4 * (n : ℝ) ^ 3 := by nlinarith
        calc
          _ ≤ (108 * 4 * (n : ℝ) ^ 3) / (κ * singularSeries F 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by ring
      have hB : 3 / κ ^ 2 ≤ (3 / κ ^ 2) * (n : ℝ) ^ 3 := by
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith [show 0 ≤ 3 / κ ^ 2 by positivity]
      calc
        108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2
          ≤ (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 + (3 / κ ^ 2) * (n : ℝ) ^ 3 := add_le_add hA hB
        _ = (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by ring
    have h2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      M_φ * M_mod_bd *
          ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
            ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1))))
        ≤ M_φ * M_mod_bd *
            (((108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3) *
              ((R : ℝ) * (((q + 2) * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (κ * (n : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) h2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow)
            (Nat.cast_nonneg R)) (by positivity) (by positivity)) (by positivity)
      _ = C_b2 * ((n : ℝ) ^ 5 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by dsimp only [C_b2]; ring
      _ ≤ ε / 12 := hdn
  -- Vanishing bucket (3): `q^{-(y+1)}` error ≤ `ε / 12`.
  have hev_err3 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
        q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
    let C_b3 : ℝ :=
      M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1 +
      M_φ * M_mod_bd * (2 : ℝ) ^ R +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ C_b3 by positivity) (show 0 < ε / 12 by linarith) 3
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hnum_le :
        (M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
        (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
        (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
        C_b3 * (n : ℝ) ^ 3 := by
      have ha : (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 ≤
          (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb : (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
          (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp only [C_b3]; linarith
    calc
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1))
        = ((M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
            (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
            (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1) /
          q ^ (roughCutoff κ n + 1) := by ring
      _ ≤ (C_b3 * (n : ℝ) ^ 3) / q ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hqpos _) hpow
      _ = C_b3 * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by ring
      _ ≤ ε / 12 := hdn
  -- Vanishing bucket (4): Hayes Weil-RH character-sum error ≤ `ε / 12`.
  have hev_err4 : ∀ᶠ n : ℕ in atTop,
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
          q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n) ≤
        ε / 12 := by
    let C_b4 : ℝ := (8 * M_φ * M_g / singularSeries F 1) * (2 : ℝ) ^ R * (1 + q) ^ R
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith)
      (show 0 < (17 / 24 : ℝ) * γ by positivity) (show 0 ≤ C_b4 by positivity)
      (show 0 < ε / 12 by linarith) (2 * R + 2)
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hDmax_le : (((4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
      push_cast
      calc
        ((4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ))
          ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
        _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
    have hq_ratio :
        q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n ≤
        (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹ := by
      have hsq_rpow : (Real.sqrt q) ^ n = q ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      rw [hsq_rpow, ← Real.rpow_natCast q (Nat.floor (c * (n : ℝ))),
        ← Real.rpow_natCast q ((4 * K + 6) * roughCutoff κ n), ← Real.rpow_natCast q n,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      dsimp only [γ] at hDmax_le ⊢
      linarith
    have hpoly_le : (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R ≤
        (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
      have h1 : (n + 1 : ℝ) ^ R ≤ (2 * (n : ℝ)) ^ R := pow_le_pow_left₀ (by positivity) (by linarith) R
      have h2 : ((n : ℝ) + q) ^ R ≤ ((1 + q) * (n : ℝ)) ^ R :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) R
      calc
        (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R
          ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ)) ^ R * ((1 + q) * (n : ℝ)) ^ R :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * ((n : ℝ) ^ 2 * (n : ℝ) ^ R * (n : ℝ) ^ R) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
            congr 1; rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (8 * M_φ * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
            q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)
        = (8 * M_φ * M_g / singularSeries F 1) *
            (((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R) *
              (q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)) := by ring
      _ ≤ (8 * M_φ * M_g / singularSeries F 1) *
            (((2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2)) *
              (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpoly_le hq_ratio (by positivity) (by positivity)) (by positivity)
      _ = C_b4 * ((n : ℝ) ^ (2 * R + 2) / q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ))) := by
          dsimp only [C_b4]; rw [div_eq_mul_inv]; ring
      _ ≤ ε / 12 := hdn
  -- Combine all eventually-holds conditions and split `g n = g⁺ - g⁻`!
  filter_upwards [hev_n1, hev_δ1, hev_S_small, hev_R_small, hev_err2, hev_err3, hev_err4] with
    n hn hδ1 hS_small hR_small herr2 herr3 herr4 slope h hh
  have hn_pos : 0 < n := by omega
  have hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n := by
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hR : ((Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        calc
          (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ)
            ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
          _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
          _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
      dsimp only [γ] at h1
      nlinarith
    exact_mod_cast hR
  -- Split `g n = gPos - gNeg` on `m.sum = n ∧ ∀ d ∈ m, 0 < d` with `0 ≤ gPos, gNeg ≤ C₁ + C₂ * 2^{m.card}`.
  let gPos (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (g n m) 0 else 0
  let gNeg (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (-g n m) 0 else 0
  have hsplit_g : ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) → g n m = gPos m + (-1) * gNeg m :=
    fun m hsum hpos => by
    dsimp only [gPos, gNeg]
    rw [ite_eq_left ⟨hsum, hpos⟩, ite_eq_left ⟨hsum, hpos⟩]
    rcases le_total 0 (g n m) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  have hdisc_split :
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos -
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg := by
    have hcongr : directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
        directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (fun m => gPos m + (-1) * gNeg m) :=
      directedRoughDiscrepancy_congr_right F fun _ m hsum hgt =>
        hsplit_g m hsum fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)
    rw [hcongr, directedRoughDiscrepancy_add_right, directedRoughDiscrepancy_const_mul_right]
    ring
  -- Helper: bound `|directedRoughDiscrepancy ... (unsignedMarkType n c φ) hfun| ≤ ε / 2` for `hfun ∈ {gPos, gNeg}`.
  have hhalf_bd : ∀ hfun : Multiset ℕ → ℝ,
      (∀ m, 0 ≤ hfun m) → (∀ m, hfun m ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) →
      |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) hfun| ≤ ε / 2 := by
    intro hfun hf0 hf_ub
    have hfB : ∀ m ∈ roughPartitions n (roughCutoff κ n), hfun m.parts ≤ M_g := fun m hm => by
      have hcard_m : m.parts.card ≤ R := by
        have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
        have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
          have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
          have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
              (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              intro h'
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
              exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
                (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
          exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
        have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
        have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
          rw [le_div_iff₀ hκ0]
          have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
          nlinarith
        exact (Nat.le_floor_iff (by positivity)).mpr hc
      refine (hf_ub m.parts).trans ?_
      dsimp only [M_g]
      have hpow : (2 : ℝ) ^ m.parts.card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hcard_m
      linarith [mul_le_mul_of_nonneg_left hpow hC₂]
    have hmod_le : modelMeasure κ n hfun ≤ M_mod_bd := by
      have h1 : modelMeasure κ n hfun ≤ C₁ * modelMeasure κ n (fun _ => 1) +
          C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
        unfold modelMeasure
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have hlw : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        have h2 := mul_le_mul_of_nonneg_left (hf_ub m.parts) hlw
        linarith
      have hm1 := modelMeasure_one_le hκ0 hκ1 hn_pos
      have hm2 := modelMeasure_two_pow_le hκ0 hκ1 hn_pos
      have hκ_inv : 1 / κ ≤ 1 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
      have h2κ : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
        have hA : 2 / κ = 2 * (1 / κ) := by ring
        have hB : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
        linarith
      have hC1_bd : C₁ * modelMeasure κ n (fun _ => 1) ≤ C₁ * (1 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm1.trans hκ_inv) hC₁
      have hC2_bd : C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) ≤ C₂ * (3 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm2.trans h2κ) hC₂
      have hEq : C₁ * (1 / κ ^ 2) + C₂ * (3 / κ ^ 2) = (C₁ + 3 * C₂) / κ ^ 2 := by ring
      dsimp only [M_mod_bd]; linarith
    have hmain := abs_directedRoughDiscrepancy_unsignedMark_nonneg_le hq hκ0 hκ1 hn_pos hK8 hh
      hc0 (by linarith) hMφ hφ hf0 hMg0 hfB hdeg_room hδ1 hS_small hR_small
    -- Replace `modelMeasure κ n hfun` by `M_mod_bd` in each nonnegative coefficient!
    have hB1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
        ε / 4 := by
      have h1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
          (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_mod_bd * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le (by positivity)) (by positivity)
      linarith
    have hB2 : M_φ * modelMeasure κ n hfun *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)).trans herr2
    have hB3 :
        M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
      have ha : M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      have hb : M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      linarith
    linarith
  have hP := hhalf_bd gPos (fun m => by dsimp only [gPos]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gPos]; split_ifs with hsp
      · exact max_le ((le_abs_self _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  have hN := hhalf_bd gNeg (fun m => by dsimp only [gNeg]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gNeg]; split_ifs with hsp
      · exact max_le ((neg_le_abs _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  rw [hdisc_split]
  have htri := abs_sub (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos)
    (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg)
  linarith

/-- **UNCONDITIONAL 0-HYPOTHESIS DISCHARGE OF FIELD #8 (`ConcreteChar3AnalyticCore.unsigned_vanish`)**:
For EVERY finite field `F` with `3 ≤ |F|` (in particular every finite field of characteristic 3),
every unsigned tag `t ∈ {.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79}`, and
EVERY concrete tag `g : ConcreteChar3MarkTag` (all 14 tags, including `.primeIndicator`, `.signedZL`,
`.signedZH`, `.signedZL1a`, `.signedZL1b`, `.signedCutoff79`, `.signedTHigh`, `.minDeleted1a`,
`.minDeleted1b`, `.zeroSign`, and all unsigned tags), `tagDDir F κ n slope h t g` vanishes uniformly! -/
theorem concrete_unsigned_vanish_unconditional (hq : 3 ≤ Fintype.card F) :
    ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
        Finset ConcreteChar3MarkTag),
      ∀ g : ConcreteChar3MarkTag,
        VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t g) := by
  intro t ht g
  have hgB : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |tagWeight n g m| ≤ (12 : ℝ) + 2 * (2 : ℝ) ^ m.card := fun n hn m hsum hpos =>
    abs_tagWeight_le_two_pow hn g hsum hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · -- `.unsignedU0`: `c = 9/20`, clamped `φ t = if 0 ≤ t ∧ t ≤ 9/20 then 1 - t else 0`.
    let φU0 : ℝ → ℝ := fun t => if 0 ≤ t ∧ t ≤ (9 / 20 : ℝ) then 1 - t else 0
    have hφU0 : ∀ x, |φU0 x| ≤ 1 := fun x => by
      dsimp only [φU0]; split_ifs with h
      · rw [abs_le]; constructor <;> linarith [h.1, h.2]
      · simp
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 9 / 20)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) φU0 hφU0
      (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    refine directedRoughDiscrepancy_congr_left F fun hn m _ hgt => ?_
    change char3U0Type n m = unsignedMarkType n (9 / 20) φU0 m
    rw [char3U0Type_eq_unsignedMarkType]
    unfold unsignedMarkType
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hle : mass (partWeight n m) s ≤ (9 / 20 : ℝ)
    · have h0 : 0 ≤ mass (partWeight n m) s :=
        Finset.sum_nonneg fun x _ => (partWeight_pos hn (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)) x).le
      rw [ite_eq_left hle, ite_eq_left hle]
      dsimp only [φU0]; rw [ite_eq_left ⟨h0, hle⟩]
    · rw [ite_eq_right hle, ite_eq_right hle]
  · -- `.unsignedTLow`: `c = 9/20`, `φ = 1`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 9 / 20)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) (fun _ => 1)
      (fun _ => by norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    change directedRoughDiscrepancy F κ n slope h (char3TLowType n) (tagWeight n g) = _
    exact directedRoughDiscrepancy_congr_left F fun _ m _ _ => char3TLowType_eq_unsignedMarkType n m
  · -- `.unsignedConstOne`: `c = 0`, `φ = 1`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 0)
      le_rfl (by norm_num) zero_le_one (by norm_num) (by norm_num) (fun _ => 1)
      (fun _ => by norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    refine directedRoughDiscrepancy_congr_left F fun hn m _ hgt => ?_
    exact constOneType_eq_unsignedMarkType hn fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)
  · -- `.unsignedCutoff79`: `c = 79/200`, `φ t = if 0 < t then 1 else 0`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 79 / 200)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num)
      (fun t => if 0 < t then 1 else 0)
      (fun t => by split_ifs <;> norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    change directedRoughDiscrepancy F κ n slope h (cutoffSignedType n (79 / 200)) (tagWeight n g) = _
    exact directedRoughDiscrepancy_congr_left F fun _ m _ _ => cutoffSignedType_eq_unsignedMarkType n (79 / 200) m


/-! ### Unconditional Reduced Closure Bundle (Field #8 Discharged with 0 Hypotheses!) -/

/-- **Reduced Characteristic-3 Closure Core (`ConcreteChar3ReducedClosureCore F`)**:
Directly replaces `Char3ConcreteUnsigned.ConcreteChar3TwoEngineCore F` with Field #8
(`unsigned_vanish`) **COMPLETELY DISCHARGED UNCONDITIONALLY** (bypassing the unprovable
`HasConcreteUnsignedDivisorExpansion` and `ConcretePeelingCert` wrapper interfaces).
All Group-I fields (#1–#7), Field #8 (`unsigned_vanish`), Field #10 (`zero_sign`), and
Field #13 (`high_triangle`) are unconditionally proved; ONLY the three genuine signed/peeling
analytic engines remain:
- **#9 (Concrete Proposition 3.3)** on `ZRawType n I f ⊗ ZRawType n J g`
- **#12 (Concrete Proposition 2.6)** on `ZRawType n J g ⊗ ZRawType n I f`
- **#11 (Concrete Corollary 2.3(1) + Prop 3.3 minimal-prime deletion)** for `minDeleted1a` and `minDeleted1b`. -/
structure ConcreteChar3ReducedClosureCore (F : Type) [Field F] [Fintype F] [CharP F 3] : Prop where
  concrete_prop33_single_row :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g))
  concrete_prop26_reflection :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f))
  char3_min_prime_deletion :
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1a .signedZL1a) ∧
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1b .signedZL1b)

/-- Unconditional upgrade from `ConcreteChar3ReducedClosureCore F` to `ConcreteChar3AnalyticCore F`,
using `concrete_unsigned_vanish_unconditional` for Field #8! -/
theorem ConcreteChar3ReducedClosureCore.toConcreteChar3AnalyticCore
    {F : Type} [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3ReducedClosureCore F) : ConcreteChar3AnalyticCore F := by
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  refine ⟨concrete_unsigned_vanish_unconditional hq3, ?_, ?_, ?_, ?_, ?_⟩
  · -- Field #9
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      have h := H.concrete_prop33_single_row 0 (79 / 200) 0 (17 / 50) δ
        (Set.Ioc 0 (79 / 200)) (Set.Ioc 0 (17 / 50)) (fun _ => -1) id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun _ _ => by norm_num)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
      refine vanishes_congr' (fun κ n slope h => ?_) h
      change directedRoughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) (char3ZL1aType n) = _
      rw [signedCutoffType_eq_ZRawType, char3ZL1aType_eq_ZRawType]
    · intro δ hδ hM
      exact H.concrete_prop33_single_row 0 (10 / 27) 0 (10 / 27) δ
        (Set.Ioc 0 (10 / 27)) (Set.Ioc 0 (10 / 27)) id id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #10
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc 0 (17 / 50)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc (17 / 50) (10 / 27)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #11
    exact ⟨fun _ _ _ => H.char3_min_prime_deletion.1, fun _ _ _ => H.char3_min_prime_deletion.2⟩
  · -- Field #12
    intro δ hδ hM
    have h := H.concrete_prop26_reflection (17 / 50) (10 / 27) (1 / 2) (11 / 20) δ
      (Set.Ioc (17 / 50) (10 / 27)) (Set.Ico (1 / 2) (11 / 20)) id tieWeight hδ
      (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by norm_num; exact ⟨ht.1, ht.2.le⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (fun t _ => by unfold tieWeight; split_ifs <;> norm_num) hM
    refine vanishes_congr' (fun κ n slope h => ?_) h
    change directedRoughDiscrepancy F κ n slope h (char3THighType n) (char3ZL1bType n) = _
    rw [char3THighType_eq_ZRawType, char3ZL1bType_eq_ZRawType]
  · -- Field #13
    intro _ _ _ _ _ _
    exact concrete_high_triangle_vanish H.concrete_prop33_single_row H.concrete_prop26_reflection

/-- **Global Closure `DswCubicOT.E F = 0` from `ConcreteChar3ReducedClosureCore F`**
(with Field #8 unconditionally closed in this module!). -/
theorem concrete_char3_E_eq_zero_of_reduced_core (F : Type) [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3ReducedClosureCore F) : DswCubicOT.E F = 0 :=
  concrete_char3_E_eq_zero F H.toConcreteChar3AnalyticCore

end UnconditionalField8AndPeelingObstructions

end

end DswCubicOT.Char3UnsignedClosure
