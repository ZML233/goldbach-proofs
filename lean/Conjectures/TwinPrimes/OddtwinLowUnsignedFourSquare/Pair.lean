import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter
open UniqueFactorizationMonoid hiding moebius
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
open DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
namespace DswCubicOT.WeightedBox
noncomputable section
variable {F : Type} [Field F] [Fintype F]

set_option maxHeartbeats 4400000 in
/-- **Instantiation 2 — Quantitative Bound on `directedRoughDiscrepancy` for ANY Unsigned Mark
Paired Against ANY Nonnegative Degree-Type Functional `g ≥ 0`**. -/
theorem abs_directedRoughDiscrepancy_multi_nonneg_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K : ℕ} (hn : 0 < n) (hK : 8 ≤ K)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {φ : Multiset ℕ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ∀ t, |φ t| ≤ M_φ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ m, |φ m| ≤ B * 8^m.card) (hy : 1 ≤ roughCutoff κ n)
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
    |directedRoughDiscrepancy F κ n slope h (multiMark n c φ) g| ≤
      -- (1) Fundamental Lemma exponential tail (2-var `18` + 1-var `3` = `21`)
      (21 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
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
  have hS1 := DswCubicOT.Char3UnsignedClosure.singularSeries_one_le hq hh.1
  have hSh_pos : 0 < singularSeries F h := hS1.1.trans_le hS1.2
  have hMg_mod0 : 0 ≤ M_g_mod :=
    Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (hg0 m.parts)
  let ESet := squarefreeRoughDivisors F y D₀
  let E_cop := ESet.filter fun E => IsCoprime E h
  let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E)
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
  -- `Emp := empiricalPairMeasure F κ n slope h (multiMark n c φ) g`
  -- `EmpRelax` (drops `Squarefree A.1` & `Squarefree (A.1 * Y)` after expanding on `E_cop`)
  -- `ModCop` (replaces each `E ∈ E_cop` sum by its dyadic sieve main term)
  -- `ModFull := multiMain F κ n c φ * M_g_mod`
  let normC : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hnormC0 : 0 ≤ normC := by positivity
  let Emp : ℝ := empiricalPairMeasure F κ n slope h (multiMark n c φ) g
  let EmpRelax : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
      then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
  let ModCop : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))
  let ModFull : ℝ := multiMain F κ n c φ * M_g_mod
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
            · rw [ite_eq_left hc, multiMark_eq_divisor_sum hn hc0 φ hc.1, Finset.sum_mul]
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
      (18 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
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

    have hsw : (∑ E ∈ E_cop, |coeffE E| * (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 6 / κ * (B*(3/κ)^7) := by
      calc
        _ ≤ ∑ E ∈ ESet, |coeffE E| * (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ 2 * ∑ E ∈ ESet, |coeffE E| * (q ^ E.natDegree)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun E hE => ?_
            rw [mul_left_comm (2:ℝ)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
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

        _ ≤ 2 * ((3/κ)*(B*(3/κ)^7)) := mul_le_mul_of_nonneg_left
          (weighted_sum (F := F) hκ0 hκ1 hn hy hD_le hB hw) (by norm_num)
        _ = _ := by ring
    have hT1 : normC * ∑ E ∈ E_cop, |coeffE E| *
        (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
          (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤
        (18 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      have hEq : normC * ∑ E ∈ E_cop, |coeffE E| *
          (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) =
          (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
            (∑ E ∈ E_cop, |coeffE E| * (Nat.card (RayGroup E 0) : ℝ)⁻¹) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        dsimp only [normC]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne'] <;> ring
      rw [hEq]
      have h12 : (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
          (∑ E ∈ E_cop, |coeffE E| * (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 18 * Real.exp (2 * q) / κ ^ 2 * (B*(3/κ)^7) := by
        calc
          _ ≤ (3 * Real.exp (2 * q) / κ) * (6 / κ * (B*(3/κ)^7)) :=
              mul_le_mul hprod_norm_le hsw (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 18 * Real.exp (2 * q) / κ ^ 2 * (B*(3/κ)^7) := by ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h12 hMg_mod0) (by positivity)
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
      _ ≤ normC * (∑ E ∈ E_cop, |coeffE E| *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K))) +
          normC * (∑ E ∈ E_cop, M_φ *
            (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2))) +
          normC * (∑ _E ∈ E_cop, M_φ * (4 * q ^ D_max * ε_abs)) := by

          rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => ?_) hnormC0
          rw [mul_add, mul_add]
          have hb := hcoeff_abs E (Finset.mem_filter.mp hE).1
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))
            (mul_le_mul_of_nonneg_right hb (by positivity))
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
      dsimp only [ModFull, multiMain, P_sieve, ESet, D₀, coeffE]; ring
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
  -- STEP D: `|ModFull - modelMeasure κ n (multiMark n c φ) * M_g_mod|` via `abs_modelMeasure_multi_sub_M1_le`.
  have hStepD : |ModFull - modelMeasure κ n (multiMark n c φ) * M_g_mod| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
      M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by
    dsimp only [ModFull]
    rw [← sub_mul, abs_mul, abs_of_nonneg hMg_mod0, abs_sub_comm]
    have hM1 := abs_modelMeasure_multi_sub_M1_le hq hκ0 hκ1 hn hK hc0 hc1 hM hφ hB hw hy hdeg_room hδ1
    calc
      |modelMeasure κ n (multiMark n c φ) - multiMain F κ n c φ| * M_g_mod
        ≤ ((3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
            (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) +
            M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) * M_g_mod :=
          mul_le_mul_of_nonneg_right hM1 hMg_mod0
      _ = (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
          M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
          M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by ring
  -- Combine Steps A + B + C + D by triangle inequality!
  change |Emp - modelMeasure κ n (multiMark n c φ) * M_g_mod| ≤ _
  have h1 := abs_sub_le Emp EmpRelax (modelMeasure κ n (multiMark n c φ) * M_g_mod)
  have h2 := abs_sub_le EmpRelax ModCop (modelMeasure κ n (multiMark n c φ) * M_g_mod)
  have h3 := abs_sub_le ModCop ModFull (modelMeasure κ n (multiMark n c φ) * M_g_mod)
  have htri : |Emp - modelMeasure κ n (multiMark n c φ) * M_g_mod| ≤
      |Emp - EmpRelax| + |EmpRelax - ModCop| + |ModCop - ModFull| +
        |ModFull - modelMeasure κ n (multiMark n c φ) * M_g_mod| := by linarith
  have hsum := add_le_add (add_le_add (add_le_add hStepA hStepB) hStepC) hStepD
  refine htri.trans (hsum.trans (le_of_eq ?_))
  dsimp only [q, R, δ₀, M_g_mod]
  ring

end
end DswCubicOT.WeightedBox
