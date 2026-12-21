import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Mark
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
set_option maxHeartbeats 3400000 in
/-- **Instantiation 1 — Buchstab-Free / Mertens-Free Model Comparison**:
Compares `modelMeasure κ n (multiMark n c φ)` directly to `multiMain F κ n c φ`
by evaluating the 1-variable empirical rough sum two ways (`roughFiber_card_bounds` at `Q = 1`
versus `dyadic_sieve_weighted_bound` with exact CRT `card_monic_dvd_eq`). -/
theorem abs_modelMeasure_multi_sub_M1_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K : ℕ} (hn : 0 < n) (hK : 8 ≤ K)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {φ : Multiset ℕ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ∀ t, |φ t| ≤ M_φ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ m, |φ m| ≤ B * 8^m.card) (hy : 1 ≤ roughCutoff κ n)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    |modelMeasure κ n (multiMark n c φ) - multiMain F κ n c φ| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) +
      M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  let Emp₁ : ℝ := ((n : ℝ) / q ^ n) *
    ∑ A : M F n, if A.1 ∈ Rough F n y then multiMark n c φ (AsymmetricRough.factorDegreeType A.1) else 0
  -- Side A: Compare `Emp₁` to `modelMeasure κ n (multiMark n c φ)` via `roughFiber_card_bounds` at `Q = 1`.
  have hSideA : |Emp₁ - modelMeasure κ n (multiMark n c φ)| ≤ (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) := by
    have hpart :
        (∑ A : M F n, if A.1 ∈ Rough F n y then multiMark n c φ (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ m ∈ roughPartitions n y, multiMark n c φ m.parts * ((roughFiber (1 : F[X]) n y m).card : ℝ) := by
      have hdisj : (roughPartitions n y : Set (Nat.Partition n)).PairwiseDisjoint (roughFiber (1 : F[X]) n y) := by
        intro m₁ _ m₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro A h1 h2
        exact hne (Nat.Partition.ext
          ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
      have hbiU : (roughPartitions n y).biUnion (roughFiber (1 : F[X]) n y) =
          Finset.univ.filter fun A : M F n => A.1 ∈ Rough F n y := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, roughFiber,
          isCoprime_one_left, and_true]
        constructor
        · rintro ⟨_, _, hR, _⟩; exact hR
        · intro hR
          let m : Nat.Partition n :=
            ⟨AsymmetricRough.factorDegreeType A.1,
              fun hi => factorDegreeType_pos_of_rough hR _ hi,
              factorDegreeType_sum_of_rough hR⟩
          exact ⟨m, mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hR), hR, rfl⟩
      rw [← Finset.sum_filter, ← hbiU, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : ∀ A ∈ roughFiber (1 : F[X]) n y m,
          multiMark n c φ (AsymmetricRough.factorDegreeType A.1) = multiMark n c φ m.parts :=
        fun A hA => by rw [(Finset.mem_filter.mp hA).2.2.1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hEmp_diff :
        Emp₁ - modelMeasure κ n (multiMark n c φ) =
        ∑ m ∈ roughPartitions n y,
          multiMark n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m) := by
      dsimp only [Emp₁]
      rw [hpart, modelMeasure, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hEmp_diff]
    have hterm : ∀ m ∈ roughPartitions n y,
        |multiMark n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)| ≤
          lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) := by
      intro m hm
      have hcard_m : (m.parts.card : ℝ) ≤ (R : ℝ) := by
        have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
        have hmul : m.parts.card * (y + 1) ≤ n := by
          have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
          have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              intro h'
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
              exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
                (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
          exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
        have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
        have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
          rw [le_div_iff₀ hκ0]
          have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
          nlinarith
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hc
      have hfib := roughFiber_card_bounds (F := F) hq monic_one hn (by simp) m hm hδ1
      have hscale : |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m| ≤
          lambdaWeight n m * ((R : ℝ) * δ₀) := by
        have hle : ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) ≤ lambdaWeight n m := by
          calc
            ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
              ≤ ((n : ℝ) / q ^ n) * ((q ^ n / (n : ℝ)) * lambdaWeight n m) :=
                mul_le_mul_of_nonneg_left hfib.1 (by positivity)
            _ = lambdaWeight n m := by field_simp [hnpos.ne', (pow_pos hqpos n).ne']
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlw0 : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        calc
          lambdaWeight n m - ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
            = ((n : ℝ) / q ^ n) * ((q ^ n / (n : ℝ)) * lambdaWeight n m - ((roughFiber (1 : F[X]) n y m).card : ℝ)) := by
                field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ ((n : ℝ) / q ^ n) * ((m.parts.card : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m)) :=
                mul_le_mul_of_nonneg_left hfib.2 (by positivity)
          _ = lambdaWeight n m * ((m.parts.card : ℝ) * δ₀) := by
                field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ lambdaWeight n m * ((R : ℝ) * δ₀) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_m (by positivity)) hlw0
      rw [abs_mul]
      calc
        |multiMark n c φ m.parts| *
            |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m|
          ≤ (M_φ * (2 : ℝ) ^ m.parts.card) * (lambdaWeight n m * ((R : ℝ) * δ₀)) :=
            mul_le_mul (abs_multiMark_le hM hφ m.parts) hscale (abs_nonneg _) (by positivity)
        _ = lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) := by ring
    have hM2 := modelMeasure_two_pow_le hκ0 hκ1 hn
    have hκ_bd : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
      have h1 : 1 / κ ≤ 1 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
      have h2 : 2 / κ = 2 * (1 / κ) := by ring
      have h3 : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
      linarith
    calc
      |∑ m ∈ roughPartitions n y,
          multiMark n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)|
        ≤ ∑ m ∈ roughPartitions n y,
            |multiMark n c φ m.parts *
              (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ roughPartitions n y, lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) :=
          Finset.sum_le_sum hterm
      _ = M_φ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) * ((R : ℝ) * δ₀) := by
          unfold modelMeasure
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ M_φ * (3 / κ ^ 2) * ((R : ℝ) * δ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM2.trans hκ_bd) hM) (by positivity)
      _ = (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) := by ring
  -- Side B: Compare `Emp₁` to `multiMain F κ n c φ` via `multiMark_eq_divisor_sum`
  -- + `dyadic_sieve_weighted_bound` with exact CRT `card_monic_dvd_eq`.
  have hSideB : |Emp₁ - multiMain F κ n c φ| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
    let D₀ := Nat.floor (c * (n : ℝ))
    let ESet := squarefreeRoughDivisors F y D₀
    let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E)
    have hcoeff_abs : ∀ E ∈ ESet, |coeffE E| ≤ M_φ := fun E hE => by
      dsimp only [coeffE]
      rw [abs_mul]
      have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
      have hmob1 : |(moebius F E : ℝ)| = 1 := by
        unfold moebius; rw [hsq.moebius_eq]; push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hmob1, one_mul]; exact hφ _
    -- Expand `Emp₁` over `E ∈ ESet`.
    have hEmp_exp :
        (∑ A : M F n, if A.1 ∈ Rough F n y then multiMark n c φ (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ E ∈ ESet, coeffE E * ∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
      calc
        _ = ∑ A : M F n, ∑ E ∈ ESet,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hR : A.1 ∈ Rough F n y
            · rw [ite_eq_left hR, multiMark_eq_divisor_sum hn hc0 φ hR]
              refine Finset.sum_congr rfl fun E _ => by rw [ite_eq_left hR]
            · rw [ite_eq_right hR]; simp [hR]
        _ = ∑ E ∈ ESet, ∑ A : M F n,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := Finset.sum_comm
        _ = ∑ E ∈ ESet, coeffE E * ∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun E _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    -- Define the non-squarefree-relaxed sum `Emp₁'` (avoiding `smallPrimes F y` without `Squarefree A.1`).
    let Emp₁' : ℝ := ((n : ℝ) / q ^ n) *
      ∑ E ∈ ESet, coeffE E *
        ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0
    -- Bound `|Emp₁ - Emp₁'| ≤ M_φ * 2^R * n^2 / q^(y+1)`.
    have hnsq_err : |Emp₁ - Emp₁'| ≤ M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
      have hdiff : Emp₁ - Emp₁' = ((n : ℝ) / q ^ n) *
          ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)) := by
        dsimp only [Emp₁, Emp₁']
        rw [hEmp_exp, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun E _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hinner : ∀ E ∈ ESet,
          |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)| =
          ∑ A : M F n,
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
        intro E _
        rw [abs_sub_comm, ← Finset.sum_sub_distrib]
        have hpt : ∀ A : M F n,
            (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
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
            by_cases h2 : Squarefree A.1 <;>
            by_cases h3 : E ∣ A.1 <;>
            simp [h1, h2, h3]
        rw [Finset.sum_congr rfl fun A _ => hpt A, abs_of_nonneg (Finset.sum_nonneg fun A _ => by split_ifs <;> norm_num)]
      have hbad_sum :
          (∑ E ∈ ESet, |coeffE E| *
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) ≤
          M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by
        calc
          _ ≤ ∑ E ∈ ESet, M_φ *
                ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun E hE =>
                mul_le_mul_of_nonneg_right (hcoeff_abs E hE)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          _ = M_φ * ∑ A : M F n, ∑ E ∈ ESet,
                if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ M_φ * ∑ A : M F n,
                if (∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1) then (2 : ℝ) ^ R else 0 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) hM
              by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1
              · have hex : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1 := by
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hcond.2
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
                rw [ite_eq_left hex]
                have hfilt : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) =
                    ((ESet.filter fun E => E ∣ A.1).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hfeq : (ESet.filter fun E => (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1) =
                      ESet.filter fun E => E ∣ A.1 := by
                    ext E; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2, h2⟩⟩
                  rw [hfeq]
                rw [hfilt]
                have hc1 := card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2
                have hc2 := card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1
                have hnat : (ESet.filter fun E => E ∣ A.1).card ≤ 2 ^ R :=
                  hc1.trans (Nat.pow_le_pow_right (by omega) hc2)
                exact_mod_cast hnat
              · have hzero : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1⟩
                rw [hzero]
                split_ifs <;> positivity
          _ = M_φ * (((Finset.univ.filter fun A : M F n =>
                ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1).card : ℝ) * (2 : ℝ) ^ R) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ M_φ * (((n : ℝ) * q ^ (n - y - 1)) * (2 : ℝ) ^ R) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM
              have hcard := card_large_prime_sq_dvd_le (F := F) n y
              dsimp only [q]; exact_mod_cast hcard
          _ = M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by ring
      have hq_cancel : ((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1)) = (n : ℝ) ^ 2 / q ^ (y + 1) := by
        have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        field_simp [(pow_pos hqpos _).ne']
      calc
        ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0))|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
                (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun E _ => abs_mul _ _
        _ = ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
            congr 1; refine Finset.sum_congr rfl fun E hE => by rw [hinner E hE]
        _ ≤ ((n : ℝ) / q ^ n) * (M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1))) :=
            mul_le_mul_of_nonneg_left hbad_sum (by positivity)
        _ = M_φ * (2 : ℝ) ^ R * (((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1))) := by ring
        _ = M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by rw [hq_cancel]; ring
    -- Bound `|Emp₁' - multiMain F κ n c φ|` via `dyadic_sieve_weighted_bound` on each `E ∈ ESet`.
    have hsieve_err : |Emp₁' - multiMain F κ n c φ| ≤
        (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      let u₀ (π : F[X]) : ℝ := (q ^ π.natDegree)⁻¹
      have hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₀ π := fun _ _ => by dsimp only [u₀]; positivity
      have hu_bd : ∀ π ∈ smallPrimes (F := F) y, u₀ π ≤ 2 / q ^ π.natDegree := fun π _ => by
        dsimp only [u₀]; rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hE_sieve : ∀ E ∈ ESet,
          |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))| ≤
          (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
            ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        intro E hE
        obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
        let W (A : M F n) : ℝ := if E ∣ A.1 then 1 else 0
        have hsum_eq :
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 := by
          refine Finset.sum_congr rfl fun A _ => by dsimp only [W]; split_ifs <;> simp_all
        rw [hsum_eq]
        have hAP : ∀ S : Finset F[X], S ⊆ smallPrimes (F := F) y →
            (∏ π ∈ S, π).natDegree ≤ (4 * K + 6) * y →
            |(∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π)| ≤
            0 * (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π) + 0 := by
          intro S hST hSdeg
          have hSm : (∏ π ∈ S, π).Monic :=
            monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
          have hcop : IsCoprime E (∏ π ∈ S, π) := by
            refine IsCoprime.prod_right fun π hπ => ?_
            have hπ' := mem_smallPrimes.mp (hST hπ)
            by_contra hnc
            have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
            have hmem := (AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩
            have := hErough π hmem; omega
          have hEDm : (E * ∏ π ∈ S, π).Monic := hEm.mul hSm
          have hEDdeg : (E * ∏ π ∈ S, π).natDegree ≤ n := by
            rw [hEm.natDegree_mul hSm]; omega
          have hsum_card :
              (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
              ((Finset.univ.filter fun A : M F n => E * (∏ π ∈ S, π) ∣ A.1).card : ℝ) := by
            have h1 : (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
                ∑ A : M F n, if E * (∏ π ∈ S, π) ∣ A.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              have hiff : ((∏ π ∈ S, π) ∣ A.1 ∧ E ∣ A.1) ↔ E * (∏ π ∈ S, π) ∣ A.1 :=
                ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd h2 h1,
                 fun h => ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩⟩
              dsimp only [W]
              by_cases hD : (∏ π ∈ S, π) ∣ A.1 <;> by_cases hEd : E ∣ A.1 <;> simp_all
            rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_card, card_monic_dvd_eq n hEDm hEDdeg, Nat.cast_pow]
          have hprod_u : (∏ π ∈ S, u₀ π) = (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hd : (∏ π ∈ S, π).natDegree = ∑ π ∈ S, π.natDegree :=
              natDegree_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
            dsimp only [u₀]
            rw [hd, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
          rw [hprod_u]
          have hEq : q ^ (n - (E * ∏ π ∈ S, π).natDegree) =
              q ^ n * (q ^ E.natDegree)⁻¹ * (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hsplit : q ^ n = q ^ (n - (E * ∏ π ∈ S, π).natDegree) *
                q ^ E.natDegree * q ^ (∏ π ∈ S, π).natDegree := by
              rw [← pow_add, ← pow_add]; congr 1
              rw [hEm.natDegree_mul hSm]; omega
            rw [hsplit]
            field_simp [(pow_pos hqpos _).ne']
          change |q ^ (n - (E * ∏ π ∈ S, π).natDegree) - _| ≤ _
          rw [hEq, sub_self, abs_zero]
          norm_num
        have hds := dyadic_sieve_weighted_bound hq hK le_rfl W
          (fun A => by dsimp only [W]; split_ifs <;> norm_num)
          u₀ hu0 hu_bd (by positivity) le_rfl le_rfl hAP
        simpa only [zero_mul, add_zero, mul_zero] using hds
      have hdiff : Emp₁' - multiMain F κ n c φ =
          ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) := by
        dsimp only [Emp₁', multiMain, ESet, D₀, coeffE, u₀]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne']
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          dsimp only [u₀]; linarith
      calc
        ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E * _|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              ((q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
                ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hE_sieve E hE) (abs_nonneg _)

        _ = ((n : ℝ) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) *
              (∑ E ∈ ESet, |coeffE E| * (q ^ E.natDegree)⁻¹) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun E _ => ?_
            field_simp [(pow_pos hqpos n).ne'] <;> ring
        _ ≤ (Real.exp (2 * q) / κ) * ((3 / κ) * (B*(3/κ)^7)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hpre (weighted_sum (F := F) hκ0 hκ1 hn hy hD_le hB hw)
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
        _ = (3 * Real.exp (2 * q) / κ ^ 2) * (B*(3/κ)^7) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
    have htri := abs_sub_le Emp₁ Emp₁' (multiMain F κ n c φ)
    linarith
  have htri := abs_sub_le (modelMeasure κ n (multiMark n c φ)) Emp₁ (multiMain F κ n c φ)
  rw [abs_sub_comm (modelMeasure κ n (multiMark n c φ)) Emp₁] at htri
  linarith

end
end DswCubicOT.WeightedBox
