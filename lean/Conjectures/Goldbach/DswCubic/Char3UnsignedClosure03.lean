import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure02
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

/-! ## Section 3: Generic One-Sided Dyadic Bonferroni Sieve & Buchstab-Free Model Bridge -/

section GenericDyadicBonferroniSieve

variable {F : Type} [Field F] [Fintype F]

/-- Local survival product `∏_{π ∈ B} (1 - u π)`. -/
def sieveAvoid (u : F[X] → ℝ) (B : Finset F[X]) : ℝ :=
  ∏ π ∈ B, (1 - u π)

/-- Even-order Bonferroni upper model `∑_{r ≤ 2k} (-1)^r ∑_{L ⊆ B, |L| = r} ∏_{π ∈ L} u π`. -/
def sieveUpper (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * ∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π

/-- Odd-order Bonferroni tail model `∑_{L ⊆ B, |L| = 2k+1} ∏_{π ∈ L} u π`. -/
def sieveTail (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ B.powersetCard (2 * k + 1), ∏ π ∈ L, u π

omit [Fintype F] in
/-- Equivalent filtered-powerset form of `sieveUpper`. -/
theorem sieveUpper_eq_filter_powerset (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) :
    sieveUpper u B k =
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k), (-1 : ℝ) ^ L.card * ∏ π ∈ L, u π := by
  unfold sieveUpper
  have hpart : B.powerset.filter (fun L => L.card ≤ 2 * k) =
      (Finset.range (2 * k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hLB, hcard⟩; exact ⟨L.card, by omega, hLB, rfl⟩
    · rintro ⟨r, hr, hLB, rfl⟩; exact ⟨hLB, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [(Finset.mem_powersetCard.mp hL).2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Equivalent filtered-powerset form of `Bonferroni.upper ((B.filter P).card) k`. -/
theorem bonferroni_upper_eq_filter_powerset {α : Type*} [DecidableEq α]
    (B : Finset α) (P : α → Prop) [DecidablePred P] (k : ℕ) :
    DswCubicOT.Bonferroni.upper (B.filter P).card k =
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k),
        if ∀ p ∈ L, P p then (-1 : ℝ) ^ L.card else 0 := by
  rw [DswCubicOT.Bonferroni.upper_eq_subset_sum]
  have hpart : B.powerset.filter (fun L => L.card ≤ 2 * k) =
      (Finset.range (2 * k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hLB, hcard⟩; exact ⟨L.card, by omega, hLB, rfl⟩
    · rintro ⟨r, hr, hLB, rfl⟩; exact ⟨hLB, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [(Finset.mem_powersetCard.mp hL).2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

omit [Fintype F] in
/-- Bernoulli-mixture proof of the blockwise model Bonferroni bounds for arbitrary `u : F[X] → [0, 1]`. -/
theorem sieveBlock_bounds (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu1 : ∀ π ∈ B, u π ≤ 1) :
    sieveAvoid u B ≤ sieveUpper u B k ∧
      sieveUpper u B k - sieveAvoid u B ≤ sieveTail u B k := by
  let w (S : Finset F[X]) : ℝ := (∏ π ∈ S, u π) * (∏ π ∈ B \ S, (1 - u π))
  have hw0 : ∀ S ∈ B.powerset, 0 ≤ w S := fun S hS =>
    mul_nonneg (Finset.prod_nonneg fun π hπ => hu0 π (Finset.mem_powerset.mp hS hπ))
      (Finset.prod_nonneg fun π hπ => sub_nonneg.mpr (hu1 π (Finset.mem_sdiff.mp hπ).1))
  -- Marginal identity: for every `L ⊆ B`, `∑_{S ⊆ B, L ⊆ S} w S = ∏_{π ∈ L} u π`.
  have hmarg : ∀ L ∈ B.powerset,
      (∑ S ∈ B.powerset, if L ⊆ S then w S else 0) = ∏ π ∈ L, u π := by
    intro L hL
    have hLB : L ⊆ B := Finset.mem_powerset.mp hL
    rw [← Finset.sum_filter]
    have hbij :
        (∑ S ∈ B.powerset.filter (fun S => L ⊆ S), w S) =
        ∑ T ∈ (B \ L).powerset, (∏ π ∈ L, u π) * ((∏ π ∈ T, u π) * (∏ π ∈ (B \ L) \ T, (1 - u π))) := by
      refine Finset.sum_nbij' (fun S => S \ L) (fun T => L ∪ T)
        (fun S hS => by
          obtain ⟨hSB, _⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSB) subset_rfl))
        (fun T hT => by
          have hT' := Finset.mem_powerset.mp hT
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset hLB (hT'.trans Finset.sdiff_subset)),
              Finset.subset_union_left⟩)
        (fun S hS => by
          have hLS := (Finset.mem_filter.mp hS).2
          exact Finset.union_sdiff_of_subset hLS)
        (fun T hT => by
          have hdisj : Disjoint T L :=
            Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx)).2
          rw [Finset.union_sdiff_cancel_left hdisj.symm])
        (fun S hS => by
          obtain ⟨hSB, hLS⟩ := Finset.mem_filter.mp hS
          have hdisj : Disjoint L (S \ L) := Finset.disjoint_sdiff
          have hS_eq : S = L ∪ (S \ L) := (Finset.union_sdiff_of_subset hLS).symm
          have hsdiff_eq : B \ S = (B \ L) \ (S \ L) := by
            ext x
            simp only [Finset.mem_sdiff]
            tauto
          dsimp only [w]
          conv_lhs => rw [hS_eq, Finset.prod_union hdisj, ← hS_eq, hsdiff_eq]
          ring)
    rw [hbij, ← Finset.mul_sum]
    have hprod_one :
        (∑ T ∈ (B \ L).powerset, (∏ π ∈ T, u π) * (∏ π ∈ (B \ L) \ T, (1 - u π))) = 1 := by
      rw [← Finset.prod_add (s := B \ L) (f := u) (g := fun π => 1 - u π)]
      exact Finset.prod_eq_one fun π _ => by ring
    rw [hprod_one, mul_one]
  -- Evaluate the Bernoulli expectation of `avoid`, `upper`, and `choose (2k+1)`.
  have hAvoid_eq : sieveAvoid u B = ∑ S ∈ B.powerset, w S * DswCubicOT.Bonferroni.avoid S.card := by
    rw [Finset.sum_eq_single (∅ : Finset F[X])]
    · simp [w, sieveAvoid, DswCubicOT.Bonferroni.avoid]
    · intro S _ hne
      have hc : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [DswCubicOT.Bonferroni.avoid, hc]
    · intro h; exact absurd (Finset.empty_mem_powerset B) h
  have hChoose_eq : ∀ r : ℕ,
      (∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π) =
        ∑ S ∈ B.powerset, w S * (S.card.choose r : ℝ) := by
    intro r
    calc
      (∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π)
        = ∑ L ∈ B.powersetCard r, ∑ S ∈ B.powerset, if L ⊆ S then w S else 0 :=
            Finset.sum_congr rfl fun L hL =>
              (hmarg L (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hL).1)).symm
      _ = ∑ S ∈ B.powerset, ∑ L ∈ B.powersetCard r, if L ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ S ∈ B.powerset, w S * (S.card.choose r : ℝ) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hfilt : (B.powersetCard r).filter (fun L => L ⊆ S) = S.powersetCard r := by
              ext L
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun ⟨⟨_, hr⟩, hLS⟩ => ⟨hLS, hr⟩,
                fun ⟨hLS, hr⟩ => ⟨⟨hLS.trans (Finset.mem_powerset.mp hS), hr⟩, hLS⟩⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
              nsmul_eq_mul, mul_comm]
  have hUpper_eq : sieveUpper u B k = ∑ S ∈ B.powerset, w S * DswCubicOT.Bonferroni.upper S.card k := by
    unfold sieveUpper DswCubicOT.Bonferroni.upper
    simp_rw [hChoose_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  have hTail_eq : sieveTail u B k = ∑ S ∈ B.powerset, w S * (S.card.choose (2 * k + 1) : ℝ) :=
    hChoose_eq (2 * k + 1)
  rw [hAvoid_eq, hUpper_eq, hTail_eq, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (DswCubicOT.Bonferroni.block_bounds S.card k).2.1 (hw0 S hS)
  · refine Finset.sum_le_sum fun S hS => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (DswCubicOT.Bonferroni.block_bounds S.card k).2.2 (hw0 S hS)

omit [Fintype F] in
/-- Block survival lower bound `exp (-6) ≤ sieveAvoid u B` whenever `0 ≤ u ≤ 2/3` and `∑_B u ≤ 2`. -/
theorem sieveAvoid_ge_exp_neg_six (u : F[X] → ℝ) (B : Finset F[X])
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu23 : ∀ π ∈ B, u π ≤ 2 / 3)
    (hMass : (∑ π ∈ B, u π) ≤ 2) :
    Real.exp (-6) ≤ sieveAvoid u B := by
  have hv_pos : ∀ π ∈ B, 0 < 1 - u π := fun π hπ => by linarith [hu23 π hπ]
  have hprod_pos : 0 < sieveAvoid u B := Finset.prod_pos hv_pos
  apply (Real.log_le_log_iff (Real.exp_pos _) hprod_pos).mp
  rw [Real.log_exp, sieveAvoid, Real.log_prod fun π hπ => (hv_pos π hπ).ne']
  have hS : (∑ π ∈ B, -3 * u π) ≤ ∑ π ∈ B, Real.log (1 - u π) := by
    refine Finset.sum_le_sum fun π hπ => ?_
    have hp : 0 < 1 - u π := hv_pos π hπ
    have hq : u π / (1 - u π) ≤ 3 * u π :=
      (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg (hu0 π hπ) (show 0 ≤ 2 - 3 * u π by linarith [hu23 π hπ])])
    calc
      -3 * u π ≤ -(u π / (1 - u π)) := by linarith
      _ = 1 - (1 - u π)⁻¹ := by field_simp [hp.ne']; ring
      _ ≤ Real.log (1 - u π) := Real.one_sub_inv_le_log_of_pos hp
  rw [← Finset.mul_sum] at hS
  linarith

omit [Fintype F] in
/-- Relative block tail bound `sieveTail u B k ≤ localRelativeTail k * sieveAvoid u B`. -/
theorem sieveTail_le_relative (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu23 : ∀ π ∈ B, u π ≤ 2 / 3)
    (hMass : (∑ π ∈ B, u π) ≤ 2) :
    sieveTail u B k ≤ DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail k * sieveAvoid u B := by
  let r := 2 * k + 1
  have htail_exp : sieveTail u B k ≤ Real.exp 4 / (2 : ℝ) ^ r := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).2
    calc
      sieveTail u B k * (2 : ℝ) ^ r
        = ∑ L ∈ B.powersetCard r, ∏ π ∈ L, (2 * u π) := by
            unfold sieveTail
            rw [mul_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hL).2]
      _ ≤ ∑ L ∈ B.powerset, ∏ π ∈ L, (2 * u π) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun L hL => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hL).1)
              (fun L hL _ => Finset.prod_nonneg fun π hπ =>
                mul_nonneg (by norm_num) (hu0 π (Finset.mem_powerset.mp hL hπ)))
      _ = ∏ π ∈ B, (2 * u π + 1) := by
            rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one]
      _ ≤ ∏ π ∈ B, Real.exp (2 * u π) :=
            Finset.prod_le_prod₀ (fun π hπ => by linarith [hu0 π hπ])
              (fun π _ => Real.add_one_le_exp _)
      _ = Real.exp (2 * ∑ π ∈ B, u π) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)
  have h10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    sieveTail u B k ≤ Real.exp 4 / (2 : ℝ) ^ r := htail_exp
    _ = (Real.exp 10 / (2 : ℝ) ^ r) * Real.exp (-6) := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    _ ≤ DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail k * Real.exp (-6) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h10 (by positivity)) (Real.exp_pos _).le
    _ ≤ DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail k * sieveAvoid u B :=
          mul_le_mul_of_nonneg_left (sieveAvoid_ge_exp_neg_six u B hu0 hu23 hMass)
            (by unfold DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail; positivity)

/-- Dyadic block hit mass is at most `2` for ANY `u π ≤ 2 / q^{deg π}` on monic primes. -/
theorem dyadicBlock_u_hitMass_le (u : F[X] → ℝ) (T : Finset F[X]) (y i : ℕ)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π)
    (hu : ∀ π ∈ T, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    (∑ π ∈ dyadicBlock T natDegree y i, u π) ≤ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  let b := dyadicCap y i
  let a := b / 2 + 1
  let S := dyadicBlock T natDegree y i
  let PB : Finset F[X] := (Finset.Ico a (b + 1)).biUnion (primesAtDegree (F := F))
  have hS : S ⊆ PB := by
    intro π hπ
    obtain ⟨hπT, hlo, hhi⟩ := Finset.mem_filter.mp hπ
    rw [dyadicCap_succ] at hlo
    exact Finset.mem_biUnion.mpr ⟨π.natDegree, Finset.mem_Ico.mpr ⟨by dsimp only [a]; omega, by omega⟩,
      mem_primesAtDegree_iff.mpr ⟨(hT π hπT).1, rfl, (hT π hπT).2⟩⟩
  have ha : (0 : ℝ) < (a : ℝ) := by dsimp only [a]; positivity
  have hCard : (Finset.Ico a (b + 1)).card ≤ a := by rw [Nat.card_Ico]; dsimp only [a]; omega
  have hpb_sum :
      (∑ π ∈ PB, (2 : ℝ) / q ^ π.natDegree) =
      ∑ d ∈ Finset.Ico a (b + 1), ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d) := by
    have hd : ((Finset.Ico a (b + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
      intro d _ e _ h
      exact Finset.disjoint_left.mpr fun _ hd' he' =>
        h ((mem_primesAtDegree_iff.mp hd').2.1.symm.trans (mem_primesAtDegree_iff.mp he').2.1)
    rw [Finset.sum_biUnion hd]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hπ => congrArg (fun k => (2 : ℝ) / q ^ k) (mem_primesAtDegree_iff.mp hπ).2.1
  calc
    (∑ π ∈ S, u π) ≤ ∑ π ∈ S, (2 : ℝ) / q ^ π.natDegree :=
      Finset.sum_le_sum fun π hπ => hu π (Finset.mem_filter.mp hπ).1
    _ ≤ ∑ π ∈ PB, (2 : ℝ) / q ^ π.natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    _ = ∑ d ∈ Finset.Ico a (b + 1), ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d) := hpb_sum
    _ ≤ ∑ _d ∈ Finset.Ico a (b + 1), (2 : ℝ) / (a : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have haD : a ≤ d := (Finset.mem_Ico.mp hd).1
      have hD : (0 : ℝ) < (d : ℝ) := ha.trans_le (by exact_mod_cast haD)
      have hN : ((primesAtDegree (F := F) d).card : ℝ) * (d : ℝ) ≤ q ^ d := by
        rw [card_primesAtDegree_eq_card_P]
        dsimp only [q]
        exact_mod_cast DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d
          (by dsimp only [a] at haD; omega)
      calc
        ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d)
          ≤ (2 : ℝ) / (d : ℝ) := by
            rw [← mul_div_assoc]
            exact (div_le_div_iff₀ (by positivity) hD).2 (by nlinarith)
        _ ≤ (2 : ℝ) / (a : ℝ) := div_le_div_of_nonneg_left (by norm_num) ha (by exact_mod_cast haD)
    _ = (((Finset.Ico a (b + 1)).card : ℕ) : ℝ) * ((2 : ℝ) / (a : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ 2 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ha).2
        (by nlinarith [show ((Finset.Ico a (b + 1)).card : ℝ) ≤ (a : ℝ) by exact_mod_cast hCard])

/-- Polynomial upper bound `∏_{π ∈ smallPrimes F y} (1 + u π) ≤ 9 * (y + 1)^2` for any
`0 ≤ u π ≤ 2 / q^{deg π}` on `smallPrimes F y`. -/
theorem prod_one_add_smallPrimes_le (u : F[X] → ℝ) (y : ℕ)
    (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    (∏ π ∈ smallPrimes (F := F) y, (1 + u π)) ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hsum_le : (∑ π ∈ smallPrimes (F := F) y, u π) ≤ 2 * (1 + Real.log ((y : ℝ) + 1)) := by
    have hpart : smallPrimes (F := F) y = (Finset.Icc 1 y).biUnion (primesAtDegree (F := F)) := by
      ext p
      simp only [mem_smallPrimes, Finset.mem_biUnion, Finset.mem_Icc, mem_primesAtDegree_iff]
      constructor
      · rintro ⟨hm, hi, hle⟩; exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
      · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩; exact ⟨hm, hi, hle⟩
    calc
      (∑ π ∈ smallPrimes (F := F) y, u π)
        ≤ ∑ π ∈ smallPrimes (F := F) y, (2 : ℝ) / q ^ π.natDegree := Finset.sum_le_sum hu
      _ = ∑ d ∈ Finset.Icc 1 y, ∑ π ∈ primesAtDegree (F := F) d, (2 : ℝ) / q ^ π.natDegree := by
          rw [hpart, Finset.sum_biUnion]
          intro d₁ _ d₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (2 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
          have hc : ∀ π ∈ primesAtDegree (F := F) d, (2 : ℝ) / q ^ π.natDegree = (2 : ℝ) / q ^ d :=
            fun π hπ => by rw [(mem_primesAtDegree_iff.mp hπ).2.1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
          have hN : ((primesAtDegree (F := F) d).card : ℝ) * (d : ℝ) ≤ q ^ d := by
            rw [card_primesAtDegree_eq_card_P]
            dsimp only [q]
            exact_mod_cast DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
          exact (div_le_div_iff₀ (by positivity) hdR).2 (by nlinarith)
      _ = 2 * ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]
      _ ≤ 2 * (1 + Real.log ((y : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hI : Finset.Icc 1 y = Finset.Ioc 0 y := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
          rw [hI]
          cases y with
          | zero => simp
          | succ y' =>
            have ht := harmonic_tail_le_one_add_log (show 0 < y' + 1 by omega)
            have hdiv : ((y' + 1 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) + 1) = ((y' + 1 : ℕ) : ℝ) := by simp
            rw [hdiv] at ht
            have hlog_le : Real.log ((y' + 1 : ℕ) : ℝ) ≤ Real.log (((y' + 1 : ℕ) : ℝ) + 1) :=
              Real.log_le_log (by positivity) (by linarith)
            linarith
  have h1 : (∏ π ∈ smallPrimes (F := F) y, (1 + u π)) ≤ Real.exp (∑ π ∈ smallPrimes (F := F) y, u π) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun π hπ => by linarith [hu0 π hπ]) fun π _ => ?_
    linarith [Real.add_one_le_exp (u π)]
  calc
    (∏ π ∈ smallPrimes (F := F) y, (1 + u π))
      ≤ Real.exp (2 * (1 + Real.log ((y : ℝ) + 1))) := h1.trans (Real.exp_le_exp.mpr hsum_le)
    _ = Real.exp 2 * (Real.exp (Real.log ((y : ℝ) + 1))) ^ 2 := by
        rw [show (2 : ℝ) * (1 + Real.log ((y : ℝ) + 1)) = 2 + (2 : ℕ) * Real.log ((y : ℝ) + 1) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul]
    _ = Real.exp 2 * ((y : ℝ) + 1) ^ 2 := by rw [Real.exp_log (by positivity)]
    _ ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        rw [he2]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

/-- Exponential relative bounds for the dyadic product of `sieveUpper` and `sieveTail` over
`J = range (y + 1)` with ranks `k i = K + i` (`K ≥ 8`). -/
theorem sieve_dyadic_exp_bounds (hq : 3 ≤ Fintype.card F) (u : F[X] → ℝ) (y K : ℕ) (hK : 8 ≤ K)
    (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    let J := Finset.range (y + 1)
    let B := dyadicBlock (smallPrimes (F := F) y) natDegree y
    let V := ∏ π ∈ smallPrimes (F := F) y, (1 - u π)
    V ≤ (∏ i ∈ J, sieveUpper u (B i) (K + i)) ∧
    (∏ i ∈ J, sieveUpper u (B i) (K + i)) - V ≤ V * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ∧
    (∑ i ∈ J, sieveTail u (B i) (K + i) * ∏ j ∈ J.erase i, sieveUpper u (B j) (K + j)) ≤
      V * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
  dsimp only
  let J := Finset.range (y + 1)
  let B := dyadicBlock (smallPrimes (F := F) y) natDegree y
  let v (i : ℕ) := sieveAvoid u (B i)
  let U (i : ℕ) := sieveUpper u (B i) (K + i)
  let E (i : ℕ) := sieveTail u (B i) (K + i)
  let δ (i : ℕ) := DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail (K + i)
  let σ := ∑ i ∈ J, δ i
  have hT_props : ∀ π ∈ smallPrimes (F := F) y, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := mem_smallPrimes.mp hπ; ⟨h.1, h.2.1⟩
  have hB_sub : ∀ i, B i ⊆ smallPrimes (F := F) y := fun i => Finset.filter_subset _ _
  have hu23 : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / 3 := fun π hπ => by
    have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ π.natDegree := by
      have h1 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (hT_props π hπ).2.natDegree_pos)
      exact_mod_cast h1
    exact (hu π hπ).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3)
  have hV_eq : (∏ π ∈ smallPrimes (F := F) y, (1 - u π)) = ∏ i ∈ J, v i := by
    have hcov := dyadicBlock_cover (smallPrimes (F := F) y) natDegree y fun π hπ =>
      ⟨(mem_smallPrimes.mp hπ).2.1.natDegree_pos, (mem_smallPrimes.mp hπ).2.2⟩
    have hdisj : (J : Set ℕ).PairwiseDisjoint B := fun i _ j _ hne =>
      dyadicBlock_disjoint (smallPrimes (F := F) y) natDegree y hne
    conv_lhs => rw [← hcov, Finset.prod_biUnion hdisj]
    rfl
  have hv0 : ∀ i ∈ J, 0 ≤ v i := fun i _ =>
    Finset.prod_nonneg fun π hπ => by linarith [hu23 π (hB_sub i hπ)]
  have hMass : ∀ i ∈ J, (∑ π ∈ B i, u π) ≤ 2 := fun i _ =>
    dyadicBlock_u_hitMass_le u (smallPrimes (F := F) y) y i hT_props hu
  have hblk : ∀ i ∈ J, v i ≤ U i ∧ U i - v i ≤ E i := fun i _ =>
    sieveBlock_bounds u (B i) (K + i) (fun π hπ => hu0 π (hB_sub i hπ))
      (fun π hπ => by linarith [hu23 π (hB_sub i hπ)])
  have hU0 : ∀ i ∈ J, 0 ≤ U i := fun i hi => (hv0 i hi).trans (hblk i hi).1
  have hrel : ∀ i ∈ J, E i ≤ δ i * v i := fun i hi =>
    sieveTail_le_relative u (B i) (K + i) (fun π hπ => hu0 π (hB_sub i hπ))
      (fun π hπ => hu23 π (hB_sub i hπ)) (hMass i hi)
  have hU_exp : ∀ i ∈ J, U i ≤ v i * Real.exp (δ i) := fun i hi => by
    calc
      U i ≤ v i + E i := by linarith [(hblk i hi).2]
      _ ≤ v i + δ i * v i := by linarith [hrel i hi]
      _ = v i * (δ i + 1) := by ring
      _ ≤ v i * Real.exp (δ i) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hv0 i hi)
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by
    dsimp only [δ, DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail]; positivity
  -- Bound `σ = ∑_{i ≤ y} 3^10 / 2^(2(K+i)+1) ≤ 3^10 / 4^K ≤ 1` (since `K ≥ 8`).
  have hσ_le : σ ≤ (3 : ℝ) ^ 10 / (4 : ℝ) ^ K := by
    have hgeom : (∑ i ∈ J, ((1 / 4 : ℝ) ^ i)) ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num)]
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ (y + 1) := by positivity
      have h2 : ((1 / 4 : ℝ) ^ (y + 1) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (y + 1)) := by
        ring
      linarith
    calc
      σ = ∑ i ∈ J, ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * (1 / 4 : ℝ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [δ, DswCubicOT.DoubleEmptyDyadicRoughSieve.localRelativeTail]
            have hden : (2 : ℝ) ^ (2 * (K + i) + 1) = 2 * (4 : ℝ) ^ K * (4 : ℝ) ^ i := by
              rw [show 2 * (K + i) + 1 = (2 * K + 2 * i) + 1 by omega, pow_succ, pow_add,
                show (2 : ℝ) ^ (2 * K) = (4 : ℝ) ^ K by rw [pow_mul]; norm_num,
                show (2 : ℝ) ^ (2 * i) = (4 : ℝ) ^ i by rw [pow_mul]; norm_num]
              ring
            rw [hden, one_div, inv_pow]
            ring
      _ = ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * ∑ i ∈ J, (1 / 4 : ℝ) ^ i := (Finset.mul_sum ..).symm
      _ ≤ ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * (4 / 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (3 : ℝ) ^ 10 / (4 : ℝ) ^ K := by
            have h4K : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h4K]
            nlinarith
  have hσ_le1 : σ ≤ 1 := by
    refine hσ_le.trans ?_
    rw [div_le_one (by positivity)]
    have h1 : (3 : ℝ) ^ 10 ≤ (4 : ℝ) ^ 8 := by norm_num
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hK)
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => hδ0 i
  have hexp_σ_le3 : Real.exp σ ≤ 3 :=
    (Real.exp_le_exp.mpr hσ_le1).trans Real.exp_one_lt_three.le
  have hexp_sub_le : Real.exp σ - 1 ≤ 3 * σ := by
    have h1 := Real.abs_exp_sub_one_le (show |σ| ≤ 1 by rw [abs_of_nonneg hσ0]; exact hσ_le1)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hσ0)), abs_of_nonneg hσ0] at h1
    linarith
  have hV0 : 0 ≤ ∏ i ∈ J, v i := Finset.prod_nonneg hv0
  rw [hV_eq]
  refine ⟨Finset.prod_le_prod₀ hv0 (fun i hi => (hblk i hi).1), ?_, ?_⟩
  · have hprod_le : (∏ i ∈ J, U i) ≤ (∏ i ∈ J, v i) * Real.exp σ := by
      calc
        (∏ i ∈ J, U i) ≤ ∏ i ∈ J, (v i * Real.exp (δ i)) := Finset.prod_le_prod₀ hU0 hU_exp
        _ = (∏ i ∈ J, v i) * Real.exp σ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    calc
      (∏ i ∈ J, U i) - (∏ i ∈ J, v i)
        ≤ (∏ i ∈ J, v i) * (Real.exp σ - 1) := by linarith
      _ ≤ (∏ i ∈ J, v i) * (3 * σ) := mul_le_mul_of_nonneg_left hexp_sub_le hV0
      _ ≤ (∏ i ∈ J, v i) * (3 * ((3 : ℝ) ^ 10 / (4 : ℝ) ^ K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_le (by norm_num)) hV0
      _ = (∏ i ∈ J, v i) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  · have hterm_le : ∀ i ∈ J,
        E i * ∏ j ∈ J.erase i, U j ≤ (∏ l ∈ J, v l) * δ i * Real.exp σ := fun i hi => by
      have hSub : J.erase i ⊆ J := Finset.erase_subset i J
      have hExp : (∑ j ∈ J.erase i, δ j) ≤ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => hδ0 j
      have hPart : (∏ j ∈ J.erase i, U j) ≤ (∏ j ∈ J.erase i, v j) * Real.exp σ := by
        calc
          (∏ j ∈ J.erase i, U j)
            ≤ ∏ j ∈ J.erase i, (v j * Real.exp (δ j)) :=
              Finset.prod_le_prod₀ (fun j hj => hU0 j (hSub hj)) (fun j hj => hU_exp j (hSub hj))
          _ = (∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          _ ≤ (∏ j ∈ J.erase i, v j) * Real.exp σ :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
                (Finset.prod_nonneg fun j hj => hv0 j (hSub hj))
      have hE0 : 0 ≤ E i := Finset.sum_nonneg fun L hL =>
        Finset.prod_nonneg fun π hπ =>
          hu0 π (hB_sub i ((Finset.mem_powersetCard.mp hL).1 hπ))
      calc
        E i * ∏ j ∈ J.erase i, U j
          ≤ (δ i * v i) * ((∏ j ∈ J.erase i, v j) * Real.exp σ) :=
            mul_le_mul (hrel i hi) hPart (Finset.prod_nonneg fun j hj => hU0 j (hSub hj))
              (mul_nonneg (hδ0 i) (hv0 i hi))
        _ = (v i * ∏ j ∈ J.erase i, v j) * δ i * Real.exp σ := by ring
        _ = (∏ l ∈ J, v l) * δ i * Real.exp σ := by rw [Finset.mul_prod_erase J v hi]
    calc
      (∑ i ∈ J, E i * ∏ j ∈ J.erase i, U j)
        ≤ ∑ i ∈ J, (∏ l ∈ J, v l) * δ i * Real.exp σ := Finset.sum_le_sum hterm_le
      _ = (∏ l ∈ J, v l) * σ * Real.exp σ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (∏ l ∈ J, v l) * ((3 : ℝ) ^ 10 / (4 : ℝ) ^ K) * 3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hσ_le hV0) hexp_σ_le3
            (Real.exp_pos _).le (mul_nonneg hV0 (by positivity))
      _ = (∏ l ∈ J, v l) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring

/-- Count of monic polynomials of degree `≤ D` is at most `2 * q^D` (for `q ≥ 3`). -/
theorem card_monic_deg_le (hq : 3 ≤ Fintype.card F) (D : ℕ) :
    (((Finset.range (D + 1)).biUnion fun d =>
        (Finset.univ : Finset (M F d)).image Subtype.val).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ D := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hnat : ((Finset.range (D + 1)).biUnion fun d =>
      (Finset.univ : Finset (M F d)).image Subtype.val).card ≤
      ∑ d ∈ Finset.range (D + 1), Fintype.card F ^ d := by
    calc
      _ ≤ ∑ d ∈ Finset.range (D + 1), ((Finset.univ : Finset (M F d)).image Subtype.val).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range (D + 1), (Finset.univ : Finset (M F d)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ d ∈ Finset.range (D + 1), Fintype.card F ^ d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_univ, card_M F d]
  have hR : (((Finset.range (D + 1)).biUnion fun d =>
      (Finset.univ : Finset (M F d)).image Subtype.val).card : ℝ) ≤
      ∑ d ∈ Finset.range (D + 1), q ^ d := by
    dsimp only [q]; exact_mod_cast hnat
  have hgeom : (∑ d ∈ Finset.range (D + 1), q ^ d) ≤ 2 * q ^ D := by
    rw [geom_sum_eq (by linarith)]
    have hq1 : 0 < q - 1 := by linarith
    rw [div_le_iff₀ hq1, pow_succ]
    have hqD : 0 ≤ q ^ D := by positivity
    nlinarith
  exact hR.trans hgeom

/-- **Master One-Sided Dyadic Bonferroni Sieve Theorem** for ANY nonnegative weight `W : M F n → ℝ`,
any local hit weight `0 ≤ u π ≤ 2 / q^{deg π}` on `smallPrimes F y`, and any truncation rank `K ≥ 8`
with `(4 * K + 6) * y ≤ D_max`:
if every squarefree product `D = ∏_{π ∈ S} π` (`S ⊆ smallPrimes F y`, `deg D ≤ D_max`) satisfies
`|(∑ A, if D ∣ A.1 then W A else 0) - M_W * ∏_{π ∈ S} u π| ≤ ε_rel * M_W * (∏_{π ∈ S} u π) + ε_abs`,
then the rough sum `∑_{A : ∀ π ∈ smallPrimes F y, ¬ π ∣ A.1} W A` matches
`M_W * ∏_{π ∈ smallPrimes F y} (1 - u π)` up to the exponential Fundamental-Lemma tail plus the
relative and absolute AP errors. -/
theorem dyadic_sieve_weighted_bound (hq : 3 ≤ Fintype.card F)
    {n y K D_max : ℕ} (hK : 8 ≤ K) (hDmax : (4 * K + 6) * y ≤ D_max)
    (W : M F n → ℝ) (hW0 : ∀ A : M F n, 0 ≤ W A)
    (u : F[X] → ℝ) (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree)
    {M_W ε_rel ε_abs : ℝ} (hMW0 : 0 ≤ M_W) (hεr0 : 0 ≤ ε_rel) (hεa0 : 0 ≤ ε_abs)
    (hAP : ∀ S : Finset F[X], S ⊆ smallPrimes (F := F) y → (∏ π ∈ S, π).natDegree ≤ D_max →
      |(∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) - M_W * (∏ π ∈ S, u π)| ≤
        ε_rel * M_W * (∏ π ∈ S, u π) + ε_abs) :
    |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0) -
      M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u π))| ≤
      M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      ε_rel * M_W * (18 * ((y : ℝ) + 1) ^ 2) +
      4 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
  let T := smallPrimes (F := F) y
  let J := Finset.range (y + 1)
  let B := dyadicBlock T natDegree y
  let k (i : ℕ) := K + i
  have hT_props : ∀ π ∈ T, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := mem_smallPrimes.mp hπ; ⟨h.1, h.2.1⟩
  have hB_sub : ∀ i, B i ⊆ T := fun i => Finset.filter_subset _ _
  have hB_disj : Pairwise (Function.onFun Disjoint B) := dyadicBlock_disjoint T natDegree y
  have hB_cov : J.biUnion B = T := dyadicBlock_cover T natDegree y fun π hπ =>
    ⟨(mem_smallPrimes.mp hπ).2.1.natDegree_pos, (mem_smallPrimes.mp hπ).2.2⟩
  -- Define actual and model upper / tail sums.
  let F_act : ℝ := ∑ A : M F n, if (∀ π ∈ T, ¬ π ∣ A.1) then W A else 0
  let U_act : ℝ := ∑ A : M F n, W A * ∏ i ∈ J, DswCubicOT.Bonferroni.upper ((B i).filter (· ∣ A.1)).card (k i)
  let E_act : ℝ := ∑ A : M F n, W A * ∑ i ∈ J,
      (∑ L ∈ (B i).powersetCard (2 * k i + 1), if ∀ p ∈ L, p ∣ A.1 then (1 : ℝ) else 0) *
      ∏ j ∈ J.erase i, DswCubicOT.Bonferroni.upper ((B j).filter (· ∣ A.1)).card (k j)
  let V_mod : ℝ := M_W * ∏ π ∈ T, (1 - u π)
  let U_mod : ℝ := M_W * ∏ i ∈ J, sieveUpper u (B i) (k i)
  let E_mod : ℝ := M_W * ∑ i ∈ J, sieveTail u (B i) (k i) * ∏ j ∈ J.erase i, sieveUpper u (B j) (k j)
  -- Step 1: Pointwise Bonferroni inequality `0 ≤ U_act - F_act ≤ E_act`.
  have hBonf_sum : 0 ≤ U_act - F_act ∧ U_act - F_act ≤ E_act := by
    have hF_eq : F_act = ∑ A : M F n, W A * ∏ i ∈ J, DswCubicOT.Bonferroni.avoid ((B i).filter (· ∣ A.1)).card := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hav : ∀ π ∈ T, ¬ π ∣ A.1
      · rw [ite_eq_left hav]
        have hp1 : (∏ i ∈ J, DswCubicOT.Bonferroni.avoid ((B i).filter (· ∣ A.1)).card) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          have hemp : (B i).filter (· ∣ A.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun π hπ => hav π (hB_sub i hπ)
          simp [hemp, DswCubicOT.Bonferroni.avoid]
        rw [hp1, mul_one]
      · rw [ite_eq_right hav]
        push Not at hav
        obtain ⟨π, hπT, hπA⟩ := hav
        rw [← hB_cov] at hπT
        obtain ⟨i, hiJ, hπB⟩ := Finset.mem_biUnion.mp hπT
        have hne : ((B i).filter (· ∣ A.1)).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨π, Finset.mem_filter.mpr ⟨hπB, hπA⟩⟩
        have hp0 : (∏ j ∈ J, DswCubicOT.Bonferroni.avoid ((B j).filter (· ∣ A.1)).card) = 0 :=
          Finset.prod_eq_zero hiJ (by simp [DswCubicOT.Bonferroni.avoid, hne])
        rw [hp0, mul_zero]
    rw [hF_eq]
    dsimp only [U_act, E_act]
    rw [← Finset.sum_sub_distrib]
    constructor
    · refine Finset.sum_nonneg fun A _ => ?_
      rw [← mul_sub]
      exact mul_nonneg (hW0 A) (DswCubicOT.Bonferroni.event_block_error J B (· ∣ A.1) k).1
    · refine Finset.sum_le_sum fun A _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (DswCubicOT.Bonferroni.event_block_error J B (· ∣ A.1) k).2 (hW0 A)
  -- Helper: for any `S ⊆ T`, `(∀ p ∈ S, p ∣ A.1) ↔ (∏ p ∈ S, p) ∣ A.1`, and `S ↦ ∏ p ∈ S, p` is injective.
  have hdvd_prod_iff : ∀ (S : Finset F[X]), S ⊆ T → ∀ (A : F[X]),
      (∀ p ∈ S, p ∣ A) ↔ (∏ p ∈ S, p) ∣ A := fun S hST A => by
    constructor
    · intro h
      refine Finset.prod_dvd_of_coprime ?_ h
      intro p hp r hr hne
      exact DswCubicOT.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hT_props p (hST hp)).1 (hT_props p (hST hp)).2
        (hT_props r (hST hr)).1 (hT_props r (hST hr)).2 hne
    · intro h p hp
      exact (Finset.dvd_prod_of_mem _ hp).trans h
  have hprod_inj : ∀ S₁ S₂ : Finset F[X], S₁ ⊆ T → S₂ ⊆ T →
      (∏ p ∈ S₁, p) = (∏ p ∈ S₂, p) → S₁ = S₂ := fun S₁ S₂ h₁ h₂ hEq => by
    have hnorm : ∀ S : Finset F[X], S ⊆ T → normalizedFactors (∏ p ∈ S, p) = S.val := fun S hS => by
      rw [show (∏ p ∈ S, p) = S.val.prod by simp [Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hT_props p (hS hp)).2]
      calc
        S.val.map normalize = S.val.map id :=
          Multiset.map_congr rfl fun p hp => (hT_props p (hS hp)).1.normalize_eq_self
        _ = S.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm S₁ h₁, ← hnorm S₂ h₂, hEq]
  let Monics : Finset F[X] :=
    (Finset.range (D_max + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
  have hprod_mem_Monics : ∀ S : Finset F[X], S ⊆ T → (∏ p ∈ S, p).natDegree ≤ D_max →
      (∏ p ∈ S, p) ∈ Monics := fun S hST hdeg => by
    have hmon : (∏ p ∈ S, p).Monic := monic_prod_of_monic S id fun p hp => (hT_props p (hST hp)).1
    exact Finset.mem_biUnion.mpr ⟨(∏ p ∈ S, p).natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨⟨∏ p ∈ S, p, hmon, rfl⟩, Finset.mem_univ _, rfl⟩⟩
  -- Helper: bound sums over any finite index `ι` injecting into `S ⊆ T` with `deg(∏ S) ≤ D_max`.
  have hsum_inj_bound : ∀ (ι : Type _) [Fintype ι] (SOf : ι → Finset F[X]),
      Function.Injective SOf →
      (∀ x : ι, SOf x ⊆ T ∧ (∏ p ∈ SOf x, p).natDegree ≤ D_max) →
      (∑ x : ι, (ε_rel * M_W * (∏ p ∈ SOf x, u p) + ε_abs)) ≤
        ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    intro ι _ SOf hinj hprop
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ x : ι, ∏ p ∈ SOf x, u p) ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
      have himg : (∑ x : ι, ∏ p ∈ SOf x, u p) =
          ∑ S ∈ Finset.univ.image SOf, ∏ p ∈ S, u p := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
      rw [himg]
      calc
        (∑ S ∈ Finset.univ.image SOf, ∏ p ∈ S, u p)
          ≤ ∑ S ∈ T.powerset, ∏ p ∈ S, u p :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun S hS => by
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
                exact Finset.mem_powerset.mpr (hprop x).1)
              (fun S hS _ => Finset.prod_nonneg fun π hπ => hu0 π (Finset.mem_powerset.mp hS hπ))
        _ = ∏ π ∈ T, (u π + 1) := by
            rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one]
        _ = ∏ π ∈ T, (1 + u π) := Finset.prod_congr rfl fun _ _ => add_comm _ _
        _ ≤ 9 * ((y : ℝ) + 1) ^ 2 := prod_one_add_smallPrimes_le u y hu0 hu
    have h2 : (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ D_max := by
      have hcard_le : Fintype.card ι ≤ Monics.card := by
        have h1' : (Finset.univ.image (fun x : ι => ∏ p ∈ SOf x, p)).card = Fintype.card ι := by
          rw [Finset.card_image_of_injective _ fun a b h =>
            hinj (hprod_inj _ _ (hprop a).1 (hprop b).1 h), Finset.card_univ]
        rw [← h1']
        exact Finset.card_le_card fun D hD => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
          exact hprod_mem_Monics (SOf x) (hprop x).1 (hprop x).2
      exact (Nat.cast_le.mpr hcard_le).trans (card_monic_deg_le hq D_max)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hεr0 hMW0))
      (mul_le_mul_of_nonneg_right h2 hεa0)
  -- Step 2: Expand `U_act - U_mod` over upper-tuple index `UIdx`.
  let UIdx := ∀ i : ↥J, ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1)
  let SU (c : UIdx) : Finset F[X] := Finset.univ.biUnion fun i : ↥J => (c i).1
  have hSU_disj : ∀ (c : UIdx) (i₁ i₂ : ↥J), i₁ ≠ i₂ → Disjoint (c i₁).1 (c i₂).1 := by
    intro c i₁ i₂ hne
    exact (hB_disj (fun h => hne (Subtype.ext h))).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i₁).2).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i₂).2).1)
  have hSU_sub : ∀ c : UIdx, SU c ⊆ T := fun c p hp => by
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact hB_sub i.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i).2).1 hpi)
  have hSU_deg : ∀ c : UIdx, (∏ p ∈ SU c, p).natDegree ≤ D_max := fun c => by
    have hd : (∏ p ∈ SU c, p).natDegree = ∑ p ∈ SU c, p.natDegree :=
      natDegree_prod_of_monic (SU c) id fun p hp => (hT_props p (hSU_sub c hp)).1
    rw [hd, Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne)]
    calc
      (∑ i : ↥J, ∑ p ∈ (c i).1, p.natDegree)
        = ∑ i ∈ J, ∑ p ∈ (if h : i ∈ J then (c ⟨i, h⟩).1 else ∅), p.natDegree := by
            rw [← Finset.sum_coe_sort J]
            refine Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
      _ ≤ ∑ i ∈ J, (2 * k i + 1) * dyadicCap y i := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [dite_eq_left hi]
            have hc := Finset.mem_filter.mp (c ⟨i, hi⟩).2
            have hcard : (c ⟨i, hi⟩).1.card ≤ 2 * k i := hc.2
            calc
              (∑ p ∈ (c ⟨i, hi⟩).1, p.natDegree)
                ≤ ∑ _p ∈ (c ⟨i, hi⟩).1, dyadicCap y i :=
                  Finset.sum_le_sum fun p hp =>
                    (Finset.mem_filter.mp (Finset.mem_powerset.mp hc.1 hp)).2.2
              _ = (c ⟨i, hi⟩).1.card * dyadicCap y i := by simp
              _ ≤ (2 * k i + 1) * dyadicCap y i := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * K + 6) * y := dyadic_degree_cost y K (y + 1)
      _ ≤ D_max := hDmax
  have hSU_inj : Function.Injective SU := fun c₁ c₂ hEq => by
    funext i
    apply Subtype.ext
    ext p
    have hrec : ∀ c : UIdx, p ∈ (c i).1 ↔ p ∈ SU c ∧ p ∈ B i.1 := fun c => by
      constructor
      · intro hp
        exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩,
          Finset.mem_powerset.mp (Finset.mem_filter.mp (c i).2).1 hp⟩
      · rintro ⟨hpU, hpB⟩
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpU
        by_cases hij : j = i
        · exact hij ▸ hpj
        · exfalso
          exact Finset.disjoint_left.mp (hB_disj (fun h => hij (Subtype.ext h)))
            (Finset.mem_powerset.mp (Finset.mem_filter.mp (c j).2).1 hpj) hpB
    rw [hrec c₁, hrec c₂, hEq]
  have hU_diff : |U_act - U_mod| ≤
      ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    have hUact_exp : U_act = ∑ c : UIdx, (-1 : ℝ) ^ (SU c).card *
        (∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) := by
      have hpt : ∀ A : M F n,
          (∏ i ∈ J, DswCubicOT.Bonferroni.upper ((B i).filter (· ∣ A.1)).card (k i)) =
          ∑ c : UIdx, if (∏ p ∈ SU c, p) ∣ A.1 then (-1 : ℝ) ^ (SU c).card else 0 := fun A => by
        rw [← Finset.prod_coe_sort J]
        have hin : ∀ i : ↥J,
            DswCubicOT.Bonferroni.upper ((B i.1).filter (· ∣ A.1)).card (k i.1) =
            ∑ L : ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1),
              if ∀ p ∈ L.1, p ∣ A.1 then (-1 : ℝ) ^ L.1.card else 0 := fun i => by
          rw [bonferroni_upper_eq_filter_powerset, ← Finset.sum_coe_sort]
        rw [Finset.prod_congr rfl (fun i _ => hin i), Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcard : (SU c).card = ∑ i : ↥J, (c i).1.card :=
          Finset.card_biUnion fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne
        by_cases hdiv : (∏ p ∈ SU c, p) ∣ A.1
        · rw [ite_eq_left hdiv, hcard, ← Finset.prod_pow_eq_pow_sum]
          have hall := (hdvd_prod_iff (SU c) (hSU_sub c) A.1).mpr hdiv
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [ite_eq_left fun p hp => hall p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)]
        · rw [ite_eq_right hdiv]
          have hnot : ¬ ∀ p ∈ SU c, p ∣ A.1 := mt (hdvd_prod_iff (SU c) (hSU_sub c) A.1).mp hdiv
          push Not at hnot
          obtain ⟨p, hpU, hnd⟩ := hnot
          obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hpU
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h => hnd (h p hpi))
      dsimp only [U_act]
      simp_rw [hpt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    have hUmod_exp : U_mod = ∑ c : UIdx, (-1 : ℝ) ^ (SU c).card * (M_W * ∏ p ∈ SU c, u p) := by
      dsimp only [U_mod]
      rw [← Finset.prod_coe_sort J]
      have hin : ∀ i : ↥J, sieveUpper u (B i.1) (k i.1) =
          ∑ L : ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1),
            (-1 : ℝ) ^ L.1.card * ∏ p ∈ L.1, u p := fun i => by
        rw [sieveUpper_eq_filter_powerset, ← Finset.sum_coe_sort]
      rw [Finset.prod_congr rfl (fun i _ => hin i), Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcard : (SU c).card = ∑ i : ↥J, (c i).1.card :=
        Finset.card_biUnion fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hcard,
        ← Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne)]
      ring
    rw [hUact_exp, hUmod_exp, ← Finset.sum_sub_distrib]
    calc
      |∑ c : UIdx, ((-1 : ℝ) ^ (SU c).card * (∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) -
          (-1 : ℝ) ^ (SU c).card * (M_W * ∏ p ∈ SU c, u p))|
        ≤ ∑ c : UIdx, |(-1 : ℝ) ^ (SU c).card * ((∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) -
            M_W * ∏ p ∈ SU c, u p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => by ring_nf
      _ ≤ ∑ c : UIdx, (ε_rel * M_W * (∏ p ∈ SU c, u p) + ε_abs) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hAP (SU c) (hSU_sub c) (hSU_deg c)
      _ ≤ ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs :=
          hsum_inj_bound UIdx SU hSU_inj fun c => ⟨hSU_sub c, hSU_deg c⟩
  -- Step 3: Expand `E_act - E_mod` over tail-tuple index `EIdx`.
  let EIdx := Σ i : ↥J,
    ↥((B i.1).powersetCard (2 * k i.1 + 1)) ×
    (∀ j : ↥(J.erase i.1), ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1))
  let SE (e : EIdx) : Finset F[X] :=
    e.2.1.1 ∪ Finset.univ.biUnion fun j : ↥(J.erase e.1.1) => (e.2.2 j).1
  have hSE_disj_tail : ∀ (e : EIdx) (j : ↥(J.erase e.1.1)), Disjoint e.2.1.1 (e.2.2 j).1 := by
    intro e j
    exact (hB_disj (Ne.symm (Finset.mem_erase.mp j.2).1)).mono
      (Finset.mem_powersetCard.mp e.2.1.2).1
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1)
  have hSE_disj_rest : ∀ (e : EIdx) (j₁ j₂ : ↥(J.erase e.1.1)), j₁ ≠ j₂ →
      Disjoint (e.2.2 j₁).1 (e.2.2 j₂).1 := by
    intro e j₁ j₂ hne
    exact (hB_disj (fun h => hne (Subtype.ext h))).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j₁).2).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j₂).2).1)
  have hSE_disj_union : ∀ e : EIdx,
      Disjoint e.2.1.1 (Finset.univ.biUnion fun j : ↥(J.erase e.1.1) => (e.2.2 j).1) := fun e =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp2
      exact Finset.disjoint_left.mp (hSE_disj_tail e j) hp1 hpj
  have hSE_sub : ∀ e : EIdx, SE e ⊆ T := fun e p hp => by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact hB_sub e.1.1 ((Finset.mem_powersetCard.mp e.2.1.2).1 hp1)
    · obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp2
      exact hB_sub j.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj)
  have hSE_deg : ∀ e : EIdx, (∏ p ∈ SE e, p).natDegree ≤ D_max := fun e => by
    have hd : (∏ p ∈ SE e, p).natDegree = ∑ p ∈ SE e, p.natDegree :=
      natDegree_prod_of_monic (SE e) id fun p hp => (hT_props p (hSE_sub e hp)).1
    rw [hd, Finset.sum_union (hSE_disj_union e),
      Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hSE_disj_rest e j₁ j₂ hne)]
    let f_deg (l : ℕ) : ℕ :=
      if h1 : l = e.1.1 then ∑ p ∈ e.2.1.1, p.natDegree
      else if h2 : l ∈ J.erase e.1.1 then ∑ p ∈ (e.2.2 ⟨l, h2⟩).1, p.natDegree
      else 0
    have hsum_eq : (∑ p ∈ e.2.1.1, p.natDegree) + (∑ j : ↥(J.erase e.1.1), ∑ p ∈ (e.2.2 j).1, p.natDegree) =
        ∑ l ∈ J, f_deg l := by
      rw [← Finset.add_sum_erase J f_deg e.1.2]
      congr 1
      · dsimp only [f_deg]; rw [dite_eq_left rfl]
      · rw [← Finset.sum_coe_sort (J.erase e.1.1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f_deg]
        rw [dite_eq_right (Finset.mem_erase.mp j.2).1, dite_eq_left j.2]
    rw [hsum_eq]
    calc
      (∑ l ∈ J, f_deg l) ≤ ∑ l ∈ J, (2 * k l + 1) * dyadicCap y l := by
        refine Finset.sum_le_sum fun l hl => ?_
        dsimp only [f_deg]
        by_cases h1 : l = e.1.1
        · rw [dite_eq_left h1, h1]
          have hc := Finset.mem_powersetCard.mp e.2.1.2
          calc
            (∑ p ∈ e.2.1.1, p.natDegree) ≤ ∑ _p ∈ e.2.1.1, dyadicCap y e.1.1 :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hc.1 hp)).2.2
            _ = e.2.1.1.card * dyadicCap y e.1.1 := by simp
            _ = (2 * k e.1.1 + 1) * dyadicCap y e.1.1 := by rw [hc.2]
        · have h2 : l ∈ J.erase e.1.1 := Finset.mem_erase.mpr ⟨h1, hl⟩
          rw [dite_eq_right h1, dite_eq_left h2]
          have hc := Finset.mem_filter.mp (e.2.2 ⟨l, h2⟩).2
          have hcard : (e.2.2 ⟨l, h2⟩).1.card ≤ 2 * k l := hc.2
          calc
            (∑ p ∈ (e.2.2 ⟨l, h2⟩).1, p.natDegree) ≤ ∑ _p ∈ (e.2.2 ⟨l, h2⟩).1, dyadicCap y l :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hc.1 hp)).2.2
            _ = (e.2.2 ⟨l, h2⟩).1.card * dyadicCap y l := by simp
            _ ≤ (2 * k l + 1) * dyadicCap y l := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * K + 6) * y := dyadic_degree_cost y K (y + 1)
      _ ≤ D_max := hDmax
  have hSE_inj : Function.Injective SE := by
    have hslice : ∀ (e : EIdx) (l : ℕ), l ∈ J →
        (SE e).filter (· ∈ B l) =
          if h1 : l = e.1.1 then e.2.1.1
          else if h2 : l ∈ J.erase e.1.1 then (e.2.2 ⟨l, h2⟩).1
          else ∅ := by
      intro e l hl
      by_cases h1 : l = e.1.1
      · rw [dite_eq_left h1]; subst h1
        ext p; simp only [SE, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp1 | ⟨j, hpj⟩, hpB⟩
          · exact hp1
          · exfalso
            exact Finset.disjoint_left.mp (hB_disj (Finset.mem_erase.mp j.2).1)
              (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj) hpB
        · intro hp
          exact ⟨Or.inl hp, (Finset.mem_powersetCard.mp e.2.1.2).1 hp⟩
      · have h2 : l ∈ J.erase e.1.1 := Finset.mem_erase.mpr ⟨h1, hl⟩
        rw [dite_eq_right h1, dite_eq_left h2]
        ext p; simp only [SE, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp1 | ⟨j, hpj⟩, hpB⟩
          · exfalso
            exact Finset.disjoint_left.mp (hB_disj (Ne.symm h1))
              ((Finset.mem_powersetCard.mp e.2.1.2).1 hp1) hpB
          · by_cases hjl : j.1 = l
            · exact (show j = ⟨l, h2⟩ from Subtype.ext hjl) ▸ hpj
            · exfalso
              exact Finset.disjoint_left.mp (hB_disj hjl)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj) hpB
        · intro hp
          exact ⟨Or.inr ⟨⟨l, h2⟩, hp⟩,
            Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 ⟨l, h2⟩).2).1 hp⟩
    intro e₁ e₂ hEq
    have hidx : e₁.1.1 = e₂.1.1 := by
      refine DswCubicOT.Bonferroni.tail_block_unique J (fun l => 2 * k l)
        (fun l => ((SE e₁).filter (· ∈ B l)).card) ?_ ?_
      · refine ⟨e₁.1.2, ?_, fun l hl => ?_⟩
        · rw [hslice e₁ e₁.1.1 e₁.1.2, dite_eq_left rfl]
          exact (Finset.mem_powersetCard.mp e₁.2.1.2).2
        · rw [hslice e₁ l (Finset.mem_of_mem_erase hl), dite_eq_right (Finset.mem_erase.mp hl).1,
            dite_eq_left hl]
          exact (Finset.mem_filter.mp (e₁.2.2 ⟨l, hl⟩).2).2
      · refine ⟨e₂.1.2, ?_, fun l hl => ?_⟩
        · rw [hEq, hslice e₂ e₂.1.1 e₂.1.2, dite_eq_left rfl]
          exact (Finset.mem_powersetCard.mp e₂.2.1.2).2
        · rw [hEq, hslice e₂ l (Finset.mem_of_mem_erase hl), dite_eq_right (Finset.mem_erase.mp hl).1,
            dite_eq_left hl]
          exact (Finset.mem_filter.mp (e₂.2.2 ⟨l, hl⟩).2).2
    rcases e₁ with ⟨i₁, L₁, c₁⟩
    rcases e₂ with ⟨i₂, L₂, c₂⟩
    dsimp only at hidx
    have hi : i₁ = i₂ := Subtype.ext hidx
    subst hi
    congr 1
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      have h1 := hslice ⟨i₁, L₁, c₁⟩ i₁.1 i₁.2
      have h2 := hslice ⟨i₁, L₂, c₂⟩ i₁.1 i₁.2
      rw [dite_eq_left rfl] at h1 h2
      exact h1.symm.trans (by rw [hEq]; exact h2)
    · funext j
      apply Subtype.ext
      have h1 := hslice ⟨i₁, L₁, c₁⟩ j.1 (Finset.mem_of_mem_erase j.2)
      have h2 := hslice ⟨i₁, L₂, c₂⟩ j.1 (Finset.mem_of_mem_erase j.2)
      rw [dite_eq_right (Finset.mem_erase.mp j.2).1, dite_eq_left j.2] at h1 h2
      rw [← h1, hEq, h2]
  have hE_diff : |E_act - E_mod| ≤
      ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    let sgnE (e : EIdx) : ℝ := (-1 : ℝ) ^ (∑ j : ↥(J.erase e.1.1), (e.2.2 j).1.card)
    have hEact_exp : E_act = ∑ e : EIdx, sgnE e *
        (∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) := by
      have hpt : ∀ A : M F n,
          (∑ i ∈ J,
            (∑ L ∈ (B i).powersetCard (2 * k i + 1), if ∀ p ∈ L, p ∣ A.1 then (1 : ℝ) else 0) *
            ∏ j ∈ J.erase i, DswCubicOT.Bonferroni.upper ((B j).filter (· ∣ A.1)).card (k j)) =
          ∑ e : EIdx, if (∏ p ∈ SE e, p) ∣ A.1 then sgnE e else 0 := fun A => by
        rw [← Finset.sum_coe_sort J, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort ((B i.1).powersetCard (2 * k i.1 + 1)),
          ← Finset.prod_coe_sort (J.erase i.1)]
        have hin : ∀ j : ↥(J.erase i.1),
            DswCubicOT.Bonferroni.upper ((B j.1).filter (· ∣ A.1)).card (k j.1) =
            ∑ L : ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1),
              if ∀ p ∈ L.1, p ∣ A.1 then (-1 : ℝ) ^ L.1.card else 0 := fun j => by
          rw [bonferroni_upper_eq_filter_powerset, ← Finset.sum_coe_sort]
        rw [Finset.prod_congr rfl (fun j _ => hin j), Fintype.prod_sum, Finset.sum_mul_sum,
          ← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨L, c⟩
        let e : EIdx := ⟨i, L, c⟩
        by_cases hdiv : (∏ r ∈ SE e, r) ∣ A.1
        · rw [ite_eq_left hdiv]
          have hall := (hdvd_prod_iff (SE e) (hSE_sub e) A.1).mpr hdiv
          have hL : ∀ r ∈ L.1, r ∣ A.1 := fun r hr => hall r (Finset.mem_union_left _ hr)
          rw [ite_eq_left hL, one_mul]
          calc
            (∏ j : ↥(J.erase i.1), if ∀ r ∈ (c j).1, r ∣ A.1 then (-1 : ℝ) ^ (c j).1.card else 0)
              = ∏ j : ↥(J.erase i.1), (-1 : ℝ) ^ (c j).1.card :=
                Finset.prod_congr rfl fun j _ =>
                  ite_eq_left fun r hr => hall r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hr⟩))
            _ = sgnE e := Finset.prod_pow_eq_pow_sum _ _ _
        · rw [ite_eq_right hdiv]
          have hnot : ¬ ∀ r ∈ SE e, r ∣ A.1 := mt (hdvd_prod_iff (SE e) (hSE_sub e) A.1).mp hdiv
          push Not at hnot
          obtain ⟨r, hrU, hnd⟩ := hnot
          rcases Finset.mem_union.mp hrU with hr1 | hr2
          · rw [ite_eq_right fun h => hnd (h r hr1), zero_mul]
          · obtain ⟨j, _, hrj⟩ := Finset.mem_biUnion.mp hr2
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun h => hnd (h r hrj)), mul_zero]
      dsimp only [E_act]
      simp_rw [hpt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    have hEmod_exp : E_mod = ∑ e : EIdx, sgnE e * (M_W * ∏ p ∈ SE e, u p) := by
      dsimp only [E_mod]
      rw [← Finset.sum_coe_sort J, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sieveTail, ← Finset.sum_coe_sort ((B i.1).powersetCard (2 * k i.1 + 1)),
        ← Finset.prod_coe_sort (J.erase i.1)]
      have hin : ∀ j : ↥(J.erase i.1), sieveUpper u (B j.1) (k j.1) =
          ∑ L : ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1),
            (-1 : ℝ) ^ L.1.card * ∏ p ∈ L.1, u p := fun j => by
        rw [sieveUpper_eq_filter_powerset, ← Finset.sum_coe_sort]
      rw [Finset.prod_congr rfl (fun j _ => hin j), Fintype.prod_sum, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨L, c⟩
      let e : EIdx := ⟨i, L, c⟩
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hSE_disj_rest e j₁ j₂ hne)]
      have hprodU : (∏ r ∈ SE e, u r) = (∏ r ∈ L.1, u r) *
          ∏ r ∈ (Finset.univ.biUnion fun j : ↥(J.erase i.1) => (c j).1), u r :=
        Finset.prod_union (hSE_disj_union e)
      rw [hprodU]
      dsimp only [sgnE, e]
      ring
    rw [hEact_exp, hEmod_exp, ← Finset.sum_sub_distrib]
    calc
      |∑ e : EIdx, (sgnE e * (∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) -
          sgnE e * (M_W * ∏ p ∈ SE e, u p))|
        ≤ ∑ e : EIdx, |sgnE e * ((∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) -
            M_W * ∏ p ∈ SE e, u p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun e _ => by ring_nf
      _ ≤ ∑ e : EIdx, (ε_rel * M_W * (∏ p ∈ SE e, u p) + ε_abs) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]
          have hsgn : |sgnE e| = 1 := by dsimp only [sgnE]; rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [hsgn, one_mul]
          exact hAP (SE e) (hSE_sub e) (hSE_deg e)
      _ ≤ ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs :=
          hsum_inj_bound EIdx SE hSE_inj fun e => ⟨hSE_sub e, hSE_deg e⟩
  -- Step 4: Combine Bonferroni bracket `U_act - E_act ≤ F_act ≤ U_act` with model bounds.
  have hmod := sieve_dyadic_exp_bounds hq u y K hK hu0 hu
  have hV_le_U : V_mod ≤ U_mod := mul_le_mul_of_nonneg_left hmod.1 hMW0
  have hU_sub_V : U_mod - V_mod ≤ V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
    calc
      U_mod - V_mod = M_W * ((∏ i ∈ J, sieveUpper u (B i) (k i)) - ∏ π ∈ T, (1 - u π)) := by ring
      _ ≤ M_W * ((∏ π ∈ T, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) :=
          mul_le_mul_of_nonneg_left hmod.2.1 hMW0
      _ = V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  have hE_mod_le : E_mod ≤ V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
    calc
      E_mod ≤ M_W * ((∏ π ∈ T, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_left hmod.2.2 hMW0
      _ = V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  change |F_act - V_mod| ≤ _
  rw [abs_le]
  have hUabs := abs_le.mp hU_diff
  have hEabs := abs_le.mp hE_diff
  constructor <;> linarith

end GenericDyadicBonferroniSieve

end

end DswCubicOT.Char3UnsignedClosure
