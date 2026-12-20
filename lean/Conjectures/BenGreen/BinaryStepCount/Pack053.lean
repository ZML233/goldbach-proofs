import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prod
import Conjectures.BenGreen.BinaryStepCount.Pack025
import Conjectures.BenGreen.BinaryStepCount.Pack038
import Conjectures.BenGreen.BinaryStepCount.Pack050
import Conjectures.BenGreen.BinaryStepCount.Pack051
import Conjectures.BenGreen.BinaryStepCount.Pack052

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/Statement.lean
section
open Filter

namespace Green17

abbrev F3 (n : ℕ) := Fin n → ZMod 3

 
def IsRestrictedAP {n : ℕ} (A : Finset (F3 n)) (x d : F3 n) : Prop :=
  d ≠ 0 ∧ (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 • d ∈ A

 
def HasRestrictedAP {n : ℕ} (A : Finset (F3 n)) : Prop :=
  ∃ x d, IsRestrictedAP A x d

 
noncomputable def numRestrictedAPs {n : ℕ} (A : Finset (F3 n)) : ℕ :=
  Nat.card {p : F3 n × F3 n // IsRestrictedAP A p.1 p.2}

end Green17
end

-- Green17/Finite.lean
section
open Filter
namespace Green17

 
def IsRestrictedAPWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (x d : Fin n → ZMod 3) : Prop :=
  (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 • d ∈ A

 
noncomputable def numRestrictedAPsWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3)) : ℕ :=
  Nat.card {p : (Fin n → ZMod 3) × (Fin n → ZMod 3) //
    IsRestrictedAPWithDiagonal A p.1 p.2}

 
theorem numRestrictedAPsWithDiagonal_eq {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    numRestrictedAPsWithDiagonal A = numRestrictedAPs A + A.card := by
  classical
  let P : (Fin n → ZMod 3) × (Fin n → ZMod 3) → Prop :=
    fun p => IsRestrictedAPWithDiagonal A p.1 p.2
  let U := (Finset.univ.filter P)
  have hfull : numRestrictedAPsWithDiagonal A = U.card := by
    rw [numRestrictedAPsWithDiagonal, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype P
  have hnon : numRestrictedAPs A = (U.filter fun p => p.2 ≠ 0).card := by
    rw [numRestrictedAPs, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype (fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      IsRestrictedAP A p.1 p.2)]
    congr 1
    ext p
    simp [U, P, IsRestrictedAP, IsRestrictedAPWithDiagonal, and_left_comm, and_comm,
      and_assoc]
  let e : (Fin n → ZMod 3) ↪ (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩
  have hdiag : (U.filter fun p => ¬ p.2 ≠ 0) = A.map e := by
    ext p
    obtain ⟨x, d⟩ := p
    rw [Finset.mem_map]
    by_cases h : d = 0
    · subst d
      have hmem : (x, (0 : F3 n)) ∈ U.filter (fun p => ¬p.2 ≠ 0) ↔ x ∈ A := by
        simp [U, P, IsRestrictedAPWithDiagonal]
      rw [hmem]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨a, ha, he⟩
        have haeq : a = x := congrArg Prod.fst he
        exact haeq ▸ ha
    · constructor
      · intro hp
        exact False.elim ((Finset.mem_filter.mp hp).2 h)
      · rintro ⟨a, _, he⟩
        exact False.elim (h (congrArg Prod.snd he).symm)
  rw [hfull, hnon, ← Finset.card_map e, ← hdiag]
  exact (U.card_filter_add_card_filter_not (fun p => p.2 ≠ 0)).symm

 
theorem vector_card (n : ℕ) : Fintype.card (Fin n → ZMod 3) = 3 ^ n := by
  simp

 
def binaryStep (n : ℕ) (b : Fin n → Bool) : Fin n → ZMod 3 :=
  fun i => if b i then 1 else 0

 
theorem binary_point_step_card (n : ℕ) :
    Fintype.card ((Fin n → ZMod 3) × (Fin n → Bool)) = 6 ^ n := by
  rw [Fintype.card_prod, vector_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow]
  rfl

 
def binaryStepEquiv (n : ℕ) :
    (Fin n → Bool) ≃ {d : F3 n // ∀ i, d i = 0 ∨ d i = 1} where
  toFun b := ⟨binaryStep n b, fun i => by cases h : b i <;> simp [binaryStep, h]⟩
  invFun d i := decide (d.1 i = 1)
  left_inv b := by
    funext i
    cases h : b i <;> simp [binaryStep, h]
  right_inv d := by
    apply Subtype.ext
    funext i
    rcases d.2 i with h | h <;> simp [binaryStep, h]

 
theorem numRestrictedAPsWithDiagonal_eq_card_binary {n : ℕ} (A : Finset (F3 n)) :
    numRestrictedAPsWithDiagonal A =
      Nat.card {p : F3 n × (Fin n → Bool) //
        p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A} := by
  classical
  unfold numRestrictedAPsWithDiagonal
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨(p.1.1, (binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩), ?_⟩
    invFun := fun p => ⟨(p.1.1, binaryStep n p.1.2), ⟨((binaryStepEquiv n) p.1.2).2, p.2⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · have he : binaryStep n ((binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩) = p.1.2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩)
    simpa only [he] using p.2.2
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl
      (congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩))
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (Equiv.symm_apply_apply (binaryStepEquiv n) p.1.2)

 
theorem numRestrictedAPsWithDiagonal_univ (n : ℕ) :
    numRestrictedAPsWithDiagonal (Finset.univ : Finset (F3 n)) = 6 ^ n := by
  classical
  rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
  simp; rw [← mul_pow]; rfl

 
def DiagonalIncludedSupersaturation : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Fin n → ZMod 3),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)

 
def CountingClaim : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Fin n → ZMod 3),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ)

private theorem diag_eventually_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ) ^ n ≤ (c / 2) * 6 ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hNn : (2 / c : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hnp : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n * c :=
    (div_lt_iff₀ hc).mp (hNn.trans_le hnp) |>.le
  have hpow : (1 : ℝ) ≤ (c / 2) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa [mul_comm] using h2
  calc
    (3 : ℝ) ^ n = 1 * (3 : ℝ) ^ n := (one_mul _).symm
    _ ≤ (c / 2 * 2 ^ n) * 3 ^ n := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (c / 2) * 6 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num

 
theorem countingClaim_of_diagonalIncluded (h : DiagonalIncludedSupersaturation) :
    CountingClaim := by
  intro α hα
  obtain ⟨c, hc, hC⟩ := h α hα
  have hc2 : (0 : ℝ) < c / 2 := div_pos hc (by norm_num)
  refine ⟨c / 2, hc2, ?_⟩
  filter_upwards [hC, diag_eventually_le c hc] with n hall hdiag
  intro A hd
  have hcard : (A.card : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast (by rw [← vector_card n]; exact Finset.card_le_univ A :
      A.card ≤ 3 ^ n)
  have hcount := hall A hd
  rw [numRestrictedAPsWithDiagonal_eq, Nat.cast_add] at hcount
  have hsum : ((c / 2) * (6 : ℝ) ^ n) + ((c / 2) * (6 : ℝ) ^ n) =
      c * (6 : ℝ) ^ n := by rw [← add_mul, add_halves]
  apply le_of_add_le_add_right (b := (c / 2) * (6 : ℝ) ^ n)
  rw [hsum]
  exact hcount.trans (add_le_add (le_refl _) (hcard.trans hdiag))

 
theorem countingClaim_iff_diagonalIncluded :
    CountingClaim ↔ DiagonalIncludedSupersaturation := by
  refine ⟨?_, countingClaim_of_diagonalIncluded⟩
  intro h α hα
  obtain ⟨c, hc, hC⟩ := h α hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [hC] with n hall
  intro A hd
  rw [numRestrictedAPsWithDiagonal_eq, Nat.cast_add]
  exact (hall A hd).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

end Green17
end

-- Green17/BadSequence.lean
section
open Filter

namespace Green17

 
theorem bad_sequence_of_not_diagonalIncluded (h : ¬ DiagonalIncludedSupersaturation) :
    ∃ α : ℝ, 0 < α ∧
      ∃ N : ℕ → ℕ, (∀ m, m ≤ N m) ∧
        ∃ A : ∀ m, Finset (F3 (N m)), ∀ m,
          α * (3 : ℝ) ^ N m ≤ ((A m).card : ℝ) ∧
            (numRestrictedAPsWithDiagonal (A m) : ℝ) <
              (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ N m := by
  classical
  have hα : ∃ α : ℝ, 0 < α ∧ ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (F3 n), α * 3 ^ n ≤ (A.card : ℝ) →
        c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)) := by
    by_contra hn
    apply h
    intro α ha
    by_contra hc
    exact hn ⟨α, ha, hc⟩
  obtain ⟨α, ha, hnone⟩ := hα
  have hstep : ∀ m : ℕ, ∃ n : ℕ, ∃ A : Finset (F3 n), m ≤ n ∧
      α * (3 : ℝ) ^ n ≤ (A.card : ℝ) ∧
      (numRestrictedAPsWithDiagonal A : ℝ) < (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ n := by
    intro m
    by_contra hm
    apply hnone
    refine ⟨1 / ((m : ℝ) + 1), by positivity, eventually_atTop.2 ⟨m, ?_⟩⟩
    intro n hmn A hA
    by_contra hbad
    exact hm ⟨n, A, hmn, hA, lt_of_not_ge hbad⟩
  choose N A hN hA hbound using hstep
  exact ⟨α, ha, N, hN, A, fun m => ⟨hA m, hbound m⟩⟩

end Green17
end

-- Green17/CountableComplexTightness.lean
section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace Green17.CharacteristicRefinement

 
theorem tight_compact_prod_countable {I K B E : Type*} [Encodable K]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure (B × (K → E)))
    (h : ∀ j : K, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x.2 j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose C hC hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w (Encodable.encode j)) (hw _)
  refine ⟨(Set.univ : Set B) ×ˢ Set.pi Set.univ C,
    isCompact_univ.prod (by convert isCompact_pi_infinite hC using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : ((Set.univ : Set B) ×ˢ (Set.pi Set.univ C))ᶜ =
      ⋃ j : K, (fun x : B × (K → E) => x.2 j) ⁻¹' (C j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w (Encodable.encode j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hm : Measurable (fun x : B × (K → E) => x.2 j) := (measurable_pi_apply j).comp measurable_snd
      rw [← Measure.map_apply hm
        (hC j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ ≤ ∑' n, ε * w n := ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective (fun n => ε * w n)
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]

theorem exists_tight_probability_ultralimit {I Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [T2Space Ω]
    (U : Ultrafilter I) (μ : I → ProbabilityMeasure Ω)
    (h : IsTightMeasureSet (Set.range fun i => (μ i : Measure Ω))) :
    ∃ ν : ProbabilityMeasure Ω, Tendsto μ (U : Filter I) (𝓝 ν) := by
  have he : {((m : ProbabilityMeasure Ω) : Measure Ω) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure Ω)) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact h)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩

theorem isTight_empirical_complex_of_energy {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (v : ∀ i, X i → ℂ)
    (hv : ∀ i, CharacteristicQuantization.energy (w i) (v i) ≤ 1) :
    IsTightMeasureSet (Set.range (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (v i) : Measure ℂ))) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  let R := Real.sqrt (1/ε.toReal)
  have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
  let C := Metric.closedBall (0 : ℂ) R
  have hC : IsCompact C := isCompact_closedBall _ _
  refine ⟨C,hC,?_⟩
  rintro μ ⟨i,rfl⟩
  rw [empiricalProbability_apply _ _ _ _ hC.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x, (w i x * ‖v i x‖^2)/(R^2) := by
      apply Finset.sum_le_sum
      intro x _
      have hmem : v i x ∈ C ↔ ‖v i x‖ ≤ R := by simp [C,Metric.mem_closedBall,dist_zero_right]
      by_cases hx : R < ‖v i x‖
      · have hx' : v i x ∈ Cᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
        rw [ite_eq_left hx',le_div_iff₀ (sq_pos_of_pos hR)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
      · have hx' : v i x ∉ Cᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
        rw [ite_eq_right hx']
        exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
    _ = CharacteristicQuantization.energy (w i) (v i)/(R^2) := by
      rw [CharacteristicQuantization.energy,Finset.sum_div]
    _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hv i) (sq_nonneg _)
    _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]

end Green17.CharacteristicRefinement
end

-- Green17/CountableMarkedObservations.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement

noncomputable def cappedComplexObservation {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) (x : Y i) : ℂ :=
  if CharacteristicQuantization.energy (w i) (V j i) ≤ 1 then V j i x else 0

theorem cappedComplexObservation_energy {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) :
    CharacteristicQuantization.energy (w i) (cappedComplexObservation w V j i) ≤ 1 := by
  classical
  by_cases h : CharacteristicQuantization.energy (w i) (V j i) ≤ 1
  · have he : cappedComplexObservation w V j i = V j i := by funext x; simp [cappedComplexObservation,h]
    rwa [he]
  · have he : cappedComplexObservation w V j i = fun _ => 0 := by funext x; simp [cappedComplexObservation,h]
    rw [he]
    simp [CharacteristicQuantization.energy]

theorem cappedComplexObservation_eventually_eq {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    {l : Filter I} (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V j i) ≤ 1) :
    ∀ᶠ i in l, cappedComplexObservation w V j i = V j i := by
  filter_upwards [h] with i hi
  funext x
  simp [cappedComplexObservation,hi]

 
theorem exists_countable_capped_complex_observation_law {I K B : Type*} [Encodable K]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (U : Ultrafilter I)
    (w : ∀ i, Y i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (phaseMark : ∀ i, Y i → B) (V : K → ∀ i, Y i → ℂ) :
    ∃ ν : ProbabilityMeasure (B × (K → ℂ)),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (phaseMark i x,fun j => cappedComplexObservation w V j i x)))
        (U : Filter I) (𝓝 ν) := by
  let F (i : I) (x : Y i) : B × (K → ℂ) :=
    (phaseMark i x,fun j => cappedComplexObservation w V j i x)
  let P (i : I) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  apply exists_tight_probability_ultralimit U P
  apply tight_compact_prod_countable
  intro j
  let π : B × (K → ℂ) → ℂ := fun x => x.2 j
  have hp : Measurable π := (measurable_pi_apply j).comp measurable_snd
  have h (i : I) : ((P i : Measure (B × (K → ℂ))).map π) =
      (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ) :=
    congrArg ProbabilityMeasure.toMeasure (empiricalProbability_map _ _ _ (F i) π hp)
  change IsTightMeasureSet (Set.range fun i => ((P i : Measure (B × (K → ℂ))).map π))
  rw [show (fun i => ((P i : Measure (B × (K → ℂ))).map π)) =
    (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ)) from funext h]
  exact isTight_empirical_complex_of_energy w hw hw1 _ (cappedComplexObservation_energy w V j)

theorem cappedComplexObservation_finite_eventually_eq {K I : Type*} {Y : I → Type*}
    [∀ i, Fintype (Y i)] {l : Filter I} (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ)
    (s : Finset K) (h : ∀ j ∈ s, ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V j i) ≤ 1) :
    ∀ᶠ i in l, ∀ x, (fun j : s => cappedComplexObservation w V j.val i x) =
      (fun j : s => V j.val i x) := by
  have H : ∀ᶠ i in l, ∀ j ∈ s, cappedComplexObservation w V j i = V j i :=
    (Filter.eventually_all_finset s).2 (fun j hj => cappedComplexObservation_eventually_eq w V j (h j hj))
  filter_upwards [H] with i hi x
  funext j
  exact congrFun (hi j.val j.property) x

end Green17.CharacteristicRefinement
end

-- Green17/FiniteObservationMeasureExtension.lean
section
open MeasureTheory Set
open scoped Topology
namespace Green17.CharacteristicRefinement

def finiteObservation {K E : Type*} (s : Finset K) :
    (K → E) → (s → E) := fun x j => x j.val

theorem measurable_finiteObservation {K E : Type*} [MeasurableSpace E] (s : Finset K) :
    Measurable (finiteObservation (E := E) s) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

theorem continuous_finiteObservation {K E : Type*} [TopologicalSpace E] (s : Finset K) :
    Continuous (finiteObservation (E := E) s) :=
  continuous_pi fun j => continuous_apply j.val

 
theorem countableObservation_measure_ext {K E : Type*} [MeasurableSpace E]
    (μ ν : Measure (K → E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (finiteObservation s) = ν.map (finiteObservation s)) : μ = ν := by
  classical
  have hUniv : μ Set.univ = ν Set.univ := by
    have H := congrArg (fun (p : Measure ((∅ : Finset K) → E)) => p Set.univ) (h ∅)
    simpa only [Measure.map_apply (measurable_finiteObservation _) MeasurableSet.univ,
      Set.preimage_univ] using H
  refine ext_of_generate_finite (measurableCylinders (fun _ : K => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ hUniv
  intro A hA
  obtain ⟨s,C,hC,rfl⟩ := (mem_measurableCylinders A).mp hA
  change μ ((finiteObservation s) ⁻¹' C) = ν ((finiteObservation s) ⁻¹' C)
  rw [← Measure.map_apply (measurable_finiteObservation _) hC,h s,
    Measure.map_apply (measurable_finiteObservation _) hC]

 
theorem baseCountableObservation_measure_ext {K B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (μ ν : Measure (B × (K → E))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (Prod.map id (finiteObservation s)) =
      ν.map (Prod.map id (finiteObservation s))) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let p (ρ : Measure (B × (K → E))) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hp (ρ : Measure (B × (K → E))) [IsFiniteMeasure ρ] : IsFiniteMeasure (p ρ) := by
    unfold p
    infer_instance
  have hEq : p μ = p ν := by
    apply countableObservation_measure_ext
    intro s
    apply Measure.ext
    intro A hA
    let Q := Prod.map (id : B → B) (finiteObservation (E := E) s)
    have hQ : Measurable Q := measurable_id.prodMap (measurable_finiteObservation s)
    have H (ρ : Measure (B × (K → E))) :
        ((p ρ).map (finiteObservation s)) A = (ρ.map Q) (S ×ˢ A) := by
      rw [Measure.map_apply (measurable_finiteObservation s) hA,
        Measure.map_apply measurable_snd ((measurable_finiteObservation s) hA),
        Measure.restrict_apply (measurable_snd ((measurable_finiteObservation s) hA)),
        Measure.map_apply hQ (hS.prod hA)]
      congr 1
      ext x
      exact and_comm
    rw [H μ,H ν,h s]
  have H (ρ : Measure (B × (K → E))) : p ρ T = ρ (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext x
    exact and_comm
  rw [← H μ,← H ν,hEq]

end Green17.CharacteristicRefinement
end

-- Green17/CountablePhaseObservationLaw.lean
section
open Filter MeasureTheory Set
open scoped Topology
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement

variable {G S K : Type*} [AddCommGroup G] [Countable G] [Countable K] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

noncomputable def countablePhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem countablePhaseFeatures_map_finite
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (s : Finset K) (n : ℕ) :
    (countablePhaseFeatures F D μ y n).map (Prod.map id (finiteObservation s)) =
      empiricalPhaseFeatures F D μ (fun n x => finiteObservation s (y n x)) n := by
  classical
  apply Subtype.ext
  change (((Measure.pi fun _ : Fin (N n) => μ).map
    (fun x => (wordPhase F D n x,y n x))).map (Prod.map id (finiteObservation s))) = _
  rw [Measure.map_map (measurable_id.prodMap (measurable_finiteObservation s)) (measurable_of_finite _)]
  rfl

 
theorem countablePhaseFeatures_limit_independent
    (U : Ultrafilter ℕ) (L : AddSubgroup (ScalarPhaseArray N))
    (hL : ∀ a ∈ L, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0)
    (hF : ∀ g s, F g s ∈ L)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)))
    (hξ : ∀ s : Finset K, Tendsto (empiricalPhaseFeatures F D μ (fun n x => finiteObservation s (y n x)))
      (U : Filter ℕ) (𝓝 (ξ.map (Prod.map id (finiteObservation s)))))
    (M : Finset K → Type*)
    (happrox : ∀ (s : Finset K) (ε : ℝ), 0 < ε → ∃ A : FeatureModes U N μ s (M s),
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (finiteObservation s (y n x)) (A.eval n x)
          ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  classical
  let R := phaseResonance F D
  letI : IsProbabilityMeasure ξ.val := ξ.property
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  apply baseCountableObservation_measure_ext
  intro s
  let q := finiteObservation (E := ℂ) s
  let Q := Prod.map (id : phaseDual R → phaseDual R) q
  have hq : Measurable q := measurable_finiteObservation s
  have hQ : Measurable Q := measurable_id.prodMap hq
  have h := empiricalPhaseFeatures_tight_independent F D μ U L hL hF o ho hμ
    (fun n x => q (y n x)) (ξ.map Q) (hξ s) (happrox s)
  change (ξ.map Q).val = ((phaseHaar R).prod (ξ.val.map Prod.snd)).map Q
  have hc : (ξ.map Q).val.map Prod.snd = (ξ.val.map Prod.snd).map q := by
    change (ξ.val.map Q).map Prod.snd = _
    rw [Measure.map_map measurable_snd hQ,Measure.map_map hq measurable_snd]
    rfl
  rw [hc] at h
  rw [h]
  rw [← Measure.map_prod_map _ _ measurable_id hq]
  simp [R]

end Green17.PhaseHaar
end

-- Green17/FiniteAtomEmpiricalMeasure.lean
section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement Green17

theorem finiteEmpirical_apply_eq_measure_map {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (g : X → Y)
    (hμ : ∑ x, (μ : Measure X).real {x} = 1) :
    (empiricalProbability (fun x => (μ : Measure X).real {x})
      (fun _ => measureReal_nonneg) hμ g : Measure Y) = (μ : Measure X).map g := by
  classical
  apply Measure.ext
  intro s hs
  rw [empiricalProbability_apply _ _ _ _ hs,Measure.map_apply (measurable_of_finite g) hs]
  have h : ((μ : Measure X) (g ⁻¹' s)).toReal =
      ∑ x, if g x ∈ s then (μ : Measure X).real {x} else 0 := by
    classical
    let A := Finset.univ.filter (fun x : X => g x ∈ s)
    have hA : (A : Set X) = g ⁻¹' s := by ext x; simp [A]
    rw [← hA,← Measure.real,← sum_measureReal_singleton,Finset.sum_filter]
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

 
theorem finiteWordEmpirical_apply_eq_measure_map {D Y : Type*} [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Y]
    (μ : Measure D) [IsProbabilityMeasure μ] (n : ℕ) (g : (Fin n → D) → Y) :
    (empiricalProbability (coordinateProductWeight (fun _ d => μ.real {d}))
      (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g : Measure Y) =
      (Measure.pi fun _ : Fin n => μ).map g := by
  let ρ : ProbabilityMeasure (Fin n → D) := ⟨Measure.pi (fun _ => μ),inferInstance⟩
  have h (x : Fin n → D) : (ρ : Measure (Fin n → D)).real {x} =
      coordinateProductWeight (fun _ d => μ.real {d}) x := by
    change ((Measure.pi (fun _ : Fin n => μ)) {x}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    rfl
  have hρ : (∑ x, (ρ : Measure (Fin n → D)).real {x}) = 1 := by
    simp_rw [h]
    exact finitePi_weight_total μ
  have he := finiteEmpirical_apply_eq_measure_map ρ g hρ
  rw [← show (ρ : Measure (Fin n → D)).map g = (Measure.pi fun _ : Fin n => μ).map g from rfl,
    ← he]
  apply Measure.ext
  intro s hs
  have L := empiricalProbability_apply (coordinateProductWeight (fun (_ : Fin n) d => μ.real {d}))
    (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g hs
  have R := empiricalProbability_apply (fun x => (ρ : Measure (Fin n → D)).real {x})
    (fun _ => measureReal_nonneg) hρ g hs
  exact L.trans ((by simp_rw [h] : _ = _).trans R.symm)

end Green17.PhaseHaar
end

-- Green17/ExactTernarySupportEmpirical.lean
section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

 
def progressionCountingRole : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

def supportCountingTriple {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    EmpiricalTernaryTriple n :=
  (fun i => (x i).val 1,fun i => (x i).val 0,fun i => (x i).val 2)

theorem supportCountingTriple_injective {n : ℕ} :
    Function.Injective (supportCountingTriple (n := n)) := by
  intro x y h
  funext i
  apply Subtype.ext
  funext j
  fin_cases j
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.2) h) i

theorem supportCountingTriple_mem_range_iff {n : ℕ} (z : EmpiricalTernaryTriple n) :
    z ∈ Set.range (supportCountingTriple (n := n)) ↔
      ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i) := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact (x i).property
  · intro h
    let x (i : Fin n) : ternaryPhaseSupport := ⟨![z.2.1 i,z.1 i,z.2.2 i],h i⟩
    refine ⟨x,?_⟩
    rfl

theorem ternarySupportWords_countingTriple_law (n : ℕ) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      supportCountingTriple =
    (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) := by
  classical
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro z
  let μ := Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  let L : EmpiricalTernaryTriple n → ℝ := empiricalTernaryWeight
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  change μ.real (supportCountingTriple ⁻¹' {z}) =
    ((empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) {z}).toReal
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [id,mem_singleton_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i)
  · obtain ⟨w,rfl⟩ := (supportCountingTriple_mem_range_iff z).mpr h
    rw [show supportCountingTriple ⁻¹' {supportCountingTriple w} = {w} from
      by ext x; exact supportCountingTriple_injective.eq_iff]
    change ((Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)) {w}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    simp only [empiricalTernaryWeight,productAtomMass]
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryBaseMass,ite_eq_left (h i)]
    exact ternaryPhaseProbability_atom (w i)
  · have hpre : supportCountingTriple ⁻¹' {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ((supportCountingTriple_mem_range_iff z).mp ⟨x,hx⟩)
    rw [hpre,measureReal_empty]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold empiricalTernaryWeight productAtomMass
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

theorem ternarySupportWords_push_counting (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (B : TWord n → Ω) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      (fun x j => B (fun i => (x i).val (progressionCountingRole j))) =
      (tripleEmpiricalProbability B : Measure (Fin 3 → Ω)) := by
  let q (z : EmpiricalTernaryTriple n) := roleWord (B z.1) (B z.2.1) (B z.2.2)
  have he : (fun (x : Fin n → ternaryPhaseSupport) (j : Fin 3) =>
        B (fun i => (x i).val (progressionCountingRole j))) = q ∘ supportCountingTriple := by
    funext x j
    fin_cases j <;> rfl
  rw [he,← Measure.map_map (measurable_of_finite q) (measurable_of_finite supportCountingTriple),
    ternarySupportWords_countingTriple_law]
  exact congrArg ProbabilityMeasure.toMeasure
    (empiricalProbability_map _ _ _ id q (measurable_of_finite _))

end Green17.PhaseHaar
end

-- Green17/ExactCountingBridge.lean
section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace Green17
open PhaseHaar CharacteristicRefinement

noncomputable def markF3 {n : ℕ} (A : Finset (F3 n)) (w : TWord n) : Bool := by
  classical
  exact decide (w ∈ A)

theorem markF3_density {n : ℕ} (A : Finset (F3 n)) :
    (∑ x : TWord n, if markF3 A x then tensorWordMass ternaryNoiseWeight x else 0) =
      (A.card : ℝ)/(3 : ℝ)^n := by
  classical
  have hw (x : TWord n) : tensorWordMass ternaryNoiseWeight x = (1/3 : ℝ)^n := by
    simp [tensorWordMass,ternaryNoiseWeight]
  calc
    (∑ x : TWord n, if markF3 A x then tensorWordMass ternaryNoiseWeight x else 0) =
        ∑ x : F3 n, if x ∈ A then (1/3 : ℝ)^n else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hw]
      simp only [markF3, decide_eq_true_eq]
      congr 1
    _ = ∑ _x ∈ A, (1/3 : ℝ)^n := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ = _ := by simp [nsmul_eq_mul,div_pow,div_eq_mul_inv]

theorem selfTernaryCorr_markCells {n : ℕ} (m : TWord n → Bool) :
    selfTernaryCorr (fun x => if m x then 1 else 0) =
      (jointTernaryCells m (fun _ => true) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have hf : roleWord (m l) (m x) (m y) = (fun _ => true) ↔ m l = true ∧ m x = true ∧ m y = true := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨hl,hx,hy⟩
      funext j
      fin_cases j <;> assumption
  simp only [hf]
  cases hl : m l <;> cases hx : m x <;> cases hy : m y <;> simp [hf,hl,hx,hy]

def supportBinaryWords (n : ℕ) :
    (Fin n → ternaryPhaseSupport) ≃ F3 n × (Fin n → Bool) where
  toFun x := (fun i => (ternaryPhaseSupportEquiv.symm (x i)).1,
    fun i => (ternaryPhaseSupportEquiv.symm (x i)).2)
  invFun x i := ternaryPhaseSupportEquiv (x.1 i,x.2 i)
  left_inv x := by funext i; exact ternaryPhaseSupportEquiv.apply_symm_apply _
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))
    · exact congrArg Prod.snd (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))

theorem supportBinaryWords_roles {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    let p := supportBinaryWords n x
    (fun i => (x i).val 0) = p.1 ∧
    (fun i => (x i).val 1) = p.1 + binaryStep n p.2 ∧
    (fun i => (x i).val 2) = p.1 + 2 • binaryStep n p.2 := by
  let p := supportBinaryWords n x
  have h (i : Fin n) (r : Fin 3) :
      (x i).val r = ternaryRole r (p.1 i,p.2 i) :=
    (congrArg (fun t : ternaryPhaseSupport => t.val r)
      (ternaryPhaseSupportEquiv.apply_symm_apply (x i))).symm
  refine ⟨funext (fun i => ?_),funext (fun i => ?_),funext (fun i => ?_)⟩
  · change (x i).val 0 = p.1 i
    rw [h i 0]
    change ternaryRole 0 (p.1 i,p.2 i) = (p.1 i : Fin 3)
    cases hb : p.2 i
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
  · rw [h i 1]
    change ternaryRole 1 (p.1 i,p.2 i) = p.1 i + binaryStep n p.2 i
    cases hb : p.2 i <;> simp [ternaryRole,binaryStep,hb]
    · exact add_zero (p.1 i : Fin 3)
    · rfl
  · rw [h i 2]
    change ternaryRole 2 (p.1 i,p.2 i) = p.1 i + 2 • binaryStep n p.2 i
    cases hb : p.2 i <;> simp [ternaryRole,binaryStep,hb,two_nsmul] <;> rfl

theorem supportBinaryWords_mark_iff {n : ℕ} (A : Finset (F3 n))
    (x : Fin n → ternaryPhaseSupport) :
    (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      let p := supportBinaryWords n x
      p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A := by
  let p := supportBinaryWords n x
  have e : (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      ∀ a : Fin 3, markF3 A (fun i => (x i).val a) = true := by
    constructor
    · intro h j
      simpa only [Equiv.apply_symm_apply] using h (progressionCountingRole.symm j)
    · intro h j
      exact h _
  rw [e]
  rcases supportBinaryWords_roles x with ⟨h0,h1,h2⟩
  have L (w : F3 n) : markF3 A w = true ↔ w ∈ A := by simp only [markF3, decide_eq_true_eq]; rfl
  constructor
  · intro h
    exact ⟨(L _).mp ((congrArg (markF3 A) h0) ▸ h 0),
      (L _).mp ((congrArg (markF3 A) h1) ▸ h 1),
      (L _).mp ((congrArg (markF3 A) h2) ▸ h 2)⟩
  · rintro ⟨ha,hb,hc⟩ j
    fin_cases j
    · exact (congrArg (markF3 A) h0).trans ((L _).mpr ha)
    · exact (congrArg (markF3 A) h1).trans ((L _).mpr hb)
    · exact (congrArg (markF3 A) h2).trans ((L _).mpr hc)

set_option maxHeartbeats 600000 in
theorem selfTernaryCorr_markF3 {n : ℕ} (A : Finset (F3 n)) :
    selfTernaryCorr (fun x => if markF3 A x then 1 else 0) =
      Complex.ofReal ((numRestrictedAPsWithDiagonal A : ℝ)/(6 : ℝ)^n) := by
  classical
  rw [selfTernaryCorr_markCells]
  refine congrArg Complex.ofReal ?_
  let m := markF3 A
  let B : Set (Fin 3 → Bool) := {z | ∀ j, z j = true}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ j : Fin 3, (fun z : Fin 3 → Bool => z j) ⁻¹' {true} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
  have hMass : (tripleEmpiricalProbability m : Measure (Fin 3 → Bool)).real B =
      jointTernaryCells m (fun _ => true) := tripleEmpiricalProbability_cell m id (fun _ => true) hB
  change (jointTernaryCells m (fun _ => true) : ℝ) = _
  rw [← hMass,← ternarySupportWords_push_counting n m]
  rw [← finiteWordEmpirical_apply_eq_measure_map,Measure.real]
  erw [empiricalProbability_toReal _ _ _ _ hB]
  let p (a : F3 n × (Fin n → Bool)) : Prop :=
    a.1 ∈ A ∧ a.1 + binaryStep n a.2 ∈ A ∧ a.1 + 2 • binaryStep n a.2 ∈ A
  have hW (x : Fin n → ternaryPhaseSupport) :
      coordinateProductWeight (fun (_ : Fin n) t =>
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t}) x = (1/6 : ℝ)^n := by
    unfold coordinateProductWeight
    simp_rw [ternaryPhaseProbability_atom]
    simp
  have hs (x : Fin n → ternaryPhaseSupport) :
      (fun a => m (fun i => (x i).val (progressionCountingRole a))) ∈ B ↔ p (supportBinaryWords n x) :=
    supportBinaryWords_mark_iff A x
  simp only [hW,hs]
  rw [show (∑ x : Fin n → ternaryPhaseSupport, if p (supportBinaryWords n x) then (1/6 : ℝ)^n else 0) =
    ∑ a : F3 n × (Fin n → Bool), if p a then (1/6 : ℝ)^n else 0 from
      Fintype.sum_equiv (supportBinaryWords n) _ _ (fun _ => rfl)]
  rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
  change (∑ a, if p a then (1/6 : ℝ)^n else 0) = (Fintype.card {a // p a} : ℝ)/(6 : ℝ)^n
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
  simp only [div_eq_mul_inv,one_mul,inv_pow]

end Green17
end
