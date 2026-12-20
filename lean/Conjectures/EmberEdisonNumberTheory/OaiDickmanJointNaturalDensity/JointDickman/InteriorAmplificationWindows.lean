import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.IndependentRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound
import Mathlib.Data.Nat.Log
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientProbabilityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
noncomputable def coefficientPairFailureMass (B L : ℕ) (τ C : ℝ) (a c : ℕ) : ℝ :=
  if RegularPrimeSet B L τ C (coefficientPrimeSet B a) ∧
      RegularPrimeSet B L τ C (coefficientPrimeSet B c) then 0
  else primeProductMass (auxiliaryPrimes B) (1 / 2) a *
    primeProductMass (auxiliaryPrimes B) (1 / 2) c

theorem auxiliaryHalfMass_nonneg (B n : ℕ) :
    0 ≤ primeProductMass (auxiliaryPrimes B) (1 / 2) n := by
  classical
  unfold primeProductMass
  apply sum_nonneg
  intro S hS
  split_ifs
  · apply bernoulliSubsetMass_nonneg (mem_powerset.mp hS)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    exact ⟨div_nonneg (by norm_num) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
  · exact le_rfl

theorem coefficientPairFailureMass_nonneg (B L : ℕ) (τ C : ℝ) (a c : ℕ) :
    0 ≤ coefficientPairFailureMass B L τ C a c := by
  unfold coefficientPairFailureMass
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (auxiliaryHalfMass_nonneg B a) (auxiliaryHalfMass_nonneg B c)

theorem coefficientPairFailureMass_le {B L a c : ℕ} {τ C D : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hc : 0 < c)
    (hma : primeProductMass (auxiliaryPrimes B) (1 / 2) a ≤
      D * coefficientWeight B a / ((B : ℝ) * a))
    (hmc : primeProductMass (auxiliaryPrimes B) (1 / 2) c ≤
      D * coefficientWeight B c / ((B : ℝ) * c)) (hD : 0 ≤ D) :
    coefficientPairFailureMass B L τ C a c ≤
      D^2 / ((B : ℝ)^2 * a * c) *
        (coefficientWeight B a * coefficientWeight B c -
          regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C c) := by
  classical
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  by_cases hreg : RegularPrimeSet B L τ C (coefficientPrimeSet B a) ∧
      RegularPrimeSet B L τ C (coefficientPrimeSet B c)
  · simp only [coefficientPairFailureMass, ite_eq_left hreg, regularCoefficientWeight,
      ite_eq_left hreg.1, ite_eq_left hreg.2, sub_self, mul_zero, le_refl]
  · have hzero : regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C c = 0 := by
      unfold regularCoefficientWeight
      split_ifs with ha hc
      · exact False.elim (hreg ⟨ha, hc⟩)
      all_goals ring
    rw [coefficientPairFailureMass, ite_eq_right hreg, hzero, sub_zero]
    calc
      _ ≤ (D * coefficientWeight B a / ((B : ℝ) * a)) *
          (D * coefficientWeight B c / ((B : ℝ) * c)) :=
        mul_le_mul hma hmc (auxiliaryHalfMass_nonneg B c)
          (div_nonneg (mul_nonneg hD (coefficientWeight_nonneg B a)) (mul_nonneg hB0.le ha0.le))
      _ = _ := by field_simp

theorem coefficient_pair_loss_nonneg (B L : ℕ) (τ C : ℝ) (a c : ℕ) :
    0 ≤ coefficientWeight B a * coefficientWeight B c -
      regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C c := by
  exact sub_nonneg.mpr (mul_le_mul (regularCoefficientWeight_le B L τ C a)
    (regularCoefficientWeight_le B L τ C c) (regularCoefficientWeight_nonneg B L τ C c)
    (coefficientWeight_nonneg B a))


theorem coefficient_failure_box_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 32) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T X : ℕ), 0 ≤ C → 0 < T →
          Real.exp (δ * B) ≤ X →
          (4 * T * X : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) →
          (∑ a ∈ Ico (T * X) (4 * T * X), ∑ c ∈ Ico X (2 * X),
            coefficientPairFailureMass B L τ C a c) ≤
            K / (B : ℝ)^2 * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨D, hD, hdom⟩ := primeProductMass_coefficient_domination hM
  obtain ⟨K, hK, hloss⟩ := independent_coefficient_regularity_loss hFord hM hδ hδ32
  refine ⟨3 * D^2 * K, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε0, hε, hlarge⟩ := hloss L τ hL hτ
  refine ⟨ε, hε0, hε, ?_⟩
  filter_upwards [hlarge, hdom, eventually_gt_atTop 0] with B hl hd hB
  intro C T X hC hT hX hsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hX0 : (0 : ℝ) < X := (Real.exp_pos _).trans_le hX
  have hXnat : 0 < X := by exact_mod_cast hX0
  have hlen : Real.exp (δ * B) ≤ ((4 * T * X : ℕ) : ℝ) - (T * X : ℕ) := by
    push_cast
    nlinarith only [hX, mul_le_mul_of_nonneg_right hT1 hX0.le]
  have hsum := hl C (T * X) (4 * T * X) X (2 * X) hC (by nlinarith) (by omega)
    hlen (by push_cast; linarith only [hX])
  let E := ε B + Real.exp (-(1 / 10 : ℝ) * C)
  have hprob : (∑ a ∈ Ico (T * X) (4 * T * X), ∑ c ∈ Ico X (2 * X),
      coefficientPairFailureMass B L τ C a c) ≤
      D^2 / ((B : ℝ)^2 * (T * X) * X) *
        (∑ a ∈ Ico (T * X) (4 * T * X), ∑ c ∈ Ico X (2 * X),
          (coefficientWeight B a * coefficientWeight B c -
            regularCoefficientWeight B L τ C a * regularCoefficientWeight B L τ C c)) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro c hc
    have ha' := mem_Ico.mp ha
    have hc' := mem_Ico.mp hc
    have ha0 : 0 < a := lt_of_lt_of_le (Nat.mul_pos hT hXnat) ha'.1
    have hc0 : 0 < c := hXnat.trans_le hc'.1
    have hasize : (a : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) :=
      (by exact_mod_cast ha'.2.le : (a : ℝ) ≤ (4 * T * X : ℝ)).trans hsize
    have hcsize : (c : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) := by
      have hh : (c : ℝ) ≤ 2 * X := by exact_mod_cast hc'.2.le
      exact hh.trans ((by nlinarith only [mul_le_mul_of_nonneg_right hT1 hX0.le] :
        (2 * X : ℝ) ≤ 4 * T * X).trans hsize)
    apply (coefficientPairFailureMass_le hB ha0 hc0 (hd a ha0 hasize) (hd c hc0 hcsize) hD.le).trans
    apply mul_le_mul_of_nonneg_right _ (coefficient_pair_loss_nonneg B L τ C a c)
    apply div_le_div_of_nonneg_left (sq_nonneg D) (by positivity)
    have haR : (T * X : ℝ) ≤ a := by exact_mod_cast ha'.1
    have hcR : (X : ℝ) ≤ c := by exact_mod_cast hc'.1
    gcongr
  calc
    _ ≤ _ := hprob
    _ ≤ D^2 / ((B : ℝ)^2 * (T * X) * X) *
        (K * (((4 * T * X : ℕ) : ℝ) - (T * X : ℕ)) * (((2 * X : ℕ) : ℝ) - X) * E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      dsimp only [E]
      push_cast
      field_simp
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientDyadicBoxes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

def coefficientDyadicBox (T k : ℕ) : Finset (ℕ × ℕ) :=
  (Ico (T * 2^k) (4 * T * 2^k)) ×ˢ (Ico (2^k) (2 * 2^k))

def coefficientDyadicCover (B T : ℕ) : Finset (ℕ × ℕ) :=
  (Ico B (4 * B)).biUnion (coefficientDyadicBox T)

theorem coefficientDyadicBox_disjoint (T : ℕ) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (coefficientDyadicBox T k) (coefficientDyadicBox T l) := by
  have hforward : ∀ k l : ℕ, k < l →
      Disjoint (coefficientDyadicBox T k) (coefficientDyadicBox T l) := by
    intro k l hlt
    apply disjoint_left.mpr
    intro ac hk hl
    have hkc := mem_Ico.mp (mem_product.mp hk).2
    have hlc := mem_Ico.mp (mem_product.mp hl).2
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt
    rw [pow_succ, mul_comm _ 2] at hpow
    omega
  rcases lt_or_gt_of_ne hkl with h | h
  · exact hforward k l h
  · exact (hforward l k h).symm

open Classical in
noncomputable def amplificationCoefficientPairs (B T : ℕ) : Finset (ℕ × ℕ) :=
  (coefficientDyadicCover B T).filter fun ac =>
    Real.exp (B : ℝ) ≤ ac.2 ∧ (ac.2 : ℝ) ≤ Real.exp (2 * B) ∧
      T * ac.2 ≤ ac.1 ∧ ac.1 < 2 * T * ac.2

theorem nat_two_pow_exp (k : ℕ) :
    ((2^k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_cast

theorem coefficientDyadicCover_contains {B T a c : ℕ} (hB : 0 < B)
    (hcl : Real.exp (B : ℝ) ≤ c) (hcu : (c : ℝ) ≤ Real.exp (2 * B))
    (ha : T * c ≤ a) (ha' : a < 2 * T * c) :
    (a, c) ∈ coefficientDyadicCover B T := by
  have hc0 : 0 < c := by exact_mod_cast (Real.exp_pos (B : ℝ)).trans_le hcl
  have hcne : c ≠ 0 := Nat.ne_of_gt hc0
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlo : B ≤ Nat.log 2 c := by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow : ((2^B : ℕ) : ℝ) ≤ c := by
      rw [nat_two_pow_exp]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi : Nat.log 2 c < 4 * B := by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow : (c : ℝ) < ((2^(4 * B) : ℕ) : ℝ) := by
      rw [nat_two_pow_exp]
      apply lt_of_le_of_lt hcu
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith only [Real.log_two_gt_d9, hB0]
    exact_mod_cast hpow
  have hcp := Nat.pow_log_le_self 2 hcne
  have hcp' := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) c
  rw [pow_succ, mul_comm _ 2] at hcp'
  apply mem_biUnion.mpr
  refine ⟨Nat.log 2 c, mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
  apply mem_product.mpr
  constructor
  · apply mem_Ico.mpr
    constructor
    · exact (Nat.mul_le_mul_left T hcp).trans ha
    · have hh := Nat.mul_le_mul_left (2 * T) hcp'.le
      nlinarith only [ha', hh]
  · exact mem_Ico.mpr ⟨hcp, hcp'⟩

theorem mem_amplificationCoefficientPairs {B T a c : ℕ} (hB : 0 < B) :
    (a, c) ∈ amplificationCoefficientPairs B T ↔
      Real.exp (B : ℝ) ≤ c ∧ (c : ℝ) ≤ Real.exp (2 * B) ∧
        T * c ≤ a ∧ a < 2 * T * c := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨coefficientDyadicCover_contains hB h.1 h.2.1 h.2.2.1 h.2.2.2, h⟩


theorem coefficientDyadicBox_scales :
    ∀ᶠ B : ℕ in atTop, ∀ T k : ℕ, (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      k ∈ Ico B (4 * B) →
      Real.exp ((1 / 2 : ℝ) * B) ≤ ((2^k : ℕ) : ℝ) ∧
        (4 * T * (2^k : ℕ) : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) := by
  have hexp : ∀ᶠ B : ℕ in atTop, (4 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10))).eventually_ge_atTop 4
  filter_upwards [hexp, eventually_gt_atTop 0] with B h4 hB
  intro T k hT hk
  have hk' := mem_Ico.mp hk
  have hklo : (B : ℝ) ≤ k := by exact_mod_cast hk'.1
  have hkhi : (k : ℝ) ≤ 4 * B := by exact_mod_cast hk'.2.le
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlog0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : Real.exp ((1 / 2 : ℝ) * B) ≤ ((2^k : ℕ) : ℝ) := by
    rw [nat_two_pow_exp]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hklo hlog0.le
    nlinarith only [hh, Real.log_two_gt_d9, hB0]
  have hhigh : ((2^k : ℕ) : ℝ) ≤ Real.exp ((14 / 5 : ℝ) * B) := by
    rw [nat_two_pow_exp]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hkhi hlog0.le
    nlinarith only [hh, Real.log_two_lt_d9, hB0]
  refine ⟨hlow, ?_⟩
  calc
    (4 * T * (2^k : ℕ) : ℝ) ≤
        Real.exp ((1 / 10 : ℝ) * B) * Real.exp ((1 / 10 : ℝ) * B) * Real.exp ((14 / 5 : ℝ) * B) := by
      gcongr
    _ = Real.exp (3 * (B : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((16 / 5 : ℝ) * B) := Real.exp_le_exp.mpr (by linarith only [hB0])

theorem amplificationCoefficientPairs_size :
    ∀ᶠ B : ℕ in atTop, ∀ T a c : ℕ, 0 < T →
      (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      (a, c) ∈ amplificationCoefficientPairs B T →
      (a : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) ∧
        (c : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) := by
  classical
  filter_upwards [coefficientDyadicBox_scales] with B hs
  intro T a c hT hTsize hac
  obtain ⟨k, hk, hbox⟩ := mem_biUnion.mp (mem_filter.mp hac).1
  have hscale := (hs T k hTsize hk).2
  obtain ⟨ha, hc⟩ := mem_product.mp hbox
  have ha' : (a : ℝ) ≤ 4 * T * (2^k : ℕ) := by exact_mod_cast (mem_Ico.mp ha).2.le
  have hc' : (c : ℝ) ≤ 2 * (2^k : ℕ) := by exact_mod_cast (mem_Ico.mp hc).2.le
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨ha'.trans hscale, hc'.trans (le_trans ?_ hscale)⟩
  have hh := mul_le_mul_of_nonneg_right hT1 (by positivity : (0 : ℝ) ≤ (2^k : ℕ))
  nlinarith only [hh, show (0 : ℝ) ≤ (2^k : ℕ) by positivity]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientCutoffRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem coefficient_cutoff_removal
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ), 0 ≤ C → 0 < T →
          (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
          (B : ℝ) * (∑ ac ∈ amplificationCoefficientPairs B T,
            coefficientPairFailureMass B L τ C ac.1 ac.2) ≤
            K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  classical
  obtain ⟨K, hK, hboxes⟩ := coefficient_failure_box_bound hFord hM
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 32)
  refine ⟨4 * K, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε0, hε, hlarge⟩ := hboxes L τ hL hτ
  refine ⟨ε, hε0, hε, ?_⟩
  filter_upwards [hlarge, coefficientDyadicBox_scales, eventually_gt_atTop 0] with B hb hs hB
  intro C T hC hT hTsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let F := ε B + Real.exp (-(1 / 10 : ℝ) * C)
  have hF : 0 ≤ F := add_nonneg (hε0 B) (Real.exp_pos _).le
  have hpoint : ∀ k ∈ Ico B (4 * B),
      (∑ ac ∈ coefficientDyadicBox T k, coefficientPairFailureMass B L τ C ac.1 ac.2) ≤
        K / (B : ℝ)^2 * F := by
    intro k hk
    have hscale := hs T k hTsize hk
    unfold coefficientDyadicBox
    rw [sum_product]
    exact hb C T (2^k) hC hT hscale.1 hscale.2
  have hsum : (∑ ac ∈ amplificationCoefficientPairs B T,
      coefficientPairFailureMass B L τ C ac.1 ac.2) ≤
      ((Ico B (4 * B)).card : ℝ) * (K / (B : ℝ)^2 * F) := by
    calc
      _ ≤ ∑ ac ∈ coefficientDyadicCover B T, coefficientPairFailureMass B L τ C ac.1 ac.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ac _ _ => coefficientPairFailureMass_nonneg B L τ C ac.1 ac.2)
      _ = ∑ k ∈ Ico B (4 * B), ∑ ac ∈ coefficientDyadicBox T k,
          coefficientPairFailureMass B L τ C ac.1 ac.2 := by
        apply sum_biUnion
        intro k _ l _ hkl
        exact coefficientDyadicBox_disjoint T hkl
      _ ≤ ∑ _k ∈ Ico B (4 * B), K / (B : ℝ)^2 * F := sum_le_sum hpoint
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hcard : ((Ico B (4 * B)).card : ℝ) ≤ 4 * B := by
    exact_mod_cast (show (Ico B (4 * B)).card ≤ 4 * B by rw [Nat.card_Ico]; omega)
  calc
    _ ≤ (B : ℝ) * (((Ico B (4 * B)).card : ℝ) * (K / (B : ℝ)^2 * F)) :=
      mul_le_mul_of_nonneg_left hsum hB0.le
    _ ≤ (B : ℝ) * ((4 * B) * (K / (B : ℝ)^2 * F)) := by
      gcongr
    _ = _ := by
      dsimp only [F]
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientEventBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem auxiliaryHalfMass_pair_le {B a c : ℕ} {D : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hc : 0 < c) (hD : 0 ≤ D)
    (hma : primeProductMass (auxiliaryPrimes B) (1 / 2) a ≤
      D * coefficientWeight B a / ((B : ℝ) * a))
    (hmc : primeProductMass (auxiliaryPrimes B) (1 / 2) c ≤
      D * coefficientWeight B c / ((B : ℝ) * c)) :
    primeProductMass (auxiliaryPrimes B) (1 / 2) a *
      primeProductMass (auxiliaryPrimes B) (1 / 2) c ≤
      D^2 / ((B : ℝ)^2 * a * c) * (coefficientWeight B a * coefficientWeight B c) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    _ ≤ (D * coefficientWeight B a / ((B : ℝ) * a)) *
        (D * coefficientWeight B c / ((B : ℝ) * c)) :=
      mul_le_mul hma hmc (auxiliaryHalfMass_nonneg B c)
        (div_nonneg (mul_nonneg hD (coefficientWeight_nonneg B a)) (mul_nonneg hB0.le ha0.le))
    _ = _ := by field_simp

theorem coefficient_pair_box_mass_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T k : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) → k ∈ Ico B (4 * B) →
      (∑ ac ∈ coefficientDyadicBox T k,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) ≤ K / (B : ℝ)^2 := by
  obtain ⟨D, hD, hdom⟩ := primeProductMass_coefficient_domination hM
  obtain ⟨M, hM0, hmean⟩ := single_coefficient_mean_bound hFord hM (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨3 * D^2 * M^2, by positivity, ?_⟩
  filter_upwards [hdom, hmean, coefficientDyadicBox_scales, eventually_gt_atTop 0]
    with B hd hm hs hB
  intro T k hT hTsize hk
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let X := 2^k
  have hXnat : 0 < X := pow_pos (by norm_num) _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hXnat
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hscale := hs T k hTsize hk
  have hlen : Real.exp ((1 / 2 : ℝ) * B) ≤ ((4 * T * X : ℕ) : ℝ) - (T * X : ℕ) := by
    push_cast
    nlinarith only [hscale.1, mul_le_mul_of_nonneg_right hT1 hX0.le]
  have hma := hm (T * X) (4 * T * X) (by nlinarith) hlen
  have hmc := hm X (2 * X) (by omega) (by push_cast; linarith only [hscale.1])
  have hcmean : 0 ≤ ∑ c ∈ Ico X (2 * X), coefficientWeight B c :=
    sum_nonneg fun c _ => coefficientWeight_nonneg B c
  have hprod := mul_le_mul hma hmc hcmean
    (mul_nonneg hM0.le (sub_nonneg.mpr (by exact_mod_cast (show T * X ≤ 4 * T * X by nlinarith))))
  have hpair : (∑ ac ∈ coefficientDyadicBox T k,
      primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) ≤
      D^2 / ((B : ℝ)^2 * (T * X) * X) *
        (∑ a ∈ Ico (T * X) (4 * T * X), coefficientWeight B a) *
        (∑ c ∈ Ico X (2 * X), coefficientWeight B c) := by
    unfold coefficientDyadicBox
    rw [sum_product]
    have hfactor : D^2 / ((B : ℝ)^2 * (T * X) * X) *
        (∑ a ∈ Ico (T * X) (4 * T * X), coefficientWeight B a) *
        (∑ c ∈ Ico X (2 * X), coefficientWeight B c) =
        ∑ a ∈ Ico (T * X) (4 * T * X), ∑ c ∈ Ico X (2 * X),
          D^2 / ((B : ℝ)^2 * (T * X) * X) * (coefficientWeight B a * coefficientWeight B c) := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    rw [hfactor]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro c hc
    have ha' := mem_Ico.mp ha
    have hc' := mem_Ico.mp hc
    have ha0 : 0 < a := lt_of_lt_of_le (Nat.mul_pos hT hXnat) ha'.1
    have hc0 : 0 < c := hXnat.trans_le hc'.1
    have hasize : (a : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) :=
      (by exact_mod_cast ha'.2.le : (a : ℝ) ≤ (4 * T * X : ℝ)).trans hscale.2
    have hcsize : (c : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) := by
      have hh : (c : ℝ) ≤ 2 * X := by exact_mod_cast hc'.2.le
      exact hh.trans ((by nlinarith only [mul_le_mul_of_nonneg_right hT1 hX0.le] :
        (2 * X : ℝ) ≤ 4 * T * X).trans hscale.2)
    apply (auxiliaryHalfMass_pair_le hB ha0 hc0 hD.le (hd a ha0 hasize) (hd c hc0 hcsize)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (coefficientWeight_nonneg B a) (coefficientWeight_nonneg B c))
    apply div_le_div_of_nonneg_left (sq_nonneg D) (by positivity)
    have haR : (T * X : ℝ) ≤ a := by exact_mod_cast ha'.1
    have hcR : (X : ℝ) ≤ c := by exact_mod_cast hc'.1
    gcongr
  calc
    _ ≤ _ := hpair
    _ ≤ D^2 / ((B : ℝ)^2 * (T * X) * X) *
        ((M * (((4 * T * X : ℕ) : ℝ) - (T * X : ℕ))) *
          (M * (((2 * X : ℕ) : ℝ) - X))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      push_cast
      field_simp
      ring

theorem coefficient_size_ratio_event_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      (B : ℝ) * (∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) ≤ K := by
  obtain ⟨K, hK, hbound⟩ := coefficient_pair_box_mass_bound hFord hM
  refine ⟨4 * K, by positivity, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hb hB
  intro T hT hTsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hsum : (∑ ac ∈ amplificationCoefficientPairs B T,
      primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) ≤
      ((Ico B (4 * B)).card : ℝ) * (K / (B : ℝ)^2) := by
    calc
      _ ≤ ∑ ac ∈ coefficientDyadicCover B T,
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
            primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ac _ _ => mul_nonneg (auxiliaryHalfMass_nonneg B ac.1) (auxiliaryHalfMass_nonneg B ac.2))
      _ = ∑ k ∈ Ico B (4 * B), ∑ ac ∈ coefficientDyadicBox T k,
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
            primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 := by
        apply sum_biUnion
        intro k _ l _ hkl
        exact coefficientDyadicBox_disjoint T hkl
      _ ≤ ∑ _k ∈ Ico B (4 * B), K / (B : ℝ)^2 :=
        sum_le_sum fun k hk => hb T k hT hTsize hk
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hcard : ((Ico B (4 * B)).card : ℝ) ≤ 4 * B := by
    exact_mod_cast (show (Ico B (4 * B)).card ≤ 4 * B by rw [Nat.card_Ico]; omega)
  calc
    _ ≤ (B : ℝ) * (((Ico B (4 * B)).card : ℝ) * (K / (B : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hsum hB0.le
    _ ≤ (B : ℝ) * ((4 * B) * (K / (B : ℝ)^2)) := by gcongr
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SelectedCoefficientRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem coefficientPrimeSet_at_product {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) :
    coefficientPrimeSet B (∏ p ∈ A, p) = A := by
  have hprime : ∀ p ∈ A, p.Prime := fun p hp => auxiliaryPrimes_prime B p (hA hp)
  have hnonzero : (∏ p ∈ A, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  have hpf := Nat.primeFactors_prod hprime
  ext p
  constructor
  · intro hp
    obtain ⟨hpP, hpd⟩ := mem_filter.mp hp
    have hh := Nat.mem_primeFactors.mpr ⟨auxiliaryPrimes_prime B p hpP, hpd, hnonzero⟩
    rwa [hpf] at hh
  · intro hp
    have hh : p ∈ (∏ p ∈ A, p).primeFactors := by rwa [hpf]
    exact mem_filter.mpr ⟨hA hp, (Nat.mem_primeFactors.mp hh).2.1⟩

open Classical in
theorem coefficientPairFailureMass_selected_sum (B L T : ℕ) (τ C : ℝ) :
    (∑ ac ∈ amplificationCoefficientPairs B T, coefficientPairFailureMass B L τ C ac.1 ac.2) =
      ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
          if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D then 0 else
            bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D
        else 0 := by
  let f : ℕ × ℕ → ℝ := fun ac =>
    if RegularPrimeSet B L τ C (coefficientPrimeSet B ac.1) ∧
      RegularPrimeSet B L τ C (coefficientPrimeSet B ac.2) then 0 else 1
  have h := primeProductPair_weighted_sum (auxiliaryPrimes B) (1 / 2)
    (amplificationCoefficientPairs B T) f
  have heq : (∑ ac ∈ amplificationCoefficientPairs B T, coefficientPairFailureMass B L τ C ac.1 ac.2) =
      ∑ ac ∈ amplificationCoefficientPairs B T,
        f ac * (primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) := by
    apply sum_congr rfl
    intro ac _
    dsimp [coefficientPairFailureMass, f]
    split_ifs <;> simp only [zero_mul, one_mul]
  rw [heq, h]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  dsimp only [f]
  rw [coefficientPrimeSet_at_product (mem_powerset.mp hA),
    coefficientPrimeSet_at_product (mem_powerset.mp hD)]
  split_ifs <;> simp only [zero_mul, one_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/AmplificationWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def amplificationLowerC (B : ℕ) : Finset ℕ :=
  Ioc ⌊Real.exp (B : ℝ)⌋₊ ⌊Real.exp ((3 / 2 : ℝ) * B)⌋₊

noncomputable def amplificationLowerA (T c : ℕ) : Finset ℕ :=
  Ioc (T * c) ⌊(3 / 2 : ℝ) * T * c⌋₊

theorem amplificationLowerC_bounds {B c : ℕ} (hc : c ∈ amplificationLowerC B) :
    Real.exp (B : ℝ) < c ∧ (c : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * B) := by
  have h := mem_Ioc.mp hc
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mp h.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).mp h.2⟩

theorem amplificationLowerPair_mem {B T a c : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hc : c ∈ amplificationLowerC B) (ha : a ∈ amplificationLowerA T c) :
    (a, c) ∈ amplificationCoefficientPairs B T := by
  obtain ⟨hcl, hcu⟩ := amplificationLowerC_bounds hc
  have hc0 : (0 : ℝ) < c := (Real.exp_pos _).trans hcl
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have ha' := mem_Ioc.mp ha
  have hau : (a : ℝ) ≤ (3 / 2 : ℝ) * T * c :=
    (Nat.le_floor_iff (by positivity)).mp ha'.2
  apply (mem_amplificationCoefficientPairs hB).mpr
  refine ⟨hcl.le, hcu.trans (Real.exp_le_exp.mpr ?_), ha'.1.le, ?_⟩
  · have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith only [this]
  · have hprod : (0 : ℝ) < (T : ℝ) * c := mul_pos hT0 hc0
    have hh : (a : ℝ) < (2 * T * c : ℕ) := by push_cast; nlinarith only [hau, hprod]
    exact_mod_cast hh

theorem amplificationWindow_log_bounds {B T c : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hTsize : (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B))
    (hc : c ∈ amplificationLowerC B) :
    1 ≤ Real.log ((T : ℝ) * c) / B ∧
      Real.log ((3 / 2 : ℝ) * T * c) / B ≤ 3 := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hcl, hcu⟩ := amplificationLowerC_bounds hc
  have hc0 : (0 : ℝ) < c := (Real.exp_pos _).trans hcl
  have hTC : (0 : ℝ) < (T : ℝ) * c := mul_pos (by linarith only [hT1]) hc0
  constructor
  · apply (le_div_iff₀ hB0).mpr
    have hmul : (c : ℝ) ≤ (T : ℝ) * c := by
      nlinarith only [mul_le_mul_of_nonneg_right hT1 hc0.le]
    have hh := Real.log_le_log (Real.exp_pos (B : ℝ))
      (hcl.le.trans hmul)
    simpa only [Real.log_exp, one_mul] using hh
  · have hTu : (T : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * B) :=
      hTsize.trans (Real.exp_le_exp.mpr (by linarith only [hB0]))
    have hTCu : (T : ℝ) * c ≤ Real.exp (2 * (B : ℝ)) := by
      calc
        _ ≤ Real.exp ((1 / 2 : ℝ) * B) * Real.exp ((3 / 2 : ℝ) * B) :=
          mul_le_mul hTu hcu hc0.le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hconst : (3 / 2 : ℝ) ≤ Real.exp (B : ℝ) := by
      have hh := Real.add_one_le_exp (B : ℝ)
      linarith only [hh, hB1]
    have hhi : (3 / 2 : ℝ) * T * c ≤ Real.exp (3 * (B : ℝ)) := by
      calc
        _ = (3 / 2 : ℝ) * ((T : ℝ) * c) := by ring
        _ ≤ Real.exp (B : ℝ) * Real.exp (2 * B) :=
          mul_le_mul hconst hTCu hTC.le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    apply (div_le_iff₀ hB0).mpr
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * T * c) hhi
    simpa only [Real.log_exp] using hh

theorem amplification_window_mass_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ T c : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) → c ∈ amplificationLowerC B →
      d / B ≤ ∑ a ∈ amplificationLowerA T c, primeProductMass (auxiliaryPrimes B) (1 / 2) a := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨d, hd, hbound⟩ := half_primeProduct_short_interval_lower hSD hM hMP hlog
  refine ⟨d, hd, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hb hB
  intro T c hT hTsize hc
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨hlo, hhi⟩ := amplificationWindow_log_bounds hB hT hTsize hc
  have hc0 : (0 : ℝ) < c := (Real.exp_pos _).trans (amplificationLowerC_bounds hc).1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTC0 : (0 : ℝ) < (T : ℝ) * c := mul_pos hT0 hc0
  have hlogs : Real.log ((3 / 2 : ℝ) * T * c) / B - Real.log ((T : ℝ) * c) / B =
      Real.log (3 / 2 : ℝ) / B := by
    rw [mul_assoc (3 / 2 : ℝ), Real.log_mul (by norm_num) hTC0.ne']
    ring
  have hwidth : 0 ≤ Real.log ((3 / 2 : ℝ) * T * c) / B - Real.log ((T : ℝ) * c) / B := by
    rw [hlogs]
    exact div_nonneg hlog.le hB0.le
  have he1 : Real.exp ((B : ℝ) * (Real.log ((T : ℝ) * c) / B)) = (T : ℝ) * c := by
    rw [mul_div_cancel₀ _ hB0.ne', Real.exp_log hTC0]
  have he2 : Real.exp ((B : ℝ) * (Real.log ((3 / 2 : ℝ) * T * c) / B)) = (3 / 2 : ℝ) * T * c := by
    rw [mul_div_cancel₀ _ hB0.ne', Real.exp_log (by positivity)]
  have hh := hb (Real.log ((T : ℝ) * c) / B) (Real.log ((3 / 2 : ℝ) * T * c) / B)
    hlo (sub_nonneg.mp hwidth) hhi hlogs.ge
  rw [he1, he2, ← Nat.cast_mul T c, Nat.floor_natCast] at hh
  exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/InteriorAmplificationWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

noncomputable def amplificationInteriorC (B : ℕ) : Finset ℕ :=
  Ioc ⌊Real.exp ((5 / 4 : ℝ) * B)⌋₊ ⌊Real.exp ((3 / 2 : ℝ) * B)⌋₊

noncomputable def amplificationInteriorA (T c : ℕ) : Finset ℕ :=
  Ioc ⌊(5 / 4 : ℝ) * T * c⌋₊ ⌊(3 / 2 : ℝ) * T * c⌋₊

theorem amplificationInteriorC_bounds {B c : ℕ} (hc : c ∈ amplificationInteriorC B) :
    Real.exp ((5 / 4 : ℝ) * B) < c ∧ (c : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * B) := by
  have h := mem_Ioc.mp hc
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mp h.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).mp h.2⟩

theorem amplificationInteriorC_subset (B : ℕ) : amplificationInteriorC B ⊆ amplificationLowerC B := by
  intro c hc
  obtain ⟨hlo,hhi⟩ := amplificationInteriorC_bounds hc
  apply mem_Ioc.mpr
  constructor
  · apply (Nat.floor_lt (Real.exp_pos _).le).mpr
    exact (Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) B; linarith)).trans_lt hlo
  · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi

theorem amplificationInteriorA_subset (T c : ℕ) : amplificationInteriorA T c ⊆ amplificationLowerA T c := by
  intro a ha
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp ha
  apply mem_Ioc.mpr
  refine ⟨?_, hhi⟩
  have hfloor : T*c ≤ ⌊(5 / 4 : ℝ)*T*c⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    have ht : (0 : ℝ) ≤ (T : ℝ)*c := by positivity
    nlinarith
  exact hfloor.trans_lt hlo

theorem amplificationInteriorPair_mem {B T a c : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hc : c ∈ amplificationInteriorC B) (ha : a ∈ amplificationInteriorA T c) :
    (a,c) ∈ amplificationCoefficientPairs B T :=
  amplificationLowerPair_mem hB hT (amplificationInteriorC_subset B hc) (amplificationInteriorA_subset T c ha)

theorem amplification_interior_row_mass_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ T c : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ)*B) → c ∈ amplificationInteriorC B →
      d / B ≤ ∑ a ∈ amplificationInteriorA T c, primeProductMass (auxiliaryPrimes B) (1 / 2) a := by
  have hlog : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨d,hd,hbound⟩ := half_primeProduct_short_interval_lower hSD hM hMP hlog
  refine ⟨d,hd,?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hb hB
  intro T c hT hTsize hc
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hc0 : (0 : ℝ) < c := (Real.exp_pos _).trans (amplificationInteriorC_bounds hc).1
  have hTC0 : (0 : ℝ) < (T : ℝ)*c := mul_pos hT0 hc0
  obtain ⟨hlo,hhi⟩ := amplificationWindow_log_bounds hB hT hTsize (amplificationInteriorC_subset B hc)
  have hlo' : 1 ≤ Real.log ((5 / 4 : ℝ)*T*c) / B := hlo.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hTC0 (by nlinarith)) hB0.le)
  have hlogs : Real.log ((3 / 2 : ℝ)*T*c) / B - Real.log ((5 / 4 : ℝ)*T*c) / B =
      Real.log (6 / 5 : ℝ) / B := by
    rw [mul_assoc (3 / 2 : ℝ), mul_assoc (5 / 4 : ℝ),
      Real.log_mul (by norm_num) hTC0.ne', Real.log_mul (by norm_num) hTC0.ne']
    have hl : Real.log (6 / 5 : ℝ) = Real.log (3 / 2 : ℝ) - Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hl]
    ring
  have hwidth : Real.log ((5 / 4 : ℝ)*T*c) / B ≤ Real.log ((3 / 2 : ℝ)*T*c) / B := by
    have := div_nonneg hlog.le hB0.le
    linarith only [hlogs, this]
  have he1 : Real.exp ((B : ℝ)*(Real.log ((5 / 4 : ℝ)*T*c) / B)) = (5 / 4 : ℝ)*T*c := by
    rw [mul_div_cancel₀ _ hB0.ne', Real.exp_log (by positivity)]
  have he2 : Real.exp ((B : ℝ)*(Real.log ((3 / 2 : ℝ)*T*c) / B)) = (3 / 2 : ℝ)*T*c := by
    rw [mul_div_cancel₀ _ hB0.ne', Real.exp_log (by positivity)]
  have hh := hb _ _ hlo' hwidth hhi hlogs.ge
  rw [he1,he2] at hh
  exact hh

end JointDickman

end OAI

end
