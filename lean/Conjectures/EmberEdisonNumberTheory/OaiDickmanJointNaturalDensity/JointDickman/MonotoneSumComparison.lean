import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanRoughEulerCorrection.JointDickman.Arithmetic.RoughConvolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.WeightedSieve
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ProductComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ParameterEstimates.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Asymptotics
open scoped Topology

noncomputable def weightBaseExponent : ℝ := (1 - Real.log 2) / 2

noncomputable def weightExponent (τ : ℝ) : ℝ := weightBaseExponent + τ * Real.log 2

noncomputable def samplingTau : ℝ := 1 / 1000

noncomputable def amplificationExponent : ℝ := (8 / 5) * Real.log 2

theorem samplingTau_pos : 0 < samplingTau := by norm_num [samplingTau]

theorem weightBaseExponent_pos : 0 < weightBaseExponent := by
  have h := Real.log_two_lt_d9
  unfold weightBaseExponent
  linarith

theorem amplificationExponent_gt_one : 1 < amplificationExponent := by
  have h := Real.log_two_gt_d9
  unfold amplificationExponent
  linarith

theorem weightExponent_mono : Monotone weightExponent := by
  intro a b hab
  unfold weightExponent
  have hmul := mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith

theorem samplingTau_weight_margins :
    2 * weightExponent samplingTau < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent samplingTau ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent samplingTau := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  unfold weightExponent weightBaseExponent samplingTau
  constructor
  · linarith
  constructor <;> linarith

theorem weight_margins_of_le_samplingTau {τ : ℝ} (hτ : τ ≤ samplingTau) :
    2 * weightExponent τ < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent τ ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent τ := by
  have hm := weightExponent_mono hτ
  obtain ⟨h₂, h₆, h₅⟩ := samplingTau_weight_margins
  constructor
  · linarith
  constructor <;> linarith


theorem power_mul_log_isLittleO {a b : ℝ} (hab : a < b) :
    (fun B : ℝ => B ^ a * Real.log B) =o[atTop] (fun B => B ^ b) := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).mul_isBigO
    (isBigO_refl (fun B : ℝ => B ^ a) atTop)
  apply h.congr'
  · exact Eventually.of_forall (fun B => mul_comm _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [← Real.rpow_add hB]
    congr 1
    ring

theorem power_mul_log_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => (B ^ a * Real.log B) / B ^ b)
      atTop (𝓝 0) :=
  (power_mul_log_isLittleO hab).tendsto_div_nhds_zero

theorem sampling_entropy_isLittleO :
    (fun B : ℝ => B ^ (14 / 100 : ℝ) * Real.log B) =o[atTop]
      (fun B => B ^ (18 / 100 : ℝ)) :=
  power_mul_log_isLittleO (by norm_num)


theorem exp_power_log_sub_power_tendsto_zero {a b c : ℝ}
    (hab : a < b) (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp (C * (B ^ a * Real.log B) - c * B ^ b))
      atTop (𝓝 0) := by
  have hquot : Tendsto (fun B : ℝ => C * ((B ^ a * Real.log B) / B ^ b) - c)
      atTop (𝓝 (-c)) := by
    simpa using ((power_mul_log_div_power_tendsto_zero hab).const_mul C).sub_const c
  have hexponent := hquot.neg_mul_atTop (by linarith) (tendsto_rpow_atTop hb)
  have heq : (fun B : ℝ => (C * ((B ^ a * Real.log B) / B ^ b) - c) * B ^ b)
      =ᶠ[atTop] (fun B => C * (B ^ a * Real.log B) - c * B ^ b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    have hpow := (Real.rpow_pos_of_pos hB b).ne'
    field_simp
  exact Real.tendsto_exp_atBot.comp (hexponent.congr' heq)

theorem sampling_union_bound_tendsto_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp
      (C * (B ^ (14 / 100 : ℝ) * Real.log B) - c * B ^ (18 / 100 : ℝ)))
      atTop (𝓝 0) :=
  exp_power_log_sub_power_tendsto_zero (by norm_num) (by norm_num) hc C

theorem power_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => B ^ a / B ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring


theorem polynomial_div_primeCutoff_tendsto_zero {k : ℕ} (hk : k < 1000) :
    Tendsto (fun B : ℝ => B ^ k / B ^ (1000 : ℕ)) atTop (𝓝 0) := by
  have h : (k : ℝ) < (1000 : ℝ) := by exact_mod_cast hk
  have hlim := power_div_power_tendsto_zero h
  change Tendsto (fun B : ℝ => B ^ (k : ℝ) / B ^ ((1000 : ℕ) : ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim

theorem log_power_div_power_tendsto_zero (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun B : ℝ => (Real.log B) ^ r / B ^ s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero


theorem amplification_log_loss_tendsto_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ α / B ^ α)
      atTop (𝓝 0) := by
  have h := (log_power_div_power_tendsto_zero α (sub_pos.mpr hα)).const_mul
    ((1000 : ℝ) ^ α)
  have heq : (fun B : ℝ => (1000 : ℝ) ^ α * ((Real.log B) ^ α / B ^ (α - 1)))
      =ᶠ[atTop] (fun B => B * (1000 * Real.log B) ^ α / B ^ α) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hB0 : 0 < B := lt_trans zero_lt_one hB
    have hpow : B ^ α ≠ 0 := (Real.rpow_pos_of_pos hB0 α).ne'
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_nonneg hB.le),
      Real.rpow_sub hB0, Real.rpow_one]
    field_simp
  simpa only [mul_zero] using h.congr' heq

theorem amplification_log_loss :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ amplificationExponent /
      B ^ amplificationExponent) atTop (𝓝 0) :=
  amplification_log_loss_tendsto_zero amplificationExponent_gt_one

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticInputs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def squarefreeSummatory (z Y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, squarefreeWeight z n

noncomputable def squarefreeLeadingConstant (z : ℝ) : ℝ :=
  (∏' p : {p : ℕ // p.Prime},
    (1 + z / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ z) / Real.Gamma z

namespace PublishedInputs


def SquarefreeSelbergDelangeInput : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
        |squarefreeSummatory z Y -
          Y * ∑ j ∈ range (H + 1), c j * (Real.log Y) ^ (z - 1 - j)| ≤
            C * Y * (Real.log Y) ^ (z - 2 - H)


def PrimeReciprocalMertensInput : Prop :=
  ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      Real.log (Real.log x) - M| ≤ C / Real.log x


def PrimeProductMertensInput : Prop :=
  Tendsto (fun x : ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

end PublishedInputs


theorem squarefreeSummatory_one_term
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
      |squarefreeSummatory z Y -
        Y * squarefreeLeadingConstant z * (Real.log Y) ^ (z - 1)| ≤
          C * Y * (Real.log Y) ^ (z - 2) := by
  obtain ⟨c, hc, _, horders⟩ := hSD z hz
  obtain ⟨C, hC, hbound⟩ := horders 0
  refine ⟨C, hC, fun Y hY => ?_⟩
  simpa [hc, mul_assoc] using hbound Y hY

theorem squarefreeSummatory_normalized_tendsto
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    Tendsto (fun Y : ℝ => squarefreeSummatory z Y /
      (Y * (Real.log Y) ^ (z - 1))) atTop (𝓝 (squarefreeLeadingConstant z)) := by
  obtain ⟨C, _, hbound⟩ := squarefreeSummatory_one_term hSD hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun Y : ℝ => C / Real.log Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with Y hY
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hp : 0 < (Real.log Y) ^ (z - 1) := Real.rpow_pos_of_pos hlog _
  have hden : 0 < Y * (Real.log Y) ^ (z - 1) := mul_pos hY0 hp
  have hexp : (Real.log Y) ^ (z - 2) = (Real.log Y) ^ (z - 1) / Real.log Y := by
    rw [show z - 2 = (z - 1) - 1 by ring, Real.rpow_sub_one hlog.ne']
  rw [Real.norm_eq_abs]
  have heq : |squarefreeSummatory z Y / (Y * (Real.log Y) ^ (z - 1)) -
      squarefreeLeadingConstant z| =
      |squarefreeSummatory z Y - Y * squarefreeLeadingConstant z * (Real.log Y) ^ (z - 1)| /
        (Y * (Real.log Y) ^ (z - 1)) := by
    calc
      _ = |(squarefreeSummatory z Y - Y * squarefreeLeadingConstant z *
          (Real.log Y) ^ (z - 1)) / (Y * (Real.log Y) ^ (z - 1))| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hden]
  rw [heq]
  calc
    _ ≤ (C * Y * (Real.log Y) ^ (z - 2)) / (Y * (Real.log Y) ^ (z - 1)) :=
      div_le_div_of_nonneg_right (hbound Y hY) hden.le
    _ = C / Real.log Y := by
      rw [hexp]
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RootSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem bernoulli_root_survival {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (root : ι → α) (θ : ι → ℝ) (x : α) :
    (∑ S ∈ I.powerset, bernoulliSubsetMass I (fun i => 1 - θ i) S *
      (if x ∈ S.image root then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => root i = x), θ i := by
  classical
  let E := I.filter (fun i => root i = x)
  have hid (S : Finset ι) (hS : S ⊆ I) :
      avoidsSelected S E = if x ∈ S.image root then 0 else 1 := by
    have hiff : Disjoint S E ↔ x ∉ S.image root := by
      constructor
      · intro h hx
        obtain ⟨i, hiS, hi⟩ := mem_image.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS, hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_image.mpr ⟨i, hiS, (mem_filter.mp hiE).2⟩)
    unfold avoidsSelected
    by_cases hx : x ∈ S.image root
    · have hn : ¬ Disjoint S E := fun h => (hiff.mp h) hx
      simp [hn, hx]
    · simp [hiff.mpr hx, hx]
  have h := bernoulliSubsetMass_avoids I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]

theorem root_survival_mean {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (T : Finset α) :
    (∑ x : α, (if x ∈ T then (0 : ℝ) else 1)) / Fintype.card α =
      1 - (T.card : ℝ) / Fintype.card α := by
  have hx (x : α) : (if x ∈ T then (0 : ℝ) else 1) =
      1 - (if x ∈ T then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  simp_rw [hx]
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_mem, sum_const]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  simp [sub_div, hcard]


theorem bernoulli_root_density {ι α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α)
    (I : Finset ι) (root : ι → α) (θ : ι → ℝ) :
    (∑ S ∈ I.powerset, bernoulliSubsetMass I (fun i => 1 - θ i) S *
      (1 - ((S.image root).card : ℝ) / Fintype.card α)) =
      (∑ x : α, ∏ i ∈ I.filter (fun i => root i = x), θ i) / Fintype.card α := by
  simp_rw [← root_survival_mean hα, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact bernoulli_root_survival I root θ x

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UnionSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem bernoulli_union_survival {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (F : ι → Finset α) (θ : ι → ℝ) (x : α) :
    (∑ S ∈ I.powerset, bernoulliSubsetMass I (fun i => 1 - θ i) S *
      (if x ∈ S.biUnion F then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => x ∈ F i), θ i := by
  classical
  let E := I.filter (fun i => x ∈ F i)
  have hid (S : Finset ι) (hS : S ⊆ I) :
      avoidsSelected S E = if x ∈ S.biUnion F then 0 else 1 := by
    have hiff : Disjoint S E ↔ x ∉ S.biUnion F := by
      constructor
      · intro h hx
        obtain ⟨i, hiS, hi⟩ := mem_biUnion.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS, hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_biUnion.mpr ⟨i, hiS, (mem_filter.mp hiE).2⟩)
    unfold avoidsSelected
    by_cases hx : x ∈ S.biUnion F
    · have hn : ¬ Disjoint S E := fun h => (hiff.mp h) hx
      simp [hn, hx]
    · simp [hiff.mpr hx, hx]
  have h := bernoulliSubsetMass_avoids I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]


theorem bernoulli_union_density {ι α : Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α)
    (I : Finset ι) (F : ι → Finset α) (θ : ι → ℝ) :
    (∑ S ∈ I.powerset, bernoulliSubsetMass I (fun i => 1 - θ i) S *
      (1 - ((S.biUnion F).card : ℝ) / Fintype.card α)) =
      (∑ x : α, ∏ i ∈ I.filter (fun i => x ∈ F i), θ i) / Fintype.card α := by
  simp_rw [← root_survival_mean hα, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact bernoulli_union_survival I F θ x

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsetPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def subsetPartitionEquiv {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) :
    (P ∪ Q).powerset ≃ P.powerset × Q.powerset where
  toFun S := (⟨S.val ∩ P, mem_powerset.mpr inter_subset_right⟩,
    ⟨S.val ∩ Q, mem_powerset.mpr inter_subset_right⟩)
  invFun AB := ⟨AB.1.val ∪ AB.2.val, mem_powerset.mpr
    (union_subset_union (mem_powerset.mp AB.1.property) (mem_powerset.mp AB.2.property))⟩
  left_inv S := by
    apply Subtype.ext
    ext p
    have hs := mem_powerset.mp S.property
    simp only [mem_union, mem_inter]
    constructor
    · tauto
    · intro hp
      exact (mem_union.mp (hs hp)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)
  right_inv AB := by
    apply Prod.ext <;> apply Subtype.ext <;> ext p
    · have ha := mem_powerset.mp AB.1.property
      have hb := mem_powerset.mp AB.2.property
      simp only [mem_union, mem_inter]
      constructor
      · rintro ⟨hp | hp, hP⟩
        · exact hp
        · exact False.elim (disjoint_left.mp hd hP (hb hp))
      · intro hp
        exact ⟨Or.inl hp, ha hp⟩
    · have ha := mem_powerset.mp AB.1.property
      have hb := mem_powerset.mp AB.2.property
      simp only [mem_union, mem_inter]
      constructor
      · rintro ⟨hp | hp, hQ⟩
        · exact False.elim (disjoint_left.mp hd (ha hp) hQ)
        · exact hp
      · intro hp
        exact ⟨Or.inr hp, hb hp⟩

theorem bernoulliSubsetMass_union {α : Type*} [DecidableEq α]
    {P Q A D : Finset α} (hd : Disjoint P Q) (hA : A ⊆ P) (hD : D ⊆ Q)
    (q : α → ℝ) :
    bernoulliSubsetMass (P ∪ Q) q (A ∪ D) =
      bernoulliSubsetMass P q A * bernoulliSubsetMass Q q D := by
  classical
  have had : Disjoint A D := hd.mono hA hD
  have hdiff : (P ∪ Q) \ (A ∪ D) = (P \ A) ∪ (Q \ D) := by
    ext p
    simp only [mem_sdiff, mem_union]
    have hAP := @hA p
    have hDQ := @hD p
    have hn : ¬(p ∈ P ∧ p ∈ Q) := fun h => disjoint_left.mp hd h.1 h.2
    tauto
  have hdd : Disjoint (P \ A) (Q \ D) := hd.mono sdiff_subset sdiff_subset
  unfold bernoulliSubsetMass
  rw [hdiff, prod_union had, prod_union hdd]
  ring

theorem bernoulliSubsetMass_partition_sum {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (q : α → ℝ) (F : Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset, bernoulliSubsetMass (P ∪ Q) q S * F S) =
      ∑ A ∈ P.powerset, ∑ D ∈ Q.powerset,
        bernoulliSubsetMass P q A * bernoulliSubsetMass Q q D * F (A ∪ D) := by
  classical
  have he := (subsetPartitionEquiv P Q hd).symm.sum_comp
    (fun S : (P ∪ Q).powerset => bernoulliSubsetMass (P ∪ Q) q S.val * F S.val)
  rw [Fintype.sum_prod_type] at he
  calc
    _ = ∑ S : (P ∪ Q).powerset, bernoulliSubsetMass (P ∪ Q) q S.val * F S.val :=
      (sum_coe_sort _ _).symm
    _ = ∑ A : P.powerset, ∑ D : Q.powerset,
        bernoulliSubsetMass (P ∪ Q) q (A.val ∪ D.val) * F (A.val ∪ D.val) := he.symm
    _ = ∑ A ∈ P.powerset, ∑ D ∈ Q.powerset,
        bernoulliSubsetMass (P ∪ Q) q (A ∪ D) * F (A ∪ D) := by
      exact (sum_coe_sort P.powerset (fun A => ∑ D : Q.powerset,
        bernoulliSubsetMass (P ∪ Q) q (A ∪ D.val) * F (A ∪ D.val))).trans
        (sum_congr rfl (fun A _ => sum_coe_sort Q.powerset
          (fun D => bernoulliSubsetMass (P ∪ Q) q (A ∪ D) * F (A ∪ D))))
    _ = _ := by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro D hD
      rw [bernoulliSubsetMass_union hd (mem_powerset.mp hA) (mem_powerset.mp hD)]


theorem bernoulliSubsetMass_projection {α : Type*} [DecidableEq α]
    (P Q D : Finset α) (hQ : Q ⊆ P) (hD : D ⊆ Q) (q : α → ℝ) :
    (∑ S ∈ P.powerset, if S ∩ Q = D then bernoulliSubsetMass P q S else 0) =
      bernoulliSubsetMass Q q D := by
  classical
  have hd : Disjoint (P \ Q) Q := disjoint_sdiff_self_left
  have hu : (P \ Q) ∪ Q = P := sdiff_union_of_subset hQ
  have hrewrite : (∑ S ∈ P.powerset, if S ∩ Q = D then bernoulliSubsetMass P q S else 0) =
      ∑ S ∈ ((P \ Q) ∪ Q).powerset,
        bernoulliSubsetMass ((P \ Q) ∪ Q) q S * (if S ∩ Q = D then 1 else 0) := by
    rw [hu]
    apply sum_congr rfl
    intro S _
    split_ifs <;> simp only [mul_one, mul_zero]
  rw [hrewrite, bernoulliSubsetMass_partition_sum _ _ hd]
  have hinter (A E : Finset α) (hA : A ⊆ P \ Q) (hE : E ⊆ Q) : (A ∪ E) ∩ Q = E := by
    ext p
    have han : p ∈ A → p ∉ Q := fun hp => (mem_sdiff.mp (hA hp)).2
    have heq := @hE p
    simp only [mem_inter, mem_union]
    tauto
  calc
    _ = ∑ A ∈ (P \ Q).powerset, bernoulliSubsetMass (P \ Q) q A * bernoulliSubsetMass Q q D := by
      apply sum_congr rfl
      intro A hA
      calc
        _ = ∑ E ∈ Q.powerset, bernoulliSubsetMass (P \ Q) q A *
            bernoulliSubsetMass Q q E * (if E = D then 1 else 0) := by
          apply sum_congr rfl
          intro E hE
          rw [hinter A E (mem_powerset.mp hA) (mem_powerset.mp hE)]
        _ = _ := by simp only [mul_ite, mul_one, mul_zero, sum_ite_eq',
          mem_powerset.mpr hD, ite_true]

    _ = _ := by rw [← sum_mul, bernoulliSubsetMass_sum, one_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OscillatoryTests.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def additivePhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem hasDerivAt_additivePhase (x : ℝ) :
    HasDerivAt additivePhase (additivePhase x * ((2 * Real.pi : ℝ) * Complex.I)) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one, id_eq] using! h

theorem continuous_additivePhase : Continuous additivePhase :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_additivePhase x).continuousAt)

noncomputable def oscillatoryTest (w : ℝ → ℝ) (ξ : ℝ) (t : ℝ) : ℂ :=
  (w t : ℂ) * additivePhase (ξ * t)

noncomputable def oscillatoryTestDeriv (w w' : ℝ → ℝ) (ξ : ℝ) (t : ℝ) : ℂ :=
  (w' t : ℂ) * additivePhase (ξ * t) +
    (w t : ℂ) * (additivePhase (ξ * t) * ((2 * Real.pi : ℝ) * Complex.I) * ξ)

theorem hasDerivAt_oscillatoryTest {w : ℝ → ℝ} {w' ξ t : ℝ}
    (hw : HasDerivAt w w' t) :
    HasDerivAt (oscillatoryTest w ξ) (oscillatoryTestDeriv w (fun _ => w') ξ t) t := by
  have hp := (hasDerivAt_additivePhase (ξ * t)).scomp t (hasDerivAt_const_mul ξ)
  simpa only [oscillatoryTest, oscillatoryTestDeriv, Function.comp_def, Complex.real_smul,
    mul_comm (ξ : ℂ)] using! hw.ofReal_comp.mul hp

theorem oscillatoryTest_norm (w : ℝ → ℝ) (ξ t : ℝ) :
    ‖oscillatoryTest w ξ t‖ = |w t| := by
  simp only [oscillatoryTest, norm_mul, norm_additivePhase, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem oscillatoryTestDeriv_norm_le (w w' : ℝ → ℝ) (ξ t : ℝ) :
    ‖oscillatoryTestDeriv w w' ξ t‖ ≤ |w' t| + 2 * Real.pi * |ξ| * |w t| := by
  unfold oscillatoryTestDeriv
  calc
    _ ≤ ‖(w' t : ℂ) * additivePhase (ξ * t)‖ +
        ‖(w t : ℂ) * (additivePhase (ξ * t) * ((2 * Real.pi : ℝ) * Complex.I) * ξ)‖ :=
      norm_add_le _ _
    _ = _ := by
      simp only [norm_mul, norm_additivePhase, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, one_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

theorem oscillatoryTestDeriv_continuousOn {w w' : ℝ → ℝ} {s : Set ℝ}
    (hw : ContinuousOn w s) (hw' : ContinuousOn w' s) (ξ : ℝ) :
    ContinuousOn (oscillatoryTestDeriv w w' ξ) s := by
  unfold oscillatoryTestDeriv
  have hp : ContinuousOn (fun t => additivePhase (ξ * t)) s :=
    (continuous_additivePhase.comp (continuous_const.mul continuous_id)).continuousOn
  exact ((Complex.continuous_ofReal.comp_continuousOn hw').mul hp).add
    ((Complex.continuous_ofReal.comp_continuousOn hw).mul ((hp.mul_const _).mul_const _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OscillatoryError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman


theorem oscillatory_error_bookkeeping {B q K X a b M N ξ : ℝ}
    (hB : 1 ≤ B) (hq : q ≤ B ^ (15 : ℝ))
    (hK : 0 ≤ K) (hX : 0 < X) (hb : 0 ≤ b) (hab : a ≤ b)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hξ : |ξ| ≤ B ^ (14 : ℝ)) :
    q * (K * B ^ (-79 : ℝ) * (b * X) *
        (2 * M + (N + 2 * Real.pi * |ξ| * M) / X * (b * X - a * X))) ≤
      (K * b * (2 * M + (N + 2 * Real.pi * M) * (b - a))) * X * B ^ (-50 : ℝ) := by
  have hB0 : 0 < B := by linarith
  have h14 : 1 ≤ B ^ (14 : ℝ) := Real.one_le_rpow hB (by norm_num)
  have hC : 0 ≤ 2 * M + (N + 2 * Real.pi * M) * (b - a) := by positivity
  have hfreq : N + 2 * Real.pi * |ξ| * M ≤ B ^ (14 : ℝ) * (N + 2 * Real.pi * M) := by
    have h1 := mul_le_mul_of_nonneg_left hξ (show 0 ≤ 2 * Real.pi * M by positivity)
    have h2 := mul_le_mul_of_nonneg_right h14 hN
    nlinarith
  have hbracket : 2 * M + (N + 2 * Real.pi * |ξ| * M) * (b - a) ≤
      B ^ (14 : ℝ) * (2 * M + (N + 2 * Real.pi * M) * (b - a)) := by
    have h1 := mul_le_mul_of_nonneg_right hfreq (sub_nonneg.mpr hab)
    have h2 := mul_le_mul_of_nonneg_right h14 (show 0 ≤ 2 * M by positivity)
    nlinarith
  have hcancel : (N + 2 * Real.pi * |ξ| * M) / X * (b * X - a * X) =
      (N + 2 * Real.pi * |ξ| * M) * (b - a) := by
    field_simp
  rw [hcancel]
  calc
    _ ≤ B ^ (15 : ℝ) * (K * B ^ (-79 : ℝ) * (b * X) *
        (B ^ (14 : ℝ) * (2 * M + (N + 2 * Real.pi * M) * (b - a)))) := by
      apply mul_le_mul hq
      · exact mul_le_mul_of_nonneg_left hbracket (by positivity)
      · positivity
      · positivity
    _ = _ := by
      have hp : B ^ (15 : ℝ) * B ^ (-79 : ℝ) * B ^ (14 : ℝ) = B ^ (-50 : ℝ) := by
        rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
        norm_num
      calc
        _ = (K * b * (2 * M + (N + 2 * Real.pi * M) * (b - a))) * X *
            (B ^ (15 : ℝ) * B ^ (-79 : ℝ) * B ^ (14 : ℝ)) := by ring
        _ = _ := by rw [hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamanujanRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

theorem stdAddChar_natCast {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * n / q) := by
  simpa only [Int.cast_natCast] using
    ZMod.stdAddChar_coe (N := q) (n : ℤ)

theorem stdAddChar_eq_primitive_power {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / q) ^ n := by
  rw [stdAddChar_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

open Classical in
theorem nthRoots_image_stdAddChar (q : ℕ) [NeZero q] :
    nthRootsFinset q (1 : ℂ) = univ.image (ZMod.stdAddChar (N := q)) := by
  ext z
  rw [mem_nthRootsFinset (NeZero.pos q), mem_image]
  constructor
  · intro hz
    obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).eq_pow_of_pow_eq_one hz
    exact ⟨(i : ZMod q), mem_univ _, (stdAddChar_eq_primitive_power i).trans hi⟩
  · rintro ⟨r, _, rfl⟩
    rw [← ZMod.natCast_zmod_val r, stdAddChar_eq_primitive_power, ← pow_mul,
      mul_comm r.val q, pow_mul, (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one,
      one_pow]

open Classical in
theorem sum_nthRoots_one (q : ℕ) (hq : 0 < q) :
    ∑ z ∈ nthRootsFinset q (1 : ℂ), z = if q = 1 then 1 else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [nthRoots_image_stdAddChar, sum_image]
  · by_cases hq1 : q = 1
    · subst q
      simp only [Fintype.sum_unique, ite_true]
      convert! (ZMod.stdAddChar (N := 1)).map_zero_eq_one using 1
    · rw [ite_eq_right hq1]
      apply AddChar.sum_eq_zero_of_ne_one
      intro h
      have hh : ZMod.stdAddChar (1 : ZMod q) = ZMod.stdAddChar (0 : ZMod q) := by rw [h]; rfl
      have h10 := ZMod.injective_stdAddChar hh
      have hq2 : 1 < q := by omega
      let : Fact (1 < q) := ⟨hq2⟩
      exact one_ne_zero h10
  · exact fun _ _ _ _ h => ZMod.injective_stdAddChar h

open Classical in
theorem sum_primitiveRoots_eq_moebius (q : ℕ) (hq : 0 < q) :
    ∑ z ∈ primitiveRoots q ℂ, z = (μ q : ℂ) := by
  have hdiv : ∀ n > 0,
      ∑ d ∈ n.divisors, (∑ z ∈ primitiveRoots d ℂ, z) =
        (if n = 1 then (1 : ℂ) else 0) := by
    intro n hn
    rw [← sum_nthRoots_one n hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      sum_biUnion]
    intro i _ j _ hij
    exact IsPrimitiveRoot.disjoint hij
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hdiv) q hq
  rw [sum_eq_single (q, 1)] at h
  · simpa using h.symm
  · rintro ⟨a, b⟩ hab hne
    by_cases hb : b = 1
    · have habq := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have ha : a = q := by simpa only [hb, mul_one] using habq
      exact False.elim (hne (Prod.ext ha hb))
    · simp [hb]
  · simp [Nat.mem_divisorsAntidiagonal, hq.ne']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamanujanSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset
open scoped ArithmeticFunction.Moebius

open Classical in
theorem primitiveRoots_image_units (q : ℕ) [NeZero q] :
    primitiveRoots q ℂ = univ.image (fun r : (ZMod q)ˣ => ZMod.stdAddChar (r : ZMod q)) := by
  ext z
  rw [mem_primitiveRoots (NeZero.pos q), mem_image]
  constructor
  · intro hz
    obtain ⟨i, _, hic, hi⟩ := (Complex.isPrimitiveRoot_iff z q (NeZero.ne q)).mp hz
    refine ⟨ZMod.unitOfCoprime i hic, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, stdAddChar_natCast]
    calc
      _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i : ℂ) / q)) := by congr 1; ring
      _ = z := hi
  · rintro ⟨r, _, rfl⟩
    have hc : (r : ZMod q).val.Coprime q := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      simpa only [ZMod.natCast_zmod_val] using r.isUnit
    rw [← ZMod.natCast_zmod_val (r : ZMod q), stdAddChar_natCast]
    have he : 2 * (Real.pi : ℂ) * Complex.I * ((r : ZMod q).val : ℂ) / q =
        2 * (Real.pi : ℂ) * Complex.I * (((r : ZMod q).val : ℂ) / q) := by ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (NeZero.ne q) hc

open Classical in
theorem sum_stdAddChar_units (q : ℕ) [NeZero q] :
    ∑ r : (ZMod q)ˣ, ZMod.stdAddChar (r : ZMod q) = (μ q : ℂ) := by
  rw [← sum_primitiveRoots_eq_moebius q (NeZero.pos q), primitiveRoots_image_units,
    sum_image]
  exact fun _ _ _ _ h => Units.val_injective (ZMod.injective_stdAddChar h)

open Classical in
theorem ramanujan_sum_unit_frequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ∑ r : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * (r : ZMod q)) = (μ q : ℂ) := by
  rw [← sum_stdAddChar_units q]
  simpa only [Units.val_mul] using
    Fintype.sum_bijective (fun r : (ZMod q)ˣ => u * r) (Equiv.mulLeft u).bijective
      (fun r : (ZMod q)ˣ => ZMod.stdAddChar ((u : ZMod q) * (r : ZMod q)))
      (fun r : (ZMod q)ˣ => ZMod.stdAddChar (r : ZMod q)) (fun _ => rfl)

theorem norm_stdAddChar {q : ℕ} [NeZero q] (r : ZMod q) :
    ‖ZMod.stdAddChar r‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle r).norm_coe

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditivePhaseBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem additivePhase_add (s t : ℝ) :
    additivePhase (s + t) = additivePhase s * additivePhase t := by
  unfold additivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem stdAddChar_as_additivePhase {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = additivePhase ((n : ℝ) / q) := by
  rw [stdAddChar_natCast]
  unfold additivePhase
  congr 1
  push_cast
  ring

theorem unit_nat_phase {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (n : ℕ) :
    ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) =
      additivePhase (((u : ZMod q).val : ℝ) * n / q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod q), ← Nat.cast_mul, stdAddChar_as_additivePhase]
  push_cast
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteAdditiveOrthogonality.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped ComplexConjugate

theorem additivePhase_conj (t : ℝ) : conj (additivePhase t) = additivePhase (-t) := by
  unfold additivePhase
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem integral_additivePhase_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, additivePhase ((k : ℝ)*θ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk,additivePhase]
  · have hc : (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he : (fun θ : ℝ => additivePhase ((k : ℝ)*θ)) =
        (fun θ : ℝ => Complex.exp ((k : ℂ)*(2*(Real.pi : ℂ)*Complex.I)*θ)) := by
      funext θ
      unfold additivePhase
      congr 1
      push_cast
      ring
    rw [he,integral_exp_mul_complex hc]
    simp [hk,Complex.exp_int_mul_two_pi_mul_I]

noncomputable def finiteAdditiveSum (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, c n*additivePhase ((n : ℝ)*θ)

theorem finiteAdditiveSum_continuous (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (finiteAdditiveSum s c) := by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (continuous_additivePhase.comp (continuous_const.mul continuous_id))

theorem integral_additive_pair (n m : ℕ) (c d : ℂ) :
    (∫ θ in (0 : ℝ)..1,
      (c*additivePhase ((n : ℝ)*θ))*conj (d*additivePhase ((m : ℝ)*θ))) =
      if n = m then c*conj d else 0 := by
  have he : (fun θ : ℝ => (c*additivePhase ((n : ℝ)*θ))*
      conj (d*additivePhase ((m : ℝ)*θ))) =
      (fun θ : ℝ => (c*conj d)*additivePhase (((n : ℤ)-m : ℤ)*θ)) := by
    funext θ
    rw [map_mul,additivePhase_conj]
    have hp : additivePhase (((n : ℤ)-m : ℤ)*θ) =
        additivePhase ((n : ℝ)*θ)*additivePhase (-((m : ℝ)*θ)) := by
      rw [← additivePhase_add]
      congr 1
      push_cast
      ring
    rw [hp]
    ring
  rw [he,intervalIntegral.integral_const_mul,integral_additivePhase_int]
  by_cases h : n = m
  · simp [h]
  · have h' : (n : ℤ)-(m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    simp [h,h']

theorem finiteAdditiveSum_pair_integral (s t : Finset ℕ) (c d : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..1, finiteAdditiveSum s c θ*conj (finiteAdditiveSum t d θ)) =
      ∑ n ∈ s, ∑ m ∈ t, if n = m then c n*conj (d m) else 0 := by
  have hcont (n m : ℕ) : Continuous (fun θ : ℝ =>
      (c n*additivePhase ((n : ℝ)*θ))*conj (d m*additivePhase ((m : ℝ)*θ))) :=
    (continuous_const.mul (continuous_additivePhase.comp (continuous_const.mul continuous_id))).mul
      (continuous_star.comp (continuous_const.mul
        (continuous_additivePhase.comp (continuous_const.mul continuous_id))))
  have hint (n m : ℕ) := (hcont n m).intervalIntegrable (μ := volume) 0 1
  simp only [finiteAdditiveSum,map_sum,mul_sum,sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro m hm
      exact integral_additive_pair m n (c m) (d n)
    · intro m _
      exact hint m n
  · intro n _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro m _
    exact hcont m n

theorem finiteAdditiveSum_parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖finiteAdditiveSum s c θ‖^2) = ∑ n ∈ s, ‖c n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have he : (fun θ : ℝ => ((‖finiteAdditiveSum s c θ‖^2 : ℝ) : ℂ)) =
      (fun θ : ℝ => finiteAdditiveSum s c θ*conj (finiteAdditiveSum s c θ)) := by
    funext θ
    simp only [Complex.ofReal_pow,Complex.mul_conj']
  rw [he,finiteAdditiveSum_pair_integral]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single n]
  · simp [Complex.mul_conj']
  · intro m _ hmn
    simp [Ne.symm hmn]
  · exact fun h => (h hn).elim

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ScaledOscillatoryTests.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory

noncomputable def scaledOscillatoryTest (w : ℝ → ℝ) (ξ X : ℝ) (t : ℝ) : ℂ :=
  oscillatoryTest w ξ (t / X)

noncomputable def scaledOscillatoryTestDeriv (w w' : ℝ → ℝ) (ξ X : ℝ) (t : ℝ) : ℂ :=
  oscillatoryTestDeriv w w' ξ (t / X) / (X : ℂ)

theorem hasDerivAt_scaledOscillatoryTest {w w' : ℝ → ℝ} {ξ X t : ℝ}
    (hw : HasDerivAt w (w' (t / X)) (t / X)) :
    HasDerivAt (scaledOscillatoryTest w ξ X)
      (scaledOscillatoryTestDeriv w w' ξ X t) t := by
  have h := (hasDerivAt_oscillatoryTest (ξ := ξ) hw).scomp t ((hasDerivAt_id t).div_const X)
  change HasDerivAt (fun s => oscillatoryTest w ξ (s / X)) _ t
  simpa only [scaledOscillatoryTestDeriv,
    oscillatoryTestDeriv, Function.comp_def, id_eq, one_div, one_mul, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_comm (X : ℂ)⁻¹] using! h

theorem scaledOscillatoryTest_norm_le {w : ℝ → ℝ} {M ξ X t : ℝ}
    (hw : |w (t / X)| ≤ M) : ‖scaledOscillatoryTest w ξ X t‖ ≤ M := by
  simpa only [scaledOscillatoryTest, oscillatoryTest_norm] using hw

theorem scaledOscillatoryTestDeriv_norm_le {w w' : ℝ → ℝ} {M N ξ X t : ℝ}
    (hX : 0 < X) (hw : |w (t / X)| ≤ M) (hw' : |w' (t / X)| ≤ N) :
    ‖scaledOscillatoryTestDeriv w w' ξ X t‖ ≤ (N + 2 * Real.pi * |ξ| * M) / X := by
  simp only [scaledOscillatoryTestDeriv, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  exact (oscillatoryTestDeriv_norm_le w w' ξ (t / X)).trans
    (add_le_add hw' (mul_le_mul_of_nonneg_left hw (by positivity)))

theorem scaledOscillatoryTestDeriv_continuous {w w' : ℝ → ℝ}
    (hw : Continuous w) (hw' : Continuous w') (ξ X : ℝ) :
    Continuous (scaledOscillatoryTestDeriv w w' ξ X) := by
  have hc := oscillatoryTestDeriv_continuousOn hw.continuousOn hw'.continuousOn ξ
    (s := Set.univ)
  have hglobal := continuousOn_univ.mp hc
  exact (hglobal.comp (continuous_id.div_const X)).div_const _

theorem scaledOscillatoryTest_integral (w : ℝ → ℝ) (ρ : ℝ → ℂ)
    (ξ a b X : ℝ) (hX : X ≠ 0) :
    (∫ t in a * X..b * X, scaledOscillatoryTest w ξ X t * ρ t) =
      (X : ℂ) * ∫ s in a..b, oscillatoryTest w ξ s * ρ (s * X) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (fun t => scaledOscillatoryTest w ξ X t * ρ t) (a := a) (b := b) X
  simpa only [scaledOscillatoryTest, mul_div_cancel_right₀ _ hX, Complex.real_smul] using h.symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CompactOscillatorySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset MeasureTheory

open Classical in
theorem tsum_eq_Ioc_of_scaled_support {w : ℝ → ℝ} {a b X : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hX : 0 < X)
    (hws : ∀ t, t ≤ a ∨ b < t → w t = 0)
    (f : ℕ → ℂ) (hf : ∀ n : ℕ, w (n / X) = 0 → f n = 0) :
    ∑' n, f n = ∑ n ∈ Ioc ⌊a * X⌋₊ ⌊b * X⌋₊, f n := by
  apply tsum_eq_sum
  intro n hn
  apply hf n
  apply hws
  by_cases hna : n ≤ ⌊a * X⌋₊
  · left
    exact (div_le_iff₀ hX).mpr ((Nat.le_floor_iff (mul_nonneg ha hX.le)).mp hna)
  · right
    have hnb : ⌊b * X⌋₊ < n := by
      have hn' : ¬(⌊a * X⌋₊ < n ∧ n ≤ ⌊b * X⌋₊) := by simpa only [mem_Ioc] using hn
      omega
    exact (lt_div_iff₀ hX).mpr ((Nat.floor_lt (mul_nonneg (ha.trans hab) hX.le)).mp hnb)

theorem oscillatory_integral_eq_integral {w : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hws : ∀ t, t ≤ a ∨ b < t → w t = 0)
    (ξ : ℝ) (ρ : ℝ → ℂ) :
    (∫ t in a..b, oscillatoryTest w ξ t * ρ t) =
      ∫ t, oscillatoryTest w ξ t * ρ t := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h : t ≤ a ∨ b < t := by
    by_cases hta : t ≤ a
    · exact Or.inl hta
    · exact Or.inr (lt_of_not_ge (fun htb => ht ⟨lt_of_not_ge hta, htb⟩))
  simp only [oscillatoryTest, hws t h, Complex.ofReal_zero, zero_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PublishedInputs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman.PublishedInputs

open Filter MeasureTheory
open scoped Topology

noncomputable def realShortAverage (f : ArithmeticFunction ℝ) (H z : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / H

noncomputable def complexShortAverage (f : ArithmeticFunction ℂ) (H z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / (H : ℂ)

noncomputable def realLongAverage (f : ArithmeticFunction ℝ) (X : ℝ) : ℝ :=
  realShortAverage f X X


def RealShortIntervalInput : Prop :=
  ∃ r : ℝ → ℝ,
    Tendsto r atTop (𝓝 0) ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative →
      (∀ n : ℕ, |f n| ≤ 1) →
      ∀ H X : ℝ, 2 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X,
          |realShortAverage f H z - realLongAverage f X| ^ 2) ≤ r H

noncomputable def primeDistanceSquared (f : ArithmeticFunction ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) /
      (p : ℝ)

noncomputable def minimumDistance (f : ArithmeticFunction ℂ) (X : ℝ) : ℝ :=
  sInf ((fun t : ℝ => primeDistanceSquared f X t) '' Set.Icc (-X) X)


def ComplexShortIntervalInput : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ H X : ℝ, 10 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X, ‖complexShortAverage f H z‖ ^ 2) ≤
          C * ((1 + minimumDistance f X) * Real.exp (-minimumDistance f X) +
            (Real.log (Real.log H) / Real.log H) ^ 2 +
            (Real.log X) ^ (-(1 : ℝ) / 50))

end JointDickman.PublishedInputs

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman


theorem divisor_edge_forward {a b c j m z : ℤ}
    (hcoeff : a - b = j * c) (hquot : c * z = a * m + 1) :
    c * (z - j * m) = b * m + 1 ∧
      b * z + j = a * (z - j * m) := by
  constructor
  · linear_combination hquot + m * hcoeff
  · linear_combination -z * hcoeff - j * hquot


theorem divisor_edge_iff {a b c j z : ℤ}
    (hcoeff : a - b = j * c) (hcop : IsCoprime a j) :
    (∃ m : ℤ, c * z = a * m + 1) ↔ a ∣ b * z + j := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨z - j * m, (divisor_edge_forward hcoeff hm).2⟩
  · rintro ⟨k, hk⟩
    have hdiv : a ∣ j * (c * z - 1) := by
      refine ⟨z - k, ?_⟩
      linear_combination -z * hcoeff - hk
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hdiv
    exact ⟨m, by linarith⟩

theorem divisor_edge_quotient_unique {a c z m₁ m₂ : ℤ} (ha : a ≠ 0)
    (hm₁ : c * z = a * m₁ + 1) (hm₂ : c * z = a * m₂ + 1) : m₁ = m₂ := by
  apply mul_left_cancel₀ ha
  linarith


theorem common_divisor_difference {a b c m : ℤ}
    (ha : c ∣ a * m + 1) (hb : c ∣ b * m + 1) : c ∣ a - b := by
  have hm : IsCoprime c m := by
    obtain ⟨z, hz⟩ := ha
    refine ⟨z, -a, ?_⟩
    linear_combination -hz
  apply hm.dvd_of_dvd_mul_right
  convert dvd_sub ha hb using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MonotoneSumComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma antitone_weighted_sum_nonpos (f w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hanti : Antitone w)
    (hf : ∀ k ≤ N, (∑ i ∈ range k, f i) ≤ 0) :
    (∑ i ∈ range N, w i*f i) ≤ 0 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [show (∑ i ∈ range (N+1), w i*f i) = ∑ i ∈ range (N+1), w i • f i by simp]
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul]
    have hfirst : w N*(∑ i ∈ range (N+1), f i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw N) (hf _ le_rfl)
    have hsecond : 0 ≤ ∑ i ∈ range N, (w (i+1)-w i)*(∑ j ∈ range (i+1), f j) := by
      apply sum_nonneg
      intro i hi
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti (by omega))) (hf _ (by have := mem_range.mp hi; omega))
    linarith

lemma antitone_weighted_sum_le (f g w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hanti : Antitone w)
    (hfg : ∀ k ≤ N, (∑ i ∈ range k, f i) ≤ ∑ i ∈ range k, g i) :
    (∑ i ∈ range N, w i*f i) ≤ ∑ i ∈ range N, w i*g i := by
  have h := antitone_weighted_sum_nonpos (fun i => f i-g i) w N hw hanti (by
    intro k hk
    simpa only [sum_sub_distrib,sub_nonpos] using hfg k hk)
  simpa only [mul_sub,sum_sub_distrib,sub_nonpos] using h

end JointDickman

end OAI

end
