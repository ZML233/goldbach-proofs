import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingleCoefficientIndicators
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormHarmonic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointCoefficientMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SingleViolationBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def singleCoefficientRemainder (B Z : ℕ) : ℝ :=
  coefficientScale B * (2 * (Z + 1 : ℝ) * Z)

theorem singleCoefficientRemainder_nonneg (B Z : ℕ) : 0 ≤ singleCoefficientRemainder B Z := by
  have hs := coefficientScale_nonneg B
  unfold singleCoefficientRemainder
  positivity

open Classical in
theorem single_prefix_pair_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B u v : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → u ≤ v →
      ∀ (g τ s : ℝ), 0 < s → Real.exp s ≤ 2 → Real.exp (-s) ≤ 2 →
      (∑ n ∈ Ico u v,
        ((if ((primePrefix B g (coefficientPrimeSet B n)).card : ℝ) <
          (g / 2 - τ) * auxiliaryLogLength B then coefficientWeight B n else 0) +
        (if (g / 2 + τ) * auxiliaryLogLength B <
          ((primePrefix B g (coefficientPrimeSet B n)).card : ℝ) then coefficientWeight B n else 0))) ≤
      C * ((v : ℝ) - u) * (prefixLowerFactor B (δ / 8) g τ s + prefixUpperFactor B (δ / 8) g τ s) +
      (Real.exp (s * ((g / 2 - τ) * auxiliaryLogLength B)) +
        Real.exp (-s * ((g / 2 + τ) * auxiliaryLogLength B))) *
          singleCoefficientRemainder B (sieveCutoff (δ / 8) B) := by
  obtain ⟨C, hC, hb⟩ := single_coefficient_count_tail hFord hM (by linarith : 0 < δ / 16)
  refine ⟨C, hC, ?_⟩
  intro B u v hB hZ hPZ hlog huv g τ s hs he hen
  have hlo := hb B (sieveCutoff (δ / 8) B) u v hB hZ hPZ hlog huv
    (primePrefix B g (auxiliaryPrimes B)) (-s) ((g / 2 - τ) * auxiliaryLogLength B) hen
  have hup := hb B (sieveCutoff (δ / 8) B) u v hB hZ hPZ hlog huv
    (primePrefix B g (auxiliaryPrimes B)) s ((g / 2 + τ) * auxiliaryLogLength B) he
  have hlow := (sum_le_sum (fun n _ => single_prefix_lower_indicator (B := B) (n := n) g τ s hs)).trans hlo
  have hupp := (sum_le_sum (fun n _ => single_prefix_upper_indicator (B := B) (n := n) g τ s hs)).trans hup
  simp only [neg_neg, mul_assoc] at hlow hupp
  rw [sum_add_distrib]
  have h := add_le_add hlow hupp
  convert h using 1
  simp only [prefixLowerFactor, prefixUpperFactor, singleCoefficientRemainder, mul_assoc]
  ring

open Classical in
theorem single_tail_violation_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B u v : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → u ≤ v →
      ∀ (i : ℕ) (C₀ : ℝ),
      (∑ n ∈ Ico u v, if (((coefficientPrimeSet B n).filter
        (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
          (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀
        then coefficientWeight B n else 0) ≤
      C * ((v : ℝ) - u) * tailChernoffFactor B i (δ / 8) C₀ +
      Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀)) *
        singleCoefficientRemainder B (sieveCutoff (δ / 8) B) := by
  obtain ⟨C, hC, hb⟩ := single_coefficient_count_tail hFord hM (by linarith : 0 < δ / 16)
  refine ⟨C, hC, ?_⟩
  intro B u v hB hZ hPZ hlog huv i C₀
  have he : Real.exp (-(1 / 10 : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.mpr (by norm_num : -(1 / 10 : ℝ) ≤ 0)).trans (by norm_num)
  have h := hb B (sieveCutoff (δ / 8) B) u v hB hZ hPZ hlog huv
    ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)) (-(1 / 10 : ℝ))
    ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀) he
  have hh := (sum_le_sum (fun n _ => single_tail_indicator (B := B) (n := n) (i := i) C₀)).trans h
  simpa only [tailChernoffFactor, singleCoefficientRemainder, neg_neg, mul_assoc] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditionSmallBall.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem addition_product_small_ball
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ (P : ℕ) (Q : Finset ℕ) (v : ℝ),
      Y / 2 ≤ v → (∀ p ∈ Q, p.Prime) → (∀ p ∈ Q, P < p) →
      (Nat.primesLE (additionSieveCutoff Y)).filter (fun p => P < p) ⊆ Q →
      (∑ n ∈ Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v + H)⌋₊, primeProductMass Q (1 / 4) n) ≤ K / Y := by
  obtain ⟨K, hK, hsieve⟩ := addition_product_interval_sieve hFord hM
  refine ⟨200 * K * (Real.exp H + 1) + 1, by positivity, ?_⟩
  filter_upwards [additionSieveCutoff_eventually] with Y hscale
  intro P Q v hv hQ hrough hprefix
  have hY : 0 < Y := hscale.1
  have hZ := hscale.2.1
  have hlog := hscale.2.2.1
  have hrem := hscale.2.2.2.2
  have hlog0 : 0 < Real.log (additionSieveCutoff Y) := (by positivity : 0 < Y / 200).trans_le hlog
  have hv0 : 0 ≤ v := (by positivity : 0 ≤ Y / 2).trans hv
  have hX : 0 < Real.exp v := Real.exp_pos v
  have hX1 : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv0
  have huv : ⌈Real.exp v⌉₊ ≤ ⌊Real.exp (v + H)⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    have hh : Real.exp v ≤ Real.exp (v + H) := Real.exp_le_exp.mpr (by linarith only [hH])
    have hf := Nat.lt_floor_add_one (Real.exp (v + H))
    exact hh.trans (by exact_mod_cast hf.le)
  have hlow : ∀ n ∈ Ico ⌈Real.exp v⌉₊ (⌊Real.exp (v + H)⌋₊ + 1), Real.exp v ≤ (n : ℝ) := by
    intro n hn
    exact (Nat.le_ceil (Real.exp v)).trans (by exact_mod_cast (mem_Ico.mp hn).1)
  have hbound := hsieve P (additionSieveCutoff Y) ⌈Real.exp v⌉₊ (⌊Real.exp (v + H)⌋₊ + 1)
    Q (Real.exp v) huv hZ hX hQ hrough hprefix hlow
  have hlen : ((⌊Real.exp (v + H)⌋₊ + 1 : ℕ) : ℝ) - ⌈Real.exp v⌉₊ ≤
      (Real.exp H + 1) * Real.exp v := by
    have hf := Nat.floor_le (Real.exp_pos (v + H)).le
    have hc := Nat.le_ceil (Real.exp v)
    rw [Real.exp_add] at hf
    push_cast
    rw [Real.exp_add]
    nlinarith only [hf, hc, hX1]
  have hfrac : (((⌊Real.exp (v + H)⌋₊ + 1 : ℕ) : ℝ) - ⌈Real.exp v⌉₊) /
      (Real.exp v * Real.log (additionSieveCutoff Y)) ≤ 200 * (Real.exp H + 1) / Y := by
    calc
      _ ≤ ((Real.exp H + 1) * Real.exp v) / (Real.exp v * Real.log (additionSieveCutoff Y)) :=
        div_le_div_of_nonneg_right hlen (mul_nonneg hX.le hlog0.le)
      _ = (Real.exp H + 1) / Real.log (additionSieveCutoff Y) := by field_simp
      _ ≤ _ := by
        apply (div_le_div_iff₀ hlog0 hY).mpr
        have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 200 * (Real.exp H + 1))
        nlinarith only [hh]
  have hrem' : 2 * (additionSieveCutoff Y + 1 : ℝ) * additionSieveCutoff Y / Real.exp v ≤ 1 / Y := by
    apply (div_le_div_iff₀ hX hY).mpr
    simpa only [one_mul] using hrem.trans (Real.exp_le_exp.mpr hv)
  have hI : Ico ⌈Real.exp v⌉₊ (⌊Real.exp (v + H)⌋₊ + 1) =
      Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v + H)⌋₊ := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hI] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ K * (200 * (Real.exp H + 1) / Y) + 1 / Y :=
      (add_le_add) (mul_le_mul_of_nonneg_left hfrac hK.le) hrem'
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ManuscriptAdditionProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def additionPrimes (B : ℕ) (Y : ℝ) : Finset ℕ :=
  largePrimeSet (Real.exp (min Y (4 * B))) (auxiliaryCutoff B)

theorem additionPrimes_prime (B : ℕ) (Y : ℝ) : ∀ p ∈ additionPrimes B Y, p.Prime := by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

theorem additionPrimes_rough (B : ℕ) (Y : ℝ) :
    ∀ p ∈ additionPrimes B Y, auxiliaryCutoff B < p := by
  intro p hp
  exact_mod_cast (mem_filter.mp hp).2

theorem additionPrimes_contains_cutoff {B : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hYB : Y ≤ 8 * B) :
    (Nat.primesLE (additionSieveCutoff Y)).filter (fun p => auxiliaryCutoff B < p) ⊆ additionPrimes B Y := by
  intro p hp
  obtain ⟨hpZ, hpP⟩ := mem_filter.mp hp
  have hscale : Y / 100 ≤ min Y (4 * B) := le_min (by linarith only [hY]) (by linarith only [hYB, hY])
  have hZ : (additionSieveCutoff Y : ℝ) ≤ Real.exp (min Y (4 * B)) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hscale)
  have hpp : (p : ℝ) ≤ Real.exp (min Y (4 * B)) :=
    (by exact_mod_cast (Nat.mem_primesLE.mp hpZ).1 : (p : ℝ) ≤ additionSieveCutoff Y).trans hZ
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpp, (Nat.mem_primesLE.mp hpZ).2⟩, ?_⟩
  exact_mod_cast hpP

theorem manuscript_addition_interval_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y v : ℝ,
      Real.log (auxiliaryCutoff B) ≤ Y → Y ≤ 8 * B → Y / 2 ≤ v →
      (∑ n ∈ Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v + H)⌋₊,
        primeProductMass (additionPrimes B Y) (1 / 4) n) ≤ K / Y := by
  obtain ⟨K, hK, hbound⟩ := addition_product_small_ball hFord hM hH
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hbound
  have hlog : Tendsto (fun B : ℕ => Real.log (auxiliaryCutoff B)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop Y₀, hlog.eventually_ge_atTop 0] with B hb hb0
  intro Y v hY hYB hv
  exact hY₀ Y (hb.trans hY) (auxiliaryCutoff B) (additionPrimes B Y) v hv
    (additionPrimes_prime B Y) (additionPrimes_rough B Y)
    (additionPrimes_contains_cutoff (hb0.trans hY) hYB)

open Classical in
noncomputable def additionLogIntervalMass (B : ℕ) (Y v H : ℝ) : ℝ :=
  ∑ S ∈ (additionPrimes B Y).powerset,
    if v ≤ Real.log (∏ p ∈ S, p : ℕ) ∧ Real.log (∏ p ∈ S, p : ℕ) ≤ v + H ∧
        Y / 2 ≤ Real.log (∏ p ∈ S, p : ℕ) then
      bernoulliSubsetMass (additionPrimes B Y) (fun p => (1 / 4 : ℝ) / p) S else 0

theorem additionLogIntervalMass_le_integer_interval (B : ℕ) (Y v H : ℝ) :
    additionLogIntervalMass B Y v H ≤
      ∑ n ∈ Icc ⌈Real.exp (max v (Y / 2))⌉₊ ⌊Real.exp (max v (Y / 2) + H)⌋₊,
        primeProductMass (additionPrimes B Y) (1 / 4) n := by
  classical
  rw [primeProductMass_sum_event]
  unfold additionLogIntervalMass
  apply sum_le_sum
  intro S hS
  have hSP := mem_powerset.mp hS
  have hn : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
    exact_mod_cast prod_pos (fun p hp => (additionPrimes_prime B Y p (hSP hp)).pos)
  have hw : 0 ≤ bernoulliSubsetMass (additionPrimes B Y) (fun p => (1 / 4 : ℝ) / p) S := by
    apply bernoulliSubsetMass_nonneg hSP
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (additionPrimes_prime B Y p hp).two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  by_cases hlog : v ≤ Real.log (∏ p ∈ S, p : ℕ) ∧
      Real.log (∏ p ∈ S, p : ℕ) ≤ v + H ∧ Y / 2 ≤ Real.log (∏ p ∈ S, p : ℕ)
  · have hlower : Real.exp (max v (Y / 2)) ≤ (∏ p ∈ S, p : ℕ) := by
      rw [← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (max_le hlog.1 hlog.2.2)
    have hupper : (∏ p ∈ S, p : ℕ) ≤ Real.exp (max v (Y / 2) + H) := by
      rw [← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (hlog.2.1.trans (add_le_add (le_max_left _ _) le_rfl))
    have hmem : (∏ p ∈ S, p) ∈ Icc ⌈Real.exp (max v (Y / 2))⌉₊
        ⌊Real.exp (max v (Y / 2) + H)⌋₊ :=
      mem_Icc.mpr ⟨Nat.ceil_le.mpr hlower, Nat.le_floor hupper⟩
    simp only [hlog, hmem, and_self, ite_true, le_refl]
  · simp only [hlog, ite_false]
    split_ifs <;> first | exact hw | exact le_rfl


theorem manuscript_addition_small_ball
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y v : ℝ,
      Real.log (auxiliaryCutoff B) ≤ Y → Y ≤ 8 * B →
      additionLogIntervalMass B Y v H ≤ K / Y := by
  obtain ⟨K, hK, hbound⟩ := manuscript_addition_interval_bound hFord hM hH
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with B hb
  intro Y v hY hYB
  exact (additionLogIntervalMass_le_integer_interval B Y v H).trans
    (hb Y (max v (Y / 2)) hY hYB (le_max_right _ _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SignedRegularityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

def coefficientTripleRegular (B L : ℕ) (τ C : ℝ) (a b c : ℕ) : Prop :=
  RegularPrimeSet B L τ C (coefficientPrimeSet B a) ∧
  RegularPrimeSet B L τ C (coefficientPrimeSet B b) ∧
  RegularPrimeSet B L τ C (coefficientPrimeSet B c)

theorem coefficientTripleRegular_swap (B L : ℕ) (τ C : ℝ) (a b c : ℕ) :
    coefficientTripleRegular B L τ C a b c ↔ coefficientTripleRegular B L τ C b a c := by
  simp only [coefficientTripleRegular, and_left_comm]

theorem coefficientForm_regular_iff (B L j b c : ℕ) (τ C : ℝ) :
    (∀ k : Fin 3, RegularPrimeSet B L τ C (coefficientPrimeSet B (coefficientForm k j b c))) ↔
      coefficientTripleRegular B L τ C (b + j * c) b c := by
  constructor
  · intro h
    exact ⟨by simpa [coefficientForm] using h 2,
      by simpa [coefficientForm] using h 0, by simpa [coefficientForm] using h 1⟩
  · rintro ⟨ha, hb, hc⟩ k
    fin_cases k <;> simpa [coefficientForm] using (by assumption)

open Classical in
noncomputable def discardedRelationWeight (B L : ℕ) (τ C : ℝ) (j : ℤ) (a b c : ℕ) : ℝ :=
  if coefficientTripleRegular B L τ C a b c then 0 else coefficientRelationWeight B j a b c

noncomputable def signedDiscardedCoefficientMass (B L : ℕ) (τ C : ℝ)
    (j : ℤ) (I J : Finset ℕ) : ℝ :=
  ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ J, discardedRelationWeight B L τ C j a b c

theorem discardedRelationWeight_neg (B L : ℕ) (τ C : ℝ) (j : ℤ) (a b c : ℕ) :
    discardedRelationWeight B L τ C (-j) a b c = discardedRelationWeight B L τ C j b a c := by
  by_cases h : coefficientTripleRegular B L τ C a b c
  · have h' := (coefficientTripleRegular_swap B L τ C a b c).mp h
    simp only [discardedRelationWeight, h, h', ite_true]
  · have h' := (coefficientTripleRegular_swap B L τ C a b c).not.mp h
    simp only [discardedRelationWeight, h, h', ite_false, coefficientRelationWeight_neg]

theorem signedDiscardedCoefficientMass_neg (B L : ℕ) (τ C : ℝ) (j : ℤ) (I J : Finset ℕ) :
    signedDiscardedCoefficientMass B L τ C (-j) I J = signedDiscardedCoefficientMass B L τ C j I J := by
  unfold signedDiscardedCoefficientMass
  simp_rw [discardedRelationWeight_neg]
  exact sum_comm

theorem discardedRelationWeight_nat (B L j a b c : ℕ) (τ C : ℝ) :
    discardedRelationWeight B L τ C (j : ℤ) a b c =
      if a = b + j * c then discardedCoefficientWeight B L j b c τ C else 0 := by
  classical
  unfold discardedRelationWeight
  rw [coefficientRelationWeight_nat]
  by_cases h : a = b + j * c
  · subst a
    simp only [ite_true, discardedCoefficientWeight, coefficientForm_regular_iff]
  · simp only [h, ite_false, ite_self]

theorem discardedCoefficientWeight_nonneg (B L j b c : ℕ) (τ C : ℝ) :
    0 ≤ discardedCoefficientWeight B L j b c τ C := by
  unfold discardedCoefficientWeight
  split_ifs
  · rfl
  · exact tripleCoefficientWeight_nonneg ..

theorem signedDiscardedCoefficientMass_nat_le (B L j : ℕ) (τ C : ℝ) (I J : Finset ℕ) :
    signedDiscardedCoefficientMass B L τ C (j : ℤ) I J ≤
      ∑ b ∈ I, ∑ c ∈ J, discardedCoefficientWeight B L j b c τ C := by
  classical
  unfold signedDiscardedCoefficientMass
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  simp_rw [discardedRelationWeight_nat]
  rw [sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact discardedCoefficientWeight_nonneg ..

theorem signed_coefficient_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 32) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (j : ℤ) (l₁ r₁ l₂ r₂ : ℕ),
          0 ≤ C → j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ →
          Real.exp (δ * B) ≤ (r₁ : ℝ) - l₁ → Real.exp (δ * B) ≤ (r₂ : ℝ) - l₂ →
          signedDiscardedCoefficientMass B L τ C j (Ico l₁ r₁) (Ico l₂ r₂) ≤
            K * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j.natAbs *
              (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨K, hK, hbound⟩ := coefficient_regularity_loss hFord hM hδ hδ32
  refine ⟨K, hK, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε, hlim, hevent⟩ := hbound L τ hL hτ
  refine ⟨ε, hε, hlim, ?_⟩
  filter_upwards [hevent] with B hB
  intro C j l₁ r₁ l₂ r₂ hC hj hI hJ hlen₁ hlen₂
  have hh := (signedDiscardedCoefficientMass_nat_le B L j.natAbs τ C (Ico l₁ r₁) (Ico l₂ r₂)).trans
    (hB C j.natAbs l₁ r₁ l₂ r₂ hC (Int.natAbs_ne_zero.mpr hj) hI hJ hlen₁ hlen₂)
  rcases Int.natAbs_eq j with hsign | hsign
  · simpa only [← hsign] using hh
  · rw [hsign, signedDiscardedCoefficientMass_neg]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hh

end JointDickman

end OAI

end
