import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RegularPrefixChoices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogarithmicAvoidanceRecurrence

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularityChernoffFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def prefixUpperFactor (B : ℕ) (c g τ s : ℝ) : ℝ :=
  Real.exp (-s * (g / 2 + τ) * auxiliaryLogLength B + ((Real.exp s - 1) / 2) *
    tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B) (primePrefix B g (auxiliaryPrimes B)))

noncomputable def prefixLowerFactor (B : ℕ) (c g τ s : ℝ) : ℝ :=
  Real.exp (s * (g / 2 - τ) * auxiliaryLogLength B + ((Real.exp (-s) - 1) / 2) *
    tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B) (primePrefix B g (auxiliaryPrimes B)))

theorem actual_prefix_chernoff_decay
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 10 ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ c g : ℝ, 0 < c → c ≤ 4 → 0 < g → g ≤ 1 →
        Tendsto (fun B => prefixUpperFactor B c g τ s) atTop (𝓝 0) ∧
        Tendsto (fun B => prefixLowerFactor B c g τ s) atTop (𝓝 0) := by
  obtain ⟨s, hs, _hsτ, hs1, he, hen, hmargin⟩ := exists_prefix_tilt hτ
  refine ⟨s, hs, hs1, he, hen, ?_⟩
  intro c g hc hc4 hg hg1
  let m := fun B => tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B) (primePrefix B g (auxiliaryPrimes B))
  have hm : Tendsto (fun B => m B / auxiliaryLogLength B) atTop (𝓝 g) :=
    tilt_prefix_mass_tendsto hM hc hc4 hg hg1
  have hpos : -s * (g / 2 + τ) + ((Real.exp s - 1) / 2) * g < 0 := by
    have h := (hmargin g hg.le hg1).1
    nlinarith [mul_pos hs hτ]
  have hneg : s * (g / 2 - τ) + ((Real.exp (-s) - 1) / 2) * g < 0 := by
    have h := (hmargin g hg.le hg1).2
    nlinarith [mul_pos hs hτ]
  have hℓ : ∀ᶠ B : ℕ in atTop, auxiliaryLogLength B ≠ 0 :=
    (auxiliaryLogLength_tendsto.eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  constructor
  · have hlim := (hm.const_mul ((Real.exp s - 1) / 2)).const_add (-s * (g / 2 + τ))
    have hprod := hlim.neg_mul_atTop hpos auxiliaryLogLength_tendsto
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [prefixUpperFactor, m]
    field_simp
  · have hlim := (hm.const_mul ((Real.exp (-s) - 1) / 2)).const_add (s * (g / 2 - τ))
    have hprod := hlim.neg_mul_atTop hneg auxiliaryLogLength_tendsto
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [prefixLowerFactor, m]
    field_simp

noncomputable def tailChernoffFactor (B i : ℕ) (c C : ℝ) : ℝ :=
  Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C) +
    ((Real.exp (-(1 / 10 : ℝ)) - 1) / 2) *
      tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B)
        ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)))

theorem actual_tail_chernoff_sum
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ B : ℕ in atTop, ∀ (S : Finset ℕ) (C : ℝ),
      (∀ i ∈ S, primeTailEndpoint B i ≤ B) →
      (∑ i ∈ S, tailChernoffFactor B i c C) ≤ D * Real.exp (-(1 / 10 : ℝ) * C) := by
  classical
  obtain ⟨K, _hK, hbound⟩ := tilt_tail_mass_lower hM hc hc4
  let D := Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) *
    ((2 : ℝ) ^ tailSaving / ((2 : ℝ) ^ tailSaving - 1))
  have hr : 1 < (2 : ℝ) ^ tailSaving := Real.one_lt_rpow (by norm_num) tailSaving_pos
  refine ⟨D, mul_pos (Real.exp_pos _) (div_pos (by positivity) (by linarith)), ?_⟩
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [hbound, hloglarge, eventually_gt_atTop 0] with B hB hlog hBpos
  intro S C hS
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hY0 : 0 < Real.log (auxiliaryCutoff B) := by linarith
  have hY (i : ℕ) : Real.log (auxiliaryCutoff B) ≤ primeTailEndpoint B i := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left hY0.le hp
  exact dyadic_tail_chernoff_sum S hB0 hY0
    (fun i => tiltPrimeReciprocalMass (auxiliaryCutoff B) (sieveCutoff c B)
      ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)))
    (fun i _ => hB (primeTailEndpoint B i) (hY i)) hS

theorem tail_endpoint_index_lt {B i : ℕ} (hlog : 1 ≤ Real.log (auxiliaryCutoff B))
    (hi : primeTailEndpoint B i < B) : i < B := by
  have hp : (i : ℝ) < (2 : ℝ) ^ i := by exact_mod_cast (show i < 2 ^ i from Nat.lt_two_pow_self)
  have hm : (2 : ℝ) ^ i ≤ primeTailEndpoint B i :=
    le_mul_of_one_le_right (by positivity) hlog
  exact_mod_cast hp.trans (hm.trans_lt hi)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MarkovRemainders.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem auxiliaryLogLength_between :
    ∀ᶠ B : ℕ in atTop, 0 ≤ auxiliaryLogLength B ∧ auxiliaryLogLength B ≤ Real.log B := by
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [auxiliaryLogLength_tendsto.eventually_ge_atTop 0,
    hloglarge, eventually_gt_atTop 1] with B hℓ hlog hB
  refine ⟨hℓ, ?_⟩
  have hr : auxiliaryRatio B = (B : ℝ) / Real.log (auxiliaryCutoff B) := by
    rw [log_auxiliaryCutoff]
    rfl
  have hRB : auxiliaryRatio B ≤ B := by
    rw [hr]
    exact div_le_self (Nat.cast_nonneg _) hlog
  exact Real.log_le_log (auxiliaryRatio_pos hB) hRB

theorem prefix_markov_multiplier_bounds {B : ℕ} {g τ s : ℝ}
    (hB : 1 ≤ B) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hℓ : 0 ≤ auxiliaryLogLength B) (hℓlog : auxiliaryLogLength B ≤ Real.log B) :
    Real.exp (-s * ((g / 2 + τ) * auxiliaryLogLength B)) ≤ B ∧
    Real.exp (s * ((g / 2 - τ) * auxiliaryLogLength B)) ≤ B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB)
  have hexp : Real.exp (Real.log B) = B := Real.exp_log hB0
  constructor
  · have hexponent : -s * ((g / 2 + τ) * auxiliaryLogLength B) ≤ Real.log B := by
      have hm := mul_nonneg hs (mul_nonneg (by linarith : 0 ≤ g / 2 + τ) hℓ)
      nlinarith
    exact (Real.exp_le_exp.mpr hexponent).trans_eq hexp
  · have hscoeff : s * (g / 2 - τ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (show g / 2 - τ ≤ 1 by linarith) hs
      nlinarith
    have h := mul_le_mul_of_nonneg_right hscoeff hℓ
    have hexponent : s * ((g / 2 - τ) * auxiliaryLogLength B) ≤ Real.log B := by nlinarith
    exact (Real.exp_le_exp.mpr hexponent).trans_eq hexp

theorem tail_markov_multiplier_bound {B Y C : ℝ} (hB : 1 ≤ B) (hY : 1 ≤ Y) (hC : 0 ≤ C) :
    Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log (B / Y) - C)) ≤ B := by
  have hB0 : 0 < B := by linarith
  have hY0 : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hdiv : B / Y ≤ B := div_le_self hB0.le hY
  have hlogdiv := Real.log_le_log (div_pos hB0 hY0) hdiv
  have hexponent : (1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log (B / Y) - C) ≤ Real.log B := by linarith
  exact (Real.exp_le_exp.mpr hexponent).trans_eq (Real.exp_log hB0)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularityUnionBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
noncomputable def prefixViolationMass (B L : ℕ) (τ : ℝ) (S : Finset ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 L,
    ((if ((primePrefix B ((i : ℝ) / L) S).card : ℝ) <
        (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B then w else 0) +
    (if (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B <
        ((primePrefix B ((i : ℝ) / L) S).card : ℝ) then w else 0))

open Classical in
noncomputable def tailViolationMass (B : ℕ) (C : ℝ) (S : Finset ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ range B,
    if ((S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
      (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C then w else 0

theorem prefixViolationMass_nonneg (B L : ℕ) (τ : ℝ) (S : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ prefixViolationMass B L τ S w := by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith

theorem tailViolationMass_nonneg (B : ℕ) (C : ℝ) (S : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ tailViolationMass B C S w := by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith

theorem regularity_failure_union_bound {B L : ℕ} {τ C w : ℝ} (S : Finset ℕ)
    (hC : 0 ≤ C) (hlog : 1 ≤ Real.log (auxiliaryCutoff B)) (hw : 0 ≤ w)
    (hbad : ¬RegularPrimeSet B L τ C S) :
    w ≤ prefixViolationMass B L τ S w + tailViolationMass B C S w := by
  classical
  have hpnon := prefixViolationMass_nonneg B L τ S hw
  have htnon := tailViolationMass_nonneg B C S hw
  unfold RegularPrimeSet at hbad
  rcases not_and_or.mp hbad with hprefix | htail
  · obtain ⟨i, hi⟩ := not_forall.mp hprefix
    obtain ⟨hi, hbad_i⟩ := not_imp.mp hi
    have hsingle :
        (if ((primePrefix B ((i : ℝ) / L) S).card : ℝ) <
            (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B then w else 0) +
        (if (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B <
            ((primePrefix B ((i : ℝ) / L) S).card : ℝ) then w else 0) ≤ prefixViolationMass B L τ S w := by
      apply single_le_sum (fun j _ => ?_) hi
      split_ifs <;> linarith
    rcases not_and_or.mp hbad_i with hlo | hhi
    · rw [ite_eq_left (lt_of_not_ge hlo)] at hsingle
      split_ifs at hsingle <;> linarith
    · rw [ite_eq_left (lt_of_not_ge hhi)] at hsingle
      split_ifs at hsingle <;> linarith
  · obtain ⟨i, hi⟩ := not_forall.mp htail
    have hfail := lt_of_not_ge hi
    have hY : 0 < primeTailEndpoint B i := by
      unfold primeTailEndpoint
      positivity
    have hcount : (0 : ℝ) ≤ (S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card :=
      Nat.cast_nonneg _
    have hYi : primeTailEndpoint B i < B := by
      by_contra h
      have hBY : (B : ℝ) ≤ primeTailEndpoint B i := le_of_not_gt h
      have hdiv : (B : ℝ) / primeTailEndpoint B i ≤ 1 := (div_le_one hY).mpr hBY
      have hlog' := Real.log_nonpos (div_nonneg (Nat.cast_nonneg B) hY.le) hdiv
      linarith
    have hiB : i ∈ range B := mem_range.mpr (tail_endpoint_index_lt hlog hYi)
    have hsingle :
        (if ((S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
            (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C then w else 0) ≤
          tailViolationMass B C S w := by
      apply single_le_sum (fun j _ => ?_) hiB
      split_ifs <;> linarith
    rw [ite_eq_left hfail] at hsingle
    linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteProductTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem prod_one_add_le_exp_sum {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) :
    (∏ i ∈ S, (1+b i)) ≤ Real.exp (∑ i ∈ S, b i) := by
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · intro i hi
    linarith [hb i hi]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (b i)

theorem exp_sub_one_le_exp_mul (x : ℝ) : Real.exp x-1 ≤ Real.exp x*x := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  nlinarith

theorem prod_one_add_difference_bound {ι : Type*} [DecidableEq ι]
    {P Q : Finset ι} (hQP : Q ⊆ P) (b : ι → ℝ) (hb : ∀ i ∈ P, 0 ≤ b i) :
    0 ≤ (∏ i ∈ P, (1+b i))-(∏ i ∈ Q, (1+b i)) ∧
    (∏ i ∈ P, (1+b i))-(∏ i ∈ Q, (1+b i)) ≤
      Real.exp (∑ i ∈ P, b i)*(∑ i ∈ P \ Q, b i) := by
  let R := P \ Q
  have hbQ i hi := hb i (hQP hi)
  have hbR i (hi : i ∈ R) := hb i (mem_sdiff.mp hi).1
  have hP0 : 0 ≤ ∏ i ∈ Q, (1+b i) := prod_nonneg (fun i hi => by linarith [hbQ i hi])
  have hR1 : 1 ≤ ∏ i ∈ R, (1+b i) := one_le_prod₀ (fun i hi => by linarith [hbR i hi])
  have hid : (∏ i ∈ P, (1+b i))-(∏ i ∈ Q, (1+b i)) =
      (∏ i ∈ Q, (1+b i))*((∏ i ∈ R, (1+b i))-1) := by
    rw [← prod_sdiff hQP]
    dsimp only [R]
    ring
  rw [hid]
  refine ⟨mul_nonneg hP0 (sub_nonneg.mpr hR1),?_⟩
  have hprodQ := prod_one_add_le_exp_sum Q b hbQ
  have htail : (∏ i ∈ R, (1+b i))-1 ≤ Real.exp (∑ i ∈ R, b i)*(∑ i ∈ R, b i) :=
    (sub_le_sub_right (prod_one_add_le_exp_sum R b hbR) 1).trans (exp_sub_one_le_exp_mul _)
  have hh := mul_le_mul hprodQ htail (sub_nonneg.mpr hR1) (Real.exp_pos _).le
  refine hh.trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  congr 1
  have hs : (∑ i ∈ Q, b i)+(∑ i ∈ R, b i) = ∑ i ∈ P, b i := by
    dsimp only [R]
    rw [add_comm,sum_sdiff hQP]
  rw [hs]

end JointDickman

end OAI

end
