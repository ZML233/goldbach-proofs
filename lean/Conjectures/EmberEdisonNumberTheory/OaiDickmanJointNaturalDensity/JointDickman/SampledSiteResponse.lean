import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicAverages
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ColumnResponseMean

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueSummatory.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology

noncomputable def roughResidueSummatory {q : ℕ} (r : ZMod q)
    (E : Finset ℕ) (z Y : ℝ) : ℝ :=
  progressionSum (Ioc 0 ⌊Y⌋₊) (roughSquarefreeWeight E z) r

theorem auxiliary_modulus_le_cutoff {B q : ℕ} (hB : 1 ≤ B)
    (hq : (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ)) : q ≤ auxiliaryCutoff B := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hcut : (auxiliaryCutoff B : ℝ) = (B : ℝ) ^ (1000 : ℝ) := by
    norm_num [auxiliaryCutoff]
  have hle := hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : (100 : ℝ) ≤ 1000))
  rw [← hcut] at hle
  exact_mod_cast hle

theorem roughResidueSummatory_error
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z D : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
      (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log Y → 9 ≤ Y →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ r : (ZMod q)ˣ,
      |roughResidueSummatory (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z Y -
        roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y / q.totient| ≤
        K * Y * (B : ℝ) ^ (-D) := by
  obtain ⟨K, hK, hbound⟩ := moving_rough_character_bound hSW hM hz hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro Y hY hY9 q _ hq r
  have hqP := auxiliary_modulus_le_cutoff hB hq
  exact progressionSum_error_le (Ioc 0 ⌊Y⌋₊)
    (roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) z) r (by positivity)
    (fun n _ hn => (ZMod.isUnit_iff_coprime n q).mpr
      (roughSquarefreeWeight_coprime (NeZero.ne q) hqP z hn))
    (fun χ hχ => hboundB Y hY hY9 q hq χ hχ)


theorem roughResidueSummatory_expansion
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z D : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
        (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log Y → 9 ≤ Y →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
        ∀ r : (ZMod q)ˣ,
        |roughResidueSummatory (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z Y -
          (Y * ∑ ν ∈ range (H + 1),
            roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) z ν *
              (Real.log Y) ^ (z - 1 - ν)) / q.totient| ≤
          K * Y * (B : ℝ) ^ (-D) := by
  obtain ⟨c, hc0, hcpos, H, K, hK, hbound⟩ := moving_rough_auxiliary_expansion hSD hM hz D
  obtain ⟨K', hK', hres⟩ := roughResidueSummatory_error hSW hM hz hD
  refine ⟨c, hc0, hcpos, H, K + K', add_nonneg hK hK', ?_⟩
  filter_upwards [hbound, hres] with B hboundB hresB
  intro Y hY hY9 q _ hq r
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hφ0 : (0 : ℝ) < q.totient := by linarith
  have hu := hboundB Y hY hY9
  have hr := hresB Y hY hY9 q hq r
  let T := Y * ∑ ν ∈ range (H + 1),
    roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) z ν * (Real.log Y) ^ (z - 1 - ν)
  have hdiv : |roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y / q.totient -
      T / q.totient| ≤ K * Y * (B : ℝ) ^ (-D) := by
    rw [← sub_div, abs_div, abs_of_pos hφ0]
    exact (div_le_self (abs_nonneg _) hφ).trans hu
  calc
    _ ≤ |roughResidueSummatory (r : ZMod q) (Nat.primesLE (auxiliaryCutoff B)) z Y -
        roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y / q.totient| +
        |roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y / q.totient -
          T / q.totient| := abs_sub_le _ _ _
    _ ≤ K' * Y * (B : ℝ) ^ (-D) + K * Y * (B : ℝ) ^ (-D) := add_le_add hr hdiv
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueQuotientMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem periodic_mean_at_multiple {d q : ℕ} [NeZero d] (hq : 0 < q)
    (hd : d ∣ q) (F : ZMod d → ℝ) :
    (∑ n ∈ range q, F n) / (q : ℝ) = (∑ a : ZMod d, F a) / (d : ℝ) := by
  obtain ⟨k, hk⟩ := hd
  have he : q = k*d := hk.trans (Nat.mul_comm _ _)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by intro h; simp [h] at he; omega
    exact_mod_cast this
  have hs := periodic_sum_blocks (fun a => (F a : ℂ)) k 0
  simp only [add_zero, sum_range_zero, add_zero] at hs
  have hs' : (∑ n ∈ range (k*d), F n) = (k : ℝ) * ∑ n ∈ range d, F n := by
    exact_mod_cast hs
  have hf := residue_sum_eq_range (fun a => (F a : ℂ))
  have hf' : (∑ a : ZMod d, F a) = ∑ n ∈ range d, F n := by exact_mod_cast hf
  rw [he, hs', hf', Nat.cast_mul]
  field_simp


theorem residue_quotient_mean {d q : ℕ} [NeZero d] [NeZero q]
    (hd : d ∣ q) (F : ZMod d → ℝ) :
    (∑ a : ZMod q, F (a.val : ZMod d)) / (q : ℝ) =
      (∑ a : ZMod d, F a) / (d : ℝ) := by
  have hs := residue_sum_eq_range (fun a : ZMod q => (F (a.val : ZMod d) : ℂ))
  have hs' : (∑ a : ZMod q, F (a.val : ZMod d)) = ∑ n ∈ range q, F n := by
    have hn (n : ℕ) (hn : n ∈ range q) : (n : ZMod q).val = n :=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr : (∑ n ∈ range q, F ((n : ZMod q).val : ZMod d)) =
        ∑ n ∈ range q, F n := sum_congr rfl (fun n hn' => by rw [hn n hn'])
    exact (by exact_mod_cast hs : (∑ a : ZMod q, F (a.val : ZMod d)) =
      ∑ n ∈ range q, F ((n : ZMod q).val : ZMod d)).trans hr
  rw [hs']
  exact periodic_mean_at_multiple (NeZero.pos q) hd F

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueProductMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem residue_divisor_mean {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q) :
    (∑ a : ZMod q, if d ∣ a.val then (1 : ℝ) else 0) / (q : ℝ) = 1 / (d : ℝ) := by
  have h := residue_quotient_mean hd (fun a : ZMod d => if a = 0 then (1 : ℝ) else 0)
  simpa only [ZMod.natCast_eq_zero_iff, sum_ite_eq', mem_univ, ite_true] using h

open Classical in

theorem residue_divisor_product_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {q : ℕ} [NeZero q] (hdiv : (∏ p ∈ P, p) ∣ q) (b : ℕ → ℝ) :
    (∑ a : ZMod q, ∏ p ∈ P, if p ∣ a.val then 1+b p else 1) / (q : ℝ) =
      ∏ p ∈ P, (1+b p/(p : ℝ)) := by
  simp_rw [divisor_product_expansion P hP b]
  rw [sum_comm, sum_div]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  have hDP := mem_powerset.mp hD
  have hd : (∏ p ∈ D, p) ∣ q := (prod_dvd_prod_of_subset _ _ id hDP).trans hdiv
  let : NeZero (∏ p ∈ D, p) := ⟨prod_ne_zero_iff.mpr (fun p hp => (hP p (hDP hp)).ne_zero)⟩
  have he : (∑ a : ZMod q, if (∏ p ∈ D, p) ∣ a.val then ∏ p ∈ D, b p else 0) =
      (∏ p ∈ D, b p) * ∑ a : ZMod q, if (∏ p ∈ D, p) ∣ a.val then (1 : ℝ) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [he, mul_div_assoc, residue_divisor_mean hd, prod_div_distrib, Nat.cast_prod]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/UnitResidueSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
theorem sum_unit_residues {q : ℕ} [NeZero q] (S : Finset ℕ)
    (f : ℕ → ℂ) (ψ : ZMod q → ℂ)
    (hunit : ∀ n ∈ S, f n ≠ 0 → IsUnit (n : ZMod q)) :
    ∑ n ∈ S, ψ (n : ZMod q) * f n =
      ∑ r : (ZMod q)ˣ, ψ r * ∑ n ∈ S, if (n : ZMod q) = r then f n else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hf : f n = 0
  · simp [hf]
  obtain ⟨r, hr⟩ := hunit n hn hf
  rw [← hr]
  symm
  rw [sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : (r : ZMod q) ≠ s := fun h => hsr (Units.val_injective h.symm)
    simp [hne]
  · simp

open Classical in
theorem sum_unit_residue_error {q : ℕ} [NeZero q] (S : Finset ℕ)
    (f : ℕ → ℂ) (ψ : ZMod q → ℂ) (I : ℂ) {E : ℝ}
    (hunit : ∀ n ∈ S, f n ≠ 0 → IsUnit (n : ZMod q))
    (hψ : ∀ r : (ZMod q)ˣ, ‖ψ r‖ ≤ 1)
    (hE : ∀ r : (ZMod q)ˣ,
      ‖(∑ n ∈ S, if (n : ZMod q) = r then f n else 0) - I‖ ≤ E) :
    ‖(∑ n ∈ S, ψ (n : ZMod q) * f n) - (∑ r : (ZMod q)ˣ, ψ r) * I‖ ≤
      q.totient * E := by
  rw [sum_unit_residues S f ψ hunit, sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r : (ZMod q)ˣ,
        ‖ψ r * (∑ n ∈ S, if (n : ZMod q) = r then f n else 0) - ψ r * I‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _r : (ZMod q)ˣ, E := by
      apply sum_le_sum
      intro r _
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hψ r) (norm_nonneg _)).trans
        (by simpa using hE r)
    _ = _ := by simp [ZMod.card_units_eq_totient]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RamanujanResidueFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ArithmeticFunction.Moebius

theorem ramanujanSum_crt {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (hab : a.Coprime b) (h : ZMod (a*b)) :
    ramanujanSum (a*b) h =
      ramanujanSum a ((ZMod.chineseRemainder hab) h).1 *
      ramanujanSum b ((ZMod.chineseRemainder hab) h).2 := by
  have he : (ZMod.chineseRemainder hab) h =
      ((h.val : ZMod a), (h.val : ZMod b)) := by
    calc
      _ = (ZMod.chineseRemainder hab) (h.val : ZMod (a*b)) := by
        rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast]; rfl
  rw [he]
  simpa only [ZMod.natCast_zmod_val] using ramanujanSum_multiplicative hab h.val

theorem ramanujanSum_parseval (q : ℕ) [NeZero q] :
    (∑ h : ZMod q, ‖ramanujanSum q h‖^2) = (q : ℝ)*q.totient := by
  simpa [ramanujanSum,unitResidueFourier,ZMod.card_units_eq_totient] using
    unitResidue_fourier_parseval (q := q) (fun _ => (1 : ℂ))

theorem ramanujanSum_coprime_norm {q : ℕ} [NeZero q] (hq : Squarefree q)
    {h : ZMod q} (hh : h.val.Coprime q) : ‖ramanujanSum q h‖ = 1 := by
  rw [← ZMod.natCast_zmod_val h,ramanujanSum_coprime hh,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq

theorem coprime_residue_count (q : ℕ) [NeZero q] :
    (∑ h : ZMod q, if h.val.Coprime q then (1 : ℝ) else 0) = q.totient := by
  classical
  have hc := Fintype.card_congr (ZMod.unitsEquivCoprime (n := q))
  rw [ZMod.card_units_eq_totient] at hc
  simp only [Fintype.card_subtype] at hc
  calc
    _ = ((univ.filter (fun h : ZMod q => h.val.Coprime q)).card : ℝ) := by
      rw [← sum_filter]
      simp
    _ = q.totient := by exact_mod_cast hc.symm

theorem crt_coprime_frequency {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (hab : a.Coprime b) (h : ZMod (a*b)) :
    ((ZMod.chineseRemainder hab h).2).val.Coprime b ↔ h.val.Coprime b := by
  have he : (ZMod.chineseRemainder hab h).2 = (h.val : ZMod b) := by
    have ht : ZMod.chineseRemainder hab h = ((h.val : ZMod a),(h.val : ZMod b)) := by
      calc
        _ = (ZMod.chineseRemainder hab) (h.val : ZMod (a*b)) := by
          rw [ZMod.natCast_zmod_val]
        _ = _ := by rw [map_natCast]; rfl
    exact congrArg Prod.snd ht
  rw [he,ZMod.val_natCast,ZMod.coprime_mod_iff_coprime]

theorem ramanujan_restricted_parseval {j q : ℕ} [NeZero j] [NeZero q]
    [NeZero (j*q)] (hcop : j.Coprime q) (hq : Squarefree q) :
    (∑ h : ZMod (j*q), if h.val.Coprime q then ‖ramanujanSum (j*q) h‖^2 else 0) =
      (j : ℝ)*j.totient*q.totient := by
  classical
  let f : ZMod j × ZMod q → ℝ := fun h =>
    ‖ramanujanSum j h.1‖^2 * (if h.2.val.Coprime q then 1 else 0)
  calc
    _ = ∑ h : ZMod j × ZMod q, f h := by
      apply Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv
      intro h
      change (if h.val.Coprime q then ‖ramanujanSum (j*q) h‖^2 else 0) =
        ‖ramanujanSum j (ZMod.chineseRemainder hcop h).1‖^2 *
          (if (ZMod.chineseRemainder hcop h).2.val.Coprime q then 1 else 0)
      simp only [← crt_coprime_frequency hcop h]
      split_ifs with hh
      · rw [ramanujanSum_crt hcop,norm_mul,ramanujanSum_coprime_norm hq hh]
        simp
      · simp
    _ = (j : ℝ)*j.totient*q.totient := by
      simp only [f,Fintype.sum_prod_type,← mul_sum,coprime_residue_count,← sum_mul,
        ramanujanSum_parseval]

theorem ramanujan_residue_factor {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (hq : Squarefree q) :
    (∑ h : ZMod (j*q), if h.val.Coprime q then
      ‖ramanujanSum (j*q) h‖^2 / ((j*q).totient : ℝ)^2 else 0) =
      if j.Coprime q then (j : ℝ)/(j.totient*q.totient) else 0 := by
  classical
  by_cases hcop : j.Coprime q
  · rw [ite_eq_left hcop]
    have hj : (j.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos j)).ne'
    have hq' : (q.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have he (h : ZMod (j*q)) :
        (if h.val.Coprime q then ‖ramanujanSum (j*q) h‖^2 / ((j*q).totient : ℝ)^2 else 0) =
        (if h.val.Coprime q then ‖ramanujanSum (j*q) h‖^2 else 0) /
          ((j*q).totient : ℝ)^2 := by split_ifs <;> simp
    simp_rw [he]
    rw [← sum_div,ramanujan_restricted_parseval hcop hq,Nat.totient_mul hcop,Nat.cast_mul]
    field_simp
  · rw [ite_eq_right hcop]
    apply sum_eq_zero
    intro h _
    split_ifs with hh
    · have hz : ramanujanSum (j*q) h = 0 := by
        simpa only [ZMod.natCast_zmod_val] using ramanujanSum_zero_of_not_coprime hcop hh
      simp [hz]
    · rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteResponseConcentration.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]

theorem siteColumnResponse_concentration (hMC : FiniteMcDiarmidInput ι A)
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b, E i j a b = E j i b a)
    (hHsym : ∀ i j a b, H i j a b = H j i b a)
    (hEdiag : ∀ i a, E i i a a = 0) (hHdiag : ∀ i a, H i i a a = 0)
    (hdom : ∀ i j a b, |E i j a b| ≤ H i j a b)
    (g : ι → A → ℝ) (hg : ∀ i a, |g i a| ≤ 1)
    {C q d Ctest L u a : ℝ} (hd : 0 < d) (hgap : C < d)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hmean : ∀ i b, |siteRowMean p H i b| ≤ C)
    (hsquareH : ∀ i, siteRowSquareMass p H i ≤ q)
    (hsquareE : ∀ i, siteRowSquareMass p E i ≤ q)
    (htest : ∀ h : ι → A → ℝ, (∀ i b, |h i b| ≤ 1) → siteTestMean p E g h ≤ Ctest)
    (hbad : (Fintype.card ι : ℝ)*q/(d-C)^2 < 1)
    (hbound : Ctest/Fintype.card ι + Real.sqrt q +
      L*((Fintype.card ι : ℝ)*q/(d-C)^2) ≤ u)
    (hcut : u+a < L) :
    finiteProbability (siteProductMass p)
      (fun x => (∀ i, siteRowSum H i x ≤ d) ∧
        u+a < siteColumnResponse E g x/Fintype.card ι) ≤
      Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let G : Finset (ι → A) := univ.filter (fun x => ∀ i, siteRowSum H i x ≤ d)
  have hGmem (x : ι → A) : x ∈ G ↔ ∀ i, siteRowSum H i x ≤ d := by simp [G]
  have hprob := siteDegree_bad_probability p hp hpone H hHdiag hgap hmean hsquareH
  have hG : G.Nonempty := by
    by_contra hne
    have hb (x : ι → A) : ¬ ∀ i, siteRowSum H i x ≤ d := by
      intro hx
      exact hne ⟨x,(hGmem x).mpr hx⟩
    have he : finiteProbability (siteProductMass p)
        (fun x => ¬ ∀ i, siteRowSum H i x ≤ d) = 1 := by
      simp only [finiteProbability,hb]
      exact siteProductMass_sum p hpone
    rw [he] at hprob
    linarith
  have hresp := siteColumnResponse_mean_le p hp hpone E hEsym hEdiag g hg Ctest q htest hsquareE
  have hmeanZ : finiteExpectation (siteProductMass p)
      (fun x => siteColumnResponse E g x/Fintype.card ι) +
      L*finiteProbability (siteProductMass p) (fun x => x ∉ G) ≤ u := by
    rw [finiteExpectation_div]
    have hpg : finiteProbability (siteProductMass p) (fun x => x ∉ G) ≤
        (Fintype.card ι : ℝ)*q/(d-C)^2 := by
      simpa only [hGmem] using hprob
    have hr := div_le_div_of_nonneg_right hresp hN.le
    rw [add_div,mul_div_cancel_left₀ _ hN.ne'] at hr
    exact (add_le_add hr (mul_le_mul_of_nonneg_left hpg hL)).trans hbound
  have hlip : ∀ x ∈ G, ∀ y ∈ G,
      |siteColumnResponse E g x/Fintype.card ι - siteColumnResponse E g y/Fintype.card ι| ≤
        (4*d/Fintype.card ι)*hammingDist x y := by
    intro x hx y hy
    rw [← sub_div,abs_div,abs_of_pos hN]
    have hh := div_le_div_of_nonneg_right
      (siteColumnResponse_lipschitz_on_good E H g hHsym hdom hg d x y
        ((hGmem x).mp hx) ((hGmem y).mp hy)) hN.le
    convert hh using 1
    ring
  have hh := goodSet_concentration hMC p hp hpone G hG
    (fun x => siteColumnResponse E g x/Fintype.card ι)
    (div_nonneg (by positivity) hN.le) hL ha
    (fun x => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hN.le) hlip hmeanZ hcut
  have hexp : -2*a^2/((Fintype.card ι : ℝ)*(4*d/Fintype.card ι)^2) =
      -(a^2*(Fintype.card ι : ℝ))/(8*d^2) := by
    field_simp
    ring
  simpa only [hGmem,hexp] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledSiteResponse.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def sampledSiteTest (E : ι → ι → A → A → ℝ) {m : ℕ}
    (s : ColumnSample (ι := ι) m) (t : ι → A) (i : ι) (a : A) : ℝ :=
  responseSign (∑ r, E i (s.1 r) a (t (s.1 r))*cutSign (s.2 r))

omit [Fintype ι] [Fintype A] [DecidableEq ι] in
theorem sampledSiteTest_bound (E : ι → ι → A → A → ℝ) {m : ℕ}
    (s : ColumnSample (ι := ι) m) (t : ι → A) (i : ι) (a : A) :
    |sampledSiteTest E s t i a| ≤ 1 := by simp [sampledSiteTest]

omit [Fintype ι] [Fintype A] in
theorem sampledSiteTest_agree (E : ι → ι → A → A → ℝ) {m : ℕ}
    (s : ColumnSample (ι := ι) m) (t x : ι → A)
    (ht : ∀ i ∈ univ.image s.1, x i = t i) :
    sampledSiteTest E s t = sampledSiteTest E s x := by
  funext i a
  unfold sampledSiteTest
  congr 1
  apply sum_congr rfl
  intro r _
  rw [ht (s.1 r) (mem_image.mpr ⟨r,mem_univ _,rfl⟩)]

omit [Fintype A] in
theorem siteColumnResponse_masked (E : ι → ι → A → A → ℝ)
    (g : ι → A → ℝ) (J : Finset ι) (x : ι → A) :
    siteColumnResponse (maskedSiteKernel J E) g x =
      residualColumnBound (realizedSiteKernel E x) J (fun i => g i (x i)) := by
  have he : univ \ J = univ.filter (fun i => i ∉ J) := by ext i; simp
  simp only [siteColumnResponse,residualColumnBound,he,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ J
  · simp [maskedSiteKernel,hj]
  · simp only [maskedSiteKernel,hj,not_false_eq_true,and_true,ite_mul,zero_mul,realizedSiteKernel]
    simp only [ite_true]

omit [Fintype A] in
theorem columnSampleNorm_eq_response (E : ι → ι → A → A → ℝ) {m : ℕ}
    (s : ColumnSample (ι := ι) m) (x : ι → A) :
    columnSampleNorm (realizedSiteKernel E x) s =
      siteColumnResponse (maskedSiteKernel (univ.image s.1) E) (sampledSiteTest E s x) x /
        Fintype.card ι := by
  rw [siteColumnResponse_masked]
  rfl

omit [Fintype A] in
theorem maskedSiteKernel_row_le (H : ι → ι → A → A → ℝ)
    (hH : ∀ i j a b, 0 ≤ H i j a b) (J : Finset ι) (x : ι → A) (i : ι) :
    siteRowSum (maskedSiteKernel J H) i x ≤ siteRowSum H i x := by
  apply sum_le_sum
  intro j _
  unfold maskedSiteKernel
  split_ifs <;> first | exact le_rfl | exact hH i j (x i) (x j)

end JointDickman

end OAI

end
