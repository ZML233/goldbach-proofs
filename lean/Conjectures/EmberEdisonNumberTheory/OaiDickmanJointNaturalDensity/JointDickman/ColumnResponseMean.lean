import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.RequiredPrimeSubset
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CorrectionTails.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem log_pow_tail_bound (k : ℕ) {v V ε : ℝ}
    (hv : 1 ≤ v) (hV : 0 < V) (hVv : V ≤ v) (hε : 0 < ε) :
    (Real.log v) ^ k ≤
      ((k.factorial : ℝ) / (ε / 2) ^ k / V ^ (ε / 2)) * v ^ ε := by
  have hhalf : 0 < ε / 2 := by positivity
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hcut := Real.rpow_le_rpow hV.le hVv hhalf.le
  have hlog := log_pow_le_rpow k hv hhalf
  have hfact : 0 ≤ (k.factorial : ℝ) / (ε / 2) ^ k := by positivity
  have hmul := mul_le_mul hlog hcut (Real.rpow_nonneg hV.le _) (mul_nonneg hfact
    (Real.rpow_nonneg hv0.le _))
  have hsquare : v ^ (ε / 2) * v ^ (ε / 2) = v ^ ε := by
    rw [← Real.rpow_add hv0]
    congr 1
    ring
  have hquot := (le_div_iff₀ (Real.rpow_pos_of_pos hV _)).mpr hmul
  calc
    _ ≤ (((k.factorial : ℝ) / (ε / 2) ^ k * v ^ (ε / 2)) * v ^ (ε / 2)) /
        V ^ (ε / 2) := hquot
    _ = _ := by rw [mul_assoc, hsquare]; ring

theorem correctionLogTerm_tail_bound (E : Finset ℕ) (z : ℝ) (k : ℕ)
    {n : ℕ} {V ε : ℝ} (hV : 0 < V) (hn : V ≤ n) (hε : 0 < ε) :
    ‖correctionLogTerm E z k n‖ ≤
      ((k.factorial : ℝ) / (ε / 2) ^ k / V ^ (ε / 2)) *
        (|smoothCorrection E z n| / (n : ℝ) ^ (1 - ε)) := by
  have hn0 : (0 : ℝ) < n := hV.trans_le hn
  have hnNat : 0 < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
  rw [correctionLogTerm_norm]
  calc
    _ ≤ (|smoothCorrection E z n| / (n : ℝ)) *
        (((k.factorial : ℝ) / (ε / 2) ^ k / V ^ (ε / 2)) * (n : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (log_pow_tail_bound k hn1 hV hn hε) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hn0, Real.rpow_one]
      field_simp


theorem correctionLogMoment_tail_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P V : ℕ) (z : ℝ) (k : ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1 / 2 →
      |correctionLogMoment (Nat.primesLE P) z k -
        ∑ n ∈ range (V + 1), correctionLogTerm (Nat.primesLE P) z k n| ≤
          ((k.factorial : ℝ) / ((1 / Real.log P) / 2) ^ k /
            (V : ℝ) ^ ((1 / Real.log P) / 2)) *
              (A * (Real.log P) ^ (Real.exp 1)) := by
  obtain ⟨A, hA, hbound⟩ := smoothCorrection_shifted_bound hM
  refine ⟨A, hA, fun P V z k hP hlog hV hz hzhalf => ?_⟩
  let E := Nat.primesLE P
  let ε := 1 / Real.log (P : ℝ)
  let D := (k.factorial : ℝ) / (ε / 2) ^ k / (V : ℝ) ^ (ε / 2)
  let f := correctionLogTerm E z k
  let g := fun n : ℕ => |smoothCorrection E z n| / (n : ℝ) ^ (1 - ε)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by linarith)).mpr hlog
  have hVreal : (0 : ℝ) < V := by exact_mod_cast hV
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg : Summable g :=
    (smoothCorrection_abs_hasSum E hz (by linarith) (by linarith : 0 ≤ 1 - ε)).summable
  have hf := correctionLogTerm_summable E hz (by linarith) k
  have hnorm : Summable (fun n : {n // n ∉ range (V + 1)} => ‖f n‖) := hf.subtype _
  have hgD : Summable (fun n => D * g n) := hg.mul_left D
  have hcomparison : (∑' n : {n // n ∉ range (V + 1)}, ‖f n‖) ≤
      ∑' n : ℕ, D * g n := by
    apply Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun n _ => mul_nonneg hD (by dsimp [g]; positivity)) _ hnorm hgD
    intro n
    have hnV : V < n.val := by
      have hnrange := n.property
      simp only [mem_range] at hnrange
      omega
    exact correctionLogTerm_tail_bound E z k hVreal (by exact_mod_cast hnV.le) hε
  have htotal : (∑' n, g n) ≤ A * (Real.log P) ^ (Real.exp 1) := by
    apply hg.tsum_le_of_sum_le
    intro S
    exact hbound P S z hP hlog hz hzhalf
  have hsplit := hf.of_norm.sum_add_tsum_subtype_compl (range (V + 1))
  have heq : correctionLogMoment E z k - ∑ n ∈ range (V + 1), f n =
      ∑' n : {n // n ∉ range (V + 1)}, f n := by
    change (∑' n, f n) - _ = _
    linarith [hsplit]
  change |correctionLogMoment E z k - ∑ n ∈ range (V + 1), f n| ≤ D * _
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : {n // n ∉ range (V + 1)}, ‖f n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, D * g n := hcomparison
    _ = D * ∑' n, g n := hg.tsum_mul_left D
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal hD

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPowerExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def truncatedLogMoment (E : Finset ℕ) (z : ℝ) (V k : ℕ) : ℝ :=
  ∑ v ∈ Ioc 0 V, correctionLogTerm E z k v

theorem truncatedLogMoment_eq_range (E : Finset ℕ) (z : ℝ) (V k : ℕ) :
    truncatedLogMoment E z V k = ∑ v ∈ range (V + 1), correctionLogTerm E z k v := by
  have hset : insert 0 (Ioc 0 V) = range (V + 1) := by
    ext n
    simp only [mem_insert, mem_Ioc, mem_range]
    omega
  rw [← hset, sum_insert (by simp)]
  simp [truncatedLogMoment, correctionLogTerm]

theorem correction_expansion_reindex (E : Finset ℕ) (z a L : ℝ) (V H : ℕ) :
    (∑ k ∈ range (H + 1), rpowShiftCoeff a k * truncatedLogMoment E z V k * L ^ (a - k)) =
      ∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
        ∑ k ∈ range (H + 1), rpowShiftCoeff a k * (Real.log v) ^ k * L ^ (a - k) := by
  unfold truncatedLogMoment correctionLogTerm
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring


theorem correction_power_expansion (E : Finset ℕ) (z a : ℝ) (H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (V : ℕ), 0 < L →
      (∀ v ∈ Ioc 0 V, Real.log v ≤ L / 2) →
      |(∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) * (L - Real.log v) ^ a) -
        ∑ k ∈ range (H + 1), rpowShiftCoeff a k * truncatedLogMoment E z V k * L ^ (a - k)| ≤
          C * L ^ (a - (H + 1)) *
            ∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ) * (Real.log v) ^ (H + 1) := by
  obtain ⟨C, hC, hbound⟩ := rpow_scaled_remainder a H
  refine ⟨C, hC, fun L V hL hlog => ?_⟩
  rw [correction_expansion_reindex, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos hv0]
  calc
    _ ≤ (|smoothCorrection E z v| / (v : ℝ)) *
        (C * L ^ (a - (H + 1)) * (Real.log v) ^ (H + 1)) :=
      mul_le_mul_of_nonneg_left
        (hbound L (Real.log v) hL (Real.log_natCast_nonneg v) (hlog v hv)) (by positivity)
    _ = _ := by ring


theorem correction_power_expansion_full
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (z a : ℝ) (H : ℕ), 0 ≤ z → z ≤ 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P V : ℕ) (L : ℝ),
        2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 < L →
        (∀ v ∈ Ioc 0 V, Real.log v ≤ L / 2) →
        |(∑ v ∈ Ioc 0 V, smoothCorrection (Nat.primesLE P) z v / (v : ℝ) *
            (L - Real.log v) ^ a) -
          ∑ k ∈ range (H + 1), rpowShiftCoeff a k *
            correctionLogMoment (Nat.primesLE P) z k * L ^ (a - k)| ≤
          C * L ^ (a - (H + 1)) * (Real.log P) ^ (Real.exp 1 + (H + 1 : ℕ)) +
            A * (Real.log P) ^ (Real.exp 1) *
              ∑ k ∈ range (H + 1), |rpowShiftCoeff a k| * L ^ (a - k) *
                ((k.factorial : ℝ) / ((1 / Real.log P) / 2) ^ k /
                  (V : ℝ) ^ ((1 / Real.log P) / 2)) := by
  obtain ⟨A, hA, htail⟩ := correctionLogMoment_tail_bound hM
  obtain ⟨B, hB, hmom⟩ := smoothCorrection_log_moments_bound hM
  refine ⟨A, hA, fun z a H hz hzhalf => ?_⟩

  obtain ⟨C₀, hC₀, hunit⟩ := rpow_scaled_remainder a H
  refine ⟨C₀ * B * ((H + 1).factorial : ℝ), by positivity,
    fun P V L hP hlog hV hL hsmall => ?_⟩
  let E := Nat.primesLE P
  let T := ∑ k ∈ range (H + 1), rpowShiftCoeff a k * truncatedLogMoment E z V k * L ^ (a - k)
  let F := ∑ k ∈ range (H + 1), rpowShiftCoeff a k * correctionLogMoment E z k * L ^ (a - k)
  have hfirst : |(∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
      (L - Real.log v) ^ a) - T| ≤
      C₀ * L ^ (a - (H + 1)) *
        ∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ) * (Real.log v) ^ (H + 1) := by
    dsimp only [T]
    rw [correction_expansion_reindex, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
    rw [← mul_sub, abs_mul, abs_div, abs_of_pos hv0]
    exact (mul_le_mul_of_nonneg_left
      (hunit L (Real.log v) hL (Real.log_natCast_nonneg v) (hsmall v hv))
        (by positivity)).trans_eq (by ring)
  have hfirst' : |(∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
      (L - Real.log v) ^ a) - T| ≤
      (C₀ * B * ((H + 1).factorial : ℝ)) * L ^ (a - (H + 1)) *
        (Real.log P) ^ (Real.exp 1 + (H + 1 : ℕ)) := by
    apply hfirst.trans
    have h := mul_le_mul_of_nonneg_left
      (hmom P (Ioc 0 V) z (H + 1) hP hlog hz hzhalf)
      (mul_nonneg hC₀ (Real.rpow_nonneg hL.le (a - ((H : ℝ) + 1))))
    convert h using 1
    ring
  have hsecond : |T - F| ≤ A * (Real.log P) ^ (Real.exp 1) *
      ∑ k ∈ range (H + 1), |rpowShiftCoeff a k| * L ^ (a - k) *
        ((k.factorial : ℝ) / ((1 / Real.log P) / 2) ^ k /
          (V : ℝ) ^ ((1 / Real.log P) / 2)) := by
    dsimp [T, F]
    rw [← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    have hk := htail P V z k hP hlog hV hz hzhalf
    rw [← truncatedLogMoment_eq_range, abs_sub_comm] at hk
    have heq : rpowShiftCoeff a k * truncatedLogMoment E z V k * L ^ (a - k) -
        rpowShiftCoeff a k * correctionLogMoment E z k * L ^ (a - k) =
        (rpowShiftCoeff a k * L ^ (a - k)) *
          (truncatedLogMoment E z V k - correctionLogMoment E z k) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  have heq : (∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
      (L - Real.log v) ^ a) - F =
      ((∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) * (L - Real.log v) ^ a) - T) +
        (T - F) := by ring
  change |(∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) * (L - Real.log v) ^ a) - F| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamanujanMultiplicative.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def divisorIndicatorWeight (k : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∣ k then (n : ℂ) else 0, by simp⟩

theorem divisorIndicatorWeight_multiplicative (k : ℕ) :
    (divisorIndicatorWeight k).IsMultiplicative := by
  refine ⟨by simp [divisorIndicatorWeight],?_⟩
  intro m n hcop
  have hdiv : m*n ∣ k ↔ m ∣ k ∧ n ∣ k := by
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right m n) h,dvd_trans (dvd_mul_left n m) h⟩
    · rintro ⟨hm,hn⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hm hn
  simp only [divisorIndicatorWeight,coe_mk,hdiv,Nat.cast_mul]
  by_cases hm : m ∣ k <;> by_cases hn : n ∣ k <;> simp [hm,hn]

noncomputable def ramanujanArithmetic (k : ℕ) : ArithmeticFunction ℂ :=
  (μ : ArithmeticFunction ℂ)*divisorIndicatorWeight k

theorem ramanujanArithmetic_multiplicative (k : ℕ) :
    (ramanujanArithmetic k).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (divisorIndicatorWeight_multiplicative k)

theorem ramanujanSum_eq_arithmetic (q : ℕ) [NeZero q] (k : ℕ) :
    ramanujanSum q (k : ZMod q) = ramanujanArithmetic k q := by
  rw [ramanujanSum_divisor_formula]
  unfold ramanujanArithmetic
  rw [ArithmeticFunction.mul_apply]
  simp only [intCoe_apply,divisorIndicatorWeight,coe_mk]

theorem ramanujanSum_multiplicative {a b : ℕ} [NeZero a] [NeZero b]
    [NeZero (a*b)] (hab : a.Coprime b) (k : ℕ) :
    ramanujanSum (a*b) (k : ZMod (a*b)) =
      ramanujanSum a (k : ZMod a)*ramanujanSum b (k : ZMod b) := by
  simp_rw [ramanujanSum_eq_arithmetic]
  exact (ramanujanArithmetic_multiplicative k).map_mul_of_coprime hab

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamanujanVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open scoped ArithmeticFunction.Moebius

theorem ramanujanSum_coprime {q : ℕ} [NeZero q] {k : ℕ}
    (hk : k.Coprime q) : ramanujanSum q (k : ZMod q) = (μ q : ℂ) := by
  simpa only [ZMod.coe_unitOfCoprime] using
    ramanujanSum_unit (ZMod.unitOfCoprime k hk)

theorem ramanujanSum_prime_power_zero {p a k : ℕ} [NeZero (p^a)] (hp : p.Prime)
    (ha : 2 ≤ a) (hk : ¬p ∣ k) :
    ramanujanSum (p^a) (k : ZMod (p^a)) = 0 := by
  rw [ramanujanSum_coprime ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right a),
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  simp

theorem ramanujanSum_zero_of_prime_sq_dvd {n p k : ℕ} [NeZero n]
    (hp : p.Prime) (hpn : p^2 ∣ n) (hpk : ¬p ∣ k) :
    ramanujanSum n (k : ZMod n) = 0 := by
  let a := n.factorization p
  let b := n / p^a
  have ha : 2 ≤ a := (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mp hpn
  have hdiv : p^a ∣ n := Nat.ordProj_dvd n p
  have he : p^a*b = n := Nat.mul_div_cancel' hdiv
  have hb : b ≠ 0 := by
    intro hb
    have : n = 0 := by rw [← he, hb, mul_zero]
    exact NeZero.ne n this
  let : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero b := ⟨hb⟩
  have hcop : (p^a).Coprime b := (Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left a
  rw [ramanujanSum_eq_arithmetic, ← he,
    (ramanujanArithmetic_multiplicative k).map_mul_of_coprime hcop,
    ← ramanujanSum_eq_arithmetic, ramanujanSum_prime_power_zero hp ha hpk, zero_mul]

theorem ramanujanSum_zero_of_not_coprime {j q k : ℕ} [NeZero (j*q)]
    (hjq : ¬j.Coprime q) (hk : k.Coprime q) :
    ramanujanSum (j*q) (k : ZMod (j*q)) = 0 := by
  obtain ⟨p,hp,hpj,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hjq
  apply ramanujanSum_zero_of_prime_sq_dvd hp
  · simpa only [pow_two] using Nat.mul_dvd_mul hpj hpq
  · intro hpk
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hk hpk hpq)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GcdReciprocalMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma reciprocal_square_initial_sum (X : ℕ) :
    (∑ k ∈ Ioc 0 X, 1/(k:ℝ)^2) ≤ 2 := by
  have he : Ioc 0 X = Ioo 0 (X+1) := by
    ext k
    simp only [mem_Ioc,mem_Ioo]
    omega
  rw [he]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (X+1))

lemma reciprocal_initial_sum (q : ℕ) :
    (∑ r ∈ Ioc 0 q, 1/(r:ℝ)) ≤ 1+Real.log q := by
  have he : Ioc 0 q = Icc 1 q := by
    ext r
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [he]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log q

theorem gcd_reciprocal_square_sum (q X : ℕ) (hq : 0 < q) :
    (∑ d ∈ Ioc 0 X, (Nat.gcd d q:ℝ)/(d:ℝ)^2) ≤ 2*(1+Real.log q) := by
  have hpoint (d : ℕ) (hd : d ∈ Ioc 0 X) :
      (Nat.gcd d q:ℝ)/(d:ℝ)^2 ≤
        ∑ r ∈ d.divisors, if r ≤ q then (r:ℝ)/(r*(d/r):ℕ)^2 else 0 := by
    have hd0 := (mem_Ioc.mp hd).1
    have hg : Nat.gcd d q ∈ d.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd0.ne'⟩
    have hgq : Nat.gcd d q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)
    have hsum : (Nat.gcd d q:ℝ) ≤ ∑ r ∈ d.divisors, if r ≤ q then (r:ℝ) else 0 := by
      have hs := single_le_sum (s := d.divisors) (f := fun r => if r ≤ q then (r:ℝ) else 0)
        (fun r hr => by split_ifs <;> positivity) hg
      simpa only [ite_eq_left hgq] using hs
    calc
      _ ≤ (∑ r ∈ d.divisors, if r ≤ q then (r:ℝ) else 0)/(d:ℝ)^2 :=
        div_le_div_of_nonneg_right hsum (sq_nonneg _)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro r hr
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)]
        split_ifs <;> simp
  have hmain := sum_le_sum hpoint
  rw [sum_Ioc_divisors_reindex (fun r k => if r ≤ q then (r:ℝ)/(r*k:ℕ)^2 else 0)] at hmain
  have hinner (r : ℕ) (hr : r ∈ Ioc 0 X) :
      (∑ k ∈ Ioc 0 (X/r), if r ≤ q then (r:ℝ)/(r*k:ℕ)^2 else 0) ≤
        if r ≤ q then 2/(r:ℝ) else 0 := by
    by_cases hrq : r ≤ q
    · simp only [ite_eq_left hrq]
      have hr0 : (r:ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hr).1.ne'
      have he (k : ℕ) : (r:ℝ)/(r*k:ℕ)^2 = (1/(r:ℝ))*(1/(k:ℝ)^2) := by
        push_cast
        field_simp
      simp_rw [he]
      rw [←mul_sum]
      have hh := mul_le_mul_of_nonneg_left (reciprocal_square_initial_sum (X/r))
        (show 0 ≤ 1/(r:ℝ) by positivity)
      convert hh using 1
      ring
    · simp [hrq]
  have hsum : (∑ r ∈ Ioc 0 X, if r ≤ q then 2/(r:ℝ) else 0) ≤
      2*(1+Real.log q) := by
    rw [←sum_filter]
    have hsub : (Ioc 0 X).filter (fun r => r ≤ q) ⊆ Ioc 0 q := by
      intro r hr
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    calc
      _ ≤ ∑ r ∈ Ioc 0 q, 2/(r:ℝ) := sum_le_sum_of_subset_of_nonneg hsub
        (fun r _ _ => by positivity)
      _ = 2*(∑ r ∈ Ioc 0 q, 1/(r:ℝ)) := by simp only [mul_sum,mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_initial_sum q) (by norm_num)
  exact hmain.trans ((sum_le_sum hinner).trans hsum)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RootCutDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open PublishedInputs

theorem independent_candidate_cutNorm_small {ι Ω κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (row col : ι → κ) (w Y : ι → Ω → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hwone : ∀ i, (∑ x, w i x) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1/2)
    (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ δ^2) :
    finiteExpectation (siteProductMass w) (fun x =>
      kernelCutNorm (candidateMatrix row col
        (fun i => Y i (x i)-finiteExpectation (w i) (Y i)))) ≤
      δ*(3*Real.log 2+4*(∑ i, finiteExpectation (w i) (Y i))/(Fintype.card κ : ℝ)) := by
  have hsmall : 2*(1/δ)*δ^2 ≤ 1 := by
    have he : 2*(1/δ)*δ^2 = 2*δ := by field_simp
    rw [he]
    linarith only [hδsmall]
  have h := independent_candidate_cutNorm row col w Y hw hwone (sq_nonneg δ) hY
    (one_div_pos.mpr hδ) hsmall
  have hM : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hM0 : (Fintype.card κ : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM)
  have hinv : 1/(Fintype.card κ : ℝ) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one hM)).mpr hM
  apply h.trans
  calc
    _ = δ*((2+1/(Fintype.card κ : ℝ))*Real.log 2+
        4*(∑ i, finiteExpectation (w i) (Y i))/(Fintype.card κ : ℝ)) := by
      field_simp
    _ ≤ _ := by
      gcongr
      linarith only [hinv]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RequiredSubsetTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical


theorem bernoulliSubsetMass_required_test (P A : Finset ℕ) (q : ℕ → ℝ)
    (hA : A ⊆ P) (F : Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, if A ⊆ S then bernoulliSubsetMass P q S*F S else 0) =
      (∏ p ∈ A, q p)*∑ R ∈ (P \ A).powerset,
        bernoulliSubsetMass (P \ A) q R*F (A ∪ R) := by
  rw [← sum_filter,mul_sum]
  apply sum_bij (fun S _ => S \ A)
  · intro S hS
    exact mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
  · intro S hS T hT he
    have hs := sdiff_union_of_subset (mem_filter.mp hS).2
    have ht := sdiff_union_of_subset (mem_filter.mp hT).2
    rw [he] at hs
    exact hs.symm.trans ht
  · intro R hR
    have hr := mem_powerset.mp hR
    refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
    ext p
    have hp : p ∈ R → p ∉ A := fun h => (mem_sdiff.mp (hr h)).2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  · intro S hS
    have has := (mem_filter.mp hS).2
    have he : (P \ A) \ (S \ A) = P \ S := by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (has h)⟩,fun h => hs h.1⟩
    have hu : A ∪ (S \ A) = S := union_sdiff_of_subset has
    rw [hu]
    unfold bernoulliSubsetMass
    rw [he,← prod_sdiff has]
    ring


theorem bernoulliSubsetMass_required_prefix_tail (P A Q : Finset ℕ) (q : ℕ → ℝ)
    (hA : A ⊆ P) (hAQ : A ⊆ Q) (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    (∑ S ∈ P.powerset, if A ⊆ S ∧ ((S ∩ Q).card : ℝ) ≤ r then
      bernoulliSubsetMass P q S else 0) ≤
      (∏ p ∈ A, q p)*Real.exp (t*(r-A.card)+
        (Real.exp (-t)-1)*∑ p ∈ (P \ A) ∩ Q, q p) := by
  have he : (∑ S ∈ P.powerset, if A ⊆ S ∧ ((S ∩ Q).card : ℝ) ≤ r then
      bernoulliSubsetMass P q S else 0) =
      (∏ p ∈ A, q p)*∑ R ∈ (P \ A).powerset,
        if ((R ∩ Q).card : ℝ) ≤ r-A.card then bernoulliSubsetMass (P \ A) q R else 0 := by
    calc
      _ = ∑ S ∈ P.powerset, if A ⊆ S then bernoulliSubsetMass P q S*
          (if ((S ∩ Q).card : ℝ) ≤ r then 1 else 0) else 0 := by
        apply sum_congr rfl
        intro S _
        split_ifs <;> simp_all
      _ = (∏ p ∈ A, q p)*∑ R ∈ (P \ A).powerset, bernoulliSubsetMass (P \ A) q R*
          (if (((A ∪ R) ∩ Q).card : ℝ) ≤ r then 1 else 0) :=
        bernoulliSubsetMass_required_test P A q hA _
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro R hR
        have hr := mem_powerset.mp hR
        have hd : Disjoint A (R ∩ Q) := by
          apply disjoint_left.mpr
          intro p hp hpR
          exact (mem_sdiff.mp (hr (mem_inter.mp hpR).1)).2 hp
        have hc : (((A ∪ R) ∩ Q).card : ℝ) = (A.card : ℝ)+(R ∩ Q).card := by
          rw [union_inter_distrib_right,inter_eq_left.mpr hAQ,card_union_of_disjoint hd,Nat.cast_add]
        rw [hc]
        have hh : (A.card : ℝ)+(R ∩ Q).card ≤ r ↔ ((R ∩ Q).card : ℝ) ≤ r-A.card := by
          constructor <;> intro hh <;> linarith
        simp only [hh,mul_ite,mul_one,mul_zero]
  rw [he]
  have htail := bernoulliSubsetMass_restricted_count_tail (P \ A) Q q (-t) (r-A.card)
    (fun p hp => hq p (mem_sdiff.mp hp).1)
  have hb : (∑ R ∈ (P \ A).powerset,
        if ((R ∩ Q).card : ℝ) ≤ r-A.card then bernoulliSubsetMass (P \ A) q R else 0) ≤
      Real.exp (t*(r-A.card)+(Real.exp (-t)-1)*∑ p ∈ (P \ A) ∩ Q, q p) := by
    refine le_trans ?_ (by simpa only [neg_neg] using htail)
    apply sum_le_sum
    intro R hR
    have hnon := bernoulliSubsetMass_nonneg (mem_powerset.mp hR)
      (fun p hp => hq p (mem_sdiff.mp hp).1)
    split_ifs with hc hs
    · exact le_rfl
    · exact False.elim (hs (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr ht)))
    · exact hnon
    · exact le_rfl
  exact mul_le_mul_of_nonneg_left hb (prod_nonneg (fun p hp => (hq p (hA hp)).1))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsetCountBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem subset_count_exp_sum (P : Finset ℕ) (t : ℝ) :
    (∑ A ∈ P.powerset, Real.exp (-t*(A.card : ℝ))) = (1+Real.exp (-t))^P.card := by
  have hh := Finset.prod_add (s := P) (f := fun _ => Real.exp (-t)) (g := fun _ => (1 : ℝ))
  simp only [prod_const,one_pow,mul_one] at hh
  calc
    _ = ∑ A ∈ P.powerset, (Real.exp (-t))^A.card := by
      apply sum_congr rfl
      intro A _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ = _ := by rw [← hh]; simp [add_comm]

theorem subset_count_exp_bound (P : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    ((P.powerset.filter (fun A => (A.card : ℝ) ≤ r)).card : ℝ) ≤
      Real.exp (t*r)*(1+Real.exp (-t))^P.card := by
  let I := P.powerset.filter (fun A => (A.card : ℝ) ≤ r)
  have he : (I.card : ℝ)*Real.exp (-t*r) ≤ (1+Real.exp (-t))^P.card := by
    calc
      _ = ∑ _A ∈ I, Real.exp (-t*r) := by simp
      _ ≤ ∑ A ∈ I, Real.exp (-t*(A.card : ℝ)) := by
        apply sum_le_sum
        intro A hA
        exact Real.exp_le_exp.mpr (by nlinarith [(mem_filter.mp hA).2])
      _ ≤ ∑ A ∈ P.powerset, Real.exp (-t*(A.card : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := subset_count_exp_sum P t
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (t*r)).le
  have hc : Real.exp (t*r)*Real.exp (-t*r) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_left_comm (Real.exp (t*r)) (I.card : ℝ),hc,mul_one] at hm
  exact hm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsetCardEntropy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem subset_exact_count_exp_bound (P : Finset ℕ) (k : ℕ) (t : ℝ) :
    ((P.powerset.filter (fun A => A.card = k)).card : ℝ) ≤
      Real.exp (t*k)*(1+Real.exp (-t))^P.card := by
  let I := P.powerset.filter (fun A => A.card = k)
  have he : (I.card : ℝ)*Real.exp (-t*k) ≤ (1+Real.exp (-t))^P.card := by
    calc
      _ = ∑ _A ∈ I, Real.exp (-t*k) := by simp
      _ = ∑ A ∈ I, Real.exp (-t*(A.card : ℝ)) := by
        apply sum_congr rfl
        intro A hA
        rw [(mem_filter.mp hA).2]
      _ ≤ ∑ A ∈ P.powerset, Real.exp (-t*(A.card : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := subset_count_exp_sum P t
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (t*k)).le
  have hc : Real.exp (t*k)*Real.exp (-t*k) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_left_comm (Real.exp (t*k)) (I.card : ℝ),hc,mul_one] at hm
  exact hm

theorem subset_exact_count_entropy (P : Finset ℕ) {k : ℕ} (hk : k ≤ P.card) :
    ((P.powerset.filter (fun A => A.card = k)).card : ℝ) ≤
      Real.exp ((P.card : ℝ)*Real.binEntropy ((k : ℝ)/P.card)) := by
  by_cases hk0 : k = 0
  · subst k
    have hf : P.powerset.filter (fun A => A.card = 0) = {∅} := by
      ext A
      simp only [mem_filter,mem_powerset,card_eq_zero,mem_singleton]
      exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact empty_subset _,h⟩⟩
    rw [hf]
    simp
  by_cases hkn : k = P.card
  · subst k
    have hf : P.powerset.filter (fun A => A.card = P.card) = {P} := by
      ext A
      simp only [mem_filter,mem_powerset,mem_singleton]
      exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,fun h => by subst A; simp⟩
    have hn : (P.card : ℝ) ≠ 0 := by exact_mod_cast hk0
    simp [hf,hn]
  have hn : 0 < P.card := lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hk
  have hnr : (0 : ℝ) < P.card := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hlt : (k : ℝ) < P.card := by exact_mod_cast lt_of_le_of_ne hk hkn
  let θ : ℝ := (k : ℝ)/P.card
  have hθ : 0 < θ := div_pos hkr hnr
  have hθ1 : θ < 1 := (div_lt_one hnr).mpr hlt
  let t := Real.log (1-θ)-Real.log θ
  have he : Real.exp (-t) = θ/(1-θ) := by
    dsimp [t]
    rw [neg_sub,Real.exp_sub,Real.exp_log hθ,Real.exp_log (by linarith)]
  have hb : 1+Real.exp (-t) = (1-θ)⁻¹ := by
    rw [he]
    field_simp [ne_of_gt (show 0 < 1-θ by linarith)]
    ring
  have hlog : Real.log (1+Real.exp (-t)) = -Real.log (1-θ) := by rw [hb,Real.log_inv]
  have hp : (1+Real.exp (-t))^P.card =
      Real.exp ((P.card : ℝ)*Real.log (1+Real.exp (-t))) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  refine (subset_exact_count_exp_bound P k t).trans_eq ?_
  rw [hp,← Real.exp_add,hlog]
  congr 1
  have hθn : θ*(P.card : ℝ) = k := div_mul_cancel₀ _ hnr.ne'
  change _ = (P.card : ℝ)*Real.binEntropy θ
  simp only [Real.binEntropy,Real.log_inv,t]
  rw [← hθn]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ColumnResponseMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem siteRowSquareMass_mono (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (E F : ι → ι → A → A → ℝ)
    (hEF : ∀ i j a b, (E i j a b)^2 ≤ (F i j a b)^2) (i : ι) :
    siteRowSquareMass p E i ≤ siteRowSquareMass p F i := by
  apply finiteExpectation_mono _ (hp i)
  intro a
  apply sum_le_sum
  intro j _
  exact finiteExpectation_mono _ (hp j) (fun b => hEF i j a b)

theorem siteColumnResponse_mean_le (p : ι → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E : ι → ι → A → A → ℝ)
    (hsym : ∀ i j a b, E i j a b = E j i b a)
    (hdiag : ∀ i a, E i i a a = 0)
    (g : ι → A → ℝ) (hg : ∀ i a, |g i a| ≤ 1) (C q : ℝ)
    (htest : ∀ h : ι → A → ℝ, (∀ i a, |h i a| ≤ 1) → siteTestMean p E g h ≤ C)
    (hsquare : ∀ i, siteRowSquareMass p E i ≤ q) :
    finiteExpectation (siteProductMass p) (siteColumnResponse E g) ≤
      C + (Fintype.card ι : ℝ) * Real.sqrt q := by
  let K := fun i j a b => E j i b a * g j b
  have hKd : ∀ i a, K i i a a = 0 := by intro i a; simp [K,hdiag]
  have hKsq : ∀ i, siteRowSquareMass p K i ≤ q := by
    intro i
    refine (siteRowSquareMass_mono p hp K E ?_ i).trans (hsquare i)
    intro k j a b
    have hb : |K k j a b| ≤ |E k j a b| := by
      simp only [K,abs_mul]
      calc
        _ ≤ |E j k b a| * 1 := mul_le_mul_of_nonneg_left (hg j b) (abs_nonneg _)
        _ = _ := by rw [mul_one,hsym j k b a]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hb
  have hKt : ∀ h : ι → A → ℝ, (∀ i a, |h i a| ≤ 1) →
      finiteExpectation (siteProductMass p)
        (fun x => ∑ k, siteRowSum K k x*h k (x k)) ≤ C := by
    intro h hh
    convert htest h hh using 1
    congr 1
    funext x
    simp only [siteRowSum,K,sum_mul]
    rw [sum_comm]
  have hb := siteRow_total_abs_of_tests p hp hpone K hKd C hKt
  change finiteExpectation (siteProductMass p) (siteColumnResponse E g) ≤ _ at hb
  refine hb.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _i : ι, Real.sqrt q := sum_le_sum fun i _ => Real.sqrt_le_sqrt (hKsq i)
    _ = _ := by simp

end JointDickman

end OAI

end
