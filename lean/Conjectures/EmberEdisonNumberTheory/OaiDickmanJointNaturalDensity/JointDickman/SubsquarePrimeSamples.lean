import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinCounts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeTupleBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinMarginalMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.OscillatoryThetaError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquareKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeBinPartition.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem primeBin_disjoint {x : ℝ} (hx : 1 ≤ x) {J k l : ℕ}
    (hJ : 0 < J) (hkl : k < l) : Disjoint (primeBin x J k) (primeBin x J l) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_primeBin_iff (zero_le_one.trans hx) J k p).mp hp
  have hq' := (mem_primeBin_iff (zero_le_one.trans hx) J l p).mp hq
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have he : ((k : ℝ)+1)/J ≤ (l : ℝ)/J := by
    apply div_le_div_of_nonneg_right _ hJr.le
    exact_mod_cast (Nat.succ_le_iff.mpr hkl)
  have hb := Real.rpow_le_rpow_of_exponent_le hx he
  exact (not_lt_of_ge (hp'.2.2.trans hb)) hq'.2.1

theorem largePrime_has_unique_bin {x : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    {p : ℕ} (hp : p ∈ largePrimeSet x (x^((1 : ℝ)/J))) :
    ∃! i : Fin (J-1), p ∈ primeBin x J (i.val+1) := by
  obtain ⟨hp,hlo⟩ := mem_filter.mp hp
  obtain ⟨hpx,hprime⟩ := Nat.mem_primesLE.mp hp
  have hpx' : (p : ℝ) ≤ x := (Nat.le_floor_iff (zero_le_one.trans hx)).mp hpx
  obtain ⟨k,hk,hpk⟩ := exists_higher_primeBin (zero_le_one.trans hx) (by omega : 0 < J)
    (by omega : 1 ≤ J) hprime (by simpa only [Nat.cast_one] using hlo) hpx'
  have hkl := mem_Ico.mp hk
  let i : Fin (J-1) := ⟨k-1,by omega⟩
  have hik : i.val+1 = k := by dsimp [i]; omega
  refine ⟨i,by simpa only [hik] using hpk,?_⟩
  intro j hj
  by_contra hji
  have hv : j.val ≠ i.val := fun he => hji (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact (disjoint_left.mp (primeBin_disjoint hx (by omega : 0 < J) (by omega : j.val+1 < k))) hj hpk
  · exact (disjoint_left.mp (primeBin_disjoint hx (by omega : 0 < J) (by omega : k < j.val+1))) hpk hj

noncomputable def primeBinWeight (J : ℕ) (z : Fin (J-1) → ℝ) (x : ℝ) (p : ℕ) : ℝ := by
  classical
  exact ∏ i, if p ∈ primeBin x J (i.val+1) then z i else 1

theorem primeBinWeight_mem_Icc (J : ℕ) (z : Fin (J-1) → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) (p : ℕ) :
    primeBinWeight J z x p ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold primeBinWeight
  constructor
  · apply prod_nonneg
    intro i hi
    split_ifs
    · exact (hz i).1
    · exact zero_le_one
  · apply prod_le_one₀
    · intro i hi
      split_ifs
      · exact (hz i).1
      · exact zero_le_one
    · intro i hi
      split_ifs
      · exact (hz i).2
      · exact le_rfl

theorem primeBinWeight_sub_one {x : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) {p : ℕ} (hp : p ∈ largePrimeSet x (x^((1 : ℝ)/J))) :
    primeBinWeight J z x p - 1 =
      ∑ i : Fin (J-1), if p ∈ primeBin x J (i.val+1) then z i-1 else 0 := by
  classical
  obtain ⟨i,hi,huniq⟩ := largePrime_has_unique_bin hx hJ hp
  have hnot (j : Fin (J-1)) (hji : j ≠ i) : p ∉ primeBin x J (j.val+1) :=
    fun hj => hji (huniq j hj)
  have hpw : primeBinWeight J z x p = z i := by
    unfold primeBinWeight
    rw [prod_eq_single i]
    · simp [hi]
    · intro j hj hji
      simp [hnot j hji]
    · simp
  rw [hpw, sum_eq_single i]
  · simp [hi]
  · intro j hj hji
    simp [hnot j hji]
  · simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RepeatedPrimeDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def repeatedPrimeExceptions (Q : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (fun n => ∃ p ∈ Q, p^2 ∣ n)

theorem repeatedPrimeExceptions_card_le (Q : Finset ℕ) (N : ℕ) :
    (repeatedPrimeExceptions Q N).card ≤ ∑ p ∈ Q, N / p^2 := by
  classical
  have heq : repeatedPrimeExceptions Q N =
      Q.biUnion (fun p => (Ioc 0 N).filter (fun n => p^2 ∣ n)) := by
    ext n
    simp only [repeatedPrimeExceptions,mem_filter,mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ p ∈ Q, ((Ioc 0 N).filter (fun n => p^2 ∣ n)).card := card_biUnion_le
    _ = _ := by simp only [Nat.Ioc_filter_dvd_card_eq_div]

theorem repeatedPrimeExceptions_bound (Q : Finset ℕ) (N : ℕ)
    {K : ℕ} (hK : K ≠ 0) (hQ : ∀ p ∈ Q, K < p) :
    ((repeatedPrimeExceptions Q N).card : ℝ) ≤ (N : ℝ)/K := by
  have hcard : ((repeatedPrimeExceptions Q N).card : ℝ) ≤
      ∑ p ∈ Q, ((N / p^2 : ℕ) : ℝ) := by
    exact_mod_cast repeatedPrimeExceptions_card_le Q N
  calc
    _ ≤ ∑ p ∈ Q, ((N / p^2 : ℕ) : ℝ) := hcard
    _ ≤ ∑ p ∈ Q, (N : ℝ)/(p : ℝ)^2 := by
      apply sum_le_sum
      intro p _
      exact_mod_cast (Nat.cast_div_le (m := N) (n := p^2) :
        ((N / p^2 : ℕ) : ℝ) ≤ (N : ℝ)/(p^2 : ℕ))
    _ = (N : ℝ) * ∑ p ∈ Q, 1/(p : ℝ)^2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ (N : ℝ) * (1/K) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail Q hK hQ) (Nat.cast_nonneg N)
    _ = _ := by ring

noncomputable def distinctBinCount (E : Finset ℕ) (n : ℕ) : ℕ := by
  classical
  exact (E.filter (fun p => p ∣ n)).card

theorem binCount_eq_distinct_of_no_squares (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ p ∈ E, ¬p^2 ∣ n) : binCount E n = distinctBinCount E n := by
  classical
  simp only [binCount,distinctBinCount,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    have hlo := (hE p hp).factorization_pos_of_dvd hn hd
    have hhi : ¬2 ≤ n.factorization p := by
      intro h
      exact hsq p hp (((hE p hp).pow_dvd_iff_le_factorization hn).mpr h)
    omega
  · rw [ite_eq_right hd]
    exact Nat.factorization_eq_zero_of_not_dvd hd

noncomputable def allLargeBinPrimes (J : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Ioc ⌊x^((1 : ℝ)/J)⌋₊ ⌊x⌋₊).filter Nat.Prime

theorem repeatedLargeBinPrimes_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      ((repeatedPrimeExceptions (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/(A*x))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x^((1 : ℝ)/J)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hK := tendsto_nat_floor_atTop.comp hpow
  have hKr : Tendsto (fun x : ℝ => (⌊x^((1 : ℝ)/J)⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hlim : Tendsto (fun x : ℝ => 1/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hKr
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le (by linarith))
  filter_upwards [hK.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1 : ℝ)] with x hKx hx
  change 1 ≤ ⌊x^((1 : ℝ)/J)⌋₊ at hKx
  have hxA : 0 < A*x := mul_pos hA (by linarith)
  have hbound := repeatedPrimeExceptions_bound (allLargeBinPrimes J x) ⌊A*x⌋₊
    (by omega : ⌊x^((1 : ℝ)/J)⌋₊ ≠ 0)
    (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
  calc
    _ ≤ ((⌊A*x⌋₊ : ℝ)/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ))/(A*x) :=
      div_le_div_of_nonneg_right hbound hxA.le
    _ ≤ ((A*x)/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ))/(A*x) := by
      gcongr
      exact Nat.floor_le hxA.le
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/BoundedPrimeSubsets.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem bounded_largePrimeSubsets_eventually (J : ℕ) (hJ : 0 < J) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ D ∈ boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊,
      D.card ≤ J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hroot := (tendsto_rpow_atTop (div_pos zero_lt_one hJr)).eventually
    (eventually_gt_atTop A)
  filter_upwards [hroot,eventually_gt_atTop (1 : ℝ)] with x hxA hx D hD
  obtain ⟨hDP,hDN⟩ := mem_filter.mp hD
  have hDP := mem_powerset.mp hDP
  let q : ℝ := x^((1 : ℝ)/J)
  have hq : 1 ≤ q := Real.one_le_rpow hx.le (by positivity)
  have hpow : q^D.card ≤ (∏ p ∈ D, p : ℕ) := by
    rw [← prod_const]
    push_cast
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    have hl := (mem_Ioc.mp (mem_filter.mp (hDP hp)).1).1
    exact (Nat.lt_of_floor_lt hl).le
  have hN : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ A*x := by
    have hn : 0 < ⌊A*x⌋₊ := by
      have hp : 0 < ∏ p ∈ D, p := prod_pos (fun p hp =>
        (mem_filter.mp (hDP hp)).2.pos)
      omega
    exact (by exact_mod_cast hDN : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (⌊A*x⌋₊ : ℝ)).trans
      (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hn)))
  have hqJ : q^J = x := by
    simpa only [q,one_div] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ x) (by omega : J ≠ 0)
  by_contra hcard
  have hmon := pow_le_pow_right₀ hq (show J+1 ≤ D.card by omega)
  have hbig : A*x < q^(J+1) := by
    rw [pow_succ,hqJ]
    dsimp [q] at hxA ⊢
    nlinarith
  linarith

theorem generating_coefficient_le_one (z : ℕ → ℝ) (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    (D : Finset ℕ) : |∏ p ∈ D, (z p-1)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p _ => by
    rw [abs_le]
    constructor <;> linarith [(hz p).1,(hz p).2])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DistinctBinDistribution.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem primeBin_subset_allLarge {J k : ℕ} {x : ℝ} (hJ : 0 < J)
    (hk : 0 < k) (hkJ : k < J) (hx : 1 ≤ x) :
    primeBin x J k ⊆ allLargeBinPrimes J x := by
  intro p hp
  obtain ⟨hpp,hlo,hhi⟩ := (mem_primeBin_iff (by linarith) J k p).mp hp
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hl : x^((1 : ℝ)/J) ≤ x^((k : ℝ)/J) :=
    Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) hJr.le)
  have hu : x^(((k : ℝ)+1)/J) ≤ x := by
    have he : ((k : ℝ)+1)/J ≤ 1 := (div_le_one hJr).mpr (by exact_mod_cast hkJ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx he
  exact mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(Nat.floor_lt (Real.rpow_nonneg (by linarith) _)).mpr (hl.trans_lt hlo),
      (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (hhi.trans hu)⟩,hpp⟩

noncomputable def distinctBinVector (J : ℕ) (x : ℝ) (n : ℕ) : BinCountState J :=
  fun i => ⟨min (distinctBinCount (primeBin x J (i.val+1)) n) J,
    (min_le_right _ _).trans_lt (Nat.lt_succ_self J)⟩

theorem canonical_eq_distinctBinVector {J n : ℕ} {x : ℝ} (hJ : 0 < J)
    (hx : 1 ≤ x) (hn : n ≠ 0)
    (hsq : ∀ p ∈ allLargeBinPrimes J x, ¬p^2 ∣ n) :
    canonicalBinVector J x n = distinctBinVector J x n := by
  funext i
  apply Fin.ext
  change min (binCount (primeBin x J (i.val+1)) n) J = _
  have hs : ∀ p ∈ primeBin x J (i.val+1), ¬p^2 ∣ n := by
    intro p hp
    exact hsq p (primeBin_subset_allLarge hJ (by omega) (by have := i.isLt; omega) hx hp)
  rw [binCount_eq_distinct_of_no_squares _
    (fun p hp => ((mem_primeBin_iff (by linarith) _ _ _).mp hp).1) hn hs]
  rfl

open Classical in
theorem state_count_difference_bound {G : Type*} (S B : Finset ℕ)
    (u v : ℕ → G) (r : G) (heq : ∀ n ∈ S, n ∉ B → u n = v n) :
    |(((S.filter (fun n => u n = r)).card : ℝ) -
      ((S.filter (fun n => v n = r)).card : ℝ))| ≤ (B.card : ℝ) := by
  classical
  have hc (f : ℕ → G) : ((S.filter (fun n => f n = r)).card : ℝ) =
      ∑ n ∈ S, if f n = r then (1 : ℝ) else 0 := by simp
  rw [hc u,hc v,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S, |(if u n = r then (1 : ℝ) else 0) -
        (if v n = r then 1 else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, if n ∈ B then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hB : n ∈ B
      · simp only [hB,ite_true]
        split_ifs <;> norm_num
      · rw [heq n hn hB]
        simp [hB]
    _ = ((S ∩ B).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card inter_subset_right

noncomputable def distinctBinStateDensity (J : ℕ) (A x : ℝ) (r : BinCountState J) : ℝ :=
  (((Ioc 0 ⌊A*x⌋₊).filter (fun n => distinctBinVector J x n = r)).card : ℝ)/(A*x)

theorem binStateDensity_sub_distinct_tendsto {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) (r : BinCountState J) :
    Tendsto (fun x : ℝ => binStateDensity J A x r - distinctBinStateDensity J A x r)
      atTop (𝓝 0) := by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (repeatedLargeBinPrimes_tendsto_zero hJ hA)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hden : 0 < A*x := mul_pos hA (by linarith)
  have hc := state_count_difference_bound (Ioc 0 ⌊A*x⌋₊)
    (repeatedPrimeExceptions (allLargeBinPrimes J x) ⌊A*x⌋₊)
    (canonicalBinVector J x) (distinctBinVector J x) r (by
      intro n hn hnot
      apply canonical_eq_distinctBinVector hJ hx (by have := (mem_Ioc.mp hn).1; omega)
      intro p hp hd
      exact hnot (mem_filter.mpr ⟨hn,⟨p,hp,hd⟩⟩))
  simp only [binStateDensity,distinctBinStateDensity,← sub_div,Real.norm_eq_abs,
    abs_div,abs_of_pos hden]
  convert div_le_div_of_nonneg_right hc hden.le using 1
  congr 6

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DistinctBinGenerating.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem distinctBinCount_le_binCount (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime)
    {n : ℕ} (hn : n ≠ 0) : distinctBinCount E n ≤ binCount E n := by
  classical
  have he : distinctBinCount E n = ∑ p ∈ E, if p ∣ n then 1 else 0 := by
    simp [distinctBinCount]
  rw [he, binCount]
  apply sum_le_sum
  intro p hp
  split_ifs with hpn
  · exact (hE p hp).factorization_pos_of_dvd hn hpn
  · exact Nat.zero_le _

theorem distinctBinVector_val {J : ℕ} (hJ : 0 < J) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A*x →
      ∀ i : Fin (J-1), (distinctBinVector J x n i).val =
        distinctBinCount (primeBin x J (i.val+1)) n := by
  filter_upwards [primeBin_count_eventually_le J hJ A, eventually_ge_atTop (0 : ℝ)] with x hx hx0 n hn hnx i
  apply min_eq_left
  exact (distinctBinCount_le_binCount _
    (fun p hp => ((mem_primeBin_iff hx0 _ _ _).mp hp).1) (by omega)).trans
    (hx _ (by omega) n hn hnx)

noncomputable def distinctBinGeneratingAverage (J : ℕ) (z : Fin (J-1) → ℝ) (A x : ℝ) : ℝ :=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊, ∏ i, z i^(distinctBinVector J x n i).val)/(A*x)

theorem binStateGeneratingAverage_states (J : ℕ) (z : Fin (J-1) → ℝ) (A x : ℝ) :
    binStateGeneratingAverage J z A x =
      ∑ r : BinCountState J, binStateDensity J A x r * ∏ i, z i^(r i).val := by
  rw [binStateGeneratingAverage, finite_state_sum (Ioc 0 ⌊A*x⌋₊) (canonicalBinVector J x)
    (fun r : BinCountState J => ∏ i, z i^(r i).val)]
  simp only [sum_div, binStateDensity]
  apply sum_congr rfl
  intros
  ring

theorem distinctBinGeneratingAverage_states (J : ℕ) (z : Fin (J-1) → ℝ) (A x : ℝ) :
    distinctBinGeneratingAverage J z A x =
      ∑ r : BinCountState J, distinctBinStateDensity J A x r * ∏ i, z i^(r i).val := by
  rw [distinctBinGeneratingAverage, finite_state_sum (Ioc 0 ⌊A*x⌋₊) (distinctBinVector J x)
    (fun r : BinCountState J => ∏ i, z i^(r i).val)]
  simp only [sum_div, distinctBinStateDensity]
  apply sum_congr rfl
  intros
  ring

theorem binGenerating_sub_distinct_tendsto {J : ℕ} (hJ : 0 < J)
    (z : Fin (J-1) → ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x => binStateGeneratingAverage J z A x - distinctBinGeneratingAverage J z A x)
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum univ (fun r _ =>
    (binStateDensity_sub_distinct_tendsto hJ hA r).mul_const (∏ i, z i^(r i).val))
  simpa only [binStateGeneratingAverage_states, distinctBinGeneratingAverage_states,
    ← sum_sub_distrib, ← sub_mul, zero_mul, sum_const_zero] using ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeBinProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem generating_product_bins {ι : Type*} [Fintype ι] (P : Finset ℕ)
    (E : ι → Finset ℕ) (hE : ∀ i, E i ⊆ P) (z : ι → ℝ) (n : ℕ) :
    (∏ p ∈ P, if p ∣ n then ∏ i, (if p ∈ E i then z i else 1) else 1) =
      ∏ i, z i ^ distinctBinCount (E i) n := by
  classical
  calc
    _ = ∏ p ∈ P, ∏ i, if p ∈ E i ∧ p ∣ n then z i else 1 := by
      apply prod_congr rfl
      intro p hp
      by_cases hpn : p ∣ n <;> simp [hpn]
    _ = ∏ i, ∏ p ∈ P, if p ∈ E i ∧ p ∣ n then z i else 1 := prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      rw [← prod_filter]
      have he : P.filter (fun p => p ∈ E i ∧ p ∣ n) = (E i).filter (fun p => p ∣ n) := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hE i h.1,h⟩⟩
      rw [he]
      exact prod_const _

theorem primeBin_subset_largePrimeSet {x : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    (i : Fin (J-1)) : primeBin x J (i.val+1) ⊆ largePrimeSet x (x^((1 : ℝ)/J)) := by
  intro p hp
  obtain ⟨hprime,hpl,hpu⟩ := (mem_primeBin_iff (zero_le_one.trans hx) J (i.val+1) p).mp hp
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hl : (1 : ℝ)/J ≤ ((i.val+1 : ℕ) : ℝ)/J := by
    apply div_le_div_of_nonneg_right _ hJr.le
    exact_mod_cast (show 1 ≤ i.val+1 by omega)
  have hu : (((i.val+1 : ℕ) : ℝ)+1)/J ≤ 1 := by
    apply (div_le_one hJr).mpr
    have hi := i.isLt
    exact_mod_cast (show i.val+1+1 ≤ J by omega)
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,hprime⟩, ?_⟩
  · apply Nat.le_floor
    exact hpu.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hu)
  · exact (Real.rpow_le_rpow_of_exponent_le hx hl).trans_lt hpl

theorem primeBin_generating_product {x : ℝ} (hx : 1 ≤ x) {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) (n : ℕ) :
    (∏ p ∈ largePrimeSet x (x^((1 : ℝ)/J)), if p ∣ n then primeBinWeight J z x p else 1) =
      ∏ i : Fin (J-1), z i ^ distinctBinCount (primeBin x J (i.val+1)) n :=
  generating_product_bins _ _ (primeBin_subset_largePrimeSet hx hJ) z n

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeMomentNormalized.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical

theorem fixed_prime_moment_large_bound (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, Real.exp 1 ≤ a → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ U : Finset ℝ,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, |t| ≤ a^r) → ∀ V : ℝ, 0 < V →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ) ≤ C*(Real.log a)^2/V^(2*r) := by
  obtain ⟨D,hD,hmass⟩ := prime_reciprocal_square_mass
  let C := 8*Real.exp 1*(2+(3:ℝ)^r)*(2+9*(r:ℝ)^2)*(r.factorial:ℝ)*D^r
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha Q hQ f hf U hsep hU V hV hlarge
  have ha1 : 1 ≤ a := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans ha
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  let M := ⌈2*a⌉₊
  have hMlo : 2*a ≤ (M:ℝ) := Nat.le_ceil _
  have hMhi : (M:ℝ) ≤ 3*a := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*a by positivity)
    dsimp [M]
    linarith
  have hM0 : 0 < (M:ℝ) := by linarith
  have hcoeff : (∑ p ∈ Q, ‖f p/(p:ℂ)‖^2) ≤ D/a := by
    calc
      _ ≤ ∑ p ∈ Q, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        rw [norm_div,Complex.norm_natCast,div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hf p (hQ p hp).1.pos,norm_nonneg (f p)]
      _ ≤ D/(a*Real.log a) := hmass a ha2 Q hQ
      _ ≤ D/a := div_le_div_of_nonneg_left hD.le ha0 (by nlinarith)
  have hbound := mrt_prime_large_values Q (fun p => f p/(p:ℂ)) M r
    (fun p hp => (hQ p hp).1)
    (fun p hp => by exact_mod_cast (hQ p hp).2.2.trans hMlo) U
    (show 0 ≤ a^r by positivity) hV hU hsep hlarge
  have hpow : ((M^r:ℕ):ℝ) ≤ (3:ℝ)^r*a^r := by
    simpa only [Nat.cast_pow,mul_pow] using pow_le_pow_left₀ hM0.le hMhi r
  have hfirst : a^r+1+((M^r:ℕ):ℝ) ≤ (2+(3:ℝ)^r)*a^r := by
    have hh : 1 ≤ a^r := one_le_pow₀ ha1
    nlinarith
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by linarith)
  have hlogMu : Real.log (M:ℝ) ≤ 3*Real.log a := by
    have hh := Real.log_le_log hM0 hMhi
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) ha0.ne'] at hh
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith
  have hsecond : 2+(Real.log ((M^r:ℕ):ℝ))^2 ≤ (2+9*(r:ℝ)^2)*(Real.log a)^2 := by
    rw [Nat.cast_pow,Real.log_pow]
    have hp := pow_le_pow_left₀ hlogM hlogMu 2
    have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (r:ℝ))
    nlinarith [sq_nonneg (Real.log a-1),sq_nonneg (r:ℝ)]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hV.le _)
  calc
    _ ≤ (8*Real.exp 1*((2+(3:ℝ)^r)*a^r)*
        ((2+9*(r:ℝ)^2)*(Real.log a)^2)*(r.factorial:ℝ))*(D/a)^r := by
      gcongr
    _ = C*(Real.log a)^2 := by
      dsimp [C]
      rw [div_pow]
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SubsquarePrimeSamples.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem subsquare_prime_samples : ∀ᶠ X : ℝ in atTop,
    ∀ (M r : ℕ), 2 ≤ M → (M:ℝ)^r ≤ X → X ≤ (M:ℝ)^(r+1) →
      (M:ℝ) ≤ X^(1/100:ℝ) →
      ∀ (P : Finset ℕ) (a : ℕ → ℂ), (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ M) →
      ∀ (T V : ℝ), 0 ≤ T → T ≤ X → 0 < V →
      (r:ℝ)*(∑ p ∈ P, ‖a p‖^2) ≤ (M:ℝ)^(-5/8:ℝ)*V^2 →
      ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ T) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  have hlim : Tendsto (fun X : ℝ => 72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))
      atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 2 (by norm_num : (0:ℝ)<17/480)).const_mul
      (72*Real.exp 1)
    simpa only [Real.rpow_ofNat,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with X hX hbudget
  intro M r hM hMX hXM hscale P a hP ha T V hT hTX hV hmass U hU hsep hlarge
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hX
  have hlog : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hp1 : 1 ≤ (M:ℝ)^r := one_le_pow₀ hM1
  have hlogM : 0 ≤ Real.log ((M:ℝ)^r) := Real.log_nonneg hp1
  have hlogMX : Real.log ((M:ℝ)^r) ≤ Real.log X :=
    Real.log_le_log (by positivity) hMX
  have hs : 2+(Real.log ((M:ℝ)^r))^2 ≤ 3*(Real.log X)^2 := by
    nlinarith [pow_le_pow_left₀ hlogM hlogMX 2]
  have hquot : X/(M:ℝ) ≤ (M:ℝ)^r := by
    apply (div_le_iff₀ hM0).mpr
    simpa only [pow_succ] using hXM
  have hdecay : ((M:ℝ)^(-5/8:ℝ))^r ≤ X^(-99/160:ℝ) := by
    rw [Real.rpow_pow_comm hM0.le]
    calc
      _ ≤ (X/(M:ℝ))^(-5/8:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquot (by norm_num)
      _ = X^(-5/8:ℝ)*(M:ℝ)^(5/8:ℝ) := by
        rw [Real.div_rpow hX0.le hM0.le,div_eq_mul_inv,← Real.rpow_neg hM0.le]
        norm_num
      _ ≤ X^(-5/8:ℝ)*(X^(1/100:ℝ))^(5/8:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hscale (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_mul hX0.le,← Real.rpow_add hX0]; norm_num
  have hh := mrt_prime_large_values_geometric P a M r hP ha U hT hV hmass hU hsep hlarge
  simp only [Nat.cast_pow] at hh
  apply hh.trans
  calc
    _ ≤ (8*Real.exp 1*(3*X)*(3*(Real.log X)^2))*X^(-99/160:ℝ) := by
      gcongr
      linarith
    _ = (72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))*X^(5/12:ℝ) := by
      have hd : (72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ)) =
          (72*Real.exp 1*(Real.log X)^2)*X^(-17/480:ℝ) := by
        rw [show (-17/480:ℝ)= -(17/480:ℝ) by ring,Real.rpow_neg hX0.le]
        rfl
      rw [hd]
      have he : X*X^(-99/160:ℝ)=X^(-17/480:ℝ)*X^(5/12:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
        norm_num
      linear_combination (norm := ring_nf) (72*Real.exp 1*(Real.log X)^2)*he
    _ ≤ X^(5/12:ℝ) := mul_le_of_le_one_left (by positivity) hbudget

end JointDickman

end OAI

end
