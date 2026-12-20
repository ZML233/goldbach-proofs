import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteProductTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsquarePrimeSamples
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquareKernel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePresencePhase.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

noncomputable def primePresence (P : Finset ℕ) (z : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∏ p ∈ P, if p ∣ n then z p else 1

theorem primePresence_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (n : ℕ) :
    primePresence P z n = ∑ D ∈ P.powerset,
      if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, (z p-1) else 0 := by
  classical
  have he (p : ℕ) : (if p ∣ n then z p else 1) =
      1 + (if p ∣ n then z p-1 else 0) := by split_ifs <;> simp
  simp_rw [primePresence,he]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]

theorem sum_Icc_dvd_reindex {M : Type*} [AddCommMonoid M]
    {d : ℕ} (hd : 0 < d) (N : ℕ) (F : ℕ → M) :
    (∑ n ∈ Icc 1 N, if d ∣ n then F n else 0) =
      ∑ m ∈ Icc 1 (N/d), F (d*m) := by
  classical
  rw [← sum_filter]
  apply sum_bij (fun n _ => n/d)
  · intro n hn
    obtain ⟨hn,hdn⟩ := mem_filter.mp hn
    have hp : 0 < n := (mem_Icc.mp hn).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdn) hd,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro n hn m hm he
    have hdn := (mem_filter.mp hn).2
    have hdm := (mem_filter.mp hm).2
    simpa only [Nat.mul_div_cancel' hdn,Nat.mul_div_cancel' hdm] using congrArg (d*·) he
  · intro m hm
    obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
    refine ⟨d*m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmN⟩,
      dvd_mul_right d m⟩,Nat.mul_div_cancel_left m hd⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem primePresence_phase_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    halaszPhaseMean (primePresence P z) t N =
      ∑ D ∈ boundedPrimeSubsets P N,
        (∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m := by
  classical
  have he : halaszPhaseMean (primePresence P z) t N =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m := by
    simp only [halaszPhaseMean,primePresence_expansion P hP z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D hD
    have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp => (hP p (mem_powerset.mp hD hp)).pos)
    have hi : (∑ n ∈ Icc 1 N,
        (if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, (z p-1) else 0)*halaszPowerPhase t n) =
        ∑ n ∈ Icc 1 N, if (∏ p ∈ D, p) ∣ n then
          (∏ p ∈ D, (z p-1))*halaszPowerPhase t n else 0 := by
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hi,sum_Icc_dvd_reindex hd,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [Nat.cast_mul,halasz_power_phase_mul t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast (mem_Icc.mp hm).1),Nat.cast_prod,mul_assoc]
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro D hDP hD
  have hd : N < ∏ p ∈ D, p := by
    exact lt_of_not_ge (fun h => hD (mem_filter.mpr ⟨hDP,h⟩))
  simp only [Nat.div_eq_of_lt hd,show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,mul_zero]

lemma power_phase_sum_bound (t : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    ‖∑ m ∈ Icc 1 ⌊x⌋₊, halaszPowerPhase t m‖ ≤
      2*x/(1+|t|)+9*(1+|t|) := by
  have he := halasz_power_phase_sum_real t x hx
  have hm : ‖(x:ℂ)*halaszPowerPhase t x/(1+(-t:ℂ)*Complex.I)‖ ≤ 2*x/(1+|t|) := by
    rw [mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    calc
      _ ≤ x*(2/(1+|t|)) := mul_le_mul_of_nonneg_left (halasz_phase_factor_decay t x) hx
      _ = _ := by ring
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add he hm).trans_eq (add_comm _ _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePresenceBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

lemma prime_presence_coefficient_mass (P : Finset ℕ) (z : ℕ → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) :
    (∑ D ∈ P.powerset, ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))) ≤
      Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) := by
  have he : (∑ D ∈ P.powerset, ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))) =
      ∏ p ∈ P, (1+‖z p-1‖/(p:ℝ)) := by
    simp_rw [norm_prod,← prod_div_distrib]
    exact (prod_one_add _).symm
  rw [he]
  apply (prod_one_add_le_exp_sum P (fun p => ‖z p-1‖/(p:ℝ))
    (fun p _ => by positivity)).trans
  apply Real.exp_le_exp.mpr
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hb : ‖z p-1‖ ≤ 2 := by
    have hh := norm_sub_le (z p) 1
    norm_num only [norm_one] at hh
    linarith [hz p hp]
  simpa only [mul_one_div] using div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)

lemma prime_presence_coefficient_bound (P D : Finset ℕ) (hDP : D ⊆ P)
    (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) {J : ℕ} (hD : D.card ≤ J) :
    ‖∏ p ∈ D, (z p-1)‖ ≤ (2:ℝ)^J := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ D, (2:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
      intro p hp
      have hh := norm_sub_le (z p) 1
      norm_num only [norm_one] at hh
      linarith [hz p (hDP hp)])
    _ = (2:ℝ)^D.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hD

lemma power_phase_divisor_bound (t : ℝ) (N d : ℕ) (hd : 0 < d)
    {Y : ℝ} (hY : 0 ≤ Y) :
    ‖∑ m ∈ Icc 1 (N/d), halaszPowerPhase t m‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)/(d:ℝ) +
        if Y < (d:ℝ) then (N:ℝ)/d else 0 := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < 1+|t| := by positivity
  have hA : 0 ≤ 2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y := by positivity
  by_cases hs : (d:ℝ) ≤ Y
  · rw [ite_eq_right (not_lt_of_ge hs),add_zero]
    have hb := power_phase_sum_bound t ((N:ℝ)/d) (by positivity)
    rw [Nat.floor_div_eq_div] at hb
    apply hb.trans
    have hq : 1 ≤ Y/(d:ℝ) := (le_div_iff₀ hd0).mpr (by simpa using hs)
    calc
      _ ≤ 2*((N:ℝ)/d)/(1+|t|)+9*(1+|t|)*(Y/d) := by
        nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 9*(1+|t|) by positivity)]
      _ = _ := by ring
  · rw [ite_eq_left (lt_of_not_ge hs)]
    have hb : ‖∑ m ∈ Icc 1 (N/d), halaszPowerPhase t m‖ ≤ (N:ℝ)/d := by
      calc
        _ ≤ ∑ m ∈ Icc 1 (N/d), ‖halaszPowerPhase t m‖ := norm_sum_le _ _
        _ = (N/d:ℕ) := by simp
        _ ≤ _ := Nat.cast_div_le
    exact hb.trans (le_add_of_nonneg_left (div_nonneg hA hd0.le))


theorem primePresence_phase_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) (t : ℝ) (N J : ℕ)
    {Y : ℝ} (hY : 0 ≤ Y)
    (hcard : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J) :
    ‖halaszPhaseMean (primePresence P z) t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) +
        (N:ℝ)*2^J*primeSubsetTail P Y N := by
  classical
  let A := 2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := boundedPrimeSubsets P N
  let w (D : Finset ℕ) := ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))
  have hterm (D : Finset ℕ) (hD : D ∈ B) :
      ‖(∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
        ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m‖ ≤
      A*w D+(if Y < ∏ p ∈ D, (p:ℝ) then (N:ℝ)*w D else 0) := by
    have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp =>
      (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)).pos)
    have hb := mul_le_mul_of_nonneg_left (power_phase_divisor_bound t N _ hd hY)
      (norm_nonneg (∏ p ∈ D, (z p-1)))
    rw [norm_mul,norm_mul,halasz_power_phase_norm,mul_one]
    apply hb.trans_eq
    rw [Nat.cast_prod]
    dsimp only [A,w]
    split_ifs <;> ring
  have hmass : (∑ D ∈ B, w D) ≤ Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)).trans
      (prime_presence_coefficient_mass P z hz)
  have htail : (∑ D ∈ B, if Y < ∏ p ∈ D, (p:ℝ) then (N:ℝ)*w D else 0) ≤
      (N:ℝ)*2^J*primeSubsetTail P Y N := by
    rw [← sum_filter]
    have he : B.filter (fun D : Finset ℕ => Y < ∏ p ∈ D, (p:ℝ)) =
        P.powerset.filter (fun D : Finset ℕ =>
          Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N) := by
      ext D
      simp only [B,boundedPrimeSubsets,mem_filter,mem_powerset]
      rw [← Nat.cast_le (α := ℝ)]
      simp only [Nat.cast_prod]
      tauto
    rw [he,primeSubsetTail,mul_sum]
    apply sum_le_sum
    intro D hD
    have hDP := mem_powerset.mp (mem_filter.mp hD).1
    have hDB : D ∈ B := mem_filter.mpr ⟨(mem_filter.mp hD).1,by
      have hh : ((∏ p ∈ D, p : ℕ):ℝ) ≤ N := by
        simpa only [Nat.cast_prod] using (mem_filter.mp hD).2.2
      exact_mod_cast hh⟩
    have hb := prime_presence_coefficient_bound P D hDP z hz (hcard D hDB)
    dsimp [w]
    calc
      _ ≤ (N:ℝ)*((2:ℝ)^J/(∏ p ∈ D, (p:ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (Nat.cast_nonneg N)
      _ = _ := by ring
  rw [primePresence_phase_expansion P hP]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hmass hA) htail

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughPrimePresence.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

lemma primePresence_norm_le_one (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) (n : ℕ) : ‖primePresence P F n‖ ≤ 1 := by
  classical
  unfold primePresence
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p hp
  split_ifs <;> simp_all


theorem rough_eq_primePresence (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (hF1 : F 1 = 1) (hFm : Multiplicative F)
    {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hlocal : ∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1)
    (hsq : ∀ p ∈ P, ¬p^2 ∣ n) : F n = primePresence P F n := by
  classical
  rw [← fromPrimePowers_reconstruct F hFm hF1 hn]
  unfold fromPrimePowers primePresence
  rw [Finsupp.prod,Nat.support_factorization]
  apply prod_congr_of_eq_on_inter
  · intro p hp hpP
    exact hlocal p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hpP
      ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans hnN)
  · intro p hp hpn
    have hnd : ¬p ∣ n := fun hd => hpn ((hP p hp).mem_primeFactors hd hn.ne')
    simp only [hnd,ite_false]
  · intro p hpn hp
    have hprime := hP p hp
    have hd := Nat.dvd_of_mem_primeFactors hpn
    have hlo := hprime.factorization_pos_of_dvd hn.ne' hd
    have hhi : ¬2 ≤ n.factorization p := fun h => hsq p hp
      ((hprime.pow_dvd_iff_le_factorization hn.ne').mpr h)
    have he : n.factorization p = 1 := by omega
    simp only [he,pow_one,hd,ite_true]

theorem rough_primePresence_phase_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (hF1 : F 1 = 1) (hFm : Multiplicative F) (hFb : OneBounded F)
    (t : ℝ) (N : ℕ)
    (hlocal : ∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) :
    ‖halaszPhaseMean F t N-halaszPhaseMean (primePresence P F) t N‖ ≤
      2*((repeatedPrimeExceptions P N).card:ℝ) := by
  classical
  have hpF : ∀ p ∈ P, ‖F p‖ ≤ 1 := fun p hp => hFb p (hP p hp).pos
  rw [halaszPhaseMean,halaszPhaseMean,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        ‖F n*halaszPowerPhase t n-primePresence P F n*halaszPowerPhase t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, if ∃ p ∈ P, p^2 ∣ n then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases he : ∃ p ∈ P, p^2 ∣ n
      · rw [ite_eq_left he,← sub_mul,norm_mul,halasz_power_phase_norm,mul_one]
        have hbn := hFb n (mem_Icc.mp hn).1
        have hbp := primePresence_norm_le_one P F hpF n
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [ite_eq_right he,rough_eq_primePresence P hP F hF1 hFm
          (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hlocal
          (fun p hp hd => he ⟨p,hp,hd⟩),sub_self,norm_zero]
    _ = _ := by
      have he : (Icc 1 N).filter (fun n => ∃ p ∈ P, p^2 ∣ n) =
          repeatedPrimeExceptions P N := by
        ext n
        simp only [repeatedPrimeExceptions,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughPhaseEstimate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

lemma power_lower_subset_card {X c : ℝ} (hX : 1 < X) (hc : 0 < c)
    (D : Finset ℕ) (hD : ∀ p ∈ D, X^c ≤ (p:ℝ))
    (hprod : (∏ p ∈ D, (p:ℝ)) ≤ X) : D.card ≤ ⌈1/c⌉₊ := by
  have hp : (X^c)^D.card ≤ ∏ p ∈ D, (p:ℝ) := by
    calc
      _ = ∏ _p ∈ D, X^c := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by linarith) _) hD
  have he : X^(c*(D.card:ℝ)) ≤ X^(1:ℝ) := by
    rw [Real.rpow_one]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ X)] at hp
    exact hp.trans hprod
  have hh := (Real.rpow_le_rpow_left_iff hX).mp he
  have hh' : (D.card:ℝ) ≤ 1/c := (le_div_iff₀ hc).mpr (by nlinarith)
  exact_mod_cast hh'.trans (Nat.le_ceil _)


theorem rough_phase_mean_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (F : ℕ → ℂ) (t y Y : ℝ) (N J K : ℕ),
      0 < N → K ≠ 0 → 2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ) ∧ K < p) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      (∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤
        (2/(1+|t|)+9*(1+|t|)*Y/N)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ))+
        2^J*((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
          (∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h)+2/(K:ℝ) := by
  obtain ⟨C,hC,htail⟩ := primeSubsetTail_bound
  refine ⟨C,hC,?_⟩
  intro P F t y Y N J K hN hK hy hY hYN hP hF1 hFm hFb hlocal hcard
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hcoef : ∀ p ∈ P, ‖F p‖ ≤ 1 := fun p h => hFb p (hp p h).pos
  have hbounded : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J := by
    intro D hD
    apply hcard D (mem_filter.mp hD).1
    have hh : ((∏ p ∈ D, p : ℕ):ℝ) ≤ N := by exact_mod_cast (mem_filter.mp hD).2
    simpa only [Nat.cast_prod] using hh
  have hpres := primePresence_phase_bound P hp F hcoef t N J (by linarith : 0 ≤ Y) hbounded
  have he := rough_primePresence_phase_error P hp F hF1 hFm hFb t N hlocal
  have hrep := repeatedPrimeExceptions_bound P N hK (fun p h => (hP p h).2.2)
  have htailP := htail P J y Y N hy hY hYN (fun p h => ⟨hp p h,(hP p h).2.1⟩) hcard
  have hm := norm_le_norm_sub_add (halaszPhaseMean F t N)
    (halaszPhaseMean (primePresence P F) t N)
  have hb : ‖halaszPhaseMean F t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ))+
      (N:ℝ)*2^J*(((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
        ∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h)+2*((N:ℝ)/K) := by
    have htail' := mul_le_mul_of_nonneg_left htailP
      (show 0 ≤ (N:ℝ)*2^J by positivity)
    linarith
  apply (div_le_div_of_nonneg_right hb hNp.le).trans_eq
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughPhaseScales.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset
open scoped Topology

lemma rough_logarithmic_cutoff : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ 1 ≤ Real.log x ∧
    1 ≤ x/(Real.log x)^10 ∧ x/(Real.log x)^10 ≤ x ∧
    Real.log (x/(x/(Real.log x)^10)) = 10*Real.log (Real.log x) := by
  have hsmall := (log_power_div_power_tendsto_zero 10 (by norm_num : (0:ℝ)<1)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hsmall,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hx1 hl
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hp : (Real.log x)^10 ≤ x := by
    simp only [Real.rpow_one,Real.rpow_ofNat] at hx
    exact (div_le_one hx0).mp hx
  refine ⟨hx1,hl,(le_div_iff₀ (pow_pos hl0 10)).mpr (by simpa using hp),?_,?_⟩
  · exact div_le_self hx0.le (one_le_pow₀ hl)
  · have he : x/(x/(Real.log x)^10) = (Real.log x)^10 := by field_simp
    rw [he,Real.log_pow]
    norm_num

lemma rough_cutoff_phase_loss {x t : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (ht : |t| ≤ 4*(Real.log x)^8) :
    (1+|t|)*(x/(Real.log x)^10)/x ≤ 5/(Real.log x)^2 := by
  have hl0 : 0 < Real.log x := by linarith
  have h8 : 1 ≤ (Real.log x)^8 := one_le_pow₀ hl
  have hnum : 1+|t| ≤ 5*(Real.log x)^8 := by linarith
  calc
    _ = (1+|t|)/(Real.log x)^10 := by field_simp
    _ ≤ (5*(Real.log x)^8)/(Real.log x)^10 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp

lemma rough_prime_mass_bounded {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x^c < (p:ℝ) ∧ (p:ℝ) ≤ x) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ -Real.log c+1 := by
  have hh := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [hh] with x hx P hP
  apply le_trans (b := ∑ p ∈ largePrimeSet x (x^c), 1/(p:ℝ))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
  · exact hx

lemma rough_phase_budget_tendsto (c M C : ℝ) (hc : 0 < c) (J : ℕ) :
    Tendsto (fun x : ℝ =>
      (2*(Real.log x)^(-(1:ℝ)/16)+45/(Real.log x)^2)*Real.exp (2*M)+
      2^J*((10*Real.log (Real.log x)+C)/(c*Real.log x))*(∑ h ∈ range J, M^h)+
      2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop
  have hn : Tendsto (fun x : ℝ => x^(-(1/16:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hnear : Tendsto (fun x : ℝ => (Real.log x)^(-(1:ℝ)/16)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using hn.comp hlog
  have hpow : Tendsto (fun x : ℝ => (Real.log x)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog
  have hinv : Tendsto (fun x : ℝ => 45/(Real.log x)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)/Real.log x) atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one] using hh
  have hconst : Tendsto (fun x : ℝ => C/Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hratio : Tendsto (fun x : ℝ => (10*Real.log (Real.log x)+C)/(c*Real.log x))
      atTop (𝓝 0) := by
    have hh := ((hloglog.const_mul 10).add hconst).div_const c
    simpa only [mul_zero,add_zero,zero_div] using hh.congr (fun x => by ring)
  have hfloor : Tendsto (fun x : ℝ => (⌊x^c⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hc))
  have hlast : Tendsto (fun x : ℝ => 2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfloor
  simpa only [mul_zero,add_zero,zero_mul] using
    ((((hnear.const_mul 2).add hinv).mul_const (Real.exp (2*M))).add
      ((hratio.const_mul (2^J)).mul_const (∑ h ∈ range J, M^h))).add hlast

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughMiddleFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology


theorem rough_middle_frequency {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤ ε := by
  obtain ⟨C,hC,hbound⟩ := rough_phase_mean_bound
  let M : ℝ := -Real.log c+1
  let J : ℕ := ⌈1/c⌉₊
  have hM : 0 ≤ M := by
    have hh := Real.log_nonpos hc.le hc1
    dsimp [M]
    linarith
  have hbudget := ((rough_phase_budget_tendsto c M C hc J).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hε)
  have hscales := tendsto_natCast_atTop_atTop.eventually rough_logarithmic_cutoff
  have hmass := tendsto_natCast_atTop_atTop.eventually (rough_prime_mass_bounded hc hc1)
  have hpower := (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget,hscales,hmass,hpower.eventually (eventually_ge_atTop 2)]
    with N hbudgetN hs hm hpow
  intro P F hP hF1 hFm hFb hlocal t htlo hthi
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith [hs.1])
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log N := by linarith [hs.2.1]
  let Y : ℝ := (N:ℝ)/(Real.log N)^10
  let K : ℕ := ⌊(N:ℝ)^c⌋₊
  have hK : K ≠ 0 := by
    have hh : 2 ≤ K := Nat.le_floor hpow
    omega
  have hmass0 : 0 ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hmassM : (∑ p ∈ P, 1/(p:ℝ)) ≤ M := hm P hP
  have hcard : ∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J := by
    intro D hD hDN
    exact power_lower_subset_card hs.1 hc D
      (fun p hp => (hP p (mem_powerset.mp hD hp)).2.1.le) hDN
  have hb := hbound P F t ((N:ℝ)^c) Y N J K hN hK hpow hs.2.2.1 hs.2.2.2.1
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,
      (Nat.floor_lt (Real.rpow_nonneg hNr.le c)).mpr (hP p hp).2.1⟩)
    hF1 hFm hFb hlocal hcard
  have hnear : 2/(1+|t|) ≤ 2*(Real.log N)^(-(1:ℝ)/16) := by
    have hp : 0 < (Real.log N)^((1:ℝ)/16) := Real.rpow_pos_of_pos hl _
    rw [show -(1:ℝ)/16 = -(1/16:ℝ) by ring,Real.rpow_neg hl.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith [abs_nonneg t])
  have hloss := rough_cutoff_phase_loss hNr hs.2.1 hthi
  have hfirst : (2/(1+|t|)+9*(1+|t|)*Y/N) ≤
      2*(Real.log N)^(-(1:ℝ)/16)+45/(Real.log N)^2 := by
    have h9 : 9*(1+|t|)*Y/N ≤ 45/(Real.log N)^2 := by
      calc
        _ = 9*((1+|t|)*((N:ℝ)/(Real.log N)^10)/N) := by dsimp [Y]; ring
        _ ≤ 9*(5/(Real.log N)^2) := mul_le_mul_of_nonneg_left hloss (by norm_num)
        _ = _ := by ring
    exact add_le_add hnear h9
  have hexp : Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) ≤ Real.exp (2*M) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsum : (∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h) ≤ ∑ h ∈ range J, M^h :=
    sum_le_sum (fun h _ => pow_le_pow_left₀ hmass0 hmassM h)
  have hratio : (Real.log ((N:ℝ)/Y)+C)/Real.log ((N:ℝ)^c) =
      (10*Real.log (Real.log N)+C)/(c*Real.log N) := by
    rw [Real.log_rpow hNr]
    dsimp [Y]
    rw [hs.2.2.2.2]
  have hratio0 : 0 ≤ (10*Real.log (Real.log N)+C)/(c*Real.log N) :=
    div_nonneg (by have := Real.log_nonneg hs.2.1; positivity) (mul_pos hc hl).le
  rw [hratio] at hb
  apply hb.trans
  apply le_trans _ hbudgetN
  exact add_le_add
    (add_le_add (mul_le_mul hfirst hexp (Real.exp_pos _).le (by positivity))
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hratio0))) le_rfl


theorem rough_middle_frequency_small_primes {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤ ε := by
  classical
  filter_upwards [rough_middle_frequency hc hc1 hε] with N hN
  intro F hF1 hFm hFb hlocal t htlo hthi
  apply hN (largePrimeSet N ((N:ℝ)^c)) F _ hF1 hFm hFb _ t htlo hthi
  · intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hp,hl,by exact_mod_cast hpN.trans_eq (Nat.floor_natCast N)⟩
  · intro p k hp hpP hpk
    by_cases hk : k = 0
    · simpa [hk] using hF1
    have hpN : p ≤ N := (le_self_pow hp.one_le hk).trans hpk
    have hsmall : (p:ℝ) ≤ (N:ℝ)^c := by
      by_contra h
      apply hpP
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by simpa using hpN,hp⟩,lt_of_not_ge h⟩
    exact hlocal p k hp hsmall hpk

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SparsePrimeReciprocal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology


theorem sparse_prime_reciprocal_sampling (B : ℝ) (hB : 1 ≤ B) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ q : ℕ in atTop, ∀ (N : ℝ) (Q : Finset ℕ) (S : Finset ℝ),
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ) ≤ (q:ℝ)^κ →
      ∀ f : ℕ → ℂ, OneBounded f →
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2) ≤ C/(Real.log N)^2 := by
  obtain ⟨C,κ,hC,hκ,hbound⟩ := sparse_prime_mellin_sampling B hB
  obtain ⟨D,hD,hmass⟩ := prime_reciprocal_square_mass
  refine ⟨C*D,κ,mul_pos hC hD,hκ,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with q hq hq2
  intro N Q S hNlo hNhi hQ hsep hdiam hcard f hf
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hN2 : 2 ≤ N := by
    have hh : (q:ℝ) ≤ (q:ℝ)^10 := le_self_pow₀ (by linarith) (by norm_num)
    exact hqr.trans (hh.trans hNlo)
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hm : (∑ p ∈ Q, ‖f p/(p:ℂ)‖^2) ≤ D/(N*Real.log N) := by
    apply le_trans (b := ∑ p ∈ Q, 1/(p:ℝ)^2)
    · apply sum_le_sum
      intro p hp
      rw [norm_div, Complex.norm_natCast, div_pow]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hf p (hQ p hp).1.pos, norm_nonneg (f p)]) (sq_nonneg _)
    · exact hmass N hN2 Q hQ
  apply (hq N Q S hNlo hNhi hQ hsep hdiam hcard _).trans
  calc
    _ ≤ C*N/Real.log N*(D/(N*Real.log N)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeBandExtractionCost.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

lemma sum_range_succ_eq_Icc (f : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ range J, f (j+1)) = ∑ j ∈ Icc 1 J, f j := by
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
  · intro j _ k _ hjk
    omega
  · intro j hj
    refine ⟨j-1, mem_range.mpr (by have := mem_Icc.mp hj; omega), ?_⟩
    have := mem_Icc.mp hj
    omega
  · intro j _
    rfl

lemma sum_range_succ_inv_sq_le (J : ℕ) :
    (∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹) ≤ 2 := by
  rw [sum_range_succ_eq_Icc (fun j => ((j : ℝ)^2)⁻¹) J]
  have he : Icc 1 J = Ioo 0 (J+1) := by ext j; simp; omega
  rw [he]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J+1)

lemma primeBand_square_mass_le {L U : ℝ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    (∑ p ∈ mrtPrimeBand L U, 1 / (p : ℝ)^2) ≤ 2/L := by
  have hL0 : 0 < L := by linarith
  have hM : 0 < ⌊L⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hMN : ⌊L⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hLU
  have hsub : mrtPrimeBand L U ⊆ Ioc ⌊L⌋₊ ⌊U⌋₊ := by
    intro p hp
    have hh := mrtPrimeBand_bounds hL0.le (hL0.le.trans hLU) hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hL0.le).mpr hh.1,
      (Nat.le_floor_iff (hL0.le.trans hLU)).mpr hh.2⟩
  have hs : (∑ p ∈ mrtPrimeBand L U, 1 / (p : ℝ)^2) ≤ (⌊L⌋₊ : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ Ioc ⌊L⌋₊ ⌊U⌋₊, 1 / (p : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (⌊L⌋₊ : ℝ)⁻¹ - (⌊U⌋₊ : ℝ)⁻¹ := by
        simpa only [one_div] using sum_Ioc_inv_sq_le_sub (α := ℝ) hM.ne' hMN
      _ ≤ _ := sub_le_self _ (by positivity)
  apply hs.trans
  rw [← one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hM) hL0).mpr
  have hh := Nat.lt_floor_add_one L
  nlinarith

lemma mrt_band_lower_ge_square {P Q : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (j : ℕ) (hj : 1 ≤ j) :
    P * (j : ℝ)^2 ≤ mrtBandLower P Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hp : (j : ℝ)^2 ≤ (j : ℝ)^(4*j) :=
    pow_le_pow_right₀ hj1 (by omega)
  have hq : 1 ≤ Real.log Q^(j-1) := one_le_pow₀ hQ
  have hexp : Real.log P + 2*Real.log (j : ℝ) ≤
      (j : ℝ)^(4*j) * Real.log Q^(j-1) * Real.log P := by
    have hjlog := Real.log_le_sub_one_of_pos hj0
    have hm : (j : ℝ)^2 ≤ (j : ℝ)^(4*j) * Real.log Q^(j-1) := by
      nlinarith [pow_nonneg hj0.le (4*j)]
    have hh := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ Real.log P)
    have hz : 0 ≤ ((j : ℝ)^2-1)*(Real.log P-2) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [sq_nonneg ((j : ℝ)-1)]
  calc
    _ = Real.exp (Real.log P + 2*Real.log (j : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hP0, show Real.exp (2*Real.log (j : ℝ)) =
        (Real.exp (Real.log (j : ℝ)))^2 by simpa using Real.exp_nat_mul (Real.log (j : ℝ)) 2,
        Real.exp_log hj0]
    _ ≤ _ := Real.exp_le_exp.mpr hexp

lemma canonical_square_mass_le {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q) (j : ℕ) :
    (∑ p ∈ (canonicalMellinBands P Q η).primes j, 1/(p : ℝ)^2) ≤
      (2/P) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
  have he2 : 2 ≤ P := by
    have he := Real.add_one_le_exp (2 : ℝ)
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith
  have hL := mrt_band_lower_ge_square hP0 hP hQ (j+1) (by omega)
  have hl := mrt_band_endpoints P Q (j+1) (by omega) he2 hPQ hQ
  have hsq : (0 : ℝ) < ((j+1 : ℕ) : ℝ)^2 := by positivity
  apply (primeBand_square_mass_le hl.1 hl.2).trans
  calc
    _ ≤ 2/(P*((j+1 : ℕ) : ℝ)^2) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hP0 hsq) hL
    _ = _ := by ring

lemma canonical_square_mass_le_one {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q) (j : ℕ) :
    (∑ p ∈ (canonicalMellinBands P Q η).primes j, 1/(p : ℝ)^2) ≤ 1 := by
  have hh := canonical_square_mass_le (η := η) hP0 hP hQ hPQ j
  have hP2 : 2 ≤ P := by
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hj : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ j+1 by omega))
  have h1 : 2/P ≤ 1 := (div_le_one hP0).mpr hP2
  have h2 : (((j+1 : ℕ) : ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj
  exact hh.trans ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))

theorem canonical_extraction_sum_le {P Q η : ℝ} (J N : ℕ) {T : ℝ}
    (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hT : 0 ≤ T) :
    (∑ j ∈ range J, (canonicalMellinBands P Q η).extractionCost j N T) ≤
      2816 * Real.exp 1 * (T/N+1) * (8/P + 4/(mrtBaseResolution P Q η)) := by
  let D := canonicalMellinBands P Q η
  have hterm (j : ℕ) : D.extractionCost j N T ≤
      (2816 * Real.exp 1 * (T/N+1)) *
        ((4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹) := by
    have hm0 : 0 ≤ ∑ p ∈ D.primes j, 1/(p : ℝ)^2 := by positivity
    have hm1 := canonical_square_mass_le_one (η := η) hP0 hP hQ hPQ j
    have hm := canonical_square_mass_le (η := η) hP0 hP hQ hPQ j
    have hw := (mrt_prime_log_width (canonical_resolution_ge_two hH j)).2.2
    change D.resolution j - 1 ≤ 2 / mrtResolution P Q η (j+1) at hw
    have he : 2 / mrtResolution P Q η (j+1) =
        (2 / mrtBaseResolution P Q η) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      unfold mrtResolution
      ring
    rw [he] at hw
    unfold MellinPrimeBands.extractionCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 0 ≤ _ at hm0
    change _ ≤ 1 at hm1
    change _ ≤ _ at hm
    dsimp only [D] at *
    have hec : (4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹ =
        2 * ((2/P) * (((j+1 : ℕ) : ℝ)^2)⁻¹) +
          (2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by ring
    rw [hec]
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]
  calc
    _ ≤ ∑ j ∈ range J, (2816 * Real.exp 1 * (T/N+1)) *
        ((4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹) :=
      sum_le_sum (fun j _ => hterm j)
    _ = (2816 * Real.exp 1 * (T/N+1)) * (4/P + 2/(mrtBaseResolution P Q η)) *
        ∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ (2816 * Real.exp 1 * (T/N+1)) * (4/P + 2/(mrtBaseResolution P Q η)) * 2 :=
      mul_le_mul_of_nonneg_left (sum_range_succ_inv_sq_le J) (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeHankelExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem hankel_monomial_coefficient {z L : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (j : ℕ) (a : ℂ) :
    (Real.sin (Real.pi*z)/Real.pi) •
      ((L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a*(-1:ℂ)^j)) =
        (L^(z-j-1)) • (a/(Real.Gamma (z-j):ℂ)) := by
  have hs := Real.sin_sub_nat_mul_pi (Real.pi*z) j
  rw [show Real.pi*z-(j:ℝ)*Real.pi = Real.pi*(z-j) by ring] at hs
  have hc : Real.sin (Real.pi*z)/Real.pi *
      (Real.Gamma ((j:ℝ)+1-z)*(-1:ℝ)^j) = 1/Real.Gamma (z-j) := by
    rw [← gamma_reflection_coefficient hz hz1 j,hs]
    ring
  have hc' := congrArg (fun x : ℝ => (x:ℂ)) hc
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one] at hc'
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div]
  calc
    _ = (L^(z-j-1):ℝ) * a * ((Real.sin (Real.pi*z):ℂ)/(Real.pi:ℂ) *
        ((Real.Gamma ((j:ℝ)+1-z):ℂ)*(-1:ℂ)^j)) := by ring
    _ = _ := by rw [hc']; ring

theorem squarefree_local_hankel_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℂ, c 0 = (squarefreeLeadingConstant z:ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeSingularFactor_laplace_expansion hz hz1
  refine ⟨fun j => a j/(Real.Gamma (z-j):ℂ),?_,fun H => ?_⟩
  · dsimp only
    rw [Nat.cast_zero,sub_zero,ha,Complex.ofReal_mul,mul_div_cancel_right₀]
    exact_mod_cast (Real.Gamma_pos_of_pos hz).ne'
  · obtain ⟨η,hη,he⟩ := h H
    refine ⟨η,hη,?_⟩
    have hh := he.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
    apply hh.congr_left
    intro L
    change (Real.sin (Real.pi*z)/Real.pi) •
      ((∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
        squarefreeSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a j*(-1:ℂ)^j)) = _
    rw [smul_sub,smul_sum]
    congr 1
    exact sum_congr rfl (fun j _ => hankel_monomial_coefficient hz hz1 j (a j))

noncomputable def squarefreeLocalHankel (z η L : ℝ) : ℝ :=
  ((Real.sin (Real.pi*z)/Real.pi) •
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      squarefreeSingularFactor z (1-(t:ℂ)))).re

theorem squarefree_local_hankel_real_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => squarefreeLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,h⟩ := squarefree_local_hankel_expansion hz hz1
  refine ⟨fun j => (c j).re,?_,?_,fun H => ?_⟩
  · dsimp only
    rw [hc,Complex.ofReal_re]
  · dsimp only
    rw [hc,Complex.ofReal_re]
    exact squarefreeLeadingConstant_pos hz hz1.le
  · obtain ⟨η,hη,he⟩ := h H
    refine ⟨η,hη,?_⟩
    have hr : (fun L : ℝ => ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), L^(z-j-1) • c j).re) =O[atTop]
          (fun L => L^(z-H-2)) := by
      apply IsBigO.trans _ he
      apply isBigO_of_le atTop
      intro L
      simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j))
    have hsum (L : ℝ) : (∑ j ∈ range (H+1), L^(z-j-1) • c j).re =
        ∑ j ∈ range (H+1), L^(z-j-1)*(c j).re := by
      change Complex.reCLM (∑ j ∈ range (H+1), L^(z-j-1) • c j) = _
      rw [map_sum]
      simp only [Complex.reCLM_apply,Complex.smul_re,smul_eq_mul]
    have hr' : (fun L : ℝ => squarefreeLocalHankel z η L -
        ∑ j ∈ range (H+1), (c j).re*L^(z-1-j)) =O[atTop] (fun L => L^(z-H-2)) := by
      apply hr.congr_left
      intro L
      rw [Complex.sub_re,hsum]
      change squarefreeLocalHankel z η L - _ = squarefreeLocalHankel z η L - _
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show z-j-1 = z-1-j by ring,mul_comm]
    simpa only [show z-H-2 = z-2-H by ring] using hr'

end JointDickman

end OAI

end
