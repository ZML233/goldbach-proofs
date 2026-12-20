import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BilinearEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothedBilinear.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped ComplexConjugate


lemma interval_energy_le_convolution (F : ℤ → ℂ) (a : ℤ) (Y : ℕ) :
    (Y : ℝ) * (∑ n ∈ Ico a (a+Y), ‖F n‖^2) ≤
      ∑ u ∈ Ico (0:ℤ) (2*Y), ∑ v ∈ Ico (0:ℤ) (2*Y),
        ‖F (a-Y+u+v)‖^2 := by
  have hrow (u : ℤ) (hu : u ∈ Ico (0:ℤ) Y) :
      (∑ n ∈ Ico a (a+Y), ‖F n‖^2) ≤
        ∑ v ∈ Ico (0:ℤ) (2*Y), ‖F (a-Y+u+v)‖^2 := by
    have hshift := sum_Ico_add (fun n : ℤ => ‖F n‖^2) 0 (2*Y) (a-Y+u)
    rw [hshift]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Ico] at hu hn ⊢
      omega
    · intro n _ _
      exact sq_nonneg _
  calc
    _ = ∑ _u ∈ Ico (0:ℤ) Y, ∑ n ∈ Ico a (a+Y), ‖F n‖^2 := by simp
    _ ≤ ∑ u ∈ Ico (0:ℤ) Y, ∑ v ∈ Ico (0:ℤ) (2*Y),
        ‖F (a-Y+u+v)‖^2 := sum_le_sum hrow
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro u hu
        simp only [mem_Ico] at hu ⊢
        omega
      · intro u _ _
        exact sum_nonneg (fun v _ => sq_nonneg _)

lemma additivePhase_mul_conj (x y : ℝ) :
    additivePhase x * conj (additivePhase y) = additivePhase (x-y) := by
  rw [additivePhase_conj, ←additivePhase_add, sub_eq_add_neg]

lemma convolution_phase_norm (s : Finset ℤ) (a : ℤ) (t : ℝ) :
    ‖∑ u ∈ s, ∑ v ∈ s, additivePhase (t*(a+u+v))‖ =
      ‖∑ u ∈ s, additivePhase (t*u)‖^2 := by
  have he : (∑ u ∈ s, ∑ v ∈ s, additivePhase (t*(a+u+v))) =
      additivePhase (t*a) * (∑ u ∈ s, additivePhase (t*u))^2 := by
    simp only [pow_two, mul_sum, sum_mul]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [←additivePhase_add, ←additivePhase_add]
    congr 1
    ring
  rw [he,norm_mul,norm_pow]
  have hn : ‖additivePhase (t*a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hn,one_mul]

theorem smoothed_bilinear_energy (P : Finset ℕ) (b : ℕ → ℂ)
    (θ : ℝ) (a : ℤ) (Y : ℕ) :
    (Y : ℝ) * (∑ n ∈ Ico a (a+Y),
      ‖∑ p ∈ P, b p * additivePhase (θ*p*n)‖^2) ≤
      ∑ p ∈ P, ∑ r ∈ P, ‖b p‖*‖b r‖*
        ‖∑ u ∈ Ico (0:ℤ) (2*Y), additivePhase (θ*((p:ℝ)-r)*u)‖^2 := by
  let s := Ico (0:ℤ) (2*Y)
  have henergy := BilinearEnergy.energy_le_correlations (s ×ˢ s) P b
    (fun uv p => additivePhase (θ*p*(a-Y+uv.1+uv.2)))
  simp only [sum_product] at henergy
  have hinterval := interval_energy_le_convolution
    (fun n => ∑ p ∈ P, b p * additivePhase (θ*p*n)) a Y
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast] at hinterval
  refine hinterval.trans (henergy.trans_eq ?_)
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro r hr
  congr 1
  have he : (∑ u ∈ s, ∑ v ∈ s,
      additivePhase (θ*p*(a-Y+u+v)) *
        (starRingEnd ℂ) (additivePhase (θ*r*(a-Y+u+v)))) =
      ∑ u ∈ s, ∑ v ∈ s, additivePhase ((θ*((p:ℝ)-r))*((a-Y)+u+v)) := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [show (starRingEnd ℂ) = conj by rfl,additivePhase_mul_conj]
    congr 1
    ring
  rw [he]
  simpa only [Int.cast_sub,Int.cast_natCast] using
    convolution_phase_norm s (a-Y) (θ*((p:ℝ)-r))

theorem smoothed_bilinear_bound (P : Finset ℕ) (b : ℕ → ℂ)
    (c : ℤ → ℂ) (θ : ℝ) (a : ℤ) (Y : ℕ)
    (hc : ∀ n ∈ Ico a (a+Y), ‖c n‖ ≤ 1) :
    ‖∑ n ∈ Ico a (a+Y), c n *
      ∑ p ∈ P, b p * additivePhase (θ*p*n)‖^2 ≤
      ∑ p ∈ P, ∑ r ∈ P, ‖b p‖*‖b r‖*
        ‖∑ u ∈ Ico (0:ℤ) (2*Y), additivePhase (θ*((p:ℝ)-r)*u)‖^2 := by
  let F := fun n : ℤ => ∑ p ∈ P, b p * additivePhase (θ*p*n)
  have hnorm : ‖∑ n ∈ Ico a (a+Y), c n * F n‖ ≤
      ∑ n ∈ Ico a (a+Y), ‖F n‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg (F n))
  have hCS : (∑ n ∈ Ico a (a+Y), ‖F n‖)^2 ≤
      (Y:ℝ) * ∑ n ∈ Ico a (a+Y), ‖F n‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (Ico a (a+Y)) (fun _ => (1:ℝ)) (fun n => ‖F n‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hCS.trans (smoothed_bilinear_energy P b θ a Y))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicReduction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_log_Icc_factorial (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log n) = Real.log (N.factorial:ℝ) := by
  have hprod : (∏ n ∈ Icc 1 N, n) = N.factorial := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_Icc_succ_top (by omega),ih,Nat.factorial_succ]
      ring
  rw [←Real.log_prod (fun n hn => by exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)),
    ←Nat.cast_prod,hprod]

lemma sum_log_quotient_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Icc 1 N, (Real.log N-Real.log n)) ≤ (N:ℝ) := by
  rw [sum_sub_distrib,sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,sum_log_Icc_factorial]
  have hs := Stirling.le_log_factorial_stirling hN.ne'
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith

theorem logarithmic_weight_error (g : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hg : ∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) :
    ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N, g n) -
      ∑ n ∈ Icc 1 N, (Real.log n:ℂ)*g n‖ ≤ (N:ℝ) := by
  have he : (Real.log N:ℂ)*(∑ n ∈ Icc 1 N, g n) -
      ∑ n ∈ Icc 1 N, (Real.log n:ℂ)*g n =
      ∑ n ∈ Icc 1 N, ((Real.log N-Real.log n:ℝ):ℂ)*g n := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n hn => ?_)).trans (sum_log_quotient_le N hN)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  have hlog : 0 ≤ Real.log N-Real.log n := sub_nonneg.mpr
    (Real.log_le_log hn0 (by exact_mod_cast (mem_Icc.mp hn).2))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg n hn) hlog

theorem unweighted_sum_le_logarithmic_sum (g : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hg : ∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) :
    Real.log N * ‖∑ n ∈ Icc 1 N, g n‖ ≤
      (N:ℝ) + ‖∑ n ∈ Icc 1 N, (Real.log n:ℂ)*g n‖ := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ = ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N, g n)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    _ ≤ ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N, g n) -
        ∑ n ∈ Icc 1 N, (Real.log n:ℂ)*g n‖ +
        ‖∑ n ∈ Icc 1 N, (Real.log n:ℂ)*g n‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (logarithmic_weight_error g N hN hg) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeLogarithmicReduction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def primeSquareLogError (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, ∑ p ∈ n.primeFactors, if p^2 ∣ n then Real.log p else 0

noncomputable def primeLogBilinear (f : ArithmeticFunction ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p),
    ((f p*f m*Real.log p:ℝ):ℂ)*additivePhase ((p*m:ℕ)*θ)

lemma prime_log_bilinear_identity (f : ArithmeticFunction ℝ) (N : ℕ) (θ : ℝ) :
    (∑ n ∈ Ioc 0 N, ∑ p ∈ n.primeFactors,
      ((f p*f (n/p)*Real.log p:ℝ):ℂ)*additivePhase ((n:ℝ)*θ)) =
      primeLogBilinear f N θ := by
  unfold primeLogBilinear
  rw [←sum_prime_divisors_reindex]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro p hp
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1]

lemma squarefree_logarithmic_bilinear_error (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hb : ∀ n, |f n| ≤ 1)
    (hsupport : ∀ n, ¬Squarefree n → f n = 0) (N : ℕ) (θ : ℝ) :
    ‖(∑ n ∈ Ioc 0 N, ((f n*Real.log n:ℝ):ℂ)*additivePhase ((n:ℝ)*θ)) -
      primeLogBilinear f N θ‖ ≤ primeSquareLogError N := by
  rw [←prime_log_bilinear_identity,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  have he : ((f n*Real.log n:ℝ):ℂ)*additivePhase ((n:ℝ)*θ) -
      (∑ p ∈ n.primeFactors, ((f p*f (n/p)*Real.log p:ℝ):ℂ)*additivePhase ((n:ℝ)*θ)) =
      ((f n*Real.log n - ∑ p ∈ n.primeFactors, f p*f (n/p)*Real.log p:ℝ):ℂ)*
        additivePhase ((n:ℝ)*θ) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_sum,sub_mul,sum_mul]
  rw [he,norm_mul,norm_additivePhase,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact squarefree_supported_log_error f hf hb hsupport n

theorem squarefree_sum_prime_bilinear_reduction (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hb : ∀ n, |f n| ≤ 1)
    (hsupport : ∀ n, ¬Squarefree n → f n = 0) (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    Real.log N * ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ ≤
      (N:ℝ) + primeSquareLogError N + ‖primeLogBilinear f N θ‖ := by
  let g : ℕ → ℂ := fun n => (f n:ℂ)*additivePhase ((n:ℝ)*θ)
  have hg (n : ℕ) (hn : n ∈ Icc 1 N) : ‖g n‖ ≤ 1 := by
    simpa only [g,norm_mul,norm_additivePhase,mul_one,Complex.norm_real,Real.norm_eq_abs] using hb n
  have hlog := unweighted_sum_le_logarithmic_sum g N hN hg
  have hi : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [←hi] at hlog
  have he : (∑ n ∈ Ioc 0 N, (Real.log n:ℂ)*g n) =
      ∑ n ∈ Ioc 0 N, ((f n*Real.log n:ℝ):ℂ)*additivePhase ((n:ℝ)*θ) := by
    apply sum_congr rfl
    intro n hn
    dsimp [g]
    push_cast
    ring
  rw [he] at hlog
  have hnorm := norm_le_norm_sub_add
    (∑ n ∈ Ioc 0 N, ((f n*Real.log n:ℝ):ℂ)*additivePhase ((n:ℝ)*θ))
    (primeLogBilinear f N θ)
  have herr := squarefree_logarithmic_bilinear_error f hf hb hsupport N θ
  change Real.log N * ‖∑ n ∈ Ioc 0 N, g n‖ ≤ _
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSquareErrorEstimate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma summable_log_div_square :
    Summable (fun n : ℕ => Real.log n/(n:ℝ)^2) := by
  have hs : Summable (fun n : ℕ => 2*(n:ℝ)^(-3/2:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left 2
  apply hs.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  intro n
  by_cases hn : n=0
  · simp [hn]
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl := Real.log_natCast_le_rpow_div n (by norm_num : (0:ℝ) < 1/2)
  calc
    _ ≤ ((n:ℝ)^(1/2:ℝ)/(1/2:ℝ))/(n:ℝ)^2 := div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by
      have hp : (n:ℝ)^(-3/2:ℝ) = (n:ℝ)^(1/2:ℝ)/(n:ℝ)^2 := by
        rw [show (n:ℝ)^2 = (n:ℝ)^(2:ℝ) by rw [Real.rpow_two],←Real.rpow_sub hnR]
        norm_num
      rw [hp]
      ring

lemma primeSquareLogError_eq (N : ℕ) :
    primeSquareLogError N = ∑ p ∈ Nat.primesLE N, Real.log p * ((N/p^2:ℕ):ℝ) := by
  classical
  have hi : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (∑ p ∈ n.primeFactors, if p^2 ∣ n then Real.log p else 0) =
      ∑ p ∈ Nat.primesLE N, if p^2 ∣ n then Real.log p else 0 := by
    have hsub : n.primeFactors ⊆ Nat.primesLE N := by
      intro p hp
      obtain ⟨hprime,hpn,hn0⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn).trans (mem_Ioc.mp hn).2,hprime⟩
    apply sum_subset hsub
    intro p hp hnot
    have hpd : ¬p^2 ∣ n := by
      intro hpp
      apply hnot
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
        (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hpp,(mem_Ioc.mp hn).1.ne'⟩
    simp [hpd]
  unfold primeSquareLogError
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro p hp
  calc
    _ = Real.log p * (∑ n ∈ Icc 1 N, if p^2 ∣ n then (1:ℝ) else 0) := by
      rw [hi,mul_sum]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = _ := by rw [sum_positive_multiples]

theorem primeSquareLogError_linear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, primeSquareLogError N ≤ C*N := by
  let S := ∑' n : ℕ, Real.log n/(n:ℝ)^2
  have hS : 0 ≤ S := tsum_nonneg (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  refine ⟨1+S,by positivity,fun N => ?_⟩
  rw [primeSquareLogError_eq]
  have hpoint (p : ℕ) (hp : p ∈ Nat.primesLE N) :
      Real.log p * ((N/p^2:ℕ):ℝ) ≤ (N:ℝ)*(Real.log p/(p:ℝ)^2) := by
    have hp0 := (Nat.mem_primesLE.mp hp).2.pos
    have hpsq : (0:ℝ) < (p:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hp0)
    have hfloor : ((N/p^2:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)^2 := by
      apply (le_div_iff₀ hpsq).mpr
      exact_mod_cast Nat.div_mul_le_self N (p^2)
    convert mul_le_mul_of_nonneg_left hfloor (Real.log_natCast_nonneg p) using 1
    ring
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, (N:ℝ)*(Real.log p/(p:ℝ)^2) := sum_le_sum hpoint
    _ = (N:ℝ)*(∑ p ∈ Nat.primesLE N, Real.log p/(p:ℝ)^2) := (mul_sum _ _ _).symm
    _ ≤ (N:ℝ)*S := mul_le_mul_of_nonneg_left
      (summable_log_div_square.sum_le_tsum _ (fun n _ => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _)))
      (Nat.cast_nonneg N)
    _ ≤ _ := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem squarefree_sum_prime_bilinear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n = 0) → ∀ N : ℕ, 0 < N → ∀ θ : ℝ,
    Real.log N * ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ ≤
      C*N + ‖primeLogBilinear f N θ‖ := by
  obtain ⟨C,hC,hbound⟩ := primeSquareLogError_linear_bound
  refine ⟨1+C,by positivity,?_⟩
  intro f hf hb hs N hN θ
  have h := squarefree_sum_prime_bilinear_reduction f hf hb hs N hN θ
  have he := hbound N
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorGraphSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem coprime_of_divisor_linear_succ {a c m : ℕ} (h : c ∣ a*m+1) :
    a.Coprime c ∧ m.Coprime c := by
  have ha : a.Coprime (a*m+1) :=
    (Nat.coprime_mul_left_add_right a 1 m).mpr (Nat.coprime_one_right a)
  have hm : m.Coprime (a*m+1) :=
    (Nat.coprime_mul_right_add_right m 1 a).mpr (Nat.coprime_one_right m)
  exact ⟨ha.coprime_dvd_right h, hm.coprime_dvd_right h⟩

theorem amplificationInnerWeight_support {T a c : ℕ}
    (h : amplificationInnerWeight T a c ≠ 0) :
    T*c < a ∧ a < 2*(T*c) := by
  have hs := amplificationBump_support h
  have hd : T*c ≠ 0 := by
    intro he
    have hz : (T : ℝ)*(c : ℝ) = 0 := by exact_mod_cast he
    simp only [amplificationInnerWeight, hz, div_zero] at h
    exact h (amplificationBump_zero (Or.inl (by norm_num)))
  have hp : (0 : ℝ) < (T : ℝ)*c := by exact_mod_cast Nat.pos_of_ne_zero hd
  constructor
  · have hl : (T : ℝ)*c < a := by simpa only [one_mul] using (lt_div_iff₀ hp).mp hs.1
    exact_mod_cast hl
  · exact_mod_cast (div_lt_iff₀ hp).mp hs.2

theorem divisor_pair_small_lag {T a b c m : ℕ}
    (ha : c ∣ a*m+1) (hb : c ∣ b*m+1) (hab : a ≠ b)
    (hwa : T*c < a ∧ a < 2*(T*c)) (hwb : T*c < b ∧ b < 2*(T*c)) :
    ∃ j : ℤ, j ≠ 0 ∧ (a : ℤ)-b = j*c ∧ j.natAbs < T := by
  have hc : 0 < c := by nlinarith [hwa.1, hwa.2]
  have hdiv : (c : ℤ) ∣ (a : ℤ)-b := common_divisor_difference (m := (m : ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  obtain ⟨j,hj⟩ := hdiv
  have he : (a : ℤ)-b = j*c := by simpa only [mul_comm] using hj
  have hj0 : j ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, sub_eq_zero] at he
    exact hab (by exact_mod_cast he)
  have hbnd : |(a : ℤ)-b| < (T : ℤ)*c := by
    apply abs_lt.mpr
    constructor <;> omega
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c)] at hbnd
  have hjs : |j| < (T : ℤ) := (mul_lt_mul_iff_left₀ (by exact_mod_cast hc : (0 : ℤ) < c)).mp
    (by simpa only [mul_comm] using hbnd)
  refine ⟨j,hj0,he,?_⟩
  rw [← Int.natCast_natAbs] at hjs
  exact_mod_cast hjs

theorem auxiliaryProduct_coprime_small {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) {d : ℕ} (hd : 0 < d)
    (hdsmall : d ≤ auxiliaryCutoff B) : (∏ p ∈ A, p).Coprime d := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpos : (∏ p ∈ A, p) ≠ 0 := prod_ne_zero_iff.mpr
    (fun q hq => (auxiliaryPrimes_prime B q (hA hq)).ne_zero)
  have hpA := hp.mem_primeFactors hpa hpos
  rw [Nat.primeFactors_prod (fun q hq => auxiliaryPrimes_prime B q (hA hq))] at hpA
  have hpP := hA hpA
  have hpgt : auxiliaryCutoff B < p := by
    exact_mod_cast (mem_filter.mp hpP).2
  exact (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans hdsmall)) hpgt


theorem divisor_edge_coprime {a b c : ℕ} {j : ℤ}
    (hac : a.Coprime c) (haj : a.Coprime j.natAbs)
    (he : (a : ℤ)-b = j*c) : a.Coprime b := by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpb
  have hpjc : (p : ℤ) ∣ j*c := by
    rw [← he]
    exact dvd_sub (by exact_mod_cast hpa) (by exact_mod_cast hpb)
  have hpjc' : p ∣ j.natAbs*c := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hpjc
  have hpj : p ∣ j.natAbs := (hac.coprime_dvd_left hpa).dvd_mul_right.mp hpjc'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes haj hpa hpj)

end JointDickman

end OAI

end
