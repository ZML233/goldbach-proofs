import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Major
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Minor
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Reduction

/-
Adapted from the verified Goldbach formalization KcShiftProp71WeightedCount by shuaijunchen2-bit
and its supporting modules. Public source revision 1f52a4418.
The new estimates use the full product scale and the actual slot exponent.
-/

section

namespace KcShiftTII.F
open Finset Complex
open Classical in

set_option maxHeartbeats 8000000 in

theorem perronSigmaT70 : PerronSigmaStmtT70 := by
  intro hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpar : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by linarith
    have h2 := lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hA₁ : 0 < A1par C E ζ ζβ ι ϱ k := by unfold A1par; linarith
  have hB₀ : 0 < B0parT70 δ C E ζ ζβ ι ϱ k := by
    unfold B0parT70
    have h0 : 0 < 2 * (k : ℝ) * ι := by positivity
    have h1 : 0 < 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
      linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 1) ζ hδ hA₀ (by linarith) (by linarith) hζ1 N hN
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx lam hfam M₁ M₂ hR a b ha hb u v huv β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0parT70 δ C E ζ ζβ ι ϱ k ≤ B0parT70 δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν β c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro q _ ξ hq t' ht' u' v' hu' hv'
      have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
        (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq t' ht'
      rw [← hLdef] at key
      refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans key ?_)
      · have hset : Finset.Ioc (max u' a) (min v' b) =
            (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
        rw [hset, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ioc] at hm
        dsimp only
        by_cases hab : a < m ∧ m ≤ b
        · rw [if_pos hab, if_pos hab]
          have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
          have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
              I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
          rw [hexp, Complex.cpow_add _ _ hm0]
          simp only [hν]
          ring
        · rw [if_neg hab, if_neg hab]; ring
      · rw [show -(A1par C E ζ ζβ ι ϱ k + 1) = -A1par C E ζ ζβ ι ϱ k + -1 by ring,
          Real.rpow_add hL0, Real.rpow_neg_one]
        have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k) := by positivity
        have hc2 : C₂ * L⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
        calc C₂ * (M₁ : ℝ) * (L ^ (-A1par C E ζ ζβ ι ϱ k) * L⁻¹) =
            (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) := by ring
          _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) :=
            mul_le_mul_of_nonneg_right hc2 hp
          _ = _ := one_mul _
    exact hmain x hxx₀ lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith
end KcShiftTII.F

end

section

namespace KcShiftTII

set_option maxHeartbeats 1000000 in

theorem cor62Sigma_to_blockIISigmaT70 : Cor62SigmaStmtT70 → BlockIISigmaStmtT70 := by
  intro hC θ₂ ζ ι ϱ h1 h2 h3 h4 h5 h6 h7 h8 δ C E hδ hδ2 hC0 hE ζβ hζβ F hF k hk hι
    t A₀ A₁ A₂ B₀ N hN
  have hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hδ, hδ2, hC0, hE, hζβ, hF, hk, hι⟩
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hC θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  refine ⟨C₀, hC₀, x₀, hx₀, fun x hx => ?_⟩
  intro L z lam hl1 hlk hsep P inA V Aset uval M₁ M₂ hM₁ hM₂ hX1 hX2 a b ha hb u v huv β hβ
    hβs c hc ς hς hcs
  have key := hmain x hx lam ⟨hl1, hlk, hsep⟩ M₁ M₂
    ⟨hM₁, hM₂, hX1, hX2, le_rfl, le_rfl, le_rfl, le_rfl⟩ a b ha hb u v huv β hβ hβs c hc
    ς hς hcs
  convert key using 7
  all_goals (try rfl)
  all_goals (ext y; simp only [Aset, KcShiftTII.Aset, inA, InA, P, markSet, uval, Finset.mem_filter])
end KcShiftTII

end

section

noncomputable section
open scoped BigOperators
open Finset

namespace KcShiftP71

namespace T2
open KcShiftTII KcShiftTII.HA

lemma B0_leT70 {θ₂ ζ ι ϱ C E ζ' : ℝ} {k : ℕ} (hζ : ζ ≤ ζ') :
    B0parT70 (1 / 11) C E ζ' ζ' ι ϱ k ≤ B071T70 θ₂ ζ ι ϱ C E k := by
  have hF : Fpar C E ζ' ζ' ≤ E + 4 * C - 2 * ζ := by unfold Fpar; linarith
  have ht := t_mono (c := (1 / 2) * (ι * (k : ℝ) - ϱ)) hF
  simp only [B071T70, B0parT70, A0par, A2par, tpar]
  refine max_le_max (max_le_max ?_ ?_) ?_
  · linarith
  · linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
section Sets
variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
end Sets
section F
variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
end F

set_option maxHeartbeats 4000000 in

theorem typeIIPart_coreT70 (hB : BlockIISigmaStmtT70) (hsig : SigmaPrimesHyp) : TypeIIPartStmtT70 := by
  classical
  intro θ₂ ζ ι ϱ C E ζ' k hH hζ' hζ'1 hF' N hN _
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hC, hE, hF, hk, hιk⟩ := hH
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hP : ParamHyp θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hC, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith⟩
  have hB0 := B0par_ge_twoT70 hP
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hB θ₂ ζ' ι ϱ hθ hθ2 hθζ' hζ'1 h12 hι hϱ1 hϱ2 (1 / 11) C E
    (by norm_num) (by norm_num) hC hE ζ' (Or.inr rfl) (by linarith) k hk
    (by linarith) N hN
  have hBlk : ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ,
      Family x k lam (B0parT70 (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → β n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (AsetI x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx lam hFl M₁ M₂ h1 h2 h3 h4 u v huv β hβ hβs c hc ς hς hcς
    exact hmain x hx lam hFl.1 hFl.2.1 hFl.2.2 M₁ M₂ h1 h2 h3 h4 M₁ (2 * M₁) le_rfl le_rfl
      u v huv β hβ hβs c hc ς hς hcς
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large (ζ := ζ') N hθ (by linarith) hθζ' hk
  obtain ⟨x₂, _, hsig'⟩ := hsig
  refine ⟨18 * C₀, by positivity,
    max (max x₀ x₁) (max x₂ (Real.exp (((N.natAbs : ℝ) + 1) ^ 2))),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : Real.exp (((N.natAbs : ℝ) + 1) ^ 2) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  intro lam hFam W u v hWJ
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hLN2 : ((N.natAbs : ℝ) + 1) ^ 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hFl : Family x k lam (B0parT70 (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (B0_leT70 hζζ'.le) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0parT70 (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  set z := Real.exp (L ^ ζ') with hzdef
  have hzN : (N.natAbs : ℝ) < z := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L ^ ζ' := Real.rpow_le_rpow_of_exponent_le hL1.le h12.le
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hLN2
    have h3 := Real.add_one_le_exp (L ^ ζ')
    linarith
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := F71 x N k lam W u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => F71_zero_of_lt hWJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => F71_zero_of_small hWJ h
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hc : ∀ w, ‖cP W w‖ ≤ 1 := by
      intro w; unfold cP; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
      · simp
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂ W hWJ.1
    have hb := hBlk x hxx₀ lam hFl M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge) hsmall hbig
      u' v' huv (betaR x N z Vc L C M₂) hβ hβs (cP W) hc _ hς hcς
    rw [AsetI_eq, block_eq hN hxpos.le hWJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    set Bk := ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
      nuz z d * cV Vc r * Rz z r * F (d * r) with hBk
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, ← e, hSdef]
        unfold Sbound Scl71
        ring
end T2

theorem typeIIPart_of_blockIIT70 (hB : KcShiftTII.BlockIISigmaStmtT70) : TypeIIPartStmtT70 :=
  T2.typeIIPart_coreT70 hB sigma_primes
end KcShiftP71
end

end

section

namespace KcShiftP71
open Finset Filter

set_option maxHeartbeats 1000000 in

theorem prop71_of_blocksT70 (hVR : VaughanRoughStmt) (hL : LhsStmt) (hII : TypeIIPartStmtT70)
    (hI : TypeIPartStmt) (hT : TrivialCaseStmt) : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (4 * ϱ * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) * ι + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) := by
  intro θ₂ ζ ι ϱ hθ hθ' hθζ hζ hι hιϱ hϱ C E hC hE F hF k hk hιk t A₀ A₂ B₀ A hA N hN hNe
  have hFdef : F = E + 4 * C - 2 * ζ := rfl
  have htdef : t = F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) := rfl
  have hA0def : A₀ = t + 1 := rfl
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A₀ := by rw [hA0def, htdef]; linarith
  have hB2 : 2 ≤ B₀ := by
    have h12 : 2 ≤ 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) := by nlinarith
    exact le_trans h12 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBdef : B₀ = B071T70 θ₂ ζ ι ϱ C E k := rfl
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set c := Real.log 2 + 2 * Cm / Real.log 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set cK := c ^ k with hcK
  have hcK0 : 0 ≤ cK := pow_nonneg hc0 k
  have common : ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → ∀ lam : ℕ → ℝ,
      Fam71 x k lam B₀ θ₂ →
      1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ 3 ≤ Scl71 k lam ∧
        0 ≤ Vmass71 k lam ∧ Vmass71 k lam ≤ cK := by
    intro x hxe lam hfam
    obtain ⟨hl1, _, hsep⟩ := hfam
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have h1 : Real.exp 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hLx : 1 ≤ Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlx : 1 ≤ Real.log (Real.log x) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact h1
    have hlam1 : 2 ≤ lam 1 := by nlinarith
    have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith, hsep⟩
    have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := by
      intro i
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · rw [h0]; linarith
      · have := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
        linarith
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      exact (KcShiftP71.TypeI.lam_pos hadm i hi'.1 hi'.2).le
    refine ⟨hLx, hlx, ?_, ?_, Vmass_le Cm hCm hM k lam hlamI⟩
    · unfold Scl71
      have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg hsum hl2.le
      linarith
    · unfold Vmass71
      exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))
  by_cases htriv : E + 4 * C ≤ 1
  · obtain ⟨C₀, hC₀, x₀, hx₀, H⟩ := hT θ₂ k hθ hθ' hk B₀ hB2 N hN hNe
    refine ⟨C₀, hC₀, max x₀ (Real.exp (Real.exp 1)), le_trans hx₀ (le_max_left _ _), ?_⟩
    intro x hx L Ser Sa lam h1 h2 h3 P inA Aset Scl W hW1 hW2 u v huv
    have hAs : Aset = Aset71 k lam := by
      ext a
      simp only [Aset, Aset71, Finset.mem_filter, inA, InA71, P, markSet71]
    rw [hAs] at huv ⊢
    have hfam : Fam71 x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
    have key := H x (le_trans (le_max_left _ _) hx) lam hfam W u v ⟨hW1, hW2, huv⟩
    show |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * (Scl71 k lam * x *
      Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) + x * Real.log x ^ (-A))
    obtain ⟨hLx, hlx, hScl, _, _⟩ := common x (le_trans (le_max_right _ _) hx) lam hfam
    have hx0 : 0 < x := by
      have := Real.exp_pos (Real.exp 1); linarith [le_trans (le_max_right _ _) hx]
    have hpow : Real.log x ≤ Real.log x ^ (3 / 2 - C - E / 2) := by
      have he : (1 : ℝ) ≤ 3 / 2 - C - E / 2 := by linarith
      have := Real.rpow_le_rpow_of_exponent_le hLx he
      rwa [Real.rpow_one] at this
    have hX2 : 0 ≤ x * Real.log x ^ (-A) := by positivity
    have hlog0 : 0 ≤ Real.log x := by linarith
    calc |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * x * Real.log x := key
      _ ≤ C₀ * (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
          x * Real.log x ^ (-A)) := by
        have h1' : x * Real.log x ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
            Real.log (Real.log x) := by
          have hp0 : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := by linarith
          have hm := mul_le_mul hpow hlx (by norm_num) hp0
          rw [mul_one] at hm
          have hll : 0 ≤ Real.log (Real.log x) := by linarith
          have hpos : 0 ≤ x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)) :=
            mul_nonneg hx0.le (mul_nonneg hp0 hll)
          calc x * Real.log x
              ≤ x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)) :=
                mul_le_mul_of_nonneg_left hm hx0.le
            _ ≤ Scl71 k lam * (x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x))) :=
                le_mul_of_one_le_left hpos (by linarith)
            _ = _ := by ring
        calc C₀ * x * Real.log x = C₀ * (x * Real.log x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
  · replace htriv := not_le.mp htriv
    set ζ' := (max (max ζ (1 / 2)) θ₂ + min 1 ((E + 4 * C) / 2)) / 2 with hζ'
    have hF' : 0 < E + 4 * C - 2 * ζ := by rw [← hFdef]; exact hF
    have hm1 : max (max ζ (1 / 2)) θ₂ < min 1 ((E + 4 * C) / 2) :=
      max_lt (max_lt (lt_min hζ (by linarith)) (lt_min (by norm_num) (by linarith)))
        (lt_min (by linarith) (by linarith))
    have hlo : max (max ζ (1 / 2)) θ₂ < ζ' := by rw [hζ']; linarith
    have hhi : ζ' < min 1 ((E + 4 * C) / 2) := by rw [hζ']; linarith
    have hz1 : ζ' < 1 := lt_of_lt_of_le hhi (min_le_left _ _)
    have hz2 : ζ' < (E + 4 * C) / 2 := lt_of_lt_of_le hhi (min_le_right _ _)
    have hzζ : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlo
    have hzh : 1 / 2 < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlo
    have hzθ : θ₂ < ζ' := lt_of_le_of_lt (le_max_right _ _) hlo
    have hzmax : max (1 / 2) (max θ₂ ζ) < ζ' := max_lt hzh (max_lt hzθ hzζ)
    have hyp : Hyp71 θ₂ ζ ι ϱ C E k := ⟨hθ, hθ', hθζ, hζ, hι, hιϱ, hϱ, hC, hE, hF, hk, hιk⟩
    obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ :=
      hII θ₂ ζ ι ϱ C E ζ' k hyp hzmax hz1 (by linarith) N hN hNe
    obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := hI θ₂ ζ' k hθ hθ' hzθ hz1 hk B₀ hB2 A hA N hN hNe
    obtain ⟨xL, hxL, HL⟩ := hL θ₂ ζ' k hθ hzθ hz1 hk B₀ hB2 N hN hNe
    obtain ⟨x₃, hx₃, H3⟩ := eventually_pow_le A hA
    refine ⟨cK * C₂ + cK * C₁ + 1, by positivity,
      max (max (max x₁ x₂) (max xL x₃)) (Real.exp (Real.exp 1)),
      le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
    intro x hx L Ser Sa lam h1 h2 h3 P inA Aset Scl W hW1 hW2 u v huv
    have hAs : Aset = Aset71 k lam := by
      ext a
      simp only [Aset, Aset71, Finset.mem_filter, inA, InA71, P, markSet71]
    rw [hAs] at huv ⊢
    have hfam : Fam71 x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
    have hWJ : WJ71 x k lam W u v := ⟨hW1, hW2, huv⟩
    show |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ (cK * C₂ + cK * C₁ + 1) *
      (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
        x * Real.log x ^ (-A))
    have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
    have hxm := le_trans (le_max_left _ _) hx
    have hx1' : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxm
    have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxm
    have hxL' : xL ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm
    have hx3' : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm
    obtain ⟨hLx, hlx, hScl, hV0, hVK⟩ := common x hxe lam hfam
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have hX1 : 0 ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) := by
      have : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ Scl71 k lam := by linarith
      positivity
    have hX2 : 0 ≤ x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
      positivity
    by_cases hVz : Vmass71 k lam = 0
    · obtain ⟨e1, e2⟩ := lhs_main_zero_of_V x N k lam W u v hVz
      rw [e1, e2, sub_zero, abs_zero]
      positivity
    have hVpos : 0 < Vmass71 k lam := lt_of_le_of_ne hV0 (Ne.symm hVz)
    set V := Vmass71 k lam with hVdef
    set z := Real.exp (Real.log x ^ ζ') with hz
    set Fn := F71 x N k lam W u v with hFn
    have hx1 : (1 : ℝ) < x := by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)]
    have hU1 : (1 : ℝ) ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
    have hS := hVR (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) hU1 hU1 Fn
      (F71_support x hx1 N k lam W u v huv)
    have hLb := HL x hxL' lam hfam W u v hWJ
    have h1b := H1 x hx1' lam hfam W u v hWJ
    have h2b := H2 x hx2' lam hfam W u v hWJ
    have h3b := H3 x hx3'
    set S := ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n * Rz z n * Fn n
    set a1 := V * S - lhs71 x N k lam W u v
    set b1 := T1 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) Fn -
      T2 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn - (1 / V) * main71 x N k lam W u v
    set c1 := T3 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn
    have hdec : lhs71 x N k lam W u v - main71 x N k lam W u v = -a1 + V * b1 + V * c1 := by
      have hVV : V * (1 / V) = 1 := by field_simp
      simp only [a1, b1, c1]
      rw [hS]
      linear_combination (main71 x N k lam W u v) * hVV
    rw [hdec]
    have ha : |a1| ≤ x * Real.log x ^ (-A) := le_trans hLb h3b
    have hb : V * |b1| ≤ cK * (C₁ * x * Real.log x ^ (-A)) :=
      mul_le_mul hVK h1b (abs_nonneg _) hcK0
    have hc' : V * |c1| ≤ cK * (C₂ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
        Real.log (Real.log x)) := mul_le_mul hVK h2b (abs_nonneg _) hcK0
    calc |-a1 + V * b1 + V * c1| ≤ |a1| + V * |b1| + V * |c1| := by
          have e1 := abs_add_le (-a1 + V * b1) (V * c1)
          have e2 := abs_add_le (-a1) (V * b1)
          rw [abs_neg] at e2
          rw [abs_mul, abs_of_pos hVpos] at e1 e2
          linarith
      _ ≤ (cK * C₂ + cK * C₁ + 1) *
          (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
            x * Real.log x ^ (-A)) := by
        nlinarith [mul_nonneg hcK0 hC₂.le, mul_nonneg hcK0 hC₁.le]
end KcShiftP71

end

section

namespace KcShiftP71

theorem prop71_finalT70 (h33 : KcShiftTII.Prop33hStmtT70) (h34 : KcShiftTII.Prop34hStmtT70)
    (hI : TypeIPartStmt) : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (4 * ϱ * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) * ι + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  prop71_of_blocksT70 vaughanRough lhs
    (typeIIPart_of_blockIIT70
      (KcShiftTII.cor62Sigma_to_blockIISigmaT70
        (KcShiftTII.F.perronSigmaT70
          (KcShiftTII.HA.thm23hSigma_assembleT70 KcShiftTII.HA.squareSigma h33 h34))))
    hI trivialCase
end KcShiftP71

end

section

theorem Conjectures.Goldbach.KcShiftProp71WeightedCountT70 : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (4 * ϱ * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) * ι + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  KcShiftP71.prop71_finalT70
    (KcShiftTII.HB.prop33h_of_lem41T70 KcShiftTII.L41.lem41)
    (KcShiftTII.C2Red.prop34h_of_section5T70 KcShiftTII.C2Bad.minBadShiftT70
      KcShiftTII.minTransferShiftT70 KcShiftTII.C1.minContrShiftT70 KcShiftTII.lem51 KcShiftTII.lem52)
    KcShiftP71.TypeI.typeI_proof

end
