import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner006
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Rows

-- SPDX-License-Identifier: Apache-2.0
/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

-- Equal-column specialization of the approved Singmaster analytic estimates.
-- For the mathematical argument see ZeHua Lu, Prime divisors of quotients of
-- consecutive products and a problem of Erdős (2026), Appendix,
-- https://doi.org/10.5281/zenodo.25519038. Only odd prime valuations are used.

namespace Paired686
open Singmaster Filter
open scoped Real
open Finset

theorem equal_column_scale_aux (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (L X : ℝ)
    (hX : X = L ^ (2 / 3 + ε / 2 : ℝ)) (hL1 : 1 ≤ L) (hL2 : 4 ≤ L ^ (ε / 2 : ℝ))
    (hbig : 4 * (81 * 11 * 300001) ≤ (2 * X) ^ (9 / 20 : ℝ)) (hY8 : 8 ≤ 2 * X)
    (hlogY : 100 * Real.log (2 * X) ≤ X) (hE4 : 1003 * Real.log (2 * X) ≤ 4 * L)
    (m m' n n' : ℕ) (hm' : m' ≤ m) (hmn : m < n) (hnn : n < n') (hn : Real.log n' = L)
    (hyp : Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (m : ℝ) - m' ∨
      (Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ m' ∧ Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (n' : ℝ) - n)) :
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10 : ℝ))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  have hL0 : 0 < L := by linarith
  have hXge : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < 2 * X := by linarith
  have hn'pos : (0 : ℝ) < n' := by
    have : (n' : ℝ) ≠ 0 := by
      intro h
      rw [h, Real.log_zero] at hn
      linarith
    positivity
  have hexpL : Real.exp L = n' := by rw [← hn, Real.exp_log hn'pos]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set A : ℝ := (2 * X) ^ (1 / 100 : ℝ) with hAdef
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hAY : A ≤ 2 * X := by
    calc A ≤ (2 * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * X := Real.rpow_one _
  have hlog2h : 1 / 2 ≤ Real.log 2 := by linarith
  have hiprops : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, X ≤ i ∧ (i : ℝ) ≤ 2 * X ∧
      X / 2 ≤ i * Real.log 2 ∧ (i : ℝ) * Real.log 2 ≤ 2 * X ∧ (0 : ℝ) < i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have h1 : X ≤ i := (Nat.le_ceil X).trans (by exact_mod_cast hi1)
    have h2 : (i : ℝ) ≤ 2 * X := (Nat.cast_le.2 hi2).trans (Nat.floor_le hY0.le)
    have h3 : X * (1 / 2) ≤ X * Real.log 2 := mul_le_mul_of_nonneg_left hlog2h hXpos.le
    have h4 : X * Real.log 2 ≤ i * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : (i : ℝ) * Real.log 2 ≤ i * 1 := mul_le_mul_of_nonneg_left hlog2'.le (by linarith)
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  have hlogQ : ∀ i : ℕ, Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := fun i => by
    rw [Real.log_pow]
  let v : ℤ → ℤ → ℤ → ℤ → ℝ := fun a a' b b' => (a : ℝ) * m + a' * m' + b * n + b' * n'
  have hv : ∀ a a' b b', v a a' b b' = 0 ∨ 1 ≤ |v a a' b b'| := by
    intro a a' b b'
    have h : v a a' b b' = ((a * m + a' * m' + b * n + b' * n' : ℤ) : ℝ) := by
      simp only [v]; push_cast; ring
    rw [h]
    by_cases h0 : (a * m + a' * m' + b * n + b' * n' : ℤ) = 0
    · left; rw [h0]; simp
    · right
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
  have hLX : L ≤ X ^ (3 / 2 : ℝ) := by
    rw [hX, ← Real.rpow_mul hL0.le]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
  have hcount := count_ineq X L hXge hLX hL0.le hbig hY8
  have hJ : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, ⌈10 * L / X⌉₊ ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → a' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      b ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → b' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) := by
    intro i hi j hj a a' b b' ha ha' hb hb'
    obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hi
    have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
      rw [hlogQ]; positivity
    have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
      rw [hlogQ]; exact hQhi
    have hk : ∀ c : ℤ, c ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → |(c : ℝ)| ≤ A := fun c hc =>
      (abs_le_of_mem_Icc c _ hc).trans (Nat.floor_le hA0)
    have hm1 : (m : ℝ) ≤ n' := by exact_mod_cast (by omega : m ≤ n')
    have hm2 : (m' : ℝ) ≤ n' := by exact_mod_cast (by omega : m' ≤ n')
    have hm3 : (n : ℝ) ≤ n' := by exact_mod_cast (by omega : n ≤ n')
    have t1 : |(a : ℝ) * m| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a ha) hm1 (by positivity) hA0
    have t2 : |(a' : ℝ) * m'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a' ha') hm2 (by positivity) hA0
    have t3 : |(b : ℝ) * n| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk b hb) hm3 (by positivity) hA0
    have t4 : |(b' : ℝ) * n'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (hk b' hb') le_rfl (by positivity) hA0
    have e1 := abs_add_le ((a : ℝ) * m + a' * m' + b * n) (b' * n')
    have e2 := abs_add_le ((a : ℝ) * m + a' * m') (b * n)
    have e3 := abs_add_le ((a : ℝ) * m) (a' * m')
    have hvle : |v a a' b b'| ≤ (2 * X) ^ 3 * Real.exp L := by
      have h1 : |v a a' b b'| ≤ A * (4 * n') := by
        change |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ _
        linarith
      have h2 : A * (4 * n') ≤ (2 * X) ^ 3 * n' := by
        have hY2 : 4 ≤ (2 * X) ^ 2 := by nlinarith
        have h4 : 4 * A ≤ (2 * X) ^ 3 := by
          calc 4 * A ≤ 4 * (2 * X) := by linarith
            _ ≤ (2 * X) ^ 2 * (2 * X) := mul_le_mul_of_nonneg_right hY2 hY0.le
            _ = (2 * X) ^ 3 := by ring
        calc A * (4 * n') = (4 * A) * n' := by ring
          _ ≤ (2 * X) ^ 3 * n' := mul_le_mul_of_nonneg_right h4 hn'pos.le
      rw [hexpL]
      linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hQpos _), two_pow_pow_eq]
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ≤ Real.exp (Real.log (2 * X) * 1000) := by
      rw [← Real.rpow_def_of_pos hY0]
      exact Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    have hY3 : (2 * X) ^ 3 = Real.exp (3 * Real.log (2 * X)) := by
      have := Real.exp_nat_mul (Real.log (2 * X)) 3
      rw [Real.exp_log hY0] at this
      push_cast at this
      exact this.symm
    have hjge : 5 * L ≤ j * (i * Real.log 2) := by
      have h1 : 10 * L / X ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      have h2 : X / 2 ≤ i * Real.log 2 := hQlo
      calc 5 * L = 10 * L / X * (X / 2) := by field_simp; ring
        _ ≤ j * (i * Real.log 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |v a a' b b'| * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)
        ≤ (Real.exp (3 * Real.log (2 * X)) * Real.exp L) * Real.exp (Real.log (2 * X) * 1000) := by
          rw [← hY3]
          apply mul_le_mul hvle hR1 (Real.rpow_pos_of_pos hQpos _).le (by positivity)
      _ = Real.exp (L + 1003 * Real.log (2 * X)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (j * (i * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨i, hiI, hi⟩ := exists_good_index v hv X hXge _ _ hJ hcount
  obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hiI
  have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
    rw [hlogQ]; positivity
  have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
    rw [hlogQ]; exact hQhi
  have hLeps : L ^ (2 / 3 + ε : ℝ) = X * L ^ (ε / 2 : ℝ) := by
    rw [hX, ← Real.rpow_add hL0]; congr 1; ring
  refine ⟨(2 : ℝ) ^ i, one_lt_pow₀ (by norm_num) (by
      have : (1 : ℝ) ≤ i := by linarith
      have : 1 ≤ i := by exact_mod_cast this
      omega), ?_, ?_, ?_⟩
  ·
    rw [← hexpL]
    apply Real.exp_le_exp.2
    set s : ℝ := 3 / 2 - ε / 10 with hs
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have h1 : X / 2 ≤ Real.log ((2 : ℝ) ^ i) := by rw [hlogQ]; exact hQlo
    have h2 : (X / 2) ^ s ≤ Real.log ((2 : ℝ) ^ i) ^ s :=
      Real.rpow_le_rpow (by positivity) h1 hs0
    have h3 : (X / 2) ^ s = X ^ s / 2 ^ s := Real.div_rpow hXpos.le (by norm_num) s
    have h4 : X ^ s = L ^ ((2 / 3 + ε / 2) * s) := by rw [hX, ← Real.rpow_mul hL0.le]
    have h5 : L ^ (1 + ε / 2 : ℝ) ≤ L ^ ((2 / 3 + ε / 2) * s) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (exponent_ineq ε hε0 hε1)
    have h6 : L ^ (1 + ε / 2 : ℝ) = L * L ^ (ε / 2 : ℝ) := by
      rw [Real.rpow_add hL0, Real.rpow_one]
    have h7 : (2 : ℝ) ^ s ≤ 4 := by
      calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hs]; linarith)
        _ = 4 := by norm_num
    have h8 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h9 : L * 2 ^ s ≤ X ^ s := by
      calc L * 2 ^ s ≤ L * 4 := mul_le_mul_of_nonneg_left h7 hL0.le
        _ ≤ L * L ^ (ε / 2 : ℝ) := mul_le_mul_of_nonneg_left hL2 hL0.le
        _ ≤ X ^ s := by rw [h4, ← h6]; exact h5
    have h10 : L ≤ (X / 2) ^ s := by rw [h3, le_div_iff₀ h8]; exact h9
    exact h10.trans h2
  · intro a a' b b' j hj ha ha' hb hb'
    have hle : Real.log ((2 : ℝ) ^ i) ^ (1 / 100 : ℝ) ≤ A :=
      Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    exact hi j hj a a' b b' (mem_Icc_of_abs_le _ _ hA0 (ha.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (ha'.trans hle)) (mem_Icc_of_abs_le _ _ hA0 (hb.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (hb'.trans hle))
  ·
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp X := by
      calc Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ (2 * X) ^ (100 : ℝ) :=
            Real.rpow_le_rpow hQpos.le hQY (by norm_num)
        _ = Real.exp (Real.log (2 * X) * 100) := Real.rpow_def_of_pos hY0 _
        _ ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
    have hP : (2 : ℝ) ^ i ≤ Real.exp (2 * X) := by
      calc (2 : ℝ) ^ i = Real.exp (Real.log ((2 : ℝ) ^ i)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * X) := Real.exp_le_exp.2 hQY
    have key : (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤
        Real.exp (L ^ (2 / 3 + ε : ℝ)) := by
      calc (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp (2 * X) * Real.exp X :=
            mul_le_mul hP hR1 (Real.rpow_pos_of_pos hQpos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * X + X) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
          rw [hLeps]; linarith [mul_le_mul_of_nonneg_left hL2 hXpos.le])
    rcases hyp with h | ⟨h1, h2⟩
    · exact Or.inl (key.trans h)
    · exact Or.inr ⟨key.trans h1, key.trans h2⟩

theorem equal_column_scale : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ m m' n n' : ℕ,
    m' ≤ m → m < n → n < n' → N₀ ≤ n' →
    (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (m : ℝ) - m' ∨
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' ∧
        Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (n' : ℝ) - n)) →
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  intro ε hε0 hε1
  have hX : Tendsto (fun L : ℝ => L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hY : Tendsto (fun L : ℝ => 2 * L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    hX.const_mul_atTop two_pos
  have hy : ∀ᶠ y : ℝ in atTop, 4 * (81 * 11 * 300001) ≤ y ^ (9 / 20 : ℝ) ∧ 8 ≤ y ∧
      Real.log y ≤ 1 / 200 * y :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop _).and
      ((eventually_ge_atTop 8).and (eventually_log_le (by norm_num)))
  have hE : ∀ᶠ L : ℝ in atTop, (1003 ≤ L ∧ Real.log L ≤ 1 / 10000 * L) ∧
      4 ≤ L ^ (ε / 2 : ℝ) ∧ (4 * (81 * 11 * 300001) ≤ (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ^ (9 / 20 : ℝ) ∧
        8 ≤ 2 * L ^ (2 / 3 + ε / 2 : ℝ) ∧
        Real.log (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ≤ 1 / 200 * (2 * L ^ (2 / 3 + ε / 2 : ℝ))) :=
    ((eventually_ge_atTop (1003 : ℝ)).and (eventually_log_le (by norm_num))).and
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).eventually_ge_atTop 4).and
        (hY.eventually hy))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hE
  refine ⟨Real.exp L₀, fun m m' n n' hm' hmn hnn hN hyp => ?_⟩
  have hn'pos : (0 : ℝ) < n' := lt_of_lt_of_le (Real.exp_pos _) hN
  have hLL : L₀ ≤ Real.log n' := (Real.le_log_iff_exp_le hn'pos).2 hN
  obtain ⟨⟨hL1, hLlog⟩, hL2, hbig, hY8, hlogY⟩ := hL₀ _ hLL
  set L : ℝ := Real.log n' with hLdef
  set X : ℝ := L ^ (2 / 3 + ε / 2 : ℝ) with hXdef
  have hL0 : 0 < L := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : Real.log X = (2 / 3 + ε / 2) * Real.log L := Real.log_rpow hL0 _
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE4 : 1003 * Real.log (2 * X) ≤ 4 * L := by
    rw [Real.log_mul (by norm_num) hXpos.ne', hlogX]
    have h1 : (2 / 3 + ε / 2) * Real.log L ≤ 7 / 6 * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlogL0
    linarith
  exact equal_column_scale_aux ε hε0 hε1 L X hXdef (by linarith) hL2 hbig hY8 (by linarith) hE4
    m m' n n' hm' hmn hnn rfl hyp

end Paired686
