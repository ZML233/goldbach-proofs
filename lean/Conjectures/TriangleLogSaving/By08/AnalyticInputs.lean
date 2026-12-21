import Main
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.TwistedPrefix
import Conjectures.TriangleLogSaving.Pr08.Tail
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMean
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryPrimePowers

namespace Conjectures.TriangleLogSaving.By08Proof

open Finset Filter Topology
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ArithmeticFunction.vonMangoldt

lemma mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p inst s x

theorem grh_strip :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
  intro Q _ χ s h0 h1 hz
  exact LFunction_eq_zero_re Q χ s h0 h1 hz

private lemma twistedVonMangoldt_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    GoldbachProgression.twistedVonMangoldt χ Y =
      ∑ n ∈ Finset.Icc 1 Y, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q) := by
  unfold GoldbachProgression.twistedVonMangoldt
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos Y)]
  rw [ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero, zero_add]
  refine Finset.sum_congr (by ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) ?_
  intro n _
  ring

private lemma twistedVonMangoldt_modOne (Y : ℕ) :
    GoldbachProgression.twistedVonMangoldt (1 : DirichletCharacter ℂ 1) Y =
      ((∑ n ∈ Finset.Icc 1 Y, Λ n : ℝ) : ℂ) := by
  rw [twistedVonMangoldt_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu : IsUnit (n : ZMod 1) := (ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n)
  rw [MulChar.one_apply hu, mul_one]

private lemma not_prime_vonMangoldt_sum_le {Y : ℕ} (hY : 4 ≤ Y) :
    (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ n.Prime), Λ n) ≤
      2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
  have h := Chebyshev.psi_sub_theta_le (x := (Y : ℝ)) (by exact_mod_cast (show 1 ≤ Y by omega))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have hsub : (Finset.Icc 1 Y).filter (fun n => ¬ n.Prime) ⊆
      (Finset.Ioc 0 Y).filter (fun n => ¬ n.Prime) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hr⟩, h2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans h

private lemma small_prime_vonMangoldt_sum_le {Y : ℕ} (hY : 4 ≤ Y) :
    (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n < 5), Λ n) ≤
      4 * Real.log (Y : ℝ) := by
  have hsub : (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n < 5) ⊆ Finset.Icc 1 4 := by
    intro n hn
    obtain ⟨h1, _, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by omega⟩
  calc
    (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n < 5), Λ n)
      ≤ ∑ n ∈ Finset.Icc 1 4, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _n ∈ Finset.Icc 1 4, Real.log (Y : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hn4⟩ := Finset.mem_Icc.mp hn
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (hn4.trans hY)))
    _ = 4 * Real.log (Y : ℝ) := by
        rw [Finset.sum_const, show (Finset.Icc 1 4).card = 4 by decide, nsmul_eq_mul]
        push_cast
        ring

theorem no_all_ones_nontrivial_char :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ Y : ℕ, 4 ≤ Y →
        (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ Y → χ (p : ZMod q) = 1) →
        (Y : ℝ) ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
  obtain ⟨C₀, hC₀, hT⟩ := LinnikK3Outside.twistedPrefix grh_strip
  refine ⟨2 * C₀ + 16, by positivity, ?_⟩
  intro q _ χ hχ Y hY hall
  have hY2 : 2 ≤ Y := by omega
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hYR : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let LqY : ℝ := Real.log (2 * (q : ℝ) * (Y : ℝ))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log (Y : ℝ) := Real.log_le_log (by norm_num) hYR
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith
  have hlogY_le : Real.log (Y : ℝ) ≤ LqY :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hLqY_ge1 : (1 : ℝ) ≤ LqY := hlogY_ge1.trans hlogY_le
  have hsqY_ge2 : (2 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  -- Step 1: lower bound psi(Y) from GRH at modulus 1.
  let psiY : ℝ := ∑ n ∈ Finset.Icc 1 Y, Λ n
  have h1 := hT 1 (1 : DirichletCharacter ℂ 1) Y hY2
  have hP1 : GoldbachProgression.principalMainTerm (1 : DirichletCharacter ℂ 1) Y = (Y : ℂ) := by
    unfold GoldbachProgression.principalMainTerm
    exact ite_eq_left rfl
  rw [hP1, twistedVonMangoldt_modOne] at h1
  have hpsi_dev : |psiY - (Y : ℝ)| ≤ C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 := by
    have hnorm : ‖((psiY : ℂ) - (Y : ℂ))‖ = |psiY - (Y : ℝ)| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at h1
    have hL1 : Real.log (2 * ((1 : ℕ) : ℝ) * (Y : ℝ)) ≤ LqY :=
      Real.log_le_log (by push_cast; linarith) (by push_cast; nlinarith)
    have hL1_nn : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ) * (Y : ℝ)) :=
      Real.log_nonneg (by push_cast; linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL1_nn hL1 2) (by positivity))
  have hY_sub_psi : (Y : ℝ) - psiY ≤ C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 := by
    have := neg_abs_le (psiY - (Y : ℝ))
    linarith
  -- Step 2: upper bound ‖Sχ‖ from GRH for χ ≠ 1.
  let Sχ : ℂ := ∑ n ∈ Finset.Icc 1 Y, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)
  have hSχ_le : ‖Sχ‖ ≤ C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 := by
    have h2 := hT q χ Y hY2
    have hPq : GoldbachProgression.principalMainTerm χ Y = 0 := by
      unfold GoldbachProgression.principalMainTerm
      exact ite_eq_right hχ
    rw [hPq, sub_zero, twistedVonMangoldt_eq_sum] at h2
    exact h2
  -- Step 3: bound ‖(psiY : ℂ) - Sχ‖ using χ(p) = 1 for all primes 5 ≤ p ≤ Y.
  have hdiff_le : ‖(psiY : ℂ) - Sχ‖ ≤ 16 * Real.sqrt (Y : ℝ) * LqY ^ 2 := by
    have hrewrite : (psiY : ℂ) - Sχ =
        ∑ n ∈ Finset.Icc 1 Y, ((Λ n : ℝ) : ℂ) * (1 - χ (n : ZMod q)) := by
      dsimp [psiY, Sχ]
      rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrewrite]
    have hterm : ∀ n ∈ Finset.Icc 1 Y,
        ‖((Λ n : ℝ) : ℂ) * (1 - χ (n : ZMod q))‖ ≤
          2 * ((if ¬ n.Prime then Λ n else 0) + (if n.Prime ∧ n < 5 then Λ n else 0)) := by
      intro n hn
      have hnY : n ≤ Y := (Finset.mem_Icc.mp hn).2
      by_cases hnp : n.Prime
      · by_cases hn5 : 5 ≤ n
        · have hχ1 : χ (n : ZMod q) = 1 := hall n hnp hn5 hnY
          have hnotlt : ¬ n < 5 := by omega
          rw [hχ1, sub_self, mul_zero, norm_zero, ite_eq_right (not_not.mpr hnp),
            ite_eq_right (fun h => hnotlt h.2)]
          norm_num
        · have hlt5 : n < 5 := by omega
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hnorm2 : ‖(1 : ℂ) - χ (n : ZMod q)‖ ≤ 2 := by
            calc
              ‖(1 : ℂ) - χ (n : ZMod q)‖ ≤ ‖(1 : ℂ)‖ + ‖χ (n : ZMod q)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by rw [norm_one]; linarith [χ.norm_le_one (n : ZMod q)]
              _ = 2 := by norm_num
          rw [ite_eq_right (not_not.mpr hnp), ite_eq_left ⟨hnp, hlt5⟩, zero_add]
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hnorm2 : ‖(1 : ℂ) - χ (n : ZMod q)‖ ≤ 2 := by
          calc
            ‖(1 : ℂ) - χ (n : ZMod q)‖ ≤ ‖(1 : ℂ)‖ + ‖χ (n : ZMod q)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith [χ.norm_le_one (n : ZMod q)]
            _ = 2 := by norm_num
        rw [ite_eq_left hnp, ite_eq_right (fun h => hnp h.1), add_zero]
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    calc
      ‖∑ n ∈ Finset.Icc 1 Y, ((Λ n : ℝ) : ℂ) * (1 - χ (n : ZMod q))‖
        ≤ ∑ n ∈ Finset.Icc 1 Y, ‖((Λ n : ℝ) : ℂ) * (1 - χ (n : ZMod q))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 Y,
            2 * ((if ¬ n.Prime then Λ n else 0) + (if n.Prime ∧ n < 5 then Λ n else 0)) :=
          Finset.sum_le_sum hterm
      _ = 2 * ((∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ n.Prime), Λ n) +
            (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n < 5), Λ n)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ ≤ 2 * (2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) + 4 * Real.log (Y : ℝ)) := by
          gcongr
          · exact not_prime_vonMangoldt_sum_le hY
          · exact small_prime_vonMangoldt_sum_le hY
      _ ≤ 16 * Real.sqrt (Y : ℝ) * LqY ^ 2 := by
          have hLY_sq : Real.log (Y : ℝ) ≤ LqY ^ 2 := by nlinarith
          have h1L : Real.log (Y : ℝ) ≤ Real.sqrt (Y : ℝ) * LqY ^ 2 := by
            nlinarith
          have hsqLY : Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤ Real.sqrt (Y : ℝ) * LqY ^ 2 :=
            mul_le_mul_of_nonneg_left hLY_sq (Real.sqrt_nonneg _)
          nlinarith
  have hpsi_le : psiY ≤ ‖Sχ‖ + ‖(psiY : ℂ) - Sχ‖ := by
    have hnn : 0 ≤ psiY := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have htri : ‖(psiY : ℂ)‖ ≤ ‖Sχ‖ + ‖(psiY : ℂ) - Sχ‖ := by
      have heq : (psiY : ℂ) = Sχ + ((psiY : ℂ) - Sχ) := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    rwa [Complex.norm_real, Real.norm_of_nonneg hnn] at htri
  calc
    (Y : ℝ) = ((Y : ℝ) - psiY) + psiY := by ring
    _ ≤ C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 + (‖Sχ‖ + ‖(psiY : ℂ) - Sχ‖) := by linarith
    _ ≤ C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 +
          (C₀ * Real.sqrt (Y : ℝ) * LqY ^ 2 + 16 * Real.sqrt (Y : ℝ) * LqY ^ 2) := by
        linarith
    _ = (2 * C₀ + 16) * Real.sqrt (Y : ℝ) * LqY ^ 2 := by ring

theorem sparse_not_thick (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((((Finset.Ico X (2 * X)).filter fun n =>
          Even n ∧ ¬ BuyiPr08.PrimeMatrix.Community.thick (1 / 8) n).card : ℝ) *
        (Real.log (X : ℝ)) ^ d) ≤ C * (X : ℝ) := by
  have hm : BuyiPr08.Subtable.MeanInput goldbachBinarySingularSeries := by
    intro j
    have hfun :
        (fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N,
          BuyiPr08.Subtable.dev goldbachBinarySingularSeries n) =
        (fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N,
          |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)|) := by
      ext N
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold BuyiPr08.Subtable.dev BuyiPr08.Subtable.weighted
      rw [goldbachBinaryWeighted_eq_sum]
    rw [hfun]
    exact goldbachBinaryWeighted_mean_isBigO j
  have hs : BuyiPr08.Subtable.LowerInput goldbachBinarySingularSeries :=
    fun _ he hn => one_le_goldbachBinarySingularSeries_of_even he hn
  have hsp := BuyiPr08.Subtable.sparse_enough hm hs (by norm_num : (1 / 2 : ℝ) < 1) d
  obtain ⟨C₀, hC₀, hO⟩ := hsp.exists_pos
  have hmany := BuyiPr08.Subtable.many (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hO
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hmany
  refine ⟨2 * C₀, by positivity, max 3 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXN1 : N₁ ≤ 2 * X := by
    have : N₁ ≤ X := ((le_max_left N₁ N₂).trans (le_max_right 3 _)).trans hX
    omega
  have hXN2 : N₂ ≤ X := ((le_max_right N₁ N₂).trans (le_max_right 3 _)).trans hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog2X_ge : Real.log (X : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast (show X ≤ 2 * X by omega))
  have hlog2X_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) := lt_of_lt_of_le hlogX_pos hlog2X_ge
  have hbound := hN₁ (2 * X) hXN1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog2X_pos.le d))] at hbound
  have h1 : ((((Finset.Ico X (2 * X)).filter fun n =>
      Even n ∧ ¬ BuyiPr08.PrimeMatrix.Community.thick (1 / 8) n).card : ℝ)) ≤
      C₀ * (((2 * X : ℕ) : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ d) := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hbound
    intro n hn
    rw [mem_filter_any] at hn
    obtain ⟨hnI, hev, hnthick⟩ := hn
    obtain ⟨hXn, hn2X⟩ := Finset.mem_Ico.mp hnI
    rw [mem_filter_any]
    refine ⟨?_, ?_⟩
    · unfold BuyiPr08.Subtable.evens
      rw [mem_filter_any]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hn2X.le⟩, hev⟩
    · intro hen
      have hth := (hN₂ n (hXN2.trans hXn) hen).1
      rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] at hth
      exact hnthick hth
  calc
    ((((Finset.Ico X (2 * X)).filter fun n =>
        Even n ∧ ¬ BuyiPr08.PrimeMatrix.Community.thick (1 / 8) n).card : ℝ) *
      (Real.log (X : ℝ)) ^ d)
      ≤ (C₀ * (((2 * X : ℕ) : ℝ) / (Real.log ((2 * X : ℕ) : ℝ)) ^ d)) *
          (Real.log (X : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogX_pos.le d)
    _ ≤ (C₀ * (((2 * X : ℕ) : ℝ) / (Real.log (X : ℝ)) ^ d)) * (Real.log (X : ℝ)) ^ d := by
        gcongr
    _ = 2 * C₀ * (X : ℝ) := by
        have hne : (Real.log (X : ℝ)) ^ d ≠ 0 := pow_ne_zero d hlogX_pos.ne'
        push_cast
        field_simp [hne]

end Conjectures.TriangleLogSaving.By08Proof
