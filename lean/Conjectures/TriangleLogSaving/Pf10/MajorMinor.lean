import Conjectures.TriangleLogSaving.Pf10.Defs
import Conjectures.TriangleLogSaving.Pf10.FSub
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMinorArcs

namespace Pf10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset MeasureTheory Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

private lemma eAdd_eq_e (x : ℝ) : eAdd x = e x := by
  unfold eAdd e
  congr 1
  ring

private lemma pExp_eq_sum_e (a b : ℕ) (α : ℝ) :
    pExp a b α = ∑ q ∈ Ioc a b, (if q.Prime then (1 : ℂ) else 0) * e (α * (q : ℝ)) := by
  unfold pExp
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [eAdd_eq_e]

private lemma fExp_eq_sum_e (Y c d : ℕ) (α : ℝ) :
    fExp Y c d α = ∑ x ∈ Ioc c d, (fSub Y x : ℂ) * e (α * (x : ℝ)) := by
  unfold fExp
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eAdd_eq_e]

private lemma continuous_pExp (a b : ℕ) : Continuous (pExp a b) := by
  unfold pExp eAdd
  fun_prop

private lemma continuous_fExp (Y c d : ℕ) : Continuous (fExp Y c d) := by
  unfold fExp eAdd
  fun_prop

private lemma periodic_pExp (a b : ℕ) : Function.Periodic (pExp a b) 1 := by
  intro α
  rw [pExp_eq_sum_e, pExp_eq_sum_e]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  exact e_periodic_mul_nat q α

private lemma periodic_fExp (Y c d : ℕ) : Function.Periodic (fExp Y c d) 1 := by
  intro α
  rw [fExp_eq_sum_e, fExp_eq_sum_e]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact e_periodic_mul_nat x α

private lemma pExp_eq_expSum (a b : ℕ) (α : ℝ) :
    pExp a b α = expSum (fun q => if q.Prime then (1 : ℂ) else 0) (Ioc a b) α := by
  rw [pExp_eq_sum_e]
  rfl

private lemma log_half_ge_half_log {Y : ℕ} (hY : 8 ≤ Y) :
    Real.log (Y : ℝ) / 2 ≤ Real.log ((Y / 2 : ℕ) : ℝ) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hsq : Y ≤ (Y / 2) * (Y / 2) := by
    have h1 : 4 ≤ Y / 2 := by omega
    have h2 : Y ≤ 2 * (Y / 2) + 1 := by omega
    nlinarith
  have hsq_real : (Y : ℝ) ≤ (((Y / 2 : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast (by simpa [sq] using hsq)
  have h1 := Real.log_le_log hY_pos hsq_real
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma integral_norm_sq_pExp_le {Y a b : ℕ} (hY : 8 ≤ Y)
    (ha : Y / 2 ≤ a) (hb : b ≤ 2 * Y) :
    ∫ α in (0 : ℝ)..1, ‖pExp a b α‖ ^ 2 ≤ 4 * (Real.log 4 + 4) * (Y : ℝ) / Real.log (Y : ℝ) := by
  have heq : (fun α : ℝ => ‖pExp a b α‖ ^ 2) =
      fun α : ℝ => ‖expSum (fun q => if q.Prime then (1 : ℂ) else 0) (Ioc a b) α‖ ^ 2 := by
    ext α; rw [pExp_eq_expSum]
  rw [heq, integral_norm_sq_expSum]
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog_half := log_half_ge_half_log hY
  have hsum_le :
      (∑ q ∈ Ioc a b, ‖if q.Prime then (1 : ℂ) else 0‖ ^ 2) ≤
        (2 / Real.log (Y : ℝ)) * Chebyshev.psi (b : ℝ) := by
    rw [Chebyshev.psi, Finset.mul_sum]
    have hsub : Ioc a b ⊆ Ioc 0 ⌊(b : ℝ)⌋₊ := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hq
      rw [Nat.floor_natCast]
      exact Finset.mem_Ioc.mpr ⟨by omega, hq2⟩
    calc
      ∑ q ∈ Ioc a b, ‖if q.Prime then (1 : ℂ) else 0‖ ^ 2
        ≤ ∑ q ∈ Ioc a b, (2 / Real.log (Y : ℝ)) * Λ q := by
          refine Finset.sum_le_sum fun q hq => ?_
          by_cases hp : q.Prime
          · simp only [hp, ↓reduceIte, norm_one, one_pow]
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
            have hq_ge : (Y / 2 : ℕ) ≤ q := ha.trans (le_of_lt (Finset.mem_Ioc.mp hq).1)
            have hlogq : Real.log (Y : ℝ) / 2 ≤ Real.log (q : ℝ) :=
              hlog_half.trans (Real.log_le_log
                (by exact_mod_cast (show 0 < Y / 2 by omega))
                (by exact_mod_cast hq_ge))
            have hmul : (2 / Real.log (Y : ℝ)) * (Real.log (Y : ℝ) / 2) = 1 := by
              field_simp [hlogY_pos.ne']
            linarith [mul_le_mul_of_nonneg_left hlogq
              (by positivity : 0 ≤ 2 / Real.log (Y : ℝ))]
          · simp only [hp, ↓reduceIte, norm_zero, sq, mul_zero]
            exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ q ∈ Ioc 0 ⌊(b : ℝ)⌋₊, (2 / Real.log (Y : ℝ)) * Λ q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
            mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_le : Chebyshev.psi (b : ℝ) ≤ (Real.log 4 + 4) * (b : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg b)
  have hb_real : (b : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hb
  calc
    ∑ q ∈ Ioc a b, ‖if q.Prime then (1 : ℂ) else 0‖ ^ 2
      ≤ (2 / Real.log (Y : ℝ)) * Chebyshev.psi (b : ℝ) := hsum_le
    _ ≤ (2 / Real.log (Y : ℝ)) * ((Real.log 4 + 4) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hpsi_le (by positivity)
    _ ≤ (2 / Real.log (Y : ℝ)) * ((Real.log 4 + 4) * (2 * (Y : ℝ))) := by
        gcongr
    _ = 4 * (Real.log 4 + 4) * (Y : ℝ) / Real.log (Y : ℝ) := by ring

private lemma thetaExp_sub_primeExpSum_le (k : ℕ) (hk : 2 ≤ k) (α : ℝ) :
    ‖(∑ n ∈ Icc 1 k, (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ))) -
      primeExpSum (k : ℝ) α‖ ≤ 2 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
  have hpe : primeExpSum (k : ℝ) α =
      ∑ n ∈ Icc 1 k, (Λ n : ℂ) * e (α * (n : ℝ)) := by
    unfold primeExpSum expSum
    rw [Nat.floor_natCast]
  rw [hpe, ← Finset.sum_sub_distrib]
  have hbad_sub :
      (Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0) ⊆
        ((Icc 2 ⌊Real.sqrt (k : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 k))).image (fun pr => pr.1 ^ pr.2) := by
    intro n hn
    obtain ⟨hn_mem, hnotp, hlam⟩ := Finset.mem_filter.mp hn
    have hpp : IsPrimePow n := by
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hlam
      exact hlam
    obtain ⟨p, r, hp_prime, hr_pos, hpr_eq⟩ := (isPrimePow_nat_iff n).mp hpp
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1
      simp only [pow_one] at hpr_eq
      exact hnotp (hpr_eq ▸ hp_prime)
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hnk : n ≤ k := (Finset.mem_Icc.mp hn_mem).2
    have hpsq : p ^ 2 ≤ k :=
      (Nat.pow_le_pow_right hp_prime.pos hr2).trans (hpr_eq.le.trans hnk)
    have hp_le : p ≤ ⌊Real.sqrt (k : ℝ)⌋₊ := by
      refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr ?_
      have hreal : (p : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hpsq
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k), Real.sqrt_nonneg (k : ℝ)]
    have h2r : 2 ^ r ≤ k :=
      (Nat.pow_le_pow_left hp2 r).trans (hpr_eq.le.trans hnk)
    have hr_le : r ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) h2r
    exact Finset.mem_image.mpr ⟨(p, r),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩, Finset.mem_Icc.mpr ⟨hr2, hr_le⟩⟩,
      hpr_eq⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hcard_le :
      (((Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) ≤
        2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
    have hc1 : ((Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card ≤
        ⌊Real.sqrt (k : ℝ)⌋₊ * Nat.log 2 k := by
      calc
        ((Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card
          ≤ (((Icc 2 ⌊Real.sqrt (k : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 k))).image
              (fun pr => pr.1 ^ pr.2)).card := Finset.card_le_card hbad_sub
        _ ≤ ((Icc 2 ⌊Real.sqrt (k : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 k))).card :=
            Finset.card_image_le
        _ = (Icc 2 ⌊Real.sqrt (k : ℝ)⌋₊).card * (Icc 2 (Nat.log 2 k)).card :=
            Finset.card_product _ _
        _ ≤ ⌊Real.sqrt (k : ℝ)⌋₊ * Nat.log 2 k := by
            rw [Nat.card_Icc, Nat.card_Icc]
            exact Nat.mul_le_mul (by omega) (by omega)
    have hfl : (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hnl : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      nlinarith
    calc
      (((Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ)
        ≤ (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) * (Nat.log 2 k : ℝ) := by exact_mod_cast hc1
      _ ≤ Real.sqrt (k : ℝ) * (2 * Real.log (k : ℝ)) :=
          mul_le_mul hfl hnl (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by ring
  calc
    ‖∑ n ∈ Icc 1 k,
        ((if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ)) -
          (Λ n : ℂ) * e (α * (n : ℝ)))‖
      ≤ ∑ n ∈ Icc 1 k,
          ‖(if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ)) -
            (Λ n : ℂ) * e (α * (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0), Real.log (k : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun n hn => ?_
        by_cases hp : n.Prime
        · simp only [hp, not_true_eq_false, false_and, ↓reduceIte,
            ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, norm_zero]
          exact le_refl 0
        · by_cases hlam : Λ n = 0
          · simp [hp, hlam]
          · simp only [hp, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte,
              zero_mul, zero_sub, norm_neg, norm_mul, norm_e, mul_one,
              Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
                (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
    _ = (((Icc 1 k).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) * Real.log (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlogk_pos.le
    _ = 2 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by ring

private lemma abel_sum_Ioc_le {a : ℕ} (ha : 2 ≤ a) (d : ℕ) (w : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hpref : ∀ k : ℕ, a ≤ k → k ≤ a + d → ‖∑ n ∈ Ioc a k, w n‖ ≤ M) :
    ‖∑ n ∈ Ioc a (a + d), ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * w n‖ ≤
      M / Real.log (a : ℝ) := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  let g : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hg_pos : ∀ n : ℕ, a ≤ n → 0 < g n := fun n hn =>
    div_pos one_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hg_anti : ∀ n : ℕ, a ≤ n → g (n + 1) ≤ g n := fun n hn =>
    one_div_le_one_div_of_le
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.le_succ n))
  let S : ℕ → ℂ := fun k => ∑ n ∈ Ioc a k, w n
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Ioc a (a + m), (g n : ℂ) * w n =
        (g (a + m) : ℂ) * S (a + m) +
          ∑ k ∈ Ico (a + 1) (a + m), ((g k - g (k + 1) : ℝ) : ℂ) * S k := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        have hIoc : Ioc a (a + 1) = {a + 1} := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        simp [hIoc, S]
      · have hr1 : 1 ≤ r := by omega
        have hIoc_s : Ioc a (a + (r + 1)) = insert (a + r + 1) (Ioc a (a + r)) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot_Ioc : a + r + 1 ∉ Ioc a (a + r) := by simp
        have hIco_s : Ico (a + 1) (a + (r + 1)) = insert (a + r) (Ico (a + 1) (a + r)) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot_Ico : a + r ∉ Ico (a + 1) (a + r) := by simp
        have hS_step : S (a + (r + 1)) = S (a + r) + w (a + r + 1) := by
          simp only [S, hIoc_s, Finset.sum_insert hnot_Ioc]; ring
        rw [hIoc_s, Finset.sum_insert hnot_Ioc, ih hr1, hIco_s, Finset.sum_insert hnot_Ico,
          hS_step]
        have heq_idx : a + (r + 1) = a + r + 1 := by omega
        rw [heq_idx]
        push_cast
        ring
  by_cases hd : d = 0
  · subst hd
    simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact div_nonneg hM hloga.le
  · have hd1 : 1 ≤ d := by omega
    rw [htel d hd1]
    have hsum_tel : ∀ m : ℕ, 1 ≤ m →
        g (a + m) + ∑ k ∈ Ico (a + 1) (a + m), (g k - g (k + 1)) = g (a + 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr; simp
        · have hIco_s : Ico (a + 1) (a + (r + 1)) = insert (a + r) (Ico (a + 1) (a + r)) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot_Ico : a + r ∉ Ico (a + 1) (a + r) := by simp
          rw [hIco_s, Finset.sum_insert hnot_Ico, show a + (r + 1) = a + r + 1 by omega]
          linarith [ih (by omega)]
    calc
      ‖(g (a + d) : ℂ) * S (a + d) +
          ∑ k ∈ Ico (a + 1) (a + d), ((g k - g (k + 1) : ℝ) : ℂ) * S k‖
        ≤ ‖(g (a + d) : ℂ) * S (a + d)‖ +
            ∑ k ∈ Ico (a + 1) (a + d), ‖((g k - g (k + 1) : ℝ) : ℂ) * S k‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ g (a + d) * M + ∑ k ∈ Ico (a + 1) (a + d), (g k - g (k + 1)) * M := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_pos _ (by omega)).le]
            exact mul_le_mul_of_nonneg_left (hpref _ (by omega) le_rfl) (hg_pos _ (by omega)).le
          · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
            have hdiff_nn : 0 ≤ g k - g (k + 1) := sub_nonneg.mpr (hg_anti k (by omega))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hpref k (by omega) (by omega)) hdiff_nn
      _ = (g (a + d) + ∑ k ∈ Ico (a + 1) (a + d), (g k - g (k + 1))) * M := by
          rw [← Finset.sum_mul]; ring
      _ = g (a + 1) * M := by rw [hsum_tel d hd1]
      _ ≤ g a * M := mul_le_mul_of_nonneg_right (hg_anti a le_rfl) hM
      _ = M / Real.log (a : ℝ) := by simp [g, div_eq_mul_inv, mul_comm]

private lemma eventually_log_pow_le_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, (Real.log y) ^ k ≤ y ^ r := by
  let α : ℝ := r / (2 * max (k : ℝ) 1)
  have hα : 0 < α := div_pos hr (by positivity)
  let C : ℝ := (1 / α) ^ k
  have hC : 0 < C := by positivity
  filter_upwards [eventually_ge_atTop (max 1 (C ^ (2 / r)))] with y hy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyC : C ^ (2 / r) ≤ y := (le_max_right _ _).trans hy
  have hlog_le : Real.log y ≤ (1 / α) * y ^ α := by
    have hpos : 0 < y ^ α := Real.rpow_pos_of_pos (by linarith) α
    have hstep := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow (by linarith)] at hstep
    rw [one_div_mul_eq_div, le_div_iff₀ hα]
    linarith
  have hC_le : C ≤ y ^ (r / 2) := by
    calc
      C = (C ^ (2 / r)) ^ (r / 2) := by
        rw [← Real.rpow_mul hC.le, show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'],
          Real.rpow_one]
      _ ≤ y ^ (r / 2) := Real.rpow_le_rpow (by positivity) hyC (by positivity)
  have hpow_le : y ^ (α * (k : ℝ)) ≤ y ^ (r / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
    have hk_le : (k : ℝ) ≤ max (k : ℝ) 1 := le_max_left _ _
    calc
      α * (k : ℝ) ≤ α * max (k : ℝ) 1 := mul_le_mul_of_nonneg_left hk_le hα.le
      _ = r / 2 := by
        dsimp [α]
        have hne : max (k : ℝ) 1 ≠ 0 := by positivity
        field_simp [hne]
  calc
    (Real.log y) ^ k ≤ ((1 / α) * y ^ α) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg hy1) hlog_le k
    _ = C * (y ^ α) ^ k := by dsimp [C]; rw [mul_pow]
    _ = C * y ^ (α * (k : ℝ)) := by
      congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    _ ≤ y ^ (r / 2) * y ^ (r / 2) :=
      mul_le_mul hC_le hpow_le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    _ = y ^ (r / 2 + r / 2) := (Real.rpow_add (by linarith) _ _).symm
    _ = y ^ r := by ring_nf

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun α => ∑ i ∈ s, f i α) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (u v : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ α in u..v, ∑ i ∈ s, f i α = ∑ i ∈ s, ∫ α in u..v, f i α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume u v :=
      (hf i (Finset.mem_insert_self i s)).intervalIntegrable u v
    have hfs : IntervalIntegrable (fun α => ∑ j ∈ s, f j α) volume u v :=
      (continuous_sum_finset s f fun j hj => hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable u v
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma norm_pExp_le_on_minorArcs {Y a b : ℕ} (hY : 1025 ≤ Y)
    (hlog_ge : 1 ≤ Real.log (Y : ℝ))
    (hlog7 : (Real.log (Y : ℝ)) ^ 7 ≤ (Y : ℝ) ^ (1 / 5 : ℝ))
    (hlog28 : 2 * (Real.log (Y : ℝ)) ^ 28 ≤ (Y : ℝ))
    (hlog5 : 16 * (Real.log (Y : ℝ)) ^ 5 ≤ (Y : ℝ) ^ (1 / 2 : ℝ))
    (ha : Y / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Y)
    {α : ℝ} (hα : α ∈ minorArcs ((Real.log (Y : ℝ)) ^ 14) ((Y : ℝ) / (Real.log (Y : ℝ)) ^ 14)) :
    ‖pExp a b α‖ ≤ 4000000 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 4 := by
  set L : ℝ := Real.log (Y : ℝ)
  set P : ℝ := L ^ 14
  set Q : ℝ := (Y : ℝ) / P
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hL_pos : 0 < L := by linarith
  have hP1 : 1 ≤ P := one_le_pow₀ hlog_ge
  have hP_pos : 0 < P := by linarith
  have hPQ : 2 * P ≤ Q := by
    rw [show Q = (Y : ℝ) / P from rfl, le_div_iff₀ hP_pos]
    have hPP : P * P = L ^ 28 := by dsimp [P]; ring
    linarith
  have hk_bound : ∀ k : ℕ, Y / 2 ≤ k → k ≤ 2 * Y →
      ‖∑ n ∈ Icc 1 k, (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ))‖ ≤
        960001 * (Y : ℝ) / L ^ 3 := by
    intro k hk1 hk2
    have hk2_nat : 2 ≤ k := by omega
    have hk_real2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_nat
    have hk_le2Y : (k : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hk2
    have hmin := norm_primeExpSum_le_on_minorArcs hk_real2 hP1 hPQ hα
    have hL2Y : Real.log (k : ℝ) ≤ 2 * L := by
      have h1 : Real.log (k : ℝ) ≤ Real.log (2 * (Y : ℝ)) := Real.log_le_log (by linarith) hk_le2Y
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ L :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ Y by omega))
      linarith
    have hP_rpow : P ^ (-(1 / 2 : ℝ)) = 1 / L ^ 7 := by
      have h1 : P = L ^ (14 : ℝ) := by norm_cast
      rw [h1, ← Real.rpow_mul hL_pos.le]
      norm_num
    have ht1 : (k : ℝ) * P ^ (-(1 / 2 : ℝ)) ≤ 2 * (Y : ℝ) / L ^ 7 := by
      rw [hP_rpow, mul_one_div]
      exact div_le_div_of_nonneg_right hk_le2Y (by positivity)
    have ht2 : (k : ℝ) ^ (4 / 5 : ℝ) ≤ 2 * (Y : ℝ) / L ^ 7 := by
      have h1 : (k : ℝ) ^ (4 / 5 : ℝ) ≤ (2 * (Y : ℝ)) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hk_le2Y (by norm_num)
      have h2r : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (4 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
             _ = 2 := Real.rpow_one 2
      have h2 : (2 * (Y : ℝ)) ^ (4 / 5 : ℝ) ≤ 2 * (Y : ℝ) ^ (4 / 5 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hY_pos.le]
        exact mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg hY_pos.le _)
      have h3 : (Y : ℝ) ^ (4 / 5 : ℝ) ≤ (Y : ℝ) / L ^ 7 := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (Y : ℝ) ^ (4 / 5 : ℝ) * L ^ 7
            ≤ (Y : ℝ) ^ (4 / 5 : ℝ) * (Y : ℝ) ^ (1 / 5 : ℝ) := by gcongr
          _ = (Y : ℝ) ^ ((4 / 5 : ℝ) + 1 / 5) := (Real.rpow_add hY_pos _ _).symm
          _ = (Y : ℝ) := by norm_num
      calc
        (k : ℝ) ^ (4 / 5 : ℝ) ≤ 2 * (Y : ℝ) ^ (4 / 5 : ℝ) := h1.trans h2
        _ ≤ 2 * ((Y : ℝ) / L ^ 7) := by gcongr
        _ = 2 * (Y : ℝ) / L ^ 7 := by ring
    have ht3 : (k : ℝ) ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) ≤ 2 * (Y : ℝ) / L ^ 7 := by
      have h1 : (k : ℝ) ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) = ((k : ℝ) * Q) ^ (1 / 2 : ℝ) :=
        (Real.mul_rpow (by linarith) (div_nonneg hY_pos.le hP_pos.le)).symm
      rw [h1]
      have h2 : (k : ℝ) * Q ≤ 4 * ((Y : ℝ) / L ^ 7) ^ 2 := by
        calc
          (k : ℝ) * Q ≤ (2 * (Y : ℝ)) * ((Y : ℝ) / L ^ 14) := by gcongr
          _ = 2 * ((Y : ℝ) / L ^ 7) ^ 2 := by ring
          _ ≤ 4 * ((Y : ℝ) / L ^ 7) ^ 2 := by
              have : 0 ≤ ((Y : ℝ) / L ^ 7) ^ 2 := sq_nonneg _
              linarith
      calc
        ((k : ℝ) * Q) ^ (1 / 2 : ℝ)
          ≤ (4 * ((Y : ℝ) / L ^ 7) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = ((2 * (Y : ℝ) / L ^ 7) ^ 2) ^ (1 / 2 : ℝ) := by congr 1; ring
        _ = 2 * (Y : ℝ) / L ^ 7 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hlog4 : (Real.log (k : ℝ)) ^ 4 ≤ 16 * L ^ 4 := by
      calc
        (Real.log (k : ℝ)) ^ 4 ≤ (2 * L) ^ 4 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hL2Y 4
        _ = 16 * L ^ 4 := by ring
    have hlam : ‖primeExpSum (k : ℝ) α‖ ≤ 960000 * (Y : ℝ) / L ^ 3 := by
      calc
        ‖primeExpSum (k : ℝ) α‖
          ≤ 10000 * ((k : ℝ) * P ^ (-(1 / 2 : ℝ)) + (k : ℝ) ^ (4 / 5 : ℝ) +
              (k : ℝ) ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ)) * (Real.log (k : ℝ)) ^ 4 := hmin
        _ ≤ 10000 * (2 * (Y : ℝ) / L ^ 7 + 2 * (Y : ℝ) / L ^ 7 + 2 * (Y : ℝ) / L ^ 7) *
              (16 * L ^ 4) := by gcongr
        _ = 960000 * (Y : ℝ) / L ^ 3 := by field_simp [hL_pos.ne']; ring
    have hdiff := thetaExp_sub_primeExpSum_le k hk2_nat α
    have hpp : 2 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (Y : ℝ) / L ^ 3 := by
      have hsqk : Real.sqrt (k : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (Y : ℝ)) := Real.sqrt_le_sqrt hk_le2Y
          _ ≤ Real.sqrt (4 * (Y : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt (Y : ℝ) := by
              rw [Real.sqrt_mul (by norm_num)]
              norm_num
          _ = 2 * (Y : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      have hsqL : (Real.log (k : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
        calc
          (Real.log (k : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hL2Y 2
          _ = 4 * L ^ 2 := by ring
      calc
        2 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2
          ≤ 2 * (2 * (Y : ℝ) ^ (1 / 2 : ℝ)) * (4 * L ^ 2) := by gcongr
        _ = 16 * (Y : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 := by ring
        _ ≤ (Y : ℝ) / L ^ 3 := by
            rw [le_div_iff₀ (by positivity)]
            calc
              16 * (Y : ℝ) ^ (1 / 2 : ℝ) * L ^ 2 * L ^ 3
                = (Y : ℝ) ^ (1 / 2 : ℝ) * (16 * L ^ 5) := by ring
              _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by gcongr
              _ = (Y : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
    have htri := norm_add_le
      ((∑ n ∈ Icc 1 k, (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ))) -
        primeExpSum (k : ℝ) α)
      (primeExpSum (k : ℝ) α)
    simp only [sub_add_cancel] at htri
    calc
      ‖∑ n ∈ Icc 1 k, (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ))‖
        ≤ (Y : ℝ) / L ^ 3 + 960000 * (Y : ℝ) / L ^ 3 :=
          htri.trans (add_le_add (hdiff.trans hpp) hlam)
      _ = 960001 * (Y : ℝ) / L ^ 3 := by ring
  let w : ℕ → ℂ := fun n => (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0) * e (α * (n : ℝ))
  have ha2 : 2 ≤ a := by omega
  have hp_rew : pExp a b α =
      ∑ n ∈ Ioc a (a + (b - a)), ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * w n := by
    rw [show a + (b - a) = b by omega, pExp_eq_sum_e]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, _⟩ := Finset.mem_Ioc.mp hn
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    by_cases hp : n.Prime
    · simp only [w, hp, ↓reduceIte, one_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      simp [one_div, inv_mul_cancel₀ hlogn]
    · simp [w, hp]
  have hpref : ∀ k : ℕ, a ≤ k → k ≤ a + (b - a) →
      ‖∑ n ∈ Ioc a k, w n‖ ≤ 1920002 * (Y : ℝ) / L ^ 3 := by
    intro k hk1 hk2
    have hsplit : ∑ n ∈ Ioc a k, w n =
        (∑ n ∈ Icc 1 k, w n) - (∑ n ∈ Icc 1 a, w n) := by
      have hu : Icc 1 k = Icc 1 a ∪ Ioc a k := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Icc 1 a) (Ioc a k) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1
        simp only [Finset.mem_Ioc] at h2
        omega
      rw [hu, Finset.sum_union hd]
      ring
    rw [hsplit]
    calc
      ‖(∑ n ∈ Icc 1 k, w n) - (∑ n ∈ Icc 1 a, w n)‖
        ≤ ‖∑ n ∈ Icc 1 k, w n‖ + ‖∑ n ∈ Icc 1 a, w n‖ := norm_sub_le _ _
      _ ≤ 960001 * (Y : ℝ) / L ^ 3 + 960001 * (Y : ℝ) / L ^ 3 := by
          exact add_le_add (hk_bound k (ha.trans hk1) (by omega)) (hk_bound a ha (hab.trans hb))
      _ = 1920002 * (Y : ℝ) / L ^ 3 := by ring
  rw [hp_rew]
  have habel := abel_sum_Ioc_le ha2 (b - a) w (by positivity) hpref
  have hloga : L / 2 ≤ Real.log (a : ℝ) :=
    (log_half_ge_half_log (by omega)).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < Y / 2 by omega)) (by exact_mod_cast ha))
  calc
    ‖∑ n ∈ Ioc a (a + (b - a)), ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * w n‖
      ≤ (1920002 * (Y : ℝ) / L ^ 3) / Real.log (a : ℝ) := habel
    _ ≤ (1920002 * (Y : ℝ) / L ^ 3) / (L / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hloga
    _ = 3840004 * (Y : ℝ) / L ^ 4 := by field_simp [hL_pos.ne']; ring
    _ ≤ 4000000 * (Y : ℝ) / L ^ 4 := by gcongr; norm_num

private lemma conv_eq_integral {Y a b c d n : ℕ} (hc : 1 ≤ c) (α₀ : ℝ) :
    ((∑ q ∈ Ioc a b, (if q.Prime then (1 : ℝ) else 0) *
        (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)) : ℂ) =
      ∫ α in α₀..(α₀ + 1), (pExp a b α * fExp Y c d α) * e (-α * (n : ℝ)) := by
  have hexpand : ∀ α : ℝ,
      (pExp a b α * fExp Y c d α) * e (-α * (n : ℝ)) =
        ∑ q ∈ Ioc a b, ∑ x ∈ Ioc c d,
          ((if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ)) *
            (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ))) := by
    intro α
    rw [pExp_eq_sum_e, fExp_eq_sum_e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : e (α * (q : ℝ)) * e (α * (x : ℝ)) = e (α * ((q + x : ℕ) : ℝ)) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc
      (if q.Prime then (1 : ℂ) else 0) * e (α * (q : ℝ)) *
          ((fSub Y x : ℂ) * e (α * (x : ℝ))) * e (-α * (n : ℝ))
        = (if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ) *
            ((e (α * (q : ℝ)) * e (α * (x : ℝ))) * e (-α * (n : ℝ))) := by ring
      _ = _ := by rw [he]
  have hcont_term : ∀ q x : ℕ, Continuous
      (fun α : ℝ => ((if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ)) *
        (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ)))) := by
    intro q x
    exact continuous_const.mul
      ((continuous_e.comp (continuous_id.mul continuous_const)).mul
        (continuous_e.comp (continuous_neg.mul continuous_const)))
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_eq (Ioc a b) _ α₀ (α₀ + 1) fun q _ =>
    continuous_sum_finset (Ioc c d) _ fun x _ => hcont_term q x]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral_finset_sum_eq (Ioc c d) _ α₀ (α₀ + 1) fun x _ => hcont_term q x]
  have hinner : ∑ x ∈ Ioc c d,
      ∫ α in α₀..(α₀ + 1),
        ((if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ)) *
          (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ))) =
      ∑ x ∈ Ioc c d,
        ((if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ)) *
          (if q + x = n then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_e_mul_nat_sub_shift]
  rw [hinner]
  have hpull :
      ∑ x ∈ Ioc c d, ((if q.Prime then (1 : ℂ) else 0) * (fSub Y x : ℂ)) *
        (if q + x = n then (1 : ℂ) else 0) =
      (if q.Prime then (1 : ℂ) else 0) *
        ∑ x ∈ Ioc c d, (fSub Y x : ℂ) * (if q + x = n then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hpull]
  congr 1
  · by_cases hp : q.Prime <;> simp [hp]
  · by_cases hmem : n - q ∈ Ioc c d
    · have hqlt : q < n := by
        have := (Finset.mem_Ioc.mp hmem).1
        omega
      have heq : ∑ x ∈ Ioc c d, (fSub Y x : ℂ) * (if q + x = n then (1 : ℂ) else 0) =
          ∑ x ∈ Ioc c d, if x = n - q then (fSub Y x : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : q + x = n ↔ x = n - q := by omega
        by_cases h : x = n - q
        · simp [h, show q + (n - q) = n by omega]
        · simp [mt hiff.mp h, h]
      rw [heq, Finset.sum_ite_eq' _ _ (fun x => (fSub Y x : ℂ))]
      simp [hmem]
    · simp only [hmem, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : q + x ≠ n := by
        intro heq
        apply hmem
        have : n - q = x := by omega
        rwa [this]
      simp [hne]

theorem conv_var_bound :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ a b c d : ℕ, Y / 2 ≤ a → a ≤ b → b ≤ 2 * Y → Y / 4 ≤ c → c ≤ d → d ≤ Y →
      (∑ n ∈ (Ico Y (2 * Y)).filter Even,
        |∑ q ∈ Ioc a b, (if q.Prime then (1 : ℝ) else 0) *
          (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)|)
        ≤ ε * (Y : ℝ) ^ 2 / (Real.log Y) ^ 2 := by
  intro ε hε
  obtain ⟨Cf, hCf_pos, Yf, _, hfL2⟩ := fExp_L2_le
  obtain ⟨C1, hC1_pos, Y1m, _, hfMaj⟩ := fExp_major_bound 14 2 (by norm_num) (by norm_num)
  let Cp : ℝ := 4 * (Real.log 4 + 4)
  let Cm : ℝ := 4000000
  let Ctot : ℝ := (2 * C1) ^ 2 * Cp + Cm ^ 2 * Cf
  have hCp_pos : 0 < Cp := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [Cp]; linarith
  have hCtot_pos : 0 < Ctot := by dsimp [Ctot]; positivity
  have hlog7_ev := eventually_log_pow_le_rpow 7 (show (0 : ℝ) < 1 / 5 by norm_num)
  have hlog28_ev : ∀ᶠ y : ℝ in atTop, 2 * (Real.log y) ^ 28 ≤ y := by
    filter_upwards [eventually_log_pow_le_rpow 28 (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_ge_atTop (4 : ℝ)] with y hy hy4
    have hsq : 2 * y ^ (1 / 2 : ℝ) ≤ y := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), Real.sqrt_nonneg y]
    linarith
  have hlog5_ev : ∀ᶠ y : ℝ in atTop, 16 * (Real.log y) ^ 5 ≤ y ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_log_pow_le_rpow 5 (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop (max 1 ((16 : ℝ) ^ (4 : ℝ)))] with y hy hyb
    have hy1 : 1 ≤ y := (le_max_left _ _).trans hyb
    have h16 : (16 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
      calc (16 : ℝ) = ((16 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
           _ ≤ y ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hyb) (by norm_num)
    have hlog_nn : 0 ≤ (Real.log y) ^ 5 := pow_nonneg (Real.log_nonneg hy1) 5
    calc
      16 * (Real.log y) ^ 5 ≤ y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) :=
        mul_le_mul h16 hy hlog_nn (Real.rpow_nonneg (by linarith) _)
      _ = y ^ ((1 / 4 : ℝ) + 1 / 4) := (Real.rpow_add (by linarith) _ _).symm
      _ = y ^ (1 / 2 : ℝ) := by norm_num
  have hall_ev := hlog7_ev.and (hlog28_ev.and (hlog5_ev.and
    (eventually_ge_atTop (max (Real.exp 1) (Real.exp (Ctot / ε ^ 2))))))
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hall_ev
  refine ⟨max (max 1025 (max Yf Y1m)) ⌈R0⌉₊,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro Y hY a b c d ha hab hb hc hcd hd
  have hY1025 : 1025 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hYf : Yf ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hY))
  have hY1m : Y1m ≤ Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hY))
  have hYR0 : R0 ≤ (Y : ℝ) :=
    (Nat.le_ceil R0).trans (by exact_mod_cast (le_max_right _ _).trans hY)
  obtain ⟨hlog7, hlog28, hlog5, hYexp⟩ := hR0 (Y : ℝ) hYR0
  set L : ℝ := Real.log (Y : ℝ)
  set P : ℝ := L ^ 14
  set Q : ℝ := (Y : ℝ) / P
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ (Y : ℝ) := (le_max_left _ _).trans hYexp
    exact (Real.le_log_iff_exp_le hY_pos).mpr this
  have hL_pos : 0 < L := by linarith
  have hL_eps : Ctot / ε ^ 2 ≤ L := by
    have : Real.exp (Ctot / ε ^ 2) ≤ (Y : ℝ) := (le_max_right _ _).trans hYexp
    exact (Real.le_log_iff_exp_le hY_pos).mpr this
  have hP1 : 1 ≤ P := one_le_pow₀ hL1
  have hP_pos : 0 < P := by linarith
  have hQ_pos : 0 < Q := div_pos hY_pos hP_pos
  have hPQ : 2 * P ≤ Q := by
    rw [show Q = (Y : ℝ) / P from rfl, le_div_iff₀ hP_pos]
    have hPP : P * P = L ^ 28 := by dsimp [P]; ring
    linarith
  let E := (Ico Y (2 * Y)).filter Even
  let g : ℕ → ℝ := fun n =>
    ∑ q ∈ Ioc a b, (if q.Prime then (1 : ℝ) else 0) *
      (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)
  let F : ℝ → ℂ := fun α => pExp a b α * fExp Y c d α
  let α₀ : ℝ := -(1 / Q)
  have hF_cont : Continuous F := (continuous_pExp a b).mul (continuous_fExp Y c d)
  have hF_lp : MemLp F 2 (volume.restrict (Set.Ioc α₀ (α₀ + 1))) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hF_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    refine MemLp.of_bound hF_cont.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have hmem : ‖F α‖ ∈ (fun t => ‖F t‖) '' Set.Icc α₀ (α₀ + 1) :=
      ⟨α, Set.Ioc_subset_Icc_self hα, rfl⟩
    have := hB hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this
  have hsum_sq_le : ∑ n ∈ E, (g n) ^ 2 ≤ ∫ α in α₀..(α₀ + 1), ‖F α‖ ^ 2 := by
    have hrewrite : ∀ n ∈ E, (g n) ^ 2 = ‖∫ α in α₀..(α₀ + 1), F α * e (-α * (n : ℝ))‖ ^ 2 := by
      intro n _
      have hc1 : 1 ≤ c := by omega
      have hconv : ((g n : ℝ) : ℂ) = ∫ α in α₀..(α₀ + 1), F α * e (-α * (n : ℝ)) := by
        rw [← conv_eq_integral (Y := Y) (a := a) (b := b) (c := c) (d := d) (n := n) hc1 α₀]
        dsimp [g]
        push_cast
        rfl
      rw [← hconv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hrewrite]
    exact sum_sq_integral_e_neg_le F α₀ hF_lp E
  have hsub_maj : majorArcs P Q ⊆ Set.Icc α₀ (1 - 1 / Q) := majorArcs_subset_Icc hP1 hPQ
  have hsub_min : minorArcs P Q ⊆ Set.Icc α₀ (1 - 1 / Q) := minorArcs_subset_Icc P Q
  have hsplit_int : ∫ α in α₀..(α₀ + 1), ‖F α‖ ^ 2 =
      (∫ α in majorArcs P Q, ‖F α‖ ^ 2) + (∫ α in minorArcs P Q, ‖F α‖ ^ 2) := by
    have hle : α₀ ≤ α₀ + 1 := by linarith
    have heq_end : α₀ + 1 = 1 - 1 / Q := by dsimp [α₀]; ring
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      heq_end, ← majorArcs_union_minorArcs hP1 hPQ]
    have hInt_all : IntegrableOn (fun α : ℝ => ‖F α‖ ^ 2) (Set.Icc α₀ (1 - 1 / Q)) :=
      (hF_cont.norm.pow 2).continuousOn.integrableOn_Icc
    rw [MeasureTheory.setIntegral_union (disjoint_majorArcs_minorArcs P Q)
      (measurableSet_minorArcs P Q)
      (hInt_all.mono_set hsub_maj)
      (hInt_all.mono_set hsub_min)]
  have hmaj_bd : ∀ α ∈ majorArcs P Q, ‖fExp Y c d α‖ ≤ (2 * C1) * (Y : ℝ) / L ^ 2 := by
    intro α hα
    simp only [majorArcs, Set.mem_iUnion, exists_prop] at hα
    obtain ⟨q, hq_mem, a_res, ha_mem, harc⟩ := hα
    obtain ⟨hq1, hq_le⟩ := Finset.mem_Icc.mp hq_mem
    have hq_real : (q : ℝ) ≤ L ^ (14 : ℝ) := by
      have h1 : (q : ℝ) ≤ P := (Nat.le_floor_iff hP_pos.le).mp hq_le
      simpa [P] using h1
    have hcop : Int.gcd (a_res : ℤ) q = 1 := by
      have := (Finset.mem_filter.mp ha_mem).2
      simpa [Int.gcd] using this
    set β : ℝ := α - (a_res : ℝ) / (q : ℝ)
    have hβ_le : |β| ≤ L ^ (14 : ℝ) / (Y : ℝ) := by
      have h1 : |β| ≤ 1 / ((q : ℝ) * Q) := mem_majorArc_iff.mp harc
      have h2 : 1 / ((q : ℝ) * Q) ≤ 1 / Q :=
        one_div_le_one_div_of_le hQ_pos (by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          nlinarith)
      have h3 : 1 / Q = L ^ (14 : ℝ) / (Y : ℝ) := by
        simp [Q, P]
      exact h1.trans (h2.trans_eq h3)
    have happ := hfMaj Y hY1m c d hc hcd hd q (a_res : ℤ) β hq1 hq_real hcop hβ_le
    rw [show ((a_res : ℤ) : ℝ) / (q : ℝ) + β = α by push_cast; dsimp [β]; ring] at happ
    have hφ_ge : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hdiv_le : C1 * (Y : ℝ) / ((q.totient : ℝ) * L ^ 2) ≤ C1 * (Y : ℝ) / L ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have happ' : ‖fExp Y c d α‖ ≤
        C1 * (Y : ℝ) / ((q.totient : ℝ) * L ^ 2) + C1 * (Y : ℝ) / L ^ 2 := by
      simpa [Real.rpow_two] using happ
    calc
      ‖fExp Y c d α‖ ≤ C1 * (Y : ℝ) / L ^ 2 + C1 * (Y : ℝ) / L ^ 2 :=
        happ'.trans (add_le_add hdiv_le le_rfl)
      _ = (2 * C1) * (Y : ℝ) / L ^ 2 := by ring
  have hmaj_int : ∫ α in majorArcs P Q, ‖F α‖ ^ 2 ≤ (2 * C1) ^ 2 * Cp * (Y : ℝ) ^ 3 / L ^ 5 := by
    let Mf : ℝ := (2 * C1) * (Y : ℝ) / L ^ 2
    have hInt_F : IntegrableOn (fun α : ℝ => ‖F α‖ ^ 2) (majorArcs P Q) :=
      (hF_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hsub_maj
    have hInt_p_Icc : IntegrableOn (fun α : ℝ => Mf ^ 2 * ‖pExp a b α‖ ^ 2)
        (Set.Icc α₀ (1 - 1 / Q)) :=
      (continuous_const.mul ((continuous_pExp a b).norm.pow 2)).continuousOn.integrableOn_Icc
    calc
      ∫ α in majorArcs P Q, ‖F α‖ ^ 2
        ≤ ∫ α in majorArcs P Q, Mf ^ 2 * ‖pExp a b α‖ ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on hInt_F
            (hInt_p_Icc.mono_set hsub_maj)
            (measurableSet_majorArcs P Q) fun α hα => ?_
          dsimp [F]
          rw [norm_mul, mul_pow, mul_comm (Mf ^ 2)]
          gcongr
          exact hmaj_bd α hα
      _ ≤ ∫ α in Set.Icc α₀ (1 - 1 / Q), Mf ^ 2 * ‖pExp a b α‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hInt_p_Icc
            (.of_forall fun α => by positivity)
            (ae_of_all _ fun _ h => hsub_maj h)
      _ = Mf ^ 2 * ∫ α in (0 : ℝ)..1, ‖pExp a b α‖ ^ 2 := by
          rw [show (1 : ℝ) - 1 / Q = α₀ + 1 by dsimp [α₀]; ring,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : α₀ ≤ α₀ + 1),
            intervalIntegral.integral_const_mul,
            intervalIntegral_periodic_add (fun α => by simp [periodic_pExp a b α]) α₀]
      _ ≤ Mf ^ 2 * (Cp * (Y : ℝ) / L) :=
          mul_le_mul_of_nonneg_left (integral_norm_sq_pExp_le (by omega) ha hb)
            (sq_nonneg Mf)
      _ = (2 * C1) ^ 2 * Cp * (Y : ℝ) ^ 3 / L ^ 5 := by dsimp [Mf]; ring
  have hmin_int : ∫ α in minorArcs P Q, ‖F α‖ ^ 2 ≤ Cm ^ 2 * Cf * (Y : ℝ) ^ 3 / L ^ 5 := by
    let Mp : ℝ := Cm * (Y : ℝ) / L ^ 4
    have hInt_F : IntegrableOn (fun α : ℝ => ‖F α‖ ^ 2) (minorArcs P Q) :=
      (hF_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hsub_min
    have hInt_f_Icc : IntegrableOn (fun α : ℝ => Mp ^ 2 * ‖fExp Y c d α‖ ^ 2)
        (Set.Icc α₀ (1 - 1 / Q)) :=
      (continuous_const.mul ((continuous_fExp Y c d).norm.pow 2)).continuousOn.integrableOn_Icc
    have hL5 : L ^ 5 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    calc
      ∫ α in minorArcs P Q, ‖F α‖ ^ 2
        ≤ ∫ α in minorArcs P Q, Mp ^ 2 * ‖fExp Y c d α‖ ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on hInt_F
            (hInt_f_Icc.mono_set hsub_min)
            (measurableSet_minorArcs P Q) fun α hα => ?_
          dsimp [F]
          rw [norm_mul, mul_pow]
          gcongr
          exact norm_pExp_le_on_minorArcs hY1025 hL1 hlog7 hlog28 hlog5 ha hab hb hα
      _ ≤ ∫ α in Set.Icc α₀ (1 - 1 / Q), Mp ^ 2 * ‖fExp Y c d α‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hInt_f_Icc
            (.of_forall fun α => by positivity)
            (ae_of_all _ fun _ h => hsub_min h)
      _ = Mp ^ 2 * ∫ α in (0 : ℝ)..1, ‖fExp Y c d α‖ ^ 2 := by
          rw [show (1 : ℝ) - 1 / Q = α₀ + 1 by dsimp [α₀]; ring,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : α₀ ≤ α₀ + 1),
            intervalIntegral.integral_const_mul,
            intervalIntegral_periodic_add (fun α => by simp [periodic_fExp Y c d α]) α₀]
      _ ≤ Mp ^ 2 * (Cf * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (hfL2 Y hYf c d hc hcd hd) (sq_nonneg Mp)
      _ = Cm ^ 2 * Cf * (Y : ℝ) ^ 3 / L ^ 8 := by dsimp [Mp]; ring
      _ ≤ Cm ^ 2 * Cf * (Y : ℝ) ^ 3 / L ^ 5 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL5
  have hsum_sq_final : ∑ n ∈ E, (g n) ^ 2 ≤ Ctot * (Y : ℝ) ^ 3 / L ^ 5 := by
    calc
      ∑ n ∈ E, (g n) ^ 2 ≤ ∫ α in α₀..(α₀ + 1), ‖F α‖ ^ 2 := hsum_sq_le
      _ = (∫ α in majorArcs P Q, ‖F α‖ ^ 2) + (∫ α in minorArcs P Q, ‖F α‖ ^ 2) := hsplit_int
      _ ≤ (2 * C1) ^ 2 * Cp * (Y : ℝ) ^ 3 / L ^ 5 + Cm ^ 2 * Cf * (Y : ℝ) ^ 3 / L ^ 5 := by
          exact add_le_add hmaj_int hmin_int
      _ = Ctot * (Y : ℝ) ^ 3 / L ^ 5 := by dsimp [Ctot]; ring
  have hcardE : (E.card : ℝ) ≤ (Y : ℝ) := by
    have : E.card ≤ Y := by
      calc
        E.card ≤ (Ico Y (2 * Y)).card := Finset.card_filter_le _ _
        _ = Y := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hcs : (∑ n ∈ E, |g n|) ^ 2 ≤ (E.card : ℝ) * ∑ n ∈ E, (g n) ^ 2 := by
    simpa only [sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun n => |g n|)
  have hCtot_le : Ctot ≤ ε ^ 2 * L := by
    rwa [div_le_iff₀ (sq_pos_of_pos hε), mul_comm] at hL_eps
  have hsq_final : (∑ n ∈ E, |g n|) ^ 2 ≤ (ε * (Y : ℝ) ^ 2 / L ^ 2) ^ 2 := by
    calc
      (∑ n ∈ E, |g n|) ^ 2
        ≤ (E.card : ℝ) * ∑ n ∈ E, (g n) ^ 2 := hcs
      _ ≤ (Y : ℝ) * (Ctot * (Y : ℝ) ^ 3 / L ^ 5) :=
          mul_le_mul hcardE hsum_sq_final (Finset.sum_nonneg fun _ _ => sq_nonneg _) hY_pos.le
      _ = Ctot * (Y : ℝ) ^ 4 / L ^ 5 := by ring
      _ ≤ (ε ^ 2 * L) * (Y : ℝ) ^ 4 / L ^ 5 := by gcongr
      _ = (ε * (Y : ℝ) ^ 2 / L ^ 2) ^ 2 := by field_simp [hL_pos.ne']
  exact le_of_sq_le_sq hsq_final (by positivity)

end
end Pf10
