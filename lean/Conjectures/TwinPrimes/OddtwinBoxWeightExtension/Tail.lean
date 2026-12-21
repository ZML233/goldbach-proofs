import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail

namespace BoxWeightTail

open Finset Polynomial UniqueFactorizationMonoid FqtShort TubeSieve OddtwinEightTail
open scoped Classical

set_option maxRecDepth 4096 in
private lemma large_power_bound {κ : ℝ} (hκ : 0 < κ) {p w : ℕ}
    (hbig : (κ⁻¹ ^ p) ^ 8 < (8 : ℝ) ^ w) :
    (8 : ℝ) ^ w ≤ 512 * κ ^ p * (512 : ℝ) ^ ((3 * w) / 8) := by
  have h1 : (1 : ℝ) ≤ (κ ^ p) ^ 8 * (8 : ℝ) ^ w := by
    have hinv : (κ ^ p) ^ 8 * (κ⁻¹ ^ p) ^ 8 = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow, one_pow]
    have hpos : 0 < (κ ^ p) ^ 8 := pow_pos (pow_pos hκ p) 8
    have hlt := mul_lt_mul_of_pos_left hbig hpos
    exact hinv.symm.le.trans hlt.le
  have hdeg : 3 * w ≤ 8 * ((3 * w) / 8 + 1) := by omega
  have hpow : ((8 : ℝ) ^ w) ^ 8 ≤ (512 * κ ^ p * (512 : ℝ) ^ ((3 * w) / 8)) ^ 8 := by
    calc
      ((8 : ℝ) ^ w) ^ 8 = 1 * ((8 : ℝ) ^ w) ^ 8 := (one_mul _).symm
      _ ≤ ((κ ^ p) ^ 8 * (8 : ℝ) ^ w) * ((8 : ℝ) ^ w) ^ 8 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (κ ^ p) ^ 8 * (8 : ℝ) ^ (9 * w) := by
            rw [mul_assoc]
            congr 1
            rw [← pow_mul, ← pow_add, show w + w * 8 = 9 * w by ring]
      _ = (κ ^ p) ^ 8 * (512 : ℝ) ^ (3 * w) := by
            congr 1
            rw [show (512 : ℝ) = (8 : ℝ) ^ 3 by norm_num, ← pow_mul,
              show 3 * (3 * w) = 9 * w by ring]
      _ ≤ (κ ^ p) ^ 8 * (512 : ℝ) ^ (8 * ((3 * w) / 8 + 1)) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 512) hdeg) (by positivity)
      _ = (512 * κ ^ p * (512 : ℝ) ^ ((3 * w) / 8)) ^ 8 := by
            rw [mul_add, mul_one, pow_add, mul_comm 8 ((3 * w) / 8), pow_mul, mul_pow, mul_pow]
            ring
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma divisors_bound {X : F[X]} {y n : ℕ}
    (hX : X ∈ mon F n) (hsq : Squarefree X) (hf : free y X) :
    (512 : ℝ) ^ ((3 * (shape X).card) / 8) ≤
      ∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (512 : ℝ) ^ (pr E).card else 0 := by
  obtain ⟨hXm, _⟩ := mem_mon.mp hX
  obtain ⟨hcard, hdeg⟩ := sqfree_pr_card_and_deg hX hsq
  set r := (3 * (shape X).card) / 8
  have hrle : r ≤ (pr X).card := by omega
  obtain ⟨S, hSp, hSdeg⟩ := exists_small_subset (pr X) Polynomial.natDegree r hrle
  obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hSp
  have hSdeg_le : (∑ P ∈ S, P.natDegree) ≤ 3 * n / 8 := by
    rw [hdeg] at hSdeg
    rcases Nat.eq_zero_or_pos (pr X).card with hc0 | hcpos
    · have hS0 : S = ∅ := card_eq_zero.mp (by omega)
      simp [hS0]
    · have h1 : 8 * (pr X).card * (∑ P ∈ S, P.natDegree) ≤ (pr X).card * (3 * n) := by
        calc
          8 * (pr X).card * (∑ P ∈ S, P.natDegree)
              = 8 * ((pr X).card * (∑ P ∈ S, P.natDegree)) := by ring
          _ ≤ 8 * (r * n) := Nat.mul_le_mul_left 8 hSdeg
          _ = (8 * r) * n := by ring
          _ ≤ (3 * (pr X).card) * n := Nat.mul_le_mul_right n (by omega)
          _ = (pr X).card * (3 * n) := by ring
      have h2 : 8 * (∑ P ∈ S, P.natDegree) ≤ 3 * n := by
        have h1' : (pr X).card * (8 * (∑ P ∈ S, P.natDegree)) ≤ (pr X).card * (3 * n) := by
          linarith
        exact Nat.le_of_mul_le_mul_left h1' hcpos
      omega
  have hSinfo : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP =>
    ((mem_pr hXm.ne_zero).mp (hSsub hP)).1
  let E := ∏ P ∈ S, P
  have hEdvd : E ∣ X := prod_irred_dvd hXm hSsub
  obtain ⟨hEm, hEdeg⟩ := prod_irred_monic hSinfo
  obtain ⟨hEsq, hEpr⟩ := prod_irred_squarefree_and_pr hSinfo
  have hEfree : free y E := fun P hP hPE => hf P hP (hPE.trans hEdvd)
  have hEmem : E ∈ goodDivs F y (3 * n / 8) :=
    mem_filter.mpr ⟨mem_upto.mpr ⟨hEm, hEdeg.le.trans hSdeg_le⟩, hEsq, hEfree⟩
  have hterm : (512 : ℝ) ^ r = if E ∣ X then (512 : ℝ) ^ (pr E).card else 0 := by
    rw [ite_eq_left hEdvd, hEpr, hScard]
  rw [hterm]
  exact single_le_sum (f := fun D => if D ∣ X then (512 : ℝ) ^ (pr D).card else 0)
    (fun D _ => by split_ifs <;> positivity) hEmem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem high_omega_tail_vanish (ho : Odd (Fintype.card F))
    {C_f : ℝ} (hCf : 0 ≤ C_f)
    {f : ℝ → ℕ → Multiset ℕ → ℝ} {g : ℕ → Multiset ℕ → ℝ}
    (hf : ∀ κ n m, |f κ n m| ≤ C_f * (8 : ℝ) ^ m.card)
    (hg : ∀ n m, |g n m| ≤ (2 : ℝ) ^ m.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
        (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
          (∑ X ∈ mon F n,
            let Y := C (s : F) * X + h
            if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
                (∀ j ∈ shape X, cutoff κ n < j) ∧ (∀ j ∈ shape Y, cutoff κ n < j) ∧
                (κ⁻¹ ^ 516) ^ 8 < (8 : ℝ) ^ (shape X).card
            then |f κ n (shape X) * g n (shape Y)| else 0) ≤ ε := by
  have hs1 : 0 < sing (1 : F[X]) := sing_pos ho one_ne_zero
  have hq_pos : 0 < orderF F := order_pos
  let K_const : ℝ := 2048 * C_f * 3 ^ 513 / sing (1 : F[X])
  have hK_nn : 0 ≤ K_const := by unfold K_const; positivity
  let k : ℝ := min (1 / 64) (ε / (K_const + 1))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ64 : κ ≤ 1 / 64 := hκk.trans (min_le_left _ _)
  have hκe : κ ≤ ε / (K_const + 1) := hκk.trans (min_le_right _ _)
  have hKκ : K_const * κ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < K_const + 1)).mp hκe
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ0.le).trans h1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / κ)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 100)] with n hn
  have hn_N0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have h2kn : 2 / κ ≤ (n : ℝ) := hN₀.le.trans (by exact_mod_cast hn_N0)
  have hkn2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h2kn
  have hy_floor_le : 64 * ⌊κ * (n : ℝ)⌋₊ ≤ n := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : 64 * (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
      linarith only [h1, mul_le_mul_of_nonneg_right hκ64 (Nat.cast_nonneg n)]
    exact_mod_cast h2
  have hcut : cutoff κ n = ⌊κ * (n : ℝ)⌋₊ := min_eq_left (by omega)
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy1 : 1 ≤ y := Nat.le_floor (by push_cast; linarith)
  have hyn : y < n := by omega
  have hny_inv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
    rw [div_le_div_iff₀ (by positivity) hκ0, one_mul]
    linarith
  intro s h hh
  have hsh : 0 < sing h := sing_pos ho hh
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (orderF F ^ n * sing h) := by positivity
  rw [hcut]
  -- 用两个多项式的约数和控制每一项。
  have hpt : ∀ X ∈ mon F n,
      (let Y := C (s : F) * X + h
       if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
           (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
           (κ⁻¹ ^ 516) ^ 8 < (8 : ℝ) ^ (shape X).card
       then |f κ n (shape X) * g n (shape Y)| else 0) ≤
      (1024 * C_f * κ ^ 516) *
        ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          if X ∈ sliced y n (translate s h) E D then (512 : ℝ) ^ (pr E).card else 0 := by
    intro X hX
    dsimp only
    split_ifs with hcond
    · obtain ⟨hYm, hYd, hsqXY, hroughX, hroughY, hbig⟩ := hcond
      obtain ⟨hXm, _⟩ := mem_mon.mp hX
      obtain ⟨hrelXY, hsqX, hsqY⟩ := squarefree_mul_iff.mp hsqXY
      have hfX : free y X := shape_free hXm hroughX
      have hfY : free y (C (s : F) * X + h) := shape_free hYm hroughY
      have hfXtrans : free y (X - translate s h) := fun P hP hPdvd =>
        hfY P hP ((trans_dvd s h X P).mp hPdvd)
      have hYmon : C (s : F) * X + h ∈ mon F n := mem_mon.mpr ⟨hYm, hYd⟩
      have h8X := large_power_bound hκ0 hbig
      have hdiv := divisors_bound hX hsqX hfX
      have h2Y := two_pow_le_two_mul_sum_goodDivs hYmon hsqY hfY
      have hfg : |f κ n (shape X) * g n (shape (C (s : F) * X + h))| ≤
          (1024 * C_f * κ ^ 516) *
          (∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (512 : ℝ) ^ (pr E).card else 0) *
          (∑ D ∈ goodDivs F y (n / 2), if D ∣ C (s : F) * X + h then (1 : ℝ) else 0) := by
        rw [abs_mul]
        have hf1 : |f κ n (shape X)| ≤ C_f * (512 * κ ^ 516 *
            ∑ E ∈ goodDivs F y (3 * n / 8), if E ∣ X then (512 : ℝ) ^ (pr E).card else 0) :=
          (hf κ n _).trans (mul_le_mul_of_nonneg_left (h8X.trans
            (mul_le_mul_of_nonneg_left hdiv (by positivity))) hCf)
        have hg1 : |g n (shape (C (s : F) * X + h))| ≤
            2 * ∑ D ∈ goodDivs F y (n / 2), if D ∣ C (s : F) * X + h then (1 : ℝ) else 0 :=
          (hg n _).trans h2Y
        exact (mul_le_mul hf1 hg1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      refine hfg.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_mul]
      refine sum_le_sum fun E _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun D _ => ?_
      by_cases hEX : E ∣ X
      · by_cases hDY : D ∣ C (s : F) * X + h
        · have hcopED : IsCoprime E D :=
            IsRelPrime.isCoprime fun R hRE hRD => hrelXY (hRE.trans hEX) (hRD.trans hDY)
          have hDtr : D ∣ X - translate s h := (trans_dvd s h X D).mpr hDY
          have hmem : X ∈ sliced y n (translate s h) E D :=
            mem_filter.mpr ⟨hX, hcopED, hEX, hDtr, hfX, hfXtrans⟩
          rw [ite_eq_left hEX, ite_eq_left hDY, ite_eq_left hmem, mul_one]
        · rw [ite_eq_left hEX, ite_eq_right hDY, mul_zero]
          split_ifs <;> positivity
      · rw [ite_eq_right hEX, zero_mul]
        split_ifs <;> positivity
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        by split_ifs <;> positivity)
  have hsum_swap :
      (∑ X ∈ mon F n,
        ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          if X ∈ sliced y n (translate s h) E D then (512 : ℝ) ^ (pr E).card else 0) =
      ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
        ((sliced y n (translate s h) E D).card : ℝ) * (512 : ℝ) ^ (pr E).card := by
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfilt : (mon F n).filter (fun X => X ∈ sliced y n (translate s h) E D) =
        sliced y n (translate s h) E D := by
      ext X
      simp only [mem_filter, sliced, and_iff_right_iff_imp]
      exact fun hx => hx.1
    rw [hfilt]
  have hcell : ∀ E ∈ goodDivs F y (3 * n / 8), ∀ D ∈ goodDivs F y (n / 2),
      ((sliced y n (translate s h) E D).card : ℝ) * (512 : ℝ) ^ (pr E).card ≤
      (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
        (((512 : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
        (((1 : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) := by
    intro E hE D hD
    obtain ⟨hEu, _, hEf⟩ := mem_filter.mp hE
    obtain ⟨hEm, hEdeg⟩ := mem_upto.mp hEu
    obtain ⟨hDu, _, hDf⟩ := mem_filter.mp hD
    obtain ⟨hDm, hDdeg⟩ := mem_upto.mp hDu
    have hEal : E ∈ allowed F y E.natDegree := mem_filter.mpr ⟨mem_mon.mpr ⟨hEm, rfl⟩, hEf⟩
    have hDal : D ∈ allowed F y D.natDegree := mem_filter.mpr ⟨mem_mon.mpr ⟨hDm, rfl⟩, hDf⟩
    have hdeg_ok : E.natDegree + D.natDegree + 8 * y ≤ n := by omega
    have htb := two_bound ho (trans_ne s hh) (by omega : 0 < y) hdeg_ok hEal hDal
    rw [trans_sing] at htb
    have hcard_le : ((sliced y n (translate s h) E D).card : ℝ) ≤
        2 * orderF F ^ (n - (E.natDegree + D.natDegree)) * (sing h / sing (1 : F[X])) /
          ((y : ℝ) + 1) ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ((y : ℝ) + 1) ^ 2)).mpr htb
    have hpow_eq : orderF F ^ (n - (E.natDegree + D.natDegree)) =
        orderF F ^ n * (orderF F ^ E.natDegree)⁻¹ * (orderF F ^ D.natDegree)⁻¹ := by
      have h1 : orderF F ^ (n - (E.natDegree + D.natDegree)) *
          (orderF F ^ E.natDegree * orderF F ^ D.natDegree) = orderF F ^ n := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hne1 : orderF F ^ E.natDegree ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hne2 : orderF F ^ D.natDegree ≠ 0 := pow_ne_zero _ hq_pos.ne'
      rw [← h1]
      field_simp
    refine (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq ?_
    rw [hpow_eq, one_pow, one_mul]
    ring
  have hsum_bound :
      (∑ X ∈ mon F n,
        let Y := C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
            (κ⁻¹ ^ 516) ^ 8 < (8 : ℝ) ^ (shape X).card
        then |f κ n (shape X) * g n (shape Y)| else 0) ≤
      (1024 * C_f * κ ^ 516) *
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 512 *
        (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1 := by
    have h1 := sum_le_sum hpt
    rw [← mul_sum, hsum_swap] at h1
    have h2 :
        (∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
          ((sliced y n (translate s h) E D).card : ℝ) * (512 : ℝ) ^ (pr E).card) ≤
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (∑ E ∈ goodDivs F y (3 * n / 8), (((512 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
          (∑ D ∈ goodDivs F y (n / 2), (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) := by
      refine (sum_le_sum fun E hE => sum_le_sum fun D hD => hcell E hE D hD).trans_eq ?_
      simp only [Nat.cast_ofNat, Nat.cast_one]
      symm
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [sum_comm]
    have hEsum := sum_goodDivs_pow_le (F := F) (k := 512) hy1 hyn (by omega : 3 * n / 8 ≤ n)
    have hDsum := sum_goodDivs_pow_le (F := F) (k := 1) hy1 hyn (by omega : n / 2 ≤ n)
    have h3 :
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (∑ E ∈ goodDivs F y (3 * n / 8), (((512 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹) *
          (∑ D ∈ goodDivs F y (n / 2), (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹) ≤
        (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
          (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 512 *
          (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1 := by
      have hsumE_nn : 0 ≤ ∑ E ∈ goodDivs F y (3 * n / 8),
          (((512 : ℕ) : ℝ) ^ (pr E).card) * (orderF F ^ E.natDegree)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      have hsumD_nn : 0 ≤ ∑ D ∈ goodDivs F y (n / 2),
          (((1 : ℕ) : ℝ) ^ (pr D).card) * (orderF F ^ D.natDegree)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      have hc_nn : 0 ≤ 2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2 := by
        positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hEsum hc_nn) hDsum hsumD_nn (by positivity)
    calc
      _ ≤ (1024 * C_f * κ ^ 516) *
            ∑ E ∈ goodDivs F y (3 * n / 8), ∑ D ∈ goodDivs F y (n / 2),
              ((sliced y n (translate s h) E D).card : ℝ) * (512 : ℝ) ^ (pr E).card := h1
      _ ≤ (1024 * C_f * κ ^ 516) *
            ((2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 512 *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by simp only [mul_assoc]
  calc
    (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
        (∑ X ∈ mon F n,
          let Y := C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ shape X, y < j) ∧ (∀ j ∈ shape Y, y < j) ∧
              (κ⁻¹ ^ 516) ^ 8 < (8 : ℝ) ^ (shape X).card
          then |f κ n (shape X) * g n (shape Y)| else 0)
        ≤ (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
            ((1024 * C_f * κ ^ 516) *
              (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 512 *
              (3 * ((n : ℝ) / ((y : ℝ) + 1))) ^ 1) :=
          mul_le_mul_of_nonneg_left hsum_bound hpre_nn
    _ = K_const * κ ^ 516 * ((n : ℝ) / ((y : ℝ) + 1)) ^ 515 := by
          have hqne : orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
          set r : ℝ := (n : ℝ) / ((y : ℝ) + 1)
          have hscale : (n : ℝ) ^ 2 / (orderF F ^ n * sing h) *
              (2 * (orderF F ^ n * (sing h / sing (1 : F[X]))) / ((y : ℝ) + 1) ^ 2) =
              (2 / sing (1 : F[X])) * r ^ 2 := by
            unfold r
            field_simp
          have hexp : (3 * r) ^ 512 * (3 * r) ^ 1 = 3 ^ 513 * r ^ 513 := by
            rw [← pow_add, mul_pow]
          have regroup (A B C D E : ℝ) : A * (B * C * D * E) = B * (A * C) * (D * E) := by ring
          rw [regroup, hscale, hexp]
          unfold K_const
          ring
    _ ≤ K_const * κ ^ 516 * (1 / κ) ^ 515 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hny_inv 515) (by positivity)
    _ = K_const * κ := by
          rw [one_div, show κ ^ 516 = κ * κ ^ 515 by ring, mul_assoc K_const,
            mul_assoc κ, ← mul_pow, mul_inv_cancel₀ hκ0.ne', one_pow, mul_one]
    _ ≤ ε := hKκ

end BoxWeightTail
