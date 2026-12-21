import Mathlib
import Conjectures.Goldbach.DswRoughEmptyMarkTwist.TwistedJourney

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswRoughEmpty

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pattern.Unmarked OddGoldbach.Pattern.Degree

def sampleC0 (n : ℕ) : ℕ := n / 2 / 𝓹

theorem sample_bounds0 {T n : ℕ} (hn : 1000 * (𝓹 * T + 𝓹 + 1) ≤ n) :
    2 * (𝓹 * sampleC0 n) ≤ n ∧ n ≤ 3 * (𝓹 * sampleC0 n) ∧
      100 * (T + 1) ≤ sampleC0 n ∧ n ≤ 2 * (n - 𝓹 * sampleC0 n) := by
  have h := Critical.char_div (n / 2)
  have hp := char_ge
  have h1 : 2 * (𝓹 * sampleC0 n) ≤ n := by unfold sampleC0; omega
  have h2 : n ≤ 3 * (𝓹 * sampleC0 n) := by unfold sampleC0; omega
  have h3 : 100 * (T + 1) ≤ sampleC0 n := by
    apply Critical.char_floor
    rw [mul_left_comm, mul_add 𝓹, mul_one]
    omega
  exact ⟨h1, h2, h3, by omega⟩

theorem twisted_tune_sample {n T L U v : ℕ}
    (hn : 1000 * (𝓹 * T + 𝓹 + 1) ≤ n) (hL : 50000 * 𝓹 ≤ L)
    (hB : 100 * Cost.baseLength sampleR ≤ L) (hl : L * U ≤ n) (hu : n ≤ 2 * L * U)
    (hm : Cost.Large sampleR (6 * L) U)
    (hv : 𝓺 ^ 𝓹 * (Cost.marginalPrice sampleR * (6 * L)) ≤ v)
    (hd : 6 * v * n ≤ 𝓺 ^ (U / 3)) :
    TwistedSample n (n - 𝓹 * sampleC0 n) (sampleC0 n) T (sampleC0 n / 10) sampleR U (6 * L) v := by
  have hp := char_ge
  have h₁ := (Nat.mul_le_mul_right U (show 50000 ≤ L by omega)).trans hl
  have h₂ := (Nat.mul_le_mul_right U hB).trans hl
  rw [mul_assoc 100] at h₂
  have h₃ : 3 * n ≤ 6 * L * U := (Nat.mul_le_mul_left 3 hu).trans_eq (by ring)
  obtain ⟨h₄, h₅, h₆, _⟩ := sample_bounds0 hn
  have h₇ := Cost.scaled (sampleC0 n)
  have hpc_ge : 2 * 𝓹 ≤ 𝓹 * sampleC0 n := by
    have : 2 ≤ sampleC0 n := by omega
    rw [mul_comm]; exact Nat.mul_le_mul_left 𝓹 this
  have h₈ : 9 * (𝓹 * sampleC0 n) ≤ sampleR * (𝓹 * sampleC0 n - 𝓹) := by
    have hhalf : 𝓹 * sampleC0 n ≤ 2 * (𝓹 * sampleC0 n - 𝓹) := by omega
    have hsr : 18 ≤ sampleR := by unfold sampleR; omega
    calc
      9 * (𝓹 * sampleC0 n) ≤ 9 * (2 * (𝓹 * sampleC0 n - 𝓹)) := Nat.mul_le_mul_left 9 hhalf
      _ = 18 * (𝓹 * sampleC0 n - 𝓹) := by ring
      _ ≤ sampleR * (𝓹 * sampleC0 n - 𝓹) := Nat.mul_le_mul_right _ hsr
  have h₉ : 9 * (𝓹 * sampleC0 n) ≤ sampleR * (sampleC0 n / 10) := by
    unfold sampleR
    rw [mul_left_comm, mul_comm 100 𝓹, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, by unfold sampleR; omega, hm, by omega, by omega, by omega,
    by omega, by omega, hv, ?_, by omega⟩
  refine le_trans (Nat.mul_le_mul_left (2 * v)
    (show sampleC0 n / 10 + 1 + (n + (n - 𝓹 * sampleC0 n)) ≤ 3 * n by omega)) ?_
  rw [show 2 * v * (3 * n) = 6 * v * n by ring]
  exact hd

theorem twisted_tune_sample_eventually (T v L : ℕ) (hL : 50000 * 𝓹 ≤ L)
    (hB : 100 * Cost.baseLength sampleR ≤ L)
    (hv : 𝓺 ^ 𝓹 * (Cost.marginalPrice sampleR * (6 * L)) ≤ v) :
    ∀ᶠ n : ℕ in atTop,
      TwistedSample n (n - 𝓹 * sampleC0 n) (sampleC0 n) T (sampleC0 n / 10) sampleR
        (n / L) (6 * L) v := by
  have hp : 0 < L := by have := char_ge; omega
  filter_upwards [eventually_ge_atTop (1000 * (𝓹 * T + 𝓹 + 1)), tune_discard v hp,
    (div_to_top L hp).eventually (Cost.eventually_large sampleR (6 * L))] with n hn hd hm
  exact twisted_tune_sample hn hL hB (Nat.mul_div_le n L)
    (quotient_range hp (le_trans char_pos hm.1)) hm hv hd

theorem twisted_tune_supply0 (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {I B : Poly}, I.Monic →
    monicAt (n - 𝓹 * sampleC0 n) B → IsCoprime I B → I.natDegree ≤ T →
    OriginDensity I B (n - 𝓹 * sampleC0 n - 4 * I.natDegree) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 (origin_density (4 * T))
  filter_upwards [eventually_ge_atTop (4 * r + 16 * T + 10)] with n hn I B hi hb hu ht
  have := (Critical.char_div (n / 2)).1
  unfold sampleC0 at *
  exact hr _ (by omega) hi hb hu (h := 3 * I.natDegree) (by omega) (by omega)

theorem linear_le_pow_q {l : ℕ} (hl : 10 ≤ l) :
    64 * (l : ℝ) ≤ (𝓺 : ℝ) ^ l := by
  have h3 : 64 * (l : ℝ) ≤ (3 : ℝ) ^ l := by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      push_cast
      have hpow : (64 : ℝ) ≤ (3 : ℝ) ^ m := by
        have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [pow_succ]
      linarith
  have hq3 : (3 : ℝ) ≤ (𝓺 : ℝ) := order_ge_real
  exact h3.trans (pow_le_pow_left₀ (by norm_num) hq3 l)

theorem twisted_tune_many (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Poly}, I.natDegree ≤ T →
    64 * ((n - 𝓹 * sampleC0 n - 4 * I.natDegree : ℕ) : ℝ) ≤
      (𝓺 : ℝ) ^ (n - 𝓹 * sampleC0 n - 4 * I.natDegree) := by
  filter_upwards [eventually_ge_atTop (1000 * (𝓹 * T + 𝓹 + 1) + 8 * T + 30)] with n hn I ht
  obtain ⟨_, _, _, hhalf⟩ := sample_bounds0 (by omega : 1000 * (𝓹 * T + 𝓹 + 1) ≤ n)
  exact linear_le_pow_q (by omega)

theorem floor_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ⌊κ * (n : ℝ)⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / κ)
  refine ⟨N, fun n hn => Nat.le_floor ?_⟩
  have h1 : (b : ℝ) / κ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have h2 : (b : ℝ) < κ * (n : ℝ) := by
    rw [div_lt_iff₀ hκ] at h1
    linarith
  exact h2.le

theorem floor_inv_mul_floor_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ⌊1 / κ⌋₊ * ⌊κ * (n : ℝ)⌋₊ ≤ n := by
  have h1 : (⌊1 / κ⌋₊ : ℝ) ≤ 1 / κ := Nat.floor_le (by positivity)
  have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have h3 : (⌊1 / κ⌋₊ : ℝ) * (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
    calc
      (⌊1 / κ⌋₊ : ℝ) * (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (1 / κ) * (κ * (n : ℝ)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) := by field_simp
  exact_mod_cast h3

theorem div_succ_floor_le_floor_mul {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    n / (⌊1 / κ⌋₊ + 1) ≤ ⌊κ * (n : ℝ)⌋₊ := by
  apply Nat.le_floor
  have hlt : 1 / κ < (⌊1 / κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
  have hmul : (1 : ℝ) < κ * ((⌊1 / κ⌋₊ : ℝ) + 1) := by
    rw [div_lt_iff₀ hκ] at hlt
    linarith
  have hdiv : ((n / (⌊1 / κ⌋₊ + 1) : ℕ) : ℝ) * ((⌊1 / κ⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by
    have hnat : (n / (⌊1 / κ⌋₊ + 1)) * (⌊1 / κ⌋₊ + 1) ≤ n := Nat.div_mul_le_self n _
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (⌊1 / κ⌋₊ : ℝ) + 1 := by positivity
  have hstep : ((n / (⌊1 / κ⌋₊ + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((⌊1 / κ⌋₊ : ℝ) + 1) :=
    (le_div_iff₀ hpos).mpr hdiv
  calc
    ((n / (⌊1 / κ⌋₊ + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((⌊1 / κ⌋₊ : ℝ) + 1) := hstep
    _ ≤ κ * (n : ℝ) := by
      rw [div_le_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem inv_floor_inv_le {κ : ℝ} (hκ : 0 < κ) (hQ : 1 ≤ ⌊1 / κ⌋₊) :
    1 / (⌊1 / κ⌋₊ : ℝ) ≤ 2 * κ := by
  have hlt : 1 / κ < (⌊1 / κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
  have hQ1 : (1 : ℝ) ≤ (⌊1 / κ⌋₊ : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (⌊1 / κ⌋₊ : ℝ) := by linarith
  have h2 : 1 / κ ≤ 2 * (⌊1 / κ⌋₊ : ℝ) := by linarith
  rw [div_le_iff₀ hQpos]
  rw [div_le_iff₀ hκ] at h2
  linarith

theorem twisted_tune_decay {n y Q L P : ℕ} (hL : 0 < L) (hP : 0 < P)
    (hQ : 32 * P * L ≤ Q) (hQy : Q * y ≤ n) (hy : 1 ≤ y) :
    tuneExponent y (Q / (32 * P * L)) * P ≤ n / L := by
  have hd : 0 < 32 * P * L := by positivity
  have hk : 1 ≤ Q / (32 * P * L) := Nat.div_pos hQ hd
  have hh : (32 * P * L) * (Q / (32 * P * L)) * y ≤ n :=
    (Nat.mul_le_mul_right y (Nat.mul_div_le Q (32 * P * L))).trans hQy
  apply (Nat.le_div_iff_mul_le hL).mpr
  exact (Nat.mul_le_mul_right L (Nat.mul_le_mul_right P (tune_exponent_le hk hy))).trans
    (le_trans (le_of_eq (by ring)) hh)

theorem rough_count_kappa {n y : ℕ} (hy : 1 ≤ y) (hd : 12 * y + 3 ≤ n) (F : Poly) :
    ((kept F y (monics n)).card : ℝ) ≤
      roughCost * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y F) := by
  have hx : monicAt n ((X : Poly) ^ n) := ⟨monic_X_pow _, natDegree_X_pow _⟩
  have hu : OddGoldbach.rough y 1 := fun P hp h =>
    (mem_primeSet.mp hp).2.1.not_isUnit (isUnit_of_dvd_one h)
  rw [← rect_at_monic hx, kept_card hx monic_one (m := n) (by simp)]
  have he := (le_abs_self _).trans (sifted_count n y 1 F ((X : Poly) ^ n) 1 hy (by omega) hu)
  have hp := avoid_positive y F
  unfold roughCost
  linarith only [he, mul_le_mul_of_nonneg_left (le_abs_self (SuperPolyChar2.Part52JointBinBound.rate 2 1))
    (show (0 : ℝ) ≤ (𝓺 : ℝ) ^ n * OddGoldbach.avoid y F by positivity)]

theorem noncoprime_tail_absorb {L : ℕ} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      let y := ⌊κ * (n : ℝ)⌋₊
      y + 1 ≤ n ∧ ∀ h : Poly,
        (n : ℝ) * (𝓺 : ℝ) ^ (n - min n (y + 1)) ≤ κ ^ L * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
  let Q := ⌊1 / κ⌋₊
  have hD : 0 < Q + 1 := Nat.succ_pos Q
  have hε : 0 < κ ^ L * (euler 1) ^ 2 / 4 := by
    have := euler_pos 1
    positivity
  have hpoly : PolyBound (fun n : ℕ => (n : ℝ) ^ 3) := PolyBound.arg.pow 3
  have hdec := hpoly.decay hD (by positivity : (0 : ℝ) ≤ 1 / (𝓺 : ℝ))
    ((div_lt_one order_pos_real).mpr order_gt_one_real) hε
  filter_upwards [hdec, (floor_mul_atTop hκ).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 4] with n hnd hy1 hn4
  dsimp only
  let y := ⌊κ * (n : ℝ)⌋₊
  have hy_le_half : 2 * y ≤ n := by
    have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) * (y : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h2
  have hy1_le : y + 1 ≤ n := by omega
  refine ⟨hy1_le, fun h => ?_⟩
  have hmin : min n (y + 1) = y + 1 := min_eq_right hy1_le
  rw [hmin]
  have hdiv_le : n / (Q + 1) ≤ y := div_succ_floor_le_floor_mul hκ n
  have hfloor := avoid_floor h hy1
  have hy_le_n : (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show y ≤ n by omega)
  have h_avoid_lo : (euler 1) ^ 2 / 4 ≤ (n : ℝ) ^ 2 * OddGoldbach.avoid y h := by
    have hpos := avoid_positive y h
    calc
      (euler 1) ^ 2 / 4 ≤ (y : ℝ) ^ 2 * OddGoldbach.avoid y h := hfloor
      _ ≤ (n : ℝ) ^ 2 * OddGoldbach.avoid y h := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le_n 2
  have hq_pos : (0 : ℝ) < (𝓺 : ℝ) := order_pos_real
  have hnd' : (n : ℝ) ^ 3 * (1 / (𝓺 : ℝ)) ^ (y + 1) ≤ κ ^ L * (euler 1) ^ 2 / 4 := by
    rw [abs_of_nonneg (by positivity)] at hnd
    have hpow_mono : (1 / (𝓺 : ℝ)) ^ (y + 1) ≤ (1 / (𝓺 : ℝ)) ^ (n / (Q + 1)) := by
      apply pow_le_pow_of_le_one (by positivity) ((div_le_one hq_pos).mpr order_gt_one_real.le)
      omega
    exact (mul_le_mul_of_nonneg_left hpow_mono (by positivity)).trans hnd
  have hq_split : (𝓺 : ℝ) ^ (n - (y + 1)) = (𝓺 : ℝ) ^ n * (1 / (𝓺 : ℝ)) ^ (y + 1) := by
    rw [pow_sub₀ _ hq_pos.ne' hy1_le, one_div, inv_pow]
  rw [hq_split]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (n : ℝ) ^ 3 * (1 / (𝓺 : ℝ)) ^ (y + 1) ≤
      κ ^ L * ((n : ℝ) ^ 2 * OddGoldbach.avoid y h) := by
    calc
      (n : ℝ) ^ 3 * (1 / (𝓺 : ℝ)) ^ (y + 1) ≤ κ ^ L * ((euler 1) ^ 2 / 4) := by linarith
      _ ≤ κ ^ L * ((n : ℝ) ^ 2 * OddGoldbach.avoid y h) :=
        mul_le_mul_of_nonneg_left h_avoid_lo (by positivity)
  have h2 : (n : ℝ) * (1 / (𝓺 : ℝ)) ^ (y + 1) ≤ κ ^ L * OddGoldbach.avoid y h := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)
    linarith
  calc
    (n : ℝ) * ((𝓺 : ℝ) ^ n * (1 / (𝓺 : ℝ)) ^ (y + 1)) =
        (𝓺 : ℝ) ^ n * ((n : ℝ) * (1 / (𝓺 : ℝ)) ^ (y + 1)) := by ring
    _ ≤ (𝓺 : ℝ) ^ n * (κ ^ L * OddGoldbach.avoid y h) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = κ ^ L * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by ring

theorem global_twisted_box_kappa (K : ℕ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
      h - C (1 - a) * (X : Poly) ^ n ∈ vectors n →
      ∀ χ : Poly → ℂ, AddCharOn n χ →
      ‖∑ x ∈ dswV n,
        let F := (X : Poly) ^ n + x
        let G := C a * F + h
        if dswRough y (F * G) then dswMu F * dswMu G * χ x else 0‖ ≤
        B * κ ^ K * (𝓺 : ℝ) ^ n * dswDensity y h := by
  let L_t := (50000 * 𝓹) + 100 * Cost.baseLength sampleR
  let v := 𝓺 ^ 𝓹 * (Cost.marginalPrice sampleR * (6 * L_t)) + 1
  let q_f := 4 * v
  let P_exp := 2 ^ (sampleR + sampleR + 2)
  have hL_ge : 50000 * 𝓹 ≤ L_t := Nat.le_add_right _ _
  have hB_ge : 100 * Cost.baseLength sampleR ≤ L_t := Nat.le_add_left _ _
  have hv_ge : 𝓺 ^ 𝓹 * (Cost.marginalPrice sampleR * (6 * L_t)) ≤ v := Nat.le_succ _
  have hv1 : 1 ≤ v := Nat.succ_pos _
  have hq1 : 1 ≤ q_f := by unfold q_f; omega
  have hL_pos : 0 < L_t := by have := char_ge; omega
  have hP_pos : 0 < P_exp := by unfold P_exp; positivity
  have hd_pos : 0 < 32 * P_exp * L_t := by positivity
  have hrate_ev : ∀ᶠ Q : ℕ in atTop,
      (Q : ℝ) ^ K * SuperPolyChar2.Part52JointBinBound.rate 2 (Q / (32 * P_exp * L_t)) ≤ 1 :=
    (PolyBound.arg.pow K).rate hd_pos zero_lt_one
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hrate_ev.and (eventually_ge_atTop (max (32 * P_exp * L_t) 16)))
  let Q_min := max Q₀ 2
  let B_const : ℝ := (1 + 256 * (q_f : ℝ) ^ 2) * (2 : ℝ) ^ K * roughCost + 1
  have hB_pos : 0 < B_const := by
    have := roughCost_pos
    unfold B_const
    positivity
  refine ⟨B_const, hB_pos, 1 / (Q_min : ℝ), by positivity, ?_⟩
  intro κ hκ_pos hκ_lt
  let Q := ⌊1 / κ⌋₊
  have hQ_ge_min : Q_min ≤ Q := by
    apply Nat.le_floor
    have h1 : (Q_min : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ_pos]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Q_min)] at hκ_lt
      linarith
    exact h1.le
  have hQ_ge_Q₀ : Q₀ ≤ Q := (le_max_left Q₀ 2).trans hQ_ge_min
  have hQ_ge_2 : 2 ≤ Q := (le_max_right Q₀ 2).trans hQ_ge_min
  have hQ_rate := (hQ₀ Q hQ_ge_Q₀).1
  have hQ_big := (hQ₀ Q hQ_ge_Q₀).2
  have hQ_div : 32 * P_exp * L_t ≤ Q := (le_max_left _ 16).trans hQ_big
  have hQ_16 : 16 ≤ Q := (le_max_right _ 16).trans hQ_big
  have hκ_half : κ ≤ 1 / 2 := by
    have h1 : 1 / (Q_min : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast (le_max_right Q₀ 2 : 2 ≤ Q_min)
    linarith
  let δ : ℝ := 1 / (Q : ℝ) ^ K
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_half : δ ≤ 1 / 2 := by
    unfold δ
    apply one_div_le_one_div_of_le (by norm_num)
    have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_2
    exact hQ2.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) hK)
  have hrate_le : SuperPolyChar2.Part52JointBinBound.rate 2 (Q / (32 * P_exp * L_t)) ≤ δ := by
    unfold δ
    rw [le_div_iff₀ (pow_pos hQ_real_pos K), mul_comm]
    exact hQ_rate
  obtain ⟨i, hi_pow⟩ := depth_exists16 hq1 hδ_pos
  obtain ⟨j, hj_tail⟩ := (origin_tail hδ_pos).exists
  obtain ⟨T, d, M, _, prod_j⟩ := twisted_journey j i q_f v hv1 le_rfl
  have hev_all : ∀ᶠ n : ℕ in atTop,
      Nonempty (TwistedTune n ⌊κ * (n : ℝ)⌋₊ T v δ) ∧
      (1 ≤ ⌊κ * (n : ℝ)⌋₊ ∧ 12 * ⌊κ * (n : ℝ)⌋₊ + 3 ≤ n) ∧
      (⌊κ * (n : ℝ)⌋₊ + 1 ≤ n ∧ ∀ h : Poly,
        (n : ℝ) * (𝓺 : ℝ) ^ (n - min n (⌊κ * (n : ℝ)⌋₊ + 1)) ≤
          κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid ⌊κ * (n : ℝ)⌋₊ h) := by
    filter_upwards [
      twisted_tune_sample_eventually T v L_t hL_ge hB_ge hv_ge,
      (floor_mul_atTop hκ_pos).eventually (tune_tests hδ_pos),
      (floor_mul_atTop hκ_pos).eventually (eventually_ge_atTop (max (𝓹 * T + T + 1) 1)),
      twisted_tune_supply0 T,
      twisted_tune_many T,
      eventually_ge_atTop (1000 * (𝓹 * T + 𝓹 + 1) + 100 * L_t * (1 + 𝓹 + 𝓹 * T + T)),
      noncoprime_tail_absorb (L := K) hκ_pos hκ_half] with
      n hSamp hTests hy_big hSup hMany hn_big hAbs
    let y := ⌊κ * (n : ℝ)⌋₊
    have hy1 : 1 ≤ y := (le_max_right _ 1).trans hy_big
    have hyT : 𝓹 * T + T + 1 ≤ y := (le_max_left _ 1).trans hy_big
    have hQy : Q * y ≤ n := floor_inv_mul_floor_le hκ_pos n
    have hsift : SiftControl y (Q / (32 * P_exp * L_t)) (tuneExponent y (Q / (32 * P_exp * L_t))) δ :=
      ⟨hy1, hδ_half, hrate_le, hTests _⟩
    have hdec := twisted_tune_decay hL_pos hP_pos hQ_div hQy hy1
    have hbud : OddGoldbach.budget y (Q / (32 * P_exp * L_t)) + 2 + y ≤ n / L_t :=
      (Nat.le_mul_of_pos_right _ hP_pos).trans hdec
    have hsmall : (50000 * 𝓹) * (n / L_t) ≤ n :=
      (Nat.mul_le_mul_right _ hL_ge).trans (Nat.mul_div_le n L_t)
    rw [mul_assoc] at hsmall
    obtain ⟨h₁, h₂, h₃, hhalf⟩ := sample_bounds0 (by omega : 1000 * (𝓹 * T + 𝓹 + 1) ≤ n)
    have hc_lo : 100 * (n / L_t) ≤ sampleC0 n := by
      apply Nat.le_of_mul_le_mul_left _ char_pos
      rw [mul_left_comm]
      omega
    have hP_ge2 : 2 ≤ P_exp := by
      unfold P_exp
      have : 1 ≤ sampleR + sampleR + 2 := by omega
      exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
    have hbud_half : 2 * OddGoldbach.budget y (Q / (32 * P_exp * L_t)) ≤ n / L_t := by
      have h1 : OddGoldbach.budget y (Q / (32 * P_exp * L_t)) * 2 ≤
          tuneExponent y (Q / (32 * P_exp * L_t)) * P_exp := by
        unfold tuneExponent
        exact Nat.mul_le_mul (by omega) hP_ge2
      linarith [h1.trans hdec]
    have hhead_half : 2 * (1 + 𝓹 + 𝓹 * T + T) ≤ n / L_t := by
      apply (Nat.le_div_iff_mul_le hL_pos).mpr
      have : 2 * (1 + 𝓹 + 𝓹 * T + T) * L_t ≤ 100 * L_t * (1 + 𝓹 + 𝓹 * T + T) := by
        have h1 : 2 * (1 + 𝓹 + 𝓹 * T + T) * L_t = 2 * L_t * (1 + 𝓹 + 𝓹 * T + T) := by ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    have h16y : 16 * y ≤ n := (Nat.mul_le_mul_right y hQ_16).trans hQy
    have := Cost.scaled T
    have := Cost.scaled (n / L_t)
    have := char_ge
    dsimp only [y] at hy1 hyT hQy hsift hdec hbud hbud_half h16y
    refine ⟨⟨⟨_, _, _, _, _, _, _, _, hSamp, hsift, hhalf, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, hdec, hSup, hMany⟩⟩, ⟨hy1, by omega⟩, hAbs⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨⟨p⟩, ⟨hy1, h12y⟩, ⟨_, htail⟩⟩ := hN₀ n hn
  dsimp only
  let y := ⌊κ * (n : ℝ)⌋₊
  intro a ha0 h hh0 hh_top χ hχ
  let F_t := -(C a⁻¹ * h)
  have h1 := empty_sum_le_twisted (y := y) ha0 hh0 hh_top χ hχ.1
  have hj_run := (prod_j p a ha0 h hh0 hh_top hj_tail).finish hχ hq1 hi_pow
  have hsum_eq : (∑ P ∈ kept F_t y (monics n), (Pattern.Unmarked.duoSign F_t P : ℂ) * χ (P - X ^ n)) =
      totalTwisted n F_t χ y (monics n) := by
    unfold totalTwisted
    refine sum_congr rfl fun P hP => ?_
    have hPm : monicAt n P := mem_monics.mp (mem_filter.mp hP).1
    exact (twistedSign_of_monicAt hPm).symm
  dsimp only at h1
  rw [hsum_eq] at h1
  have hrc := rough_count_kappa hy1 h12y F_t
  have havoid_eq : OddGoldbach.avoid y F_t = OddGoldbach.avoid y h := by
    dsimp only [F_t]
    rw [avoid_neg, avoid_C_mul (inv_ne_zero ha0)]
  rw [havoid_eq] at hrc
  have hδ_le : δ ≤ (2 : ℝ) ^ K * κ ^ K := by
    unfold δ
    rw [← one_div_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_floor_inv_le hκ_pos (by omega)) K
  have hbox_le : ‖totalTwisted n F_t χ y (monics n)‖ ≤
      ((1 + 256 * (q_f : ℝ) ^ 2) * (2 : ℝ) ^ K * roughCost) *
        κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
    have hpos_avoid := (avoid_positive y h).le
    have hpos_rc := roughCost_pos.le
    calc
      ‖totalTwisted n F_t χ y (monics n)‖ ≤
          (1 + 256 * (q_f : ℝ) ^ 2) * δ * (kept F_t y (monics n)).card := hj_run
      _ ≤ (1 + 256 * (q_f : ℝ) ^ 2) * ((2 : ℝ) ^ K * κ ^ K) *
            (roughCost * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hδ_le (by positivity)
        · exact hrc
        · exact Nat.cast_nonneg _
        · positivity
      _ = ((1 + 256 * (q_f : ℝ) ^ 2) * (2 : ℝ) ^ K * roughCost) *
            κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by ring
  rw [dswDensity_eq_avoid]
  have htail_h := htail h
  calc
    ‖∑ x ∈ dswV n,
        let F := (X : Poly) ^ n + x
        let G := C a * F + h
        if dswRough y (F * G) then dswMu F * dswMu G * χ x else 0‖ ≤
      ‖totalTwisted n F_t χ y (monics n)‖ + (n : ℝ) * (𝓺 : ℝ) ^ (n - min n (y + 1)) := h1
    _ ≤ ((1 + 256 * (q_f : ℝ) ^ 2) * (2 : ℝ) ^ K * roughCost) *
          κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h +
        κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := add_le_add hbox_le htail_h
    _ = B_const * κ ^ K * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
      unfold B_const
      ring

end
end DswRoughEmpty

end

section

namespace DswRoughEmpty

open Polynomial Finset

theorem dsw_rough_empty_mark_twist_proof : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 3 ≤ p →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ χ : Polynomial K → ℂ, (∀ x ∈ V n, ‖χ x‖ = 1) →
    (∀ x ∈ V n, ∀ z ∈ V n, χ (x + z) = χ x * χ z) →
    ‖∑ x ∈ V n,
      let F := Polynomial.X ^ n + x
      let G := Polynomial.C a * F + h
      if rough y (F * G) then mu F * mu G * χ x else 0‖ ≤
      B * κ ^ L * q ^ n * density y h) := by
  classical
  intro K _ _ p _ hp
  let : OddCarrier.Data p := mkOddData3 K p hp
  intro q V M upto rough mu density
  have hV : ∀ d, V d = dswV (baseChar := p) d := fun d => by
    ext f
    simp only [V, dswV, Finset.mem_image, Finset.mem_univ, true_and]; rfl
  have hM : ∀ d, M d = dswM (baseChar := p) d := fun d => by
    ext f
    simp only [M, dswM, hV, Finset.mem_image]; rfl
  have hUpto : ∀ d, upto d = dswUpto (baseChar := p) d := fun d => by
    ext f
    simp only [upto, dswUpto, hM, Finset.mem_biUnion, Finset.mem_range]
  have hRough : ∀ y F, rough y F ↔ dswRough (baseChar := p) y F := fun y F => by
    simp only [rough, dswRough, hUpto]; rfl
  have hMu : ∀ F, mu F = dswMu (baseChar := p) F := fun _ => rfl
  have hDensity : ∀ y h, density y h = dswDensity (baseChar := p) y h := fun y h => by
    unfold density dswDensity
    have hfilt : (upto y).filter Irreducible = (dswUpto (baseChar := p) y).filter Irreducible := by
      ext P
      simp only [Finset.mem_filter, hUpto]
    rw [hfilt]
    refine Finset.prod_congr rfl fun P _ => ?_
    rfl
  intro L hL
  obtain ⟨B, hB, k, hk, hmain⟩ := global_twisted_box_kappa (baseChar := p) L hL
  refine ⟨B, hB, k, hk, fun κ hκ_pos hκ_lt => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain κ hκ_pos hκ_lt
  refine ⟨N₀, fun n hn => ?_⟩
  intro y a ha0 h hh0 hh_top χ hχ1 hχ2
  have hh_top' : h - Polynomial.C (1 - a) * (Polynomial.X : Polynomial K) ^ n ∈
      OddGoldbach.vectors (baseChar := p) n := by
    rwa [hV n, dswV_eq_vectors] at hh_top
  have hχ' : AddCharOn (baseChar := p) n χ := by
    constructor
    · intro x hx
      apply hχ1
      rwa [hV n, dswV_eq_vectors]
    · intro x hx z hz
      apply hχ2
      · rwa [hV n, dswV_eq_vectors]
      · rwa [hV n, dswV_eq_vectors]
  have hbound := hN₀ n hn a ha0 h hh0 hh_top' χ hχ'
  have hsum_eq :
      (∑ x ∈ V n,
        let F := Polynomial.X ^ n + x
        let G := Polynomial.C a * F + h
        if rough y (F * G) then mu F * mu G * χ x else 0) =
      (∑ x ∈ dswV (baseChar := p) n,
        let F := Polynomial.X ^ n + x
        let G := Polynomial.C a * F + h
        if dswRough (baseChar := p) y (F * G) then
          dswMu (baseChar := p) F * dswMu (baseChar := p) G * χ x else 0) := by
    rw [hV n]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases hr : rough y ((Polynomial.X ^ n + x) * (Polynomial.C a * (Polynomial.X ^ n + x) + h))
    · have hr' := (hRough y _).mp hr
      rw [ite_eq_left hr, ite_eq_left hr', hMu, hMu]
    · have hr' := mt (hRough y _).mpr hr
      rw [ite_eq_right hr, ite_eq_right hr']
  rw [hsum_eq, hDensity y h]
  exact hbound

end DswRoughEmpty

end
