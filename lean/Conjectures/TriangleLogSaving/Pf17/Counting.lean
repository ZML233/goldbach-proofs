import Conjectures.TriangleLogSaving.Pf17.Setup
import Conjectures.Goldbach.CentralPositiveDensity

-- Score
noncomputable section
namespace PF
open scoped Classical

private theorem score_card_mean (n : ℕ) (f : ℕ → ℝ) :
    ((R n).card : ℝ) * mean n f = ∑ q ∈ R n, f q := by
  by_cases h : R n = ∅
  · simp [mean, h]
  exact mul_div_cancel₀ _ (by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))

private theorem score_raw_bound (n : ℕ) (α : ℝ) (U : Finset ℕ) :
    ((R n).card : ℝ) * score n U ≤ |raw α n U| + |raw α n ∅| := by
  have hχ : |∑ q ∈ R n, chi U q| ≤ ((R n).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs (chi U) (R n)).trans ?_
    simp [chi, abs_pow]
  have hempty : ((R n).card : ℝ) * (mean n (y n) - α) = raw α n ∅ := by
    rw [mul_sub, score_card_mean]
    simp [raw, chi, Finset.sum_sub_distrib]
  have hcenter : raw (mean n (y n)) n U =
      raw α n U - (∑ q ∈ R n, chi U q) * (mean n (y n) - α) := by
    rw [raw, raw, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hn : 0 ≤ ((R n).card : ℝ) := by positivity
  rw [score, ← abs_of_nonneg hn, ← abs_mul, score_card_mean]
  change |raw (mean n (y n)) n U| ≤ _
  rw [hcenter, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul, ← hempty, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right hχ (abs_nonneg _)

theorem score_choice (X n : ℕ) (α : ℝ) :
    ∃ U : Finset ℕ, U ⊆ cols X n ∧
      ((R n).card : ℝ) * best X n ≤ |raw α n U| + |raw α n ∅| := by
  let G := (cols X n).powerset.erase ∅
  by_cases h : G.Nonempty
  · obtain ⟨U, hU, hmax⟩ := Finset.exists_mem_eq_sup' h (score n)
    refine ⟨U, Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2, ?_⟩
    have hb : best X n = score n U := by
      unfold best
      exact (dite_eq_left h).trans hmax
    rw [hb]
    exact score_raw_bound n α U
  · refine ⟨∅, Finset.empty_subset _, ?_⟩
    have hb : best X n = 0 := dite_eq_right h
    rw [hb, mul_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end PF
end

-- Endgame
noncomputable section
namespace PF
open Filter
open scoped Classical

def Desired : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c*(E X).card ≤ ((S δ X).card:ℝ) ∧ (∑ n ∈ S δ X, best X n) < ε*(S δ X).card

theorem row_lb {δ : ℝ} (hd : 0 < δ) {X n : ℕ} (hx : 2 ≤ X) (hn : n ∈ S δ X) :
    δ * X / (4 * (Real.log X)^2) ≤ ((R n).card : ℝ) := by
  obtain ⟨he,_,hb⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp he).1
  have h1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hn1 : (1:ℝ) < n := h1.trans_le (by exact_mod_cast hlo)
  have hn2 : (n:ℝ) ≤ (X:ℝ)^2 := by
    exact_mod_cast (show n ≤ X^2 by nlinarith)
  have hu := Real.log_le_log (by linarith : (0:ℝ) < n) hn2
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  have hl := Real.log_pos hn1
  have hp := Real.log_pos h1
  have hsq : (Real.log n)^2 ≤ 4 * (Real.log X)^2 := by nlinarith
  exact le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (show (X:ℝ) ≤ n by exact_mod_cast hlo) hd.le) (by positivity) hsq) hb

theorem best_nonneg (X n : ℕ) : 0 ≤ best X n := by
  unfold best
  dsimp only
  split
  next h =>
    obtain ⟨U,hU⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (score n) hU)
  next => exact le_rfl

theorem best_sum_bound {δ α η : ℝ} (hd : 0 < δ) {X : ℕ} (hx : 2 ≤ X)
    (est : ∀ u : ℕ → Finset ℕ, (∀ n ∈ E X, u n ⊆ cols X n) →
      (∑ n ∈ E X, |raw α n (u n)|) ≤ η * X^2 / (Real.log X)^2) :
    δ * X / (4 * (Real.log X)^2) * (∑ n ∈ S δ X, best X n) ≤
    2 * (η * X^2 / (Real.log X)^2) := by
  choose u hu h using fun n => score_choice X n α
  calc
    _ ≤ ∑ n ∈ S δ X, (|raw α n (u n)| + |raw α n ∅|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn =>
        (mul_le_mul_of_nonneg_right (row_lb hd hx hn) (best_nonneg X n)).trans (h n)
    _ ≤ ∑ n ∈ E X, (|raw α n (u n)| + |raw α n ∅|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add (est u (fun n _ => hu n)) (est (fun _ => ∅) (fun _ _ => Finset.empty_subset _))

theorem endgame {α : ℕ → ℝ} {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (sz : ∀ᶠ X : ℕ in atTop, c * X ≤ ((S δ X).card : ℝ)) (ha : Adaptive α) :
    Desired := by
  refine ⟨δ,c,hd,hc,fun ε he => ?_⟩
  let η := δ*ε*c/16
  have both := sz.and (ha η (by unfold η; positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp both
  refine ⟨max N 1025, le_max_right _ _, fun X hx => ?_⟩
  obtain ⟨hs, hb⟩ := hN X (le_trans (le_max_left _ _) hx)
  have hx2 : 2 ≤ X := by omega
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have lp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X from hx2))
  have es : ((E X).card : ℝ) ≤ X := by
    have h := Finset.card_filter_le (Finset.Ico X (2*X)) Even
    rw [Nat.card_Ico] at h
    exact_mod_cast (show (E X).card ≤ X from h.trans (by omega))
  refine ⟨(mul_le_mul_of_nonneg_left es hc.le).trans hs, ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ δ * X / (4 * (Real.log X)^2) by positivity)
  refine (best_sum_bound hd hx2 hb).trans_lt ?_
  calc
    _ < δ * X / (4 * (Real.log X)^2) * (ε * (c*X)) := by
      unfold η
      field_simp
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs he.le) (by positivity)

end PF
end

-- Pool
noncomputable section
namespace PF
open scoped Classical
open Filter Real

private theorem primeCounting_window :
    ∀ᶠ x : ℝ in atTop,
    9 * x ≤ 10 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x ∧
    10 * (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x ≤ 11 * x := by
  filter_upwards [eventually_gt_atTop 1, Nat.isEquivalent_primeCounting.isLittleO.def
    (show (0 : ℝ) < 1/10 by norm_num)] with x hx h
  have hlog := log_pos hx
  have hx' : 0 ≤ x := by linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg hx' hlog.le), abs_le] at h
  have h₁ := mul_le_mul_of_nonneg_right h.1 hlog.le
  have h₂ := mul_le_mul_of_nonneg_right h.2 hlog.le
  simp only [neg_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hlog.ne'] at h₁ h₂
  constructor <;> linarith

private theorem primeCounting_gap :
    ∀ᶠ L : ℝ in atTop, (Nat.primeCounting ⌊L^2⌋₊ : ℝ) + 3 * L ≤
      (Nat.primeCounting ⌊2 * L^2⌋₊ : ℝ) := by
  have ht : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually primeCounting_window,
    (ht.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).eventually primeCounting_window,
    isLittleO_log_id_atTop.def (show (0:ℝ) < 1/30 by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with L h₁ h₂ h₃ h₄ h₅
  have hL : 0 < L := by linarith
  have hlog : 0 < log L := log_pos h₅
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hlog, abs_of_pos hL] at h₃
  have h₆ : log (2 * L^2) ≤ (5 / 2) * log L := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have h₇ := h₁.2
  rw [log_pow] at h₇
  push_cast at h₇
  have h₈ := h₂.1.trans (mul_le_mul_of_nonneg_left h₆ (by positivity))
  apply le_of_mul_le_mul_right _ hlog
  linarith [mul_le_mul_of_nonneg_left h₃ hL.le]

private def primeBand (X : ℕ) :=
  (Nat.primesLE ⌊2 * (log X)^2⌋₊) \ (Nat.primesLE ⌊(log X)^2⌋₊)

private theorem band_mem {p X : ℕ} :
    p ∈ primeBand X ↔ p.Prime ∧ (log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2 * (log X)^2 := by
  rw [primeBand, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity)]
  grind

private theorem band_many :
    ∀ᶠ X : ℕ in atTop, 3 * log X ≤ ((primeBand X).card : ℝ) := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    primeCounting_gap] with X h
  have hc := Finset.card_le_card_sdiff_add_card
    (s := Nat.primesLE ⌊2 * (log X)^2⌋₊) (t := Nat.primesLE ⌊(log X)^2⌋₊)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  have hh : (Nat.primeCounting ⌊2 * (log X)^2⌋₊ : ℝ) ≤
      (primeBand X).card + (Nat.primeCounting ⌊(log X)^2⌋₊ : ℝ) := by
    unfold primeBand
    exact_mod_cast hc
  simp only [Function.comp_apply] at h
  linarith

private theorem band_cubes :
    ∀ᶠ X : ℕ in atTop, (2 * (log X)^2)^3 ≤ (X:ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop (6:ℝ) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (h.def (show (0:ℝ) < 1/8 by norm_num))] with X hX
  rw [Real.rpow_one, ← Nat.cast_ofNat (R := ℝ) (n := 6), rpow_natCast] at hX
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] at hX
  linarith [le_abs_self ((log X)^6)]

private theorem band_nondiv {X n : ℕ} (hn : 0 < n) (hL : 2 ≤ log X)
    (hc : (2 * (log X)^2)^3 ≤ (X:ℝ)) (hX : X ≤ n) :
    primeBand X \ n.primeFactors ⊆ pool X n := by
  intro p hp
  obtain ⟨h, hnd⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hprime, hl, hu⟩ := band_mem.mp h
  have h₁ : 2 < p := by
    have h₂ : (2:ℝ) < p := by nlinarith
    exact_mod_cast h₂
  have h₃ : p^3 ≤ n := by
    have : (p:ℝ)^3 ≤ (X:ℝ) := (pow_le_pow_left₀ (by positivity) hu 3).trans hc
    exact le_trans (by exact_mod_cast this) hX
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨h₁, (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans h₃⟩, hprime, hl,
    fun hpn => hnd (Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn.ne'⟩), h₃⟩

private theorem band_div {X n : ℕ} (hn : 0 < n) (hL : 2 ≤ log X) :
    ((primeBand X ∩ n.primeFactors).card:ℝ) * (2 * log (log X)) ≤ log n := by
  let D := primeBand X ∩ n.primeFactors
  have hd : (∏ p ∈ D, p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset D n.primeFactors (fun p => p)
      Finset.inter_subset_right) (Nat.prod_primeFactors_dvd n)
  have hpow : ((log X)^2)^D.card ≤ (n:ℝ) := calc
    _ = ∏ _p ∈ D, (log X)^2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ D, (p:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun _ hp => (band_mem.mp (Finset.mem_inter.mp hp).1).2.1.le
    _ ≤ (n:ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hn hd
  have hpos : 0 < log X := by linarith
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

private theorem k_mul_bound (n : ℕ) :
    (k n:ℝ) * (2 * log 2) ≤ log n := by
  have hlog : 0 < 2 * log 2 := by linarith [log_two_gt_d9]
  have hf : (k n:ℝ) ≤ log (R n).card / (2 * log 2) :=
    Nat.floor_le (div_nonneg (log_natCast_nonneg _) hlog.le)
  refine (le_div_iff₀ hlog).mp hf |>.trans ?_
  by_cases h : (R n).card = 0
  · rw [h, Nat.cast_zero, log_zero]
    exact log_natCast_nonneg _
  have hc : (R n).card ≤ n := (Finset.card_filter_le ..).trans (Finset.card_range n).le
  exact log_le_log (by positivity) (by exact_mod_cast hc)

private theorem log_dyadic {X n : ℕ} (hX : 0 < X) (hn : n ∈ E X) :
    log n ≤ log X + log 2 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  have hn' := hX.trans_le hl
  have h : (n:ℝ) < 2 * (X:ℝ) := by exact_mod_cast hu
  rw [add_comm, ← log_mul (by norm_num) (by positivity)]
  exact log_le_log (by positivity) h.le

private theorem band_room :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X,
      k n ≤ (primeBand X \ n.primeFactors).card ∧ primeBand X \ n.primeFactors ⊆ pool X n := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [band_many, band_cubes, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with X hx hc hX hL hLL
  intro n hn
  have hXn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have hn' := hX.trans_le hXn
  refine ⟨?_, band_nondiv hn' hL hc hXn⟩
  have hlog : log n ≤ 2 * log X := by linarith [log_dyadic hX hn, log_two_lt_d9]
  have hk : (k n:ℝ) ≤ 2 * log X := by
    have h₁ := k_mul_bound n
    have h₂ : 1 ≤ 2 * log 2 := by linarith [log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (k n) : (0:ℝ) ≤ k n)]
  have hd : ((primeBand X ∩ n.primeFactors).card : ℝ) ≤ log X := by
    change 1 ≤ log (log X) at hLL
    have h₁ := band_div hn' hL
    linarith [mul_le_mul_of_nonneg_left hLL
      (Nat.cast_nonneg (primeBand X ∩ n.primeFactors).card : (0:ℝ) ≤ (primeBand X ∩ n.primeFactors).card)]
  have hh : k n + (primeBand X ∩ n.primeFactors).card ≤ (primeBand X).card := by
    exact_mod_cast (show (k n:ℝ) + (primeBand X ∩ n.primeFactors).card ≤ (primeBand X).card by linarith)
  have he := Finset.card_sdiff_add_card_inter (primeBand X) n.primeFactors
  omega

theorem pool_ok :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X, k n ≤ (pool X n).card := by
  filter_upwards [band_room] with X h n hn
  exact (h n hn).1.trans (Finset.card_le_card (h n hn).2)

private theorem band_rank_bound (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X,
      k n + (primeBand X ∩ n.primeFactors).card ≤ ⌊(1 + η) * log X / (2 * log 2)⌋₊ := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (4 / η)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (4 / η))]
    with X hX hL hL' hLL
  intro n hn
  have hXn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have hn' := hX.trans_le hXn
  let d := ((primeBand X ∩ n.primeFactors).card:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlog := log_dyadic hX hn
  have h₁ : d * log (log X) ≤ log X := by
    change 2 ≤ log X at hL
    have h := band_div hn' hL
    change d * (2 * log (log X)) ≤ log n at h
    linarith [log_two_lt_d9]
  have h₂ : 4 ≤ log (log X) * η := (div_le_iff₀ hη).mp hLL
  have h₃ : 4 * d ≤ log X * η := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hd, mul_le_mul_of_nonneg_right h₁ hη.le]
  have h₄ : 4 ≤ log X * η := (div_le_iff₀ hη).mp hL'
  have h₅ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  apply Nat.le_floor
  rw [Nat.cast_add, le_div_iff₀ (show 0 < 2 * log 2 by linarith [log_two_gt_d9])]
  change ((k n:ℝ) + d) * (2 * log 2) ≤ (1 + η) * log X
  linarith only [k_mul_bound n, hlog, h₃, h₄, h₅, mul_le_mul_of_nonneg_left h₅ hd]

private def firstPrimes (T : Finset ℕ) (M : ℕ) :=
  T.filter fun p => (T.filter fun r => r < p).card < M

private theorem firstPrimes_card (T : Finset ℕ) (M : ℕ) : (firstPrimes T M).card ≤ M := by
  apply (Finset.card_filter_le_iff T _ M).mpr
  intro U hU hMU
  have hne := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hMU)
  let p := U.max' hne
  have hp : p ∈ U := Finset.max'_mem U hne
  refine ⟨p, hp, ?_⟩
  have hsub : U.erase p ⊆ T.filter fun r => r < p := by
    intro r hr
    obtain ⟨hne', hr'⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_filter.mpr ⟨hU hr', lt_of_le_of_ne (Finset.le_max' U r hr') hne'⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp] at hh
  omega

private theorem cols_in_firstPrimes {n X M : ℕ}
    (hr : k n ≤ (primeBand X \ n.primeFactors).card)
    (hs : primeBand X \ n.primeFactors ⊆ pool X n)
    (hm : k n + (primeBand X ∩ n.primeFactors).card ≤ M) :
    cols X n ⊆ firstPrimes (primeBand X) M := by
  intro p hp
  obtain ⟨hpm, hpr⟩ := Finset.mem_filter.mp hp
  let Q := (pool X n).filter fun r => r < p
  change Q.card < k n at hpr
  have hu : (p:ℝ) ≤ 2 * (log X)^2 := by
    by_contra! h
    have hsub : primeBand X \ n.primeFactors ⊆ Q := by
      intro r hr'
      have hh := (band_mem.mp (Finset.mem_sdiff.mp hr').1).2.2
      exact Finset.mem_filter.mpr ⟨hs hr', by exact_mod_cast hh.trans_lt h⟩
    exact (not_le_of_gt hpr) (hr.trans (Finset.card_le_card hsub))
  obtain ⟨_, hprime, hlo, _⟩ := Finset.mem_filter.mp hpm
  refine Finset.mem_filter.mpr ⟨band_mem.mpr ⟨hprime, hlo, hu⟩, ?_⟩
  have hs' : ((primeBand X).filter fun r => r < p) ⊆ Q ∪ (primeBand X ∩ n.primeFactors) := by
    intro r hr'
    obtain ⟨hrb, hrp⟩ := Finset.mem_filter.mp hr'
    apply Finset.mem_union.mpr
    by_cases hd : r ∈ n.primeFactors
    · exact Or.inr (Finset.mem_inter.mpr ⟨hrb, hd⟩)
    exact Or.inl (Finset.mem_filter.mpr ⟨hs (Finset.mem_sdiff.mpr ⟨hrb, hd⟩), hrp⟩)
  exact ((Finset.card_le_card hs').trans (Finset.card_union_le _ _)).trans_lt
    ((Nat.add_lt_add_right hpr _).trans_le hm)

theorem cols_cover_nonempty (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∃ T : Finset ℕ, T.Nonempty ∧ (T.card:ℝ) ≤ (1+η)*log X/(2*log 2) ∧
      (∀ p ∈ T, Nat.Prime p ∧ (log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(log X)^2) ∧
      ∀ n ∈ E X, cols X n ⊆ T := by
  filter_upwards [band_room, band_rank_bound η hη, band_many,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with X h hr hc hl
  let M := ⌊(1+η)*log X/(2*log 2)⌋₊
  refine ⟨firstPrimes (primeBand X) M, ?_, ?_, ?_, ?_⟩
  · change 2 ≤ log X at hl
    have hne : (primeBand X).Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (show (0:ℝ) < (primeBand X).card by linarith))
    let p := (primeBand X).min' hne
    have hmin : ((primeBand X).filter fun r => r < p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr'
      obtain ⟨hr₁,hr₂⟩ := Finset.mem_filter.mp hr'
      exact hr₂.not_ge (Finset.min'_le _ _ hr₁)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, ?_⟩⟩
    rw [hmin, Finset.card_empty]
    have hM : 1 ≤ M := by
      apply Nat.le_floor
      rw [Nat.cast_one, le_div_iff₀ (show 0 < 2 * log 2 by linarith [log_two_gt_d9])]
      nlinarith [log_two_lt_d9]
    exact hM
  · refine (Nat.cast_le.mpr (firstPrimes_card _ _)).trans (Nat.floor_le ?_)
    have hlog := log_natCast_nonneg X
    have h₂ : 0 < log 2 := by linarith [log_two_gt_d9]
    positivity
  · exact fun _ hp => band_mem.mp (Finset.mem_filter.mp hp).1
  exact fun n hn => cols_in_firstPrimes (h n hn).1 (h n hn).2 (hr n hn)

theorem cols_cover (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∃ T : Finset ℕ, (T.card:ℝ) ≤ (1+η)*log X/(2*log 2) ∧
      (∀ p ∈ T, Nat.Prime p ∧ (log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(log X)^2) ∧
      ∀ n ∈ E X, cols X n ⊆ T := by
  filter_upwards [cols_cover_nonempty η hη] with X h
  obtain ⟨T,_,ht⟩ := h
  exact ⟨T,ht⟩

end PF
end

-- Density
noncomputable section
namespace PF
open scoped Classical
open Filter

private def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

private def densityWindow (n : ℕ) :=
  (Finset.range (n+1)).filter fun p => n ≤ 3*p ∧ 3*p ≤ 2*n

private def centralMass (n : ℕ) : ℝ :=
  ∑ p ∈ densityWindow n, primeWeight p * primeWeight (n-p)

private def pairs (n : ℕ) :=
  (densityWindow n).filter fun p => p.Prime ∧ (n-p).Prime

private lemma large_prime_rough {n p : ℕ} (hn : 9 ≤ n) (hp : Nat.Prime p)
    (hs : n ≤ 3*p) : rough n p := by
  have hp3 : 3 ≤ p := by omega
  have hp2 : 9 ≤ p^2 := by nlinarith
  have hlt : n < p^3 := by
    nlinarith only [hs, Nat.mul_le_mul_right p hp2, hp3]
  intro l _ hl hl3 hld
  have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp hld
  exact hlt.not_ge (he ▸ hl3)

private lemma large_member {n q : ℕ} (hn : 9 ≤ n) (hq : Nat.Prime q)
    (hp : Nat.Prime (n-q)) (hlo : n < 2*q) (hhi : 3*q ≤ 2*n) : q ∈ R n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo, by omega, hq, ?_⟩
  exact large_prime_rough hn hp (by omega)

private lemma pairs_card_le {n : ℕ} (hn : 9 ≤ n) :
    (pairs n).card ≤ 2 * (R n).card + 1 := by
  let T := (R n).image (fun q => n-q)
  have hsub : pairs n ⊆ insert (n/2) (R n ∪ T) := by
    intro p hp
    obtain ⟨hw,hp1,hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hw
    rcases lt_trichotomy n (2*p) with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (large_member hn hp1 hp2 h hu))
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      have he : n - (n-p) = p := by omega
      exact ⟨n-p, large_member hn hp2 (he.symm ▸ hp1) (by omega) (by omega), he⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_insert_le (n/2) (R n ∪ T)
  have h₃ := Finset.card_union_le (R n) T
  have h₄ : T.card ≤ (R n).card := Finset.card_image_le
  omega

private lemma centralMass_le {n : ℕ} (hn : 9 ≤ n) :
    centralMass n ≤ (2 * ((R n).card : ℝ) + 1) * (Real.log n)^2 := by
  have he : centralMass n = ∑ p ∈ pairs n, primeWeight p * primeWeight (n-p) := by
    unfold centralMass pairs
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnp
    by_cases h : p.Prime
    · have h' : ¬ (n-p).Prime := fun ht => hnp (Finset.mem_filter.mpr ⟨hp, h, ht⟩)
      unfold primeWeight
      rw [ite_eq_right h', mul_zero]
    · unfold primeWeight
      rw [ite_eq_right h, zero_mul]
  rw [he]
  have hc : ((pairs n).card : ℝ) ≤ 2 * ((R n).card : ℝ) + 1 := by
    exact_mod_cast pairs_card_le hn
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((Real.log n)^2) ?_) ?_
  · intro p hp
    obtain ⟨hw,hp1,hp2⟩ := Finset.mem_filter.mp hp
    have hle := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    rw [primeWeight, ite_eq_left hp1, primeWeight, ite_eq_left hp2, sq]
    have hpp : 1 ≤ (p : ℝ) := by exact_mod_cast hp1.one_le
    have hnp : 1 ≤ ((n-p : ℕ) : ℝ) := by exact_mod_cast hp2.one_le
    exact mul_le_mul (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_of_lt_succ hle))
      (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n p))
      (Real.log_nonneg hnp) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma logSq_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, 32 * (Real.log n)^2 ≤ A * n := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).def
    (show 0 < A / 32 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [Real.rpow_one, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  linarith only [hn]

private lemma many_R {n X : ℕ} {A : ℝ} (hA : 0 < A) (hn : 9 ≤ n) (hu : n ≤ 2*X)
    (hs : 32 * (Real.log n)^2 ≤ A * n) (hm : A * X ≤ centralMass n) :
    4 ≤ (R n).card ∧ (A / 8) * n / (Real.log n)^2 ≤ ((R n).card : ℝ) := by
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hl : 0 < (Real.log n)^2 := sq_pos_of_pos hlog
  have hu' : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hu
  have hp := mul_le_mul_of_nonneg_left hu' hA.le
  have hm' := hm.trans (centralMass_le hn)
  have hr : (4 : ℝ) ≤ ((R n).card : ℝ) := by
    by_contra! hc
    have ht := mul_lt_mul_of_pos_right hc hl
    linarith only [ht, hs, hp, hm', hl]
  refine ⟨by exact_mod_cast hr, (div_le_iff₀ hl).mpr ?_⟩
  linarith only [hs, hp, hm', hl]

private def heavy (A : ℝ) (X : ℕ) :=
  ((Finset.Icc X (2*X)).filter Even).filter fun n => A * X ≤ centralMass n

private lemma heavy_card_le {A : ℝ} (hA : 0 < A) {X : ℕ} (hx : 9 ≤ X)
    (hs : ∀ n ≥ X, 32 * (Real.log n)^2 ≤ A * n)
    (hp : ∀ n ∈ E X, k n ≤ (pool X n).card) :
    (heavy A X).card ≤ (S (A/8) X).card + 1 := by
  have hsub : heavy A X ⊆ insert (2*X) (S (A/8) X) := by
    intro n hn
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn',he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn'
    rcases eq_or_lt_of_le hu with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    have hmem : n ∈ E X := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl,h⟩, he⟩
    obtain ⟨hcnt,hd⟩ := many_R hA (hx.trans hl) hu (hs n hl) hm
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmem, ⟨hcnt,hp n hmem⟩, hd⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Central prime pairs supply a positive proportion of the rows. -/
theorem density (hp : ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ E X, k n ≤ (pool X n).card) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ᶠ X : ℕ in Filter.atTop, c * X ≤ ((S δ X).card : ℝ) := by
  have hcentral : ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      b * X ≤ ((heavy A X).card : ℝ) :=
    Conjectures.Goldbach.CentralPositiveDensity
  obtain ⟨A,b,hA,hb,X₀,hC⟩ := hcentral
  obtain ⟨N,hN⟩ := eventually_atTop.1 (logSq_small hA)
  refine ⟨A/8, b/2, by positivity, by positivity, ?_⟩
  filter_upwards [hp, eventually_ge_atTop X₀, eventually_ge_atTop N, eventually_ge_atTop 9,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/b))] with X hpool hx hn h9 hlarge
  have h₁ : (2:ℝ) ≤ (X:ℝ) * b := (div_le_iff₀ hb).mp hlarge
  have h₂ : ((heavy A X).card : ℝ) ≤ ((S (A/8) X).card : ℝ) + 1 := by
    exact_mod_cast heavy_card_le hA h9 (fun n h => hN n (hn.trans h)) hpool
  linarith only [h₁, h₂, hC X hx]

end PF
end

-- WideSize
noncomputable section
namespace PF
open scoped Classical
open Filter Real

private def largePrimes (X N : ℕ) :=
  (Nat.primesLE N).filter fun p => cut X ≤ p

private def largeFactors (X n : ℕ) :=
  n.primeFactors.filter fun p => cut X ≤ p

private lemma largeFactors_card {X n : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    (largeFactors X n).card ≤ 2 := by
  let D := largeFactors X n
  have hprod : (∏ p ∈ D, p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset D n.primeFactors (fun p => p)
      (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
  by_contra! h
  apply (cut_lower X).not_ge
  calc
    (cut X)^3 ≤ (cut X)^D.card := Nat.pow_le_pow_right (cut_pos X) h
    _ = ∏ _p ∈ D, cut X := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod fun _ hp => (Finset.mem_filter.mp hp).2
    _ ≤ n := Nat.le_of_dvd hn hprod
    _ ≤ X := hX

private lemma largePrimes_sum (X : ℕ) :
    (∑ p ∈ largePrimes X X, X / p) ≤ 2 * X := by
  let T := (largePrimes X X).sigma fun p => Finset.Icc 1 (X/p)
  let D := (Finset.Icc 1 X).sigma (largeFactors X)
  have h₁ : T.card ≤ D.card := by
    apply Finset.card_le_card_of_surjOn (fun z => ⟨z.2, z.1 / z.2⟩)
    rintro ⟨p,k⟩ h
    obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp h
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primesLE hp₁
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
    change 1 ≤ k at hk₁
    change k ≤ X / p at hk₂
    have hpos : 0 < k*p := Nat.mul_pos hk₁ hp'.pos
    have hle : k*p ≤ X := (Nat.le_div_iff_mul_le hp'.pos).mp hk₂
    refine ⟨⟨k*p,p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp',dvd_mul_left _ _,hpos.ne'⟩,hp₂⟩
    · change (⟨p,k*p/p⟩ : Σ _ : ℕ, ℕ) = ⟨p,k⟩
      rw [Nat.mul_div_cancel _ hp'.pos]
  have h₂ : D.card ≤ 2*X := by
    unfold D
    rw [Finset.card_sigma]
    refine le_trans (Finset.sum_le_card_nsmul _ _ 2 ?_) ?_
    · intro n hn
      obtain ⟨h,h'⟩ := Finset.mem_Icc.mp hn
      exact largeFactors_card h h'
    · simp [Nat.card_Icc,Nat.mul_comm]
  have h₃ := h₁.trans h₂
  simpa [T, Finset.card_sigma, Nat.card_Icc] using h₃

private def roughSet (X : ℕ) := (Finset.Icc 2 X).filter fun x => rough X x

private def semiprimes (X : ℕ) :=
  (largePrimes X X).sigma fun p => largePrimes X (X/p)

private lemma roughSet_size (X : ℕ) :
    (roughSet X).card ≤ (Nat.primesLE X).card + (semiprimes X).card := by
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1 * z.2
  have hsub : roughSet X ⊆ Nat.primesLE X ∪ (semiprimes X).image f := by
    intro x hx
    obtain ⟨h,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₂,hX⟩ := Finset.mem_Icc.mp h
    apply Finset.mem_union.mpr
    by_cases hprime : x.Prime
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨hX,hprime⟩)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    have hpx := Nat.le_of_dvd (show 0 < x by omega) hpd
    have hpx' := lt_of_le_of_ne hpx (fun he => hprime (he ▸ hp))
    have hpc := rough_divisor hx' hpd hp.one_lt
    obtain ⟨r,hpr⟩ := hpd
    have hr := (rough_quotient hx' hX hp hpr hpx').1
    have hrc := rough_divisor hx' (show r ∣ x from ⟨p,hpr.trans (Nat.mul_comm _ _)⟩) hr.one_lt
    have hrX : r ≤ X/p := (Nat.le_div_iff_mul_le hp.pos).mpr
      ((Nat.mul_comm _ _).le.trans (hpr.ge.trans hX))
    exact Or.inr (Finset.mem_image.mpr ⟨⟨p,r⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpx.trans hX,hp⟩,hpc⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrX,hr⟩,hrc⟩⟩, hpr.symm⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private lemma semiprimes_size {X : ℕ}
    (hp : ∀ N ≥ cut X, ((Nat.primesLE N).card:ℝ) * log X ≤ 12 * N) :
    ((semiprimes X).card:ℝ) * log X ≤ 24 * X := by
  have hbound (N : ℕ) : ((largePrimes X N).card:ℝ) * log X ≤ 12 * N := by
    by_cases hN : cut X ≤ N
    · apply le_trans _ (hp _ hN)
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (log_natCast_nonneg _)
    have he : largePrimes X N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      exact hN (h₂.trans (Nat.le_of_mem_primesLE h₁))
    rw [he, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hsum : (∑ p ∈ largePrimes X X, ((X / p:ℕ):ℝ)) ≤ 2 * X := by
    exact_mod_cast largePrimes_sum X
  unfold semiprimes
  rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ largePrimes X X, 12 * ((X / p:ℕ):ℝ) :=
      Finset.sum_le_sum fun p _ => hbound (X/p)
    _ = 12 * ∑ p ∈ largePrimes X X, ((X / p:ℕ):ℝ) := (Finset.mul_sum ..).symm
    _ ≤ 24 * X := by linarith only [hsum]

private lemma wide_pairs {X : ℕ} (hX : 8 ≤ X) :
    (∑ n ∈ E X, (wide X n).card) ≤ (Nat.primesLE (2*X)).card * (roughSet X).card := by
  rw [← Finset.card_sigma, ← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun z => ⟨z.1 + z.2, z.1⟩)
  rintro ⟨n,q⟩ h
  obtain ⟨hn,hq⟩ := Finset.mem_sigma.mp h
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  obtain ⟨hqn,h₁,h₂,hq',h₃⟩ := Finset.mem_filter.mp hq
  have hqn' := Finset.mem_range.mp hqn
  simp only at hn₁ hn₂ h₁ h₂ hqn'
  refine ⟨(q,n-q), Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hq'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩, h₃⟩⟩, ?_⟩
  · change q ≤ 2 * X; omega
  · change 2 ≤ n - q; omega
  · change n - q ≤ X; omega
  · change (⟨q+(n-q),q⟩ : Σ _ : ℕ, ℕ) = ⟨n,q⟩
    rw [Nat.add_sub_of_le hqn'.le]

theorem wide_size_bound : ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ E X, ((wide X n).card : ℝ)) * (log X)^2 ≤ 864 * (X:ℝ)^2 := by
  filter_upwards [prime_count_uniform, eventually_ge_atTop 8] with X hp hX
  have hcut : cut X ≤ X := by
    apply (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr
    have hsq : 4 ≤ X^2 := Nat.pow_le_pow_left (by omega : 2 ≤ X) 2
    nlinarith only [Nat.mul_le_mul_left X hsq, hX]
  have hq : ((Nat.primesLE (2*X)).card:ℝ) * log X ≤ 24 * X := by
    have h := hp (2*X) (by omega)
    push_cast at h
    linarith
  have hr : ((roughSet X).card:ℝ) * log X ≤ 36 * X := by
    have hh : ((roughSet X).card:ℝ) ≤ (Nat.primesLE X).card + ((semiprimes X).card:ℝ) := by
      exact_mod_cast roughSet_size X
    linarith only [mul_le_mul_of_nonneg_right hh (log_natCast_nonneg X),
      hp X hcut, semiprimes_size hp]
  have hw : (∑ n ∈ E X, ((wide X n).card : ℝ)) ≤
      ((Nat.primesLE (2*X)).card:ℝ) * (roughSet X).card := by exact_mod_cast wide_pairs hX
  have hlog := log_natCast_nonneg X
  calc
    _ ≤ ((Nat.primesLE (2*X)).card:ℝ) * (roughSet X).card * (log X)^2 :=
      mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = (((Nat.primesLE (2*X)).card:ℝ) * log X) * ((roughSet X).card * log X) := by ring
    _ ≤ (24*(X:ℝ)) * (36*X) := mul_le_mul hq hr (by positivity) (by positivity)
    _ = 864 * (X:ℝ)^2 := by ring

theorem wide_size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ E X, ((wide X n).card : ℝ)) ≤ C * X^2 / (log X)^2 := by
  refine ⟨864, by norm_num, ?_⟩
  filter_upwards [wide_size_bound, eventually_gt_atTop 1] with X h hX
  have hlog := log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  exact (le_div_iff₀ (by positivity)).mpr h

end PF
end

-- Transfer
noncomputable section
namespace PF
open scoped Classical
open Filter

private theorem transfer_tw {X n : ℕ} (hn : n ∈ E X) (U : Finset ℕ) :
    tw X n U = ∑ q ∈ wide X n, chi U q * (y n q - weight X (n-q)) := by
  have hn' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  have sub : wide X n ⊆ window X :=
    fun _ h => Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_filter.mp h).1).trans hn')
  unfold tw ip
  symm
  apply Finset.sum_subset_zero_on_sdiff sub
  · intro q hq
    have h := (Finset.mem_sdiff.mp hq).2
    by_cases hp : Nat.Prime q
    · have hz : ¬(interval n q ∧ rough X (n-q)) := by
        rintro ⟨⟨h₁,h₂,h₃⟩,hr⟩
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁,h₂,h₃,hp,hr⟩)
      simp [vec, residual, hz]
    · simp [primes, hp]
  · intro q hq
    obtain ⟨h₁,h₂,h₃,hp,hr⟩ := Finset.mem_filter.mp hq
    have hi : interval n q := ⟨Finset.mem_range.mp h₁,h₂,h₃⟩
    simp [vec, primes, hp, residual, hi, hr]

private theorem transfer_unit (X n q : ℕ) : |y n q - center X| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ : 0 ≤ center X ∧ center X ≤ 1 := disc_bounds _ _
  unfold y
  split <;> rw [abs_le] <;> constructor <;> linarith

private theorem transfer_sum (U A : Finset ℕ) (f : ℕ → ℝ) {η : ℝ}
    (hf : ∀ q ∈ A, |f q| ≤ η) :
    |∑ q ∈ A, chi U q * f q| ≤ (A.card : ℝ) * η := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ A, η := Finset.sum_le_sum fun q hq => by
      simpa [abs_mul, chi, abs_pow] using hf q hq
    _ = _ := by simp

private theorem transfer_row {X n : ℕ} (hn : n ∈ E X) (U : Finset ℕ) {η : ℝ}
    (hw : ∀ q ∈ wide X n, |weight X (n-q) - center X| ≤ η) :
    |raw (center X) n U| ≤ |tw X n U| + (wide X n).card * η + (excess X n).card := by
  have hn' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have sub : R n ⊆ wide X n := by
    intro q hq
    obtain ⟨h₁,h₂,h₃,hp,hr⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨h₁,h₂,h₃,hp,?_⟩
    intro p h hprime hc
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
    exact hr p (Finset.mem_Icc.mpr ⟨hl,hu.trans hn'⟩) hprime (hc.trans hn')
  have heq : raw (center X) n U = tw X n U +
      (∑ q ∈ wide X n, chi U q * (weight X (n-q) - center X)) -
      (∑ q ∈ excess X n, chi U q * (y n q - center X)) := by
    rw [eq_sub_iff_add_eq, add_comm, raw, excess, Finset.sum_sdiff sub,
      transfer_tw hn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [heq, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add le_rfl (transfer_sum U _ _ hw))) ?_)
  rw [abs_neg]
  simpa only [mul_one] using transfer_sum U (excess X n) (fun q => y n q - center X)
    (fun q _ => transfer_unit X n q)

theorem transfer (b : MaskBound)
    (sz : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ E X, ((wide X n).card : ℝ)) ≤ C * X^2 / (Real.log X)^2)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X,
      ∀ q ∈ wide X n, |weight X (n-q) - center X| ≤ ε) : Adaptive center := by
  obtain ⟨C,hC,hs⟩ := sz
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  have hη : 0 < ε/3/C := by positivity
  unfold MaskBound at b
  filter_upwards [b, hs, w _ hη, rough_error _ hε', eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/(ε/3)))] with X hb hsize hw he hX hlarge u hu
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hlog : 1 ≤ Real.log X * (ε/3) := (div_le_iff₀ hε').mp hlarge
  have ht : (∑ n ∈ E X, |tw X n (u n)|) ≤ (ε/3) * X^2 / (Real.log X)^2 := by
    refine (hb u hu).trans ?_
    rw [pow_succ' (Real.log X) 2, div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ hl).mpr ?_) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hlog (sq_nonneg (X:ℝ))]
  have hwide : (∑ n ∈ E X, ((wide X n).card : ℝ)) * (ε/3/C) ≤
      (ε/3) * X^2 / (Real.log X)^2 := by
    refine (mul_le_mul_of_nonneg_right hsize hη.le).trans_eq ?_
    field_simp
  calc
    _ ≤ ∑ n ∈ E X, (|tw X n (u n)| + (wide X n).card * (ε/3/C) + (excess X n).card) :=
      Finset.sum_le_sum fun n hn => transfer_row hn (u n) (hw n hn)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      exact (add_le_add (add_le_add ht hwide) he).trans_eq (by ring)

end PF
end
