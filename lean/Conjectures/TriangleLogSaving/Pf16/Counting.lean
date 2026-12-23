import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.Goldbach.CentralPositiveDensity

-- Pool16
noncomputable section
namespace Six
open PF (E pool)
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

private theorem k_mul_bound (n : ℕ) :
    (k n:ℝ) * (log 2) ≤ log n := by
  have hlog : 0 < log 2 := by linarith [log_two_gt_d9]
  have hf : (k n:ℝ) ≤ log (R n).card / (log 2) :=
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

private theorem firstPrimes_exact {T : Finset ℕ} {M : ℕ} (hM : M ≤ T.card) :
    (firstPrimes T M).card = M := by
  refine le_antisymm (firstPrimes_card _ _) ?_
  by_contra! h
  let S := firstPrimes T M
  have hn : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    h.not_ge (hM.trans (Finset.card_le_card hs))
  let p := (T \ S).min' hn
  obtain ⟨hp,hp'⟩ := Finset.mem_sdiff.mp ((T \ S).min'_mem hn)
  apply hp'
  refine Finset.mem_filter.mpr ⟨hp, lt_of_le_of_lt (Finset.card_le_card ?_) h⟩
  intro r hr
  obtain ⟨ht,hrp⟩ := Finset.mem_filter.mp hr
  by_contra hs
  exact hrp.not_ge ((T \ S).min'_le r (Finset.mem_sdiff.mpr ⟨ht,hs⟩))

private theorem band_subset {X n : ℕ} (hn : X ≤ n) (hL : 2 ≤ log X)
    (hc : (2 * (log X)^2)^3 ≤ (X:ℝ)) (hplain : plain X n) :
    primeBand X ⊆ pool X n := by
  intro p hp
  obtain ⟨hprime, hl, hu⟩ := band_mem.mp hp
  have h₁ : 2 < p := by
    have h₂ : (2:ℝ) < p := by nlinarith
    exact_mod_cast h₂
  have h₃ : p^3 ≤ X := by
    have : (p:ℝ)^3 ≤ (X:ℝ) := (pow_le_pow_left₀ (by positivity) hu 3).trans hc
    exact_mod_cast this
  have hle := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans h₃
  have hband : p ∈ band16 X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime,hl,hu⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,hle.trans hn⟩,
    hprime,hl,hplain p hband,h₃.trans hn⟩

private theorem k_bound {X n : ℕ} (hX : 0 < X) (hL : 2 ≤ log X) (hn : n ∈ E X) :
    (k n:ℝ) ≤ 3 * log X := by
  have h₂ : 1 ≤ 2 * log 2 := by linarith [log_two_gt_d9]
  linarith only [hL, log_dyadic hX hn, k_mul_bound n, log_two_lt_d9,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (k n) : (0:ℝ) ≤ k n)]

private theorem band_room :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X, plain X n →
      k n ≤ (primeBand X).card ∧ primeBand X ⊆ pool X n := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [band_many, band_cubes, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop 2)] with X hx hc hX hL n hn hp
  have hXn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  exact ⟨Nat.cast_le.mp ((k_bound hX hL hn).trans hx), band_subset hXn hL hc hp⟩

theorem plain_good : ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ PF.E X, plain X n →
    4 ≤ (R n).card → good X n := by
  filter_upwards [band_room] with X h n hn hp hr
  obtain ⟨hk,hs⟩ := h n hn hp
  exact ⟨hr, hk.trans (Finset.card_le_card hs)⟩

private theorem cols_exact {X n : ℕ} (hk : k n ≤ (primeBand X).card)
    (hs : primeBand X ⊆ pool X n) :
    cols X n = firstPrimes (primeBand X) (k n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨hpm, hpr⟩ := Finset.mem_filter.mp hp
    let Q := (pool X n).filter fun r => r < p
    change Q.card < k n at hpr
    have hu : (p:ℝ) ≤ 2 * (log X)^2 := by
      by_contra! h
      have hsub : primeBand X ⊆ Q := by
        intro r hr
        have hh := (band_mem.mp hr).2.2
        exact Finset.mem_filter.mpr ⟨hs hr, by exact_mod_cast hh.trans_lt h⟩
      exact hpr.not_ge (hk.trans (Finset.card_le_card hsub))
    obtain ⟨_, hprime, hlo, _⟩ := Finset.mem_filter.mp hpm
    refine Finset.mem_filter.mpr ⟨band_mem.mpr ⟨hprime, hlo, hu⟩, ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans_lt hpr
  · change _ ≤ (firstPrimes (pool X n) (k n)).card
    rw [firstPrimes_exact (hk.trans (Finset.card_le_card hs))]
    exact firstPrimes_card _ _

private theorem k_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, δ*n/(log n)^2 ≤ ((R n).card:ℝ) → log n / 2 ≤ (k n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (-8 * log δ)),
    ht.eventually (isLittleO_log_id_atTop.def (show (0:ℝ) < 1/16 by norm_num))]
    with n hn hl hd h hδn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hlog := log_pos hn'
  have hn0 : (0:ℝ) < n := by linarith
  have hu := log_le_log (by positivity) hδn
  rw [log_div (by positivity) (by positivity), log_mul hδ.ne' hn0.ne', log_pow] at hu
  push_cast at hu
  change ‖log (log n)‖ ≤ 1/16 * ‖log n‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog] at h
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hk : log (R n).card < ((k n:ℝ)+1)*log 2 :=
    (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one _)
  have hu' := hk.trans_le (mul_le_of_le_one_right (by positivity)
    (show log 2 ≤ 1 by linarith [log_two_lt_d9]))
  linarith only [hu, le_abs_self (log (log n)), h, hu', hl, hd]

private theorem first_size (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ evenSet δ X, size X (cols X n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (k_lower δ hδ)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with X hx hX n hn
  obtain ⟨hne,_,hg,hd⟩ := Finset.mem_filter.mp hn
  have hXn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hne).1).1
  have hk : (cols X n).card = k n := firstPrimes_exact hg.2
  rw [size, hk]
  constructor
  · have hl := log_le_log (show (0:ℝ) < X by positivity)
      (show (X:ℝ) ≤ n by exact_mod_cast hXn)
    exact (div_le_div_of_nonneg_right hl (by norm_num)).trans (hN n (hx.trans hXn) hd)
  · have h₂ : 0 < log 2 := log_pos (by norm_num)
    rw [← sub_le_iff_le_add, le_div_iff₀ h₂]
    linarith only [k_mul_bound n, log_dyadic hX hne, h₂]

private theorem family_count {L : ℝ} (hl : 2 ≤ L) :
    (⌊3*L⌋₊:ℝ) + 1 ≤ L^5 := by
  have h := Nat.floor_le (show 0 ≤ 3*L by linarith)
  have h4 : 4 ≤ L^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 4
    linarith
  rw [show L^5 = L^4*L by ring]
  linarith only [h, hl, mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ L)]

theorem col_families (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∃ F : Finset (Finset ℕ), (F.card : ℝ) ≤ (Real.log X)^5 ∧
      (∀ T ∈ F, primes X T ∧ size X T) ∧ (∀ n ∈ evenSet δ X, cols X n ∈ F) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [band_room, first_size δ hδ, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop 2)] with X h hsize hX hl
  let U := Finset.range (⌊3 * log X⌋₊+1)
  let F := (U.image (firstPrimes (primeBand X))).filter (size X)
  refine ⟨F, ?_, ?_, ?_⟩
  · have hh : F.card ≤ U.card := (Finset.card_filter_le ..).trans Finset.card_image_le
    unfold U at hh
    rw [Finset.card_range] at hh
    apply le_trans (Nat.cast_le.mpr hh)
    rw [Nat.cast_add, Nat.cast_one]
    exact family_count hl
  · intro T hT
    obtain ⟨hT',hs⟩ := Finset.mem_filter.mp hT
    refine ⟨?_,hs⟩
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hT'
    exact fun _ hp => band_mem.mp (Finset.mem_filter.mp hp).1
  · intro n hn
    obtain ⟨hne,hp,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hk,hs⟩ := h n hne hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k n, ?_, (cols_exact hk hs).symm⟩,
      hsize n hn⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (k_bound hX hl hne)))

end Six
end

-- Plain
noncomputable section
namespace Six
open Filter Real
open scoped Classical

private lemma plain_prime_ratio (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ ε*y/4 := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop (16/ε)),
    eventually_gt_atTop 1] with y hpi hl hy
  have hy' : 0 ≤ y := zero_le_one.trans hy.le
  have h₁ : 16 ≤ log y * ε := (div_le_iff₀ he).mp hl
  have h₂ : log 4 + 1 ≤ 4 := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  refine hpi.trans ((div_le_iff₀ (log_pos hy)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right h₁ hy', mul_le_mul_of_nonneg_right h₂ hy']

private lemma plain_band_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((band16 X).card:ℝ) * 2 ≤ ε*(log X)^2 := by
  have ht : Tendsto (fun X : ℕ => 2*(log X)^2) atTop atTop :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_pow₀ (by decide : 2 ≠ 0)
      ).const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (plain_prime_ratio ε he)] with X h
  have hs : band16 X ⊆ Nat.primesLE ⌊2 * (log X)^2⌋₊ := by
    intro p hp
    obtain ⟨_,hp',_,hu⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hu, hp'⟩
  have hc := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have hh := (Nat.cast_le.mpr hc).trans h
  linarith only [hh]

private def plain_mult (X p : ℕ) := (PF.E X).filter fun n => p ∣ n

private lemma plain_mult_size {X p : ℕ} (hx : 0 < X) (hp : p ∈ band16 X) :
    ((plain_mult X p).card:ℝ) * (log X)^2 ≤ 2*X := by
  obtain ⟨_,hpp,hl,_⟩ := Finset.mem_filter.mp hp
  have hc : (plain_mult X p).card ≤ 2*X/p := by
    have he : (Finset.Ioc 0 (2*X/p)).card = 2*X/p := by rw [Nat.card_Ioc, Nat.sub_zero]
    rw [← he]
    apply Finset.card_le_card_of_injOn (fun n => n/p)
    · intro n hn
      obtain ⟨hN,hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hN).1
      exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hx.trans_le h₀) hd) hpp.pos,
        Nat.div_le_div_right h₁.le⟩
    · intro n hn m hm heq
      have h₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      have h₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
      exact h₁.symm.trans ((congrArg (fun k => p*k) heq).trans h₂)
  have hm := (Nat.mul_le_mul_right p hc).trans (Nat.div_mul_le_self (2*X) p)
  exact (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)).trans (by exact_mod_cast hm)

private lemma plain_union (X : ℕ) :
    ((PF.E X).filter fun n => ¬ plain X n) ⊆ (band16 X).biUnion (plain_mult X) := by
  intro n hn
  obtain ⟨hN,h⟩ := Finset.mem_filter.mp hn
  unfold plain at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hN,hd⟩⟩

theorem plain_sparse (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (((PF.E X).filter (fun n => ¬ plain X n)).card:ℝ) ≤ ε*X := by
  filter_upwards [plain_band_small ε he, eventually_gt_atTop 1] with X h hX
  have hx := zero_lt_one.trans hX
  have hl : 0 < log X := log_pos (by exact_mod_cast hX)
  have hc := (Finset.card_le_card (plain_union X)).trans Finset.card_biUnion_le
  have hu : (((PF.E X).filter (fun n => ¬ plain X n)).card:ℝ) ≤
      ∑ p ∈ band16 X, ((plain_mult X p).card:ℝ) := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _p ∈ band16 X, 2*(X:ℝ) := Finset.sum_le_sum fun _ hp => plain_mult_size hx hp
    _ = ((band16 X).card:ℝ) * 2 * X := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ε * (log X)^2 * X := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ = ε * X * (log X)^2 := by ring

end Six
end

-- Den16
noncomputable section
namespace Six
open PF (rough E)
open scoped Classical
open Filter

private def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

private def centralWindow (n : ℕ) :=
  (Finset.range (n+1)).filter fun p => n ≤ 3*p ∧ 3*p ≤ 2*n

private def centralMass (n : ℕ) : ℝ :=
  ∑ p ∈ centralWindow n, primeWeight p * primeWeight (n-p)

private def centralPairs (n : ℕ) :=
  (centralWindow n).filter fun p => p.Prime ∧ (n-p).Prime

private lemma large_prime_rough {n p : ℕ} (hn : 9 ≤ n) (hp : Nat.Prime p)
    (hs : n ≤ 3*p) : rough n p := by
  have hp3 : 3 ≤ p := by omega
  have hp2 : 9 ≤ p^2 := by nlinarith
  have hlt : n < p^3 := by
    nlinarith only [hs, Nat.mul_le_mul_right p hp2, hp3]
  intro l _ hl hl3 hld
  have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp hld
  exact hlt.not_ge (he ▸ hl3)

private lemma small_member {n x : ℕ} (hn : 9 ≤ n) (hx : Nat.Prime x)
    (hy : Nat.Prime (n-x)) (hlo : n ≤ 3*x) (hhi : 2*x < n) : x ∈ R n := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo, hhi,
    large_prime_rough hn hx hlo, large_prime_rough hn hy (by omega)⟩

private lemma pairs_card_le {n : ℕ} (hn : 9 ≤ n) :
    (centralPairs n).card ≤ 2 * (R n).card + 1 := by
  let T := (R n).image (fun q => n-q)
  have hsub : centralPairs n ⊆ insert (n/2) (R n ∪ T) := by
    intro p hp
    obtain ⟨hw,hp1,hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hw
    rcases lt_trichotomy (2*p) n with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (small_member hn hp1 hp2 hl h))
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      have he : n - (n-p) = p := by omega
      exact ⟨n-p, small_member hn hp2 (he.symm ▸ hp1) (by omega) (by omega), he⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_insert_le (n/2) (R n ∪ T)
  have h₃ := Finset.card_union_le (R n) T
  have h₄ : T.card ≤ (R n).card := Finset.card_image_le
  omega

private lemma centralMass_le {n : ℕ} (hn : 9 ≤ n) :
    centralMass n ≤ (2 * ((R n).card : ℝ) + 1) * (Real.log n)^2 := by
  have he : centralMass n = ∑ p ∈ centralPairs n, primeWeight p * primeWeight (n-p) := by
    unfold centralMass centralPairs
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
  have hc : ((centralPairs n).card : ℝ) ≤ 2 * ((R n).card : ℝ) + 1 := by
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

private def centralHeavy (A : ℝ) (X : ℕ) :=
  ((Finset.Icc X (2*X)).filter Even).filter fun n => A * X ≤ centralMass n

private lemma heavy_card_le {A : ℝ} (hA : 0 < A) {X : ℕ} (hx : 9 ≤ X)
    (hs : ∀ n ≥ X, 32 * (Real.log n)^2 ≤ A * n)
    (hp : ∀ n ∈ E X, plain X n → 4 ≤ (R n).card → good X n) :
    (centralHeavy A X).card ≤ (evenSet (A/8) X).card +
      ((E X).filter (fun n => ¬ plain X n)).card + 1 := by
  let B := (E X).filter (fun n => ¬ plain X n)
  have hsub : centralHeavy A X ⊆ insert (2*X) (evenSet (A/8) X ∪ B) := by
    intro n hn
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn',he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn'
    rcases eq_or_lt_of_le hu with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    have hmem : n ∈ E X := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl,h⟩, he⟩
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    by_cases hp' : plain X n
    · obtain ⟨hcnt,hd⟩ := many_R hA (hx.trans hl) hu (hs n hl) hm
      exact Or.inl (Finset.mem_filter.mpr ⟨hmem, hp', hp n hmem hp' hcnt, hd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem,hp'⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- Central prime pairs give many large rows even after excluding the
exceptional rows and the possible endpoint at twice the scale. -/
theorem density16 :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop, c * X ≤ ((evenSet δ X).card : ℝ) := by
  have hcentral : ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      b * X ≤ ((centralHeavy A X).card : ℝ) :=
    Conjectures.Goldbach.CentralPositiveDensity
  obtain ⟨A,b,hA,hb,X₀,hC⟩ := hcentral
  obtain ⟨N,hN⟩ := eventually_atTop.1 (logSq_small hA)
  refine ⟨A/8, b/2, by positivity, by positivity, ?_⟩
  filter_upwards [plain_good, plain_sparse (b/4) (by positivity), eventually_ge_atTop X₀,
    eventually_ge_atTop N, eventually_ge_atTop 9,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/b))]
    with X hpool hsparse hx hn h9 hlarge
  have h₁ : (4:ℝ) ≤ (X:ℝ) * b := (div_le_iff₀ hb).mp hlarge
  have h₂ : ((centralHeavy A X).card : ℝ) ≤ ((evenSet (A/8) X).card : ℝ) +
      (((E X).filter (fun n => ¬ plain X n)).card:ℝ) + 1 := by
    exact_mod_cast heavy_card_le hA h9 (fun n h => hN n (hn.trans h)) hpool
  linarith only [h₁, h₂, hC X hx, hsparse]

end Six
end

-- J16
noncomputable section
namespace Six
open scoped Classical

def corr (X n : ℕ) (α β : ℕ → ℝ) :=
  mean n (fun x => α x * β (n-x) * sign X n x)

private lemma j_mean {n : ℕ} {f : ℕ → ℝ} (hf : ∀ x : ℕ, |f x| ≤ 1) :
    |mean n f| ≤ 1 := by
  have hs : |∑ x ∈ R n, f x| ≤ ((R n).card:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := R n) fun x _ => hf x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : |((R n).card:ℝ)| = (R n).card := abs_of_nonneg (Nat.cast_nonneg _)
  rw [mean, abs_div, hc]
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans (div_self_le_one _)

private lemma j_dev (n : ℕ) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ℕ) :
    |f x - mean n f| ≤ 1 := by
  have hm : 0 ≤ mean n f :=
    div_nonneg (Finset.sum_nonneg fun y _ => (hf y).1) (Nat.cast_nonneg _)
  have ht : mean n f ≤ 1 := (le_abs_self _).trans
    (j_mean (fun y => (abs_of_nonneg (hf y).1).trans_le (hf y).2))
  rw [abs_le]
  constructor <;> linarith only [hm, ht, (hf x).1, (hf x).2]

private lemma j_u (x : ℕ) : 0 ≤ u x ∧ u x ≤ 1 := by
  unfold u
  split <;> simp

private lemma j_u_abs (x : ℕ) : |u x| ≤ 1 := (abs_of_nonneg (j_u x).1).trans_le (j_u x).2

private lemma j_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma j_expand (n : ℕ) (s f g : ℕ → ℝ) (A B C : ℝ) :
    mean n (fun x => (s x-C)*(f x-A)*(g x-B)) =
      mean n (fun x => f x*g x*s x) - B * mean n (fun x => f x*s x) -
      A * mean n (fun x => g x*s x) + A*B*mean n s -
      C * mean n (fun x => (f x-A)*(g x-B)) := by
  have hi (x : ℕ) : (s x-C)*(f x-A)*(g x-B) =
      f x*g x*s x - B*(f x*s x) - A*(g x*s x) + A*B*s x - C*((f x-A)*(g x-B)) := by
    ring
  simp only [hi, mean, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma j_four {a b c d y z t : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) (ht : |t| ≤ 1) :
    |a - z*b - y*c + y*z*d - d*t| ≤ |a| + |b| + |c| + 3*|d| := by
  have h₁ : |z*b| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
  have h₂ : |y*c| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hy
  have h₃ : |y*z*d| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (j_mul hy hz)
  have h₄ : |d*t| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h₅ := (abs_sub a (z*b)).trans (add_le_add le_rfl h₁)
  have h₆ := (abs_sub (a-z*b) (y*c)).trans (add_le_add h₅ h₂)
  have h₇ := (abs_add_le (a-z*b-y*c) (y*z*d)).trans (add_le_add h₆ h₃)
  exact (abs_sub _ _).trans ((add_le_add h₇ h₄).trans (by linarith only [abs_nonneg d]))

theorem j16_le (X n : ℕ) :
    |J X n| ≤ |corr X n u u| + |corr X n u (fun _ => 1)| +
      |corr X n (fun _ => 1) u| + 3*|corr X n (fun _ => 1) (fun _ => 1)| := by
  rw [J, j_expand]
  simp only [corr, one_mul, mul_one]
  apply j_four (j_mean j_u_abs) (j_mean (fun x => j_u_abs (n-x)))
  apply j_mean
  intro x
  exact j_mul (j_dev n j_u x) (j_dev n (fun y => j_u (n-y)) x)

private lemma j_corr {X n : ℕ} {α β : ℕ → ℝ}
    (hα : ∀ x, |α x| ≤ 1) (hβ : ∀ y, |β y| ≤ 1) : |corr X n α β| ≤ 1 := by
  apply j_mean
  intro x
  exact j_mul (j_mul (hα x) (hβ (n-x))) (by simp [sign, signT, abs_pow])

theorem j16_abs (X n : ℕ) : |J X n| ≤ 8 := by
  have h : ∀ _x : ℕ, |(1:ℝ)| ≤ 1 := by simp
  refine (j16_le X n).trans ?_
  linarith only [j_corr (X := X) (n := n) j_u_abs j_u_abs, j_corr (X := X) (n := n) j_u_abs h,
    j_corr (X := X) (n := n) h j_u_abs, j_corr (X := X) (n := n) h h]

end Six
end

-- End16
noncomputable section
namespace Six
open Filter
open scoped Classical

private theorem end_row_lb {δ : ℝ} (hd : 0 < δ) {X n : ℕ} (hx : 2 ≤ X)
    (hn : n ∈ evenSet δ X) :
    δ * X / (4 * (Real.log X)^2) ≤ ((R n).card : ℝ) := by
  obtain ⟨he,_,_,hb⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp he).1
  have h1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hn1 : (1:ℝ) < n := h1.trans_le (by exact_mod_cast hlo)
  have hn2 : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (show n ≤ X^2 by nlinarith)
  have hu := Real.log_le_log (by linarith : (0:ℝ) < n) hn2
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  have hl := Real.log_pos hn1
  have hp := Real.log_pos h1
  have hsq : (Real.log n)^2 ≤ 4 * (Real.log X)^2 := by nlinarith
  exact le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (show (X:ℝ) ≤ n by exact_mod_cast hlo) hd.le) (by positivity) hsq) hb

private theorem end_small (hb : boundRows) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, ∀ α β : ℕ → ℝ, (∀ x, |α x| ≤ 1) → (∀ x, |β x| ≤ 1) →
    (∑ n ∈ evenSet δ X, |corr X n α β|) ≤ t * X := by
  filter_upwards [hb δ hd (δ*t/4) (by positivity), eventually_ge_atTop 2] with X h hx α β ha hb'
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X from hx))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ * X / (4 * (Real.log X)^2))
  rw [Finset.mul_sum]
  refine le_trans ?_ ((h α β ha hb').trans_eq (by ring))
  refine Finset.sum_le_sum fun n hn => ?_
  have hr := end_row_lb hd hx hn
  have hr' : (0:ℝ) < (R n).card := lt_of_lt_of_le (by positivity) hr
  refine (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans_eq ?_
  rw [corr, mean, abs_div, abs_of_pos hr', mul_div_cancel₀ _ hr'.ne']

private theorem end_balance {δ : ℝ} (hd : δ ≤ 1/4) {X n : ℕ} (hn : n ∈ evenSet δ X)
    (hmean : |mean n (sign X n)| ≤ 1/2) : n ∈ S δ X := by
  obtain ⟨he,_,hg,hsize⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨he,hg,hsize,?_⟩
  intro t ht
  have ht' : t = -1 ∨ t = 1 := by simpa using ht
  have hline (x : ℕ) : t * sign X n x + 1 = 2 * (if sign X n x = t then 1 else 0) := by
    have hs : |sign X n x| = 1 := by simp [sign, signT, abs_pow]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;>
      rcases ht' with rfl | rfl <;> norm_num [h]
  have heq := Finset.sum_congr (rfl : R n = R n) (fun x _ => hline x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_boole] at heq
  have hc : 0 < (R n).card := lt_of_lt_of_le (by decide) hg.1
  have hc' : (0:ℝ) < (R n).card := by exact_mod_cast hc
  rw [mean, abs_div, abs_of_pos hc', div_le_iff₀ hc', abs_le] at hmean
  have hδ := mul_le_mul_of_nonneg_right hd hc'.le
  rcases ht' with rfl | rfl <;> linarith

private theorem end_dense (hb : boundRows) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (hδ : δ ≤ 1/4) (hden : ∀ᶠ X : ℕ in atTop, c*X ≤ ((evenSet δ X).card:ℝ)) :
    ∀ᶠ X : ℕ in atTop, (c/2)*X ≤ ((S δ X).card:ℝ) := by
  filter_upwards [hden, end_small hb hd (show 0 < c/4 by positivity)] with X hx hs
  have hu : ∀ _x : ℕ, |(1:ℝ)| ≤ 1 := by simp
  have hsum := hs (fun _ => 1) (fun _ => 1) hu hu
  simp only [corr, one_mul] at hsum
  let B := evenSet δ X \ S δ X
  have hB : ((B.card:ℝ)) ≤ 2 * ((c/4)*X) := by
    calc
      _ = ∑ _n ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ B, 2 * |mean n (sign X n)| := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hn
        have ht : ¬ |mean n (sign X n)| ≤ 1/2 := fun h => hn (end_balance hδ he h)
        linarith
      _ ≤ ∑ n ∈ evenSet δ X, 2 * |mean n (sign X n)| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hsub : evenSet δ X ⊆ S δ X ∪ B := by
    intro n hn
    by_cases h : n ∈ S δ X
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn,h⟩)
  have hcard : ((evenSet δ X).card:ℝ) ≤ (S δ X).card + (B.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith only [hx, hB, hcard]

private theorem end_cutdown {δ c : ℝ} (hden : ∀ᶠ X : ℕ in atTop,
    c*X ≤ ((evenSet δ X).card:ℝ)) :
    ∀ᶠ X : ℕ in atTop, c*X ≤ ((evenSet (min δ (1/4)) X).card:ℝ) := by
  filter_upwards [hden] with X h
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro n hn
  obtain ⟨he,hp,hg,hs⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨he,hp,hg,le_trans ?_ hs⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (sq_nonneg _)

private theorem end_j_small (hb : boundRows)
    {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ S δ X, |J X n|) ≤ 14 * (t * X) := by
  filter_upwards [end_small hb hd ht, plain_sparse t ht] with X hs he
  have hu : ∀ x, |u x| ≤ 1 := by intro x; unfold u; split <;> norm_num
  let one : ℕ → ℝ := fun _ => 1
  have h1 : ∀ x, |one x| ≤ 1 := by simp [one]
  have hmain : (∑ n ∈ evenSet δ X, |J X n|) ≤ 6 * (t * X) := by
    refine (Finset.sum_le_sum fun n _ => j16_le X n).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    refine (add_le_add (add_le_add (add_le_add (hs u u hu hu)
      (hs u one hu h1)) (hs one u h1 hu))
      (mul_le_mul_of_nonneg_left (hs one one h1 h1) (by norm_num : (0:ℝ) ≤ 3))).trans_eq ?_
    ring
  let B := (PF.E X).filter fun n => ¬ plain X n
  have hbad : (∑ n ∈ B, |J X n|) ≤ 8 * (t * X) := by
    calc
      _ ≤ ∑ _n ∈ B, (8:ℝ) := Finset.sum_le_sum fun n _ => j16_abs X n
      _ = 8 * (B.card:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
  have hdis : Disjoint (evenSet δ X) B := by
    refine Finset.disjoint_left.mpr fun n hn h => ?_
    exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hn).2.1
  have hsub : S δ X ⊆ evenSet δ X ∪ B := by
    intro n hn
    obtain ⟨he',hg,hr,_⟩ := Finset.mem_filter.mp hn
    by_cases hp : plain X n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he',hp,hg,hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he',hp⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [Finset.sum_union hdis]
  linarith only [hmain,hbad]

theorem end16 (hb : boundRows) : Goal16 := by
  obtain ⟨δ,c,hd,hc,hs⟩ := density16
  have hd' : 0 < min δ (1/4) := lt_min hd (by norm_num)
  refine ⟨min δ (1/4), c/2, hd', by positivity, fun ε he => ?_⟩
  have h₁ := end_dense hb hd' hc (min_le_right _ _) (end_cutdown hs)
  have h₂ := end_j_small hb hd' (show 0 < ε*c/56 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨max 1025 N, le_max_left _ _, fun X hx => ?_⟩
  obtain ⟨hs',hj'⟩ := hN X ((le_max_right _ _).trans hx)
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hE : ((PF.E X).card:ℝ) ≤ X := by
    have h := Finset.card_filter_le (Finset.Ico X (2*X)) Even
    rw [Nat.card_Ico] at h
    exact_mod_cast (show (PF.E X).card ≤ X from h.trans (by omega))
  refine ⟨(mul_le_mul_of_nonneg_left hE (by positivity)).trans hs', ?_⟩
  exact hj'.trans_lt (lt_of_lt_of_le
    (by linarith only [show 0 < ε*c*X by positivity])
    (mul_le_mul_of_nonneg_left hs' he.le))

end Six
end

-- Freeze
noncomputable section
namespace Six
open Filter
open scoped Classical
open PF (rough E)

private def freeze (m n : ℕ) := m * (n / m)
private def gate (n : ℕ) (a : ℕ → ℝ) (x : ℕ) := if rough n x then a x else 0
private def fee (m n x : ℕ) : ℝ := if rough (freeze m n) x ∧ ¬ rough n x then 1 else 0

private theorem freeze_le (m n : ℕ) : freeze m n ≤ n := by
  unfold freeze
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

private theorem rough_anti {d n x : ℕ} (h : d ≤ n) (hr : rough n x) : rough d x := by
  intro p hp hpr hc
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hp
  exact hr p (Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩) hpr (hc.trans h)

private theorem gate_bound {a : ℕ → ℝ} (ha : ∀ x, |a x| ≤ 1) (n x : ℕ) :
    |gate n a x| ≤ 1 := by
  unfold gate
  split
  · exact ha _
  · simp

private theorem fee_ge (m n x : ℕ) : 0 ≤ fee m n x := by
  unfold fee
  split <;> norm_num

private theorem fee_gate {a : ℕ → ℝ} (ha : ∀ x, |a x| ≤ 1) (m n x : ℕ) :
    |gate n a x - gate (freeze m n) a x| ≤ fee m n x := by
  by_cases hn : rough n x
  · have hd := rough_anti (freeze_le m n) hn
    simp [gate, fee, hn, hd]
  by_cases hd : rough (freeze m n) x
  · simpa [gate, fee, hn, hd] using ha x
  · simp [gate, fee, hn, hd]

private theorem fee_card {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (x : ℕ) :
    (∑ n ∈ s, fee m n x) ≤ (m:ℝ) := by
  let W := s.filter fun n => rough (freeze m n) x ∧ ¬ rough n x
  have near : ∀ a ∈ W, ∀ b ∈ W, a < b → a % m ≠ b % m := by
    intro a ha b hb hab hmod
    have ha' := (Finset.mem_filter.mp ha).2.2
    have hb' := (Finset.mem_filter.mp hb).2.1
    apply ha'
    apply rough_anti _ hb'
    have aeq := Nat.div_add_mod a m
    have beq := Nat.div_add_mod b m
    have hmul : m * (a / m) < m * (b / m) := by omega
    have hdiv : a / m + 1 ≤ b / m := (Nat.mul_lt_mul_left hm).mp hmul
    have hle := Nat.mul_le_mul_left m hdiv
    rw [Nat.mul_add, Nat.mul_one] at hle
    have hrem := Nat.mod_lt a hm
    unfold freeze
    omega
  have hc : W.card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun n => n % m)
    · intro i _
      exact Finset.mem_range.mpr (Nat.mod_lt i hm)
    · intro a ha b hb heq
      rcases lt_trichotomy a b with h|h|h
      · exact (near a ha b hb h heq).elim
      · exact h
      · exact (near b hb a ha h heq.symm).elim
  rw [Finset.card_range] at hc
  unfold fee
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

private theorem freeze_row_eq (X n : ℕ) (a b : ℕ → ℝ) :
    (∑ x ∈ R n, a x * b (n-x) * sign X n x) =
    row (cols X n) (gate n a) (gate n b) n := by
  unfold R sign row
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  have hdom : domain x (n-x) ↔ n ≤ 3*x ∧ 2*x < n := by
    unfold domain
    omega
  by_cases hd : domain x (n-x)
  · obtain ⟨h₁,h₂⟩ := hdom.mp hd
    by_cases h₃ : rough n x <;> by_cases h₄ : rough n (n-x) <;>
      simp [hd, h₁, h₂, h₃, h₄, gate]
  · have he : ¬ (n ≤ 3*x ∧ 2*x < n ∧ rough n x ∧ rough n (n-x)) :=
      fun h => hd (hdom.mpr ⟨h.1,h.2.1⟩)
    simp [he,hd]

private theorem freeze_term {a b : ℕ → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (hb : ∀ x, |b x| ≤ 1) (T : Finset ℕ) (m n x y : ℕ) :
    |(if domain x y then gate n a x * gate n b y * signT T x y else 0) -
     (if domain x y then gate (freeze m n) a x * gate (freeze m n) b y *
        signT T x y else 0)| ≤ fee m n x + fee m n y := by
  by_cases hd : domain x y
  · have hs : |signT T x y| = 1 := by simp [signT, abs_pow]
    rw [ite_eq_left hd, ite_eq_left hd, ← sub_mul, abs_mul, hs, mul_one]
    rw [show gate n a x * gate n b y - gate (freeze m n) a x * gate (freeze m n) b y =
        (gate n a x - gate (freeze m n) a x) * gate n b y +
          gate (freeze m n) a x * (gate n b y - gate (freeze m n) b y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (gate_bound hb n y)).trans
        (fee_gate ha m n x)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gate_bound ha _ _)).trans
        (fee_gate hb m n y)
  · rw [ite_eq_right hd, ite_eq_right hd, sub_zero, abs_zero]
    exact add_nonneg (fee_ge _ _ _) (fee_ge _ _ _)


private def feeSum (X m n : ℕ) := ∑ x ∈ Finset.range (2*X), fee m n x

private theorem fee_sum_row {n X : ℕ} (hn : n < 2*X) (m : ℕ) :
    (∑ x ∈ Finset.range n, (fee m n x + fee m n (n-x))) ≤
      feeSum X m n + feeSum X m n := by
  rw [Finset.sum_add_distrib]
  unfold feeSum
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.le)
      (fun i _ _ => fee_ge m n i)
  · apply Finset.sum_le_sum_of_injOn (fun x => n-x)
    · intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      dsimp at heq
      omega
    · intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (by omega)
    · intro i _
      exact le_rfl
    · exact fun i _ _ => fee_ge m n i

private theorem freeze_error {X n : ℕ} (hn : n ∈ E X) {a b : ℕ → ℝ}
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1) (m : ℕ) :
    |∑ x ∈ R n, a x * b (n-x) * sign X n x| ≤
      |row (cols X n) (gate (freeze m n) a) (gate (freeze m n) b) n|
        + (feeSum X m n + feeSum X m n) := by
  have hn' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  rw [freeze_row_eq]
  have hstep (v w e : ℝ) (h : |v-w| ≤ e) : |v| ≤ |w| + e := by
    calc
      |v| = |w+(v-w)| := by ring_nf
      _ ≤ |w| + |v-w| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl h
  apply hstep
  unfold row
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (fee_sum_row hn' m)
  exact Finset.sum_le_sum fun x _ => freeze_term ha hb _ _ _ x _

private theorem total_fee {m : ℕ} (hm : 0 < m) (X : ℕ) (s : Finset ℕ) :
    (∑ n ∈ s, feeSum X m n) ≤ 2 * (X:ℝ) * m := by
  unfold feeSum
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.range (2*X)) (fun x _ => fee_card hm s x)
  simpa [Finset.sum_const, nsmul_eq_mul] using h

private theorem selected_sum_le {s : Finset ℕ} {ι : Type} (t : Finset ι)
    (F : ι → ℕ → ℝ) (g : ℕ → ι) (hg : ∀ n ∈ s, g n ∈ t)
    (hn : ∀ i n, 0 ≤ F i n) (M : ℝ) (h : ∀ i ∈ t, (∑ n ∈ s, F i n) ≤ M) :
    (∑ n ∈ s, F (g n) n) ≤ (t.card:ℝ) * M := by
  calc
    _ ≤ ∑ n ∈ s, ∑ i ∈ t, F i n := Finset.sum_le_sum fun n hs =>
      Finset.single_le_sum (f := fun i => F i n) (fun i _ => hn i n) (hg n hs)
    _ = ∑ i ∈ t, ∑ n ∈ s, F i n := Finset.sum_comm
    _ ≤ ∑ _i ∈ t, M := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

private theorem frozen_total {X : ℕ} {s : Finset ℕ} (hs : s ⊆ E X)
    {F : Finset (Finset ℕ)} (hf : ∀ n ∈ s, cols X n ∈ F)
    {a b : ℕ → ℝ} (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (m : ℕ) (M : ℝ)
    (h : ∀ T ∈ F, ∀ α β : ℕ → ℝ, (∀ x, |α x| ≤ 1) → (∀ x, |β x| ≤ 1) →
       (∑ n ∈ E X, |row T α β n|) ≤ M) :
    (∑ n ∈ s, |row (cols X n) (gate (freeze m n) a) (gate (freeze m n) b) n|) ≤
      (F.card:ℝ) * (((2*X/m:ℕ):ℝ) + 1) * M := by
  let B := Finset.range (2*X/m+1)
  have hB : ∀ n ∈ s, n / m ∈ B := by
    intro n hn
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs hn)).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  rw [mul_assoc]
  have hcard : ((2*X/m:ℕ):ℝ) + 1 = (B.card:ℝ) := by simp [B]
  rw [hcard]
  refine selected_sum_le F (fun T n =>
    |row T (gate (freeze m n) a) (gate (freeze m n) b) n|) (cols X) hf
      (fun _ _ => abs_nonneg _) _ ?_
  intro T hT
  refine selected_sum_le B (fun j n => |row T (gate (m*j) a) (gate (m*j) b) n|)
      (fun n => n/m) hB (fun _ _ => abs_nonneg _) _ ?_
  intro j _
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
    (h T hT _ _ (gate_bound ha _) (gate_bound hb _))


private theorem freeze_parameters {X : ℕ} {L : ℝ} (hl : 1 ≤ L) (hX : L^3 ≤ (X:ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ 2 * X / L^3 ∧ ((2*X/m:ℕ):ℝ) + 1 ≤ 3 * L^3 := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hs : 1 ≤ (X:ℝ) / L^3 := (le_div_iff₀ (by positivity)).mpr (by simpa using hX)
  let m := ⌈(X:ℝ) / L^3⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hs)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlow : (X:ℝ) / L^3 ≤ m := Nat.le_ceil _
  refine ⟨m, hm, ?_, ?_⟩
  · have hu : (m:ℝ) < (X:ℝ) / L^3 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc]
    linarith only [hu, hs]
  · have hD : ((2*X/m:ℕ):ℝ) ≤ 2 * X / (m:ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (m := 2*X) (n := m) (α := ℝ))
    have hq : 2 * (X:ℝ) / m ≤ 2 * L^3 := by
      apply (div_le_iff₀ hm').mpr
      have he := (div_le_iff₀ (by positivity : 0 < L^3)).mp hlow
      linarith only [he]
    have h1 := one_le_pow₀ (n := 3) hl
    linarith only [h1,hD,hq]

private theorem freeze_cost {L X ε C B m : ℝ} (hx : 0 ≤ X) (hl : 1 ≤ L)
    (he : 11 ≤ L * ε) (hc : C ≤ L^5) (hb : B ≤ 3 * L^3) (hb' : 0 ≤ B)
    (hm : m ≤ 2*X / L^3) :
    C * B * (X^2 / L^12) + (2 * X * m + 2 * X * m) ≤ ε * X^2 / L^2 := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  calc
    _ ≤ L^5 * (3 * L^3) * (X^2 / L^12) +
          (2 * X * (2*X/L^3) + 2 * X * (2*X/L^3)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul hc hb hb' (by positivity)) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
          (mul_le_mul_of_nonneg_left hm (by positivity)))
    _ = (3 + 8 * L) * X^2 / L^4 := by field_simp; ring
    _ ≤ _ := by
      rw [show ε * X^2 / L^2 = (ε * L^2) * X^2 / L^4 by field_simp]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg X))
        (by positivity)
      linarith only [hl, mul_le_mul_of_nonneg_left he hp.le]

private theorem freeze_logs :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^3 ≤ (X:ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (h.def (show (0:ℝ) < 1 by norm_num))] with X hX
  rw [Real.rpow_one, Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] at hX
  exact (le_abs_self _).trans hX

theorem rows_of_bilinear (hb : bilinear) : boundRows := by
  intro δ hδ ε hε
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold bilinear at hb
  filter_upwards [hb, col_families δ hδ, freeze_logs, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (11/ε))] with X hX hcols hs hl he
  obtain ⟨F,hF,hp,hc'⟩ := hcols
  obtain ⟨m,hm,hu,hB⟩ := freeze_parameters hl hs
  intro a b ha hb'
  have hk : evenSet δ X ⊆ E X := Finset.filter_subset _ _
  have hf := frozen_total hk hc' ha hb' m ((X:ℝ)^2/(Real.log X)^12)
    (fun T hT => hX T (hp T hT).1 (hp T hT).2)
  have hg := total_fee hm X (evenSet δ X)
  refine le_trans (Finset.sum_le_sum (fun n hn => freeze_error (hk hn) ha hb' m)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine le_trans (add_le_add hf (add_le_add hg hg)) ?_
  exact freeze_cost (by positivity) hl ((div_le_iff₀ hε).mp he) hF hB (by positivity) hu


end Six
end
