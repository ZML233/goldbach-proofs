import Mathlib
import Conjectures.Erdos.EpsModFiveTheta
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.Erdos.EpsColemanVkPrimeSum
import Conjectures.Erdos.EpsOai007WordwiseTrace
import Conjectures.Erdos.EpsOai007DeletedEnvelope
import Conjectures.Erdos.EpsOai007TruncatedSiteWeight
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor061
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor018
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor053
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor014

-- ===== BEGIN UPSTREAM EPSCollision/Counting.lean =====

/-! Pairs are oriented by their smaller endpoint. All counting identities include both
boundary points of the original interval. -/

namespace EPSCollision
open Finset

/-- The number of distinct prime factors of a natural number. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p =>
    p.1 < p.2 ∧ p.1 + omega p.1 = p.2 + omega p.2

/-- The original pair count, with `1 ≤ m < n ≤ N`. -/
def collisions (N : ℕ) : ℕ := (pairs N).card

/-- Full base-point set used by the moving-shift theorem. -/
def fullBases (N h : ℕ) : Finset ℕ := (Icc 1 N).filter fun m =>
  (omega (m+h) : ℤ) - omega m = -(h : ℤ)

/-- Base points for which *both* endpoints lie in the original interval. -/
def bases (N h : ℕ) : Finset ℕ := (fullBases N h).filter fun m => m+h ≤ N

@[simp] theorem mem_pairs {N m n : ℕ} : (m,n) ∈ pairs N ↔
    1 ≤ m ∧ m < n ∧ n ≤ N ∧ m + omega m = n + omega n := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]; omega

@[simp] theorem mem_fullBases {N h m : ℕ} : m ∈ fullBases N h ↔
    1 ≤ m ∧ m ≤ N ∧ omega m = h + omega (m+h) := by
  simp only [fullBases, mem_filter, mem_Icc]; omega

@[simp] theorem mem_bases {N h m : ℕ} : m ∈ bases N h ↔
    1 ≤ m ∧ m+h ≤ N ∧ omega m = h + omega (m+h) := by
  simp only [bases, mem_filter, mem_fullBases]; omega

/-- The map `(m,n) ↦ n-m` partitions the pair set into its shift fibers. -/
theorem collisions_eq_shift_sum (N : ℕ) :
    collisions N = ∑ h ∈ Icc 1 N, (bases N h).card := by
  classical
  let gap (p : ℕ × ℕ) := p.2-p.1
  have maps : Set.MapsTo gap (pairs N) (Icc 1 N : Finset ℕ) := by
    rintro ⟨m,n⟩ hp; have := mem_pairs.mp hp
    simp only [gap, Finset.mem_coe, mem_Icc]; omega
  refine (card_eq_sum_card_fiberwise maps).trans (sum_congr rfl ?_)
  intro h hh
  have hpos := (mem_Icc.mp hh).1
  apply card_nbij' Prod.fst (fun m => (m,m+h))
  · rintro ⟨m,n⟩ ha
    rcases mem_filter.mp ha with ⟨hp, hg⟩
    obtain ⟨hm, hmn, hn, he⟩ := mem_pairs.mp hp
    change n-m = h at hg
    have hn' : n = m+h := by omega
    subst n; change m ∈ bases N h; apply mem_bases.mpr; omega
  · intro m hm
    obtain ⟨hm', hN, he⟩ := mem_bases.mp hm
    apply mem_filter.mpr; exact ⟨mem_pairs.mpr (by omega), by simp [gap]⟩
  · rintro ⟨m,n⟩ ha
    rcases mem_filter.mp ha with ⟨hp,hg⟩; have := mem_pairs.mp hp
    change n-m = h at hg
    change (m,m+h) = (m,n); congr 1; omega
  · intro m _; rfl

/-- Truncating the second endpoint discards at most `h` base points. -/
theorem boundary_loss (N h : ℕ) : (bases N h).card ≤ (fullBases N h).card ∧
    (fullBases N h).card ≤ (bases N h).card + h := by
  have sub : bases N h ⊆ fullBases N h := filter_subset _ _
  refine ⟨card_le_card sub, ?_⟩
  have inc : fullBases N h \ bases N h ⊆ Icc (N-h+1) N := by
    intro m hm
    rcases mem_sdiff.mp hm with ⟨hf, hb⟩
    have := mem_fullBases.mp hf
    simp only [mem_bases] at hb
    apply mem_Icc.mpr; omega
  have cn := card_le_card inc; rw [Nat.card_Icc] at cn
  have eqn := card_sdiff_add_card_eq_card sub; omega

end EPSCollision
-- ===== END UPSTREAM EPSCollision/Counting.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Gaussian.lean =====

/-! # Half-mass of a truncated lattice Gaussian -/

namespace EPSCollision

open Filter MeasureTheory Set

noncomputable section

/-- The normalized Gaussian evaluated at a nonnegative lattice point. -/
def latticeWeight (U : ℝ) (h : ℕ) : ℝ :=
  Real.exp (-(h : ℝ) ^ 2 / (4 * U)) / (2 * Real.sqrt (Real.pi * U))

/-- Last lattice point retained in the positive half-line sum. -/
def cutoff (U : ℝ) : ℕ := ⌊U ^ (3 / 5 : ℝ)⌋₊

theorem latticeWeight_nonneg (U : ℝ) (h : ℕ) : 0 ≤ latticeWeight U h :=
  div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- For `x ≥ R`, the Gaussian is bounded above by the exponential with slope `-b * R`. -/
theorem gaussian_tail_le {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    (∫ x in Ioi R, Real.exp (-b * x ^ 2)) ≤ 1 / (b * R) := by
  have ha : -(b * R) < 0 := neg_lt_zero.mpr (mul_pos hb hR)
  calc
    _ ≤ ∫ x in Ioi R, Real.exp (-(b * R) * x) := by
      refine setIntegral_mono_on (integrable_exp_neg_mul_sq hb).integrableOn
        (integrableOn_exp_mul_Ioi ha R) measurableSet_Ioi ?_
      intro x hx
      have hxR : R ≤ x := (mem_Ioi.mp hx).le
      have hs : R * x ≤ x ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hxR (hR.le.trans hxR)
      apply Real.exp_le_exp.mpr
      calc
        -b * x ^ 2 ≤ -b * (R * x) := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hb.le)
        _ = -(b * R) * x := by ring
    _ = Real.exp (-(b * R) * R) / (b * R) := by rw [integral_exp_mul_Ioi ha, neg_div_neg_eq]
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le hR.le)) (mul_pos hb hR).le

/-- Right rectangles on `[0,N]` give the upper bound. Left rectangles on `[0,N+1]`
charge at most the term at zero, and the remaining tail starts at `N+1`. -/
theorem gaussian_rectangle_bounds {b : ℝ} (hb : 0 < b) (N : ℕ) :
    let S := ∑ h ∈ Finset.Icc 1 N, Real.exp (-b * (h : ℝ) ^ 2)
    S ≤ Real.sqrt (Real.pi / b) / 2 ∧
      Real.sqrt (Real.pi / b) / 2 - S ≤ 1 + 1 / (b * ((N : ℝ) + 1)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  have hanti (k : ℕ) : AntitoneOn f (Icc 0 (0 + (k : ℝ))) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 hxy 2) (neg_nonpos.mpr hb.le))
  have hsum : (∑ h ∈ Finset.Icc 1 N, f h) = ∑ k ∈ Finset.range N, f ↑(k + 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    change (∑ k ∈ Finset.range (N + 1 - 1), f ↑(1 + k)) = _
    simp [Nat.add_comm]
  have hright : (∑ h ∈ Finset.Icc 1 N, f h) ≤ ∫ x in 0..(N : ℝ), f x := by
    rw [hsum]
    simpa only [zero_add] using (hanti N).sum_le_integral
  have hleft : (∫ x in 0..(N : ℝ) + 1, f x) ≤ (∑ h ∈ Finset.Icc 1 N, f h) + 1 := by
    rw [hsum]
    have h := (hanti (N + 1)).integral_le_sum
    simp only [zero_add] at h
    rw [Finset.sum_range_succ'] at h
    simpa [f] using h
  have hint : Integrable f := integrable_exp_neg_mul_sq hb
  have hsplit (r : ℝ) : (∫ x in 0..r, f x) + (∫ x in Ioi r, f x) =
      Real.sqrt (Real.pi / b) / 2 :=
    (intervalIntegral.integral_interval_add_Ioi hint.integrableOn hint.integrableOn).trans
      (integral_gaussian_Ioi b)
  have htail_nonneg : 0 ≤ ∫ x in Ioi (N : ℝ), f x := integral_nonneg fun x => (Real.exp_pos _).le
  have htail : (∫ x in Ioi ((N : ℝ) + 1), f x) ≤ 1 / (b * ((N : ℝ) + 1)) :=
    gaussian_tail_le hb (by positivity)
  constructor
  · exact hright.trans ((le_add_of_nonneg_right htail_nonneg).trans_eq (hsplit N))
  · change Real.sqrt (Real.pi / b) / 2 - (∑ h ∈ Finset.Icc 1 N, f h) ≤ _
    linarith only [hleft, htail, hsplit ((N : ℝ) + 1)]

/-- The rectangle and tail errors already give decay of order `U ^ (-1 / 10)` for `U ≥ 1`. -/
theorem gaussian_error_bound {U : ℝ} (hU : 1 ≤ U) :
    |(∑ h ∈ Finset.Icc 1 (cutoff U), latticeWeight U h) - 1 / 2| ≤
      (5 / (2 * Real.sqrt Real.pi)) / U ^ (1 / 10 : ℝ) := by
  let N := cutoff U
  let b : ℝ := 1 / (4 * U)
  let D : ℝ := 2 * Real.sqrt (Real.pi * U)
  let S := ∑ h ∈ Finset.Icc 1 N, Real.exp (-b * (h : ℝ) ^ 2)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : (∑ h ∈ Finset.Icc 1 (cutoff U), latticeWeight U h) = S / D := by
    dsimp only [S]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    have he : -(h : ℝ) ^ 2 / (4 * U) = -b * (h : ℝ) ^ 2 := by dsimp [b]; ring
    simp only [latticeWeight, he, D]
  have hmass : Real.sqrt (Real.pi / b) / 2 = D / 2 := by
    have harg : Real.pi / b = 4 * (Real.pi * U) := by simp [b, div_eq_mul_inv]; ring
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [D]
  obtain ⟨hhi, herr⟩ := gaussian_rectangle_bounds hb N
  change S ≤ Real.sqrt (Real.pi / b) / 2 at hhi
  change Real.sqrt (Real.pi / b) / 2 - S ≤ 1 + 1 / (b * ((N : ℝ) + 1)) at herr
  rw [hmass] at hhi herr
  have habs : |S / D - 1 / 2| = (D / 2 - S) / D := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hD).2 (by linarith only [hhi])))]
    field_simp [hD.ne']
    ring
  have hcut : U ^ (3 / 5 : ℝ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hquot : 1 / (b * ((N : ℝ) + 1)) ≤ 4 * U ^ (2 / 5 : ℝ) := by
    calc
      _ = 4 * U / ((N : ℝ) + 1) := by simp [b, div_eq_mul_inv]; ring
      _ ≤ 4 * U / U ^ (3 / 5 : ℝ) := div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hUpos _) hcut
      _ = 4 * U ^ (2 / 5 : ℝ) := by
        rw [mul_div_assoc, show (2 / 5 : ℝ) = 1 - 3 / 5 by norm_num,
          Real.rpow_sub hUpos, Real.rpow_one]
  have herr' : D / 2 - S ≤ 5 * U ^ (2 / 5 : ℝ) := by
    have hone : 1 ≤ U ^ (2 / 5 : ℝ) := Real.one_le_rpow hU (by norm_num)
    linarith only [herr, hquot, hone]
  have hpow : U ^ (1 / 2 : ℝ) = U ^ (2 / 5 : ℝ) * U ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hUpos]
    norm_num
  calc
    _ = (D / 2 - S) / D := by rw [hsum, habs]
    _ ≤ 5 * U ^ (2 / 5 : ℝ) / D := div_le_div_of_nonneg_right herr' hD.le
    _ = _ := by
      dsimp only [D]
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow U, hpow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hUpos (2 / 5 : ℝ))]

/-- The positive lattice points up to `cutoff U` carry half of the mass with a power saving. -/
theorem gaussian_half_rate : ∃ C > (0 : ℝ), ∀ᶠ U : ℝ in Filter.atTop,
    |(∑ h ∈ Finset.Icc 1 (cutoff U), latticeWeight U h) - 1 / 2| ≤ C / U ^ (1 / 40 : ℝ) := by
  refine ⟨5 / (2 * Real.sqrt Real.pi), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
  exact (gaussian_error_bound hU).trans (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hU) _)
    (Real.rpow_le_rpow_of_exponent_le hU (by norm_num)))

end

end EPSCollision
-- ===== END UPSTREAM EPSCollision/Gaussian.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Scales.lean =====

/-! # Log-log rates for collision counts

The natural cutoff `⌊(log (log X)) ^ (3/5)⌋₊` controls the three error terms.
The transfer lemmas apply to a real-valued count on natural indices with any real center.
-/

namespace EPSCollision

open Filter
open scoped Topology

theorem tendsto_logLog_atTop :
    Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem eventually_rpow_le_exp_mul (s b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, x ^ s ≤ Real.exp (b * x) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_exp_mul_div_rpow_atTop s b hb).eventually_ge_atTop 1] with x hx h
  exact (one_le_div₀ (Real.rpow_pos_of_pos hx s)).mp h

/-- The integer cutoff absorbs all three errors into the same log-log rate. -/
theorem cutoff_scales (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      let U := Real.log (Real.log X)
      let H := ⌊U ^ (3 / 5 : ℝ)⌋₊
      1 ≤ X ∧ 1 ≤ U ∧ 1 ≤ H ∧ (H : ℝ) ≤ Real.exp (c * Real.sqrt U) ∧
        (H : ℝ) ^ 2 / X ≤ 1 / U ^ (1 / 40 : ℝ) ∧
        (H : ℝ) / U ^ (5 / 8 : ℝ) ≤ 1 / U ^ (1 / 40 : ℝ) ∧
        U ^ 4 / (H : ℝ) ^ 7 ≤ 128 / U ^ (1 / 40 : ℝ) := by
  have hPoly := tendsto_logLog_atTop.eventually
    (eventually_rpow_le_exp_mul (3 / 5 * 2 + 1 / 40) 1 one_pos)
  have hExp := (Real.tendsto_sqrt_atTop.comp tendsto_logLog_atTop).eventually
    (eventually_rpow_le_exp_mul 2 c hc)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_logLog_atTop.eventually_ge_atTop 1,
    hPoly, hExp] with X hX hU hPolyX hExpX
  let U := Real.log (Real.log X)
  let H := ⌊U ^ (3 / 5 : ℝ)⌋₊
  change 1 ≤ U at hU
  change U ^ (3 / 5 * 2 + 1 / 40 : ℝ) ≤ Real.exp (1 * U) at hPolyX
  change Real.sqrt U ^ (2 : ℝ) ≤ Real.exp (c * Real.sqrt U) at hExpX
  have hUpos : 0 < U := one_pos.trans_le hU
  have hCut : 1 ≤ U ^ (3 / 5 : ℝ) := Real.one_le_rpow hU (by norm_num)
  have hH : 1 ≤ H := (Nat.one_le_floor_iff _).mpr hCut
  have hHreal : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hUpper : (H : ℝ) ≤ U ^ (3 / 5 : ℝ) := Nat.floor_le (zero_le_one.trans hCut)
  have hDouble : U ^ (3 / 5 : ℝ) ≤ 2 * (H : ℝ) := by
    have hLt : U ^ (3 / 5 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hLt, hHreal]
  have hRatePos := Real.rpow_pos_of_pos hUpos (1 / 40 : ℝ)
  refine ⟨hX.le, hU, hH, ?_, ?_, ?_, ?_⟩
  · calc
      (H : ℝ) ≤ U ^ (3 / 5 : ℝ) := hUpper
      _ ≤ U := Real.rpow_le_self_of_one_le hU (by norm_num)
      _ ≤ Real.exp (c * Real.sqrt U) := by
        simpa only [Real.rpow_two, Real.sq_sqrt hUpos.le] using hExpX
  · apply (div_le_div_iff₀ (one_pos.trans hX) hRatePos).mpr
    rw [one_mul]
    calc
      (H : ℝ) ^ 2 * U ^ (1 / 40 : ℝ) ≤ (U ^ (3 / 5 : ℝ)) ^ 2 * U ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg H) hUpper 2) hRatePos.le
      _ = U ^ (3 / 5 * 2 + 1 / 40 : ℝ) := by
        rw [← Real.rpow_mul_natCast hUpos.le _ 2, ← Real.rpow_add hUpos]
        norm_num
      _ ≤ Real.exp U := by simpa only [one_mul] using hPolyX
      _ ≤ X := by
        rw [show Real.exp U = Real.log X from Real.exp_log (Real.log_pos hX)]
        exact Real.log_le_self (one_pos.trans hX).le
  · apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hUpos _) hRatePos).mpr
    rw [one_mul]
    calc
      (H : ℝ) * U ^ (1 / 40 : ℝ) ≤ U ^ (3 / 5 : ℝ) * U ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right hUpper hRatePos.le
      _ = U ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hUpos]; norm_num
  · apply (div_le_div_iff₀ (pow_pos (one_pos.trans_le hHreal) 7) hRatePos).mpr
    calc
      U ^ 4 * U ^ (1 / 40 : ℝ) = U ^ (4 + 1 / 40 : ℝ) := by
        rw [Real.rpow_add hUpos, Real.rpow_ofNat U 4]
      _ ≤ U ^ (3 / 5 * 7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
      _ = (U ^ (3 / 5 : ℝ)) ^ 7 := by
        simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hUpos.le (3 / 5) 7
      _ ≤ (2 * (H : ℝ)) ^ 7 := pow_le_pow_left₀ (zero_le_one.trans hCut) hDouble 7
      _ = 128 * (H : ℝ) ^ 7 := by rw [mul_pow]; norm_num

theorem log_ratio_le_ratio {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / Real.log x ≤ y / x := by
  have hxpos := (Real.exp_pos 1).trans_le hx
  have hlogpos : 0 < Real.log x := one_pos.trans_le ((Real.le_log_iff_exp_le hxpos).mpr hx)
  have h := Real.log_div_self_antitoneOn hx (hx.trans hxy) hxy
  apply (div_le_div_iff₀ hlogpos hxpos).mpr
  simpa only [mul_comm y (Real.log x)] using (div_le_div_iff₀ (hxpos.trans_le hxy) hxpos).mp h

/-- Above `exp (exp 1)`, the count error weight is increasing even between integers. -/
theorem count_weight_le {x y : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    x / Real.log (Real.log x) ^ (1 / 40 : ℝ) ≤ y / Real.log (Real.log y) ^ (1 / 40 : ℝ) := by
  have hxpos := (Real.exp_pos _).trans_le hx
  have hlogx : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlogpos := (Real.exp_pos 1).trans_le hlogx
  have hlogs := Real.log_le_log hxpos hxy
  have hUpos : 0 < Real.log (Real.log x) :=
    one_pos.trans_le ((Real.le_log_iff_exp_le hlogpos).mpr hlogx)
  have hVpos := hUpos.trans_le (Real.log_le_log hlogpos hlogs)
  have hLogsRatio : Real.log (Real.log y) / Real.log (Real.log x) ≤ y / x :=
    (log_ratio_le_ratio hlogx hlogs).trans
      (log_ratio_le_ratio (hlogx.trans (Real.log_le_self hxpos.le)) hxy)
  have hPowRatio :
      Real.log (Real.log y) ^ (1 / 40 : ℝ) / Real.log (Real.log x) ^ (1 / 40 : ℝ) ≤ y / x := calc
    _ = (Real.log (Real.log y) / Real.log (Real.log x)) ^ (1 / 40 : ℝ) :=
      (Real.div_rpow hVpos.le hUpos.le _).symm
    _ ≤ (y / x) ^ (1 / 40 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hVpos.le hUpos.le) hLogsRatio (by norm_num)
    _ ≤ y / x := Real.rpow_le_self_of_one_le ((one_le_div₀ hxpos).mpr hxy) (by norm_num)
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hUpos _) (Real.rpow_pos_of_pos hVpos _)).mpr
  simpa only [mul_comm x (Real.log (Real.log y) ^ (1 / 40 : ℝ))] using
    (div_le_div_iff₀ (Real.rpow_pos_of_pos hUpos _) hxpos).mp hPowRatio

theorem density_bound_iff_count_bound {v x a C d : ℝ} (hx : 0 < x) :
    |v / x - a| ≤ C / d ↔ |v - x * a| ≤ C * x / d := by
  have h : (v - x * a) / x = v / x - a := by
    rw [sub_div, mul_comm x a, mul_div_cancel_right₀ a hx.ne']
  rw [← h, abs_div, abs_of_pos hx, div_le_iff₀ hx, div_mul_eq_mul_div]

/-- Transfer a centered count estimate from integers to real cutoffs. The change of
center from `⌊X⌋₊ * a` to `X * a` costs at most `|a|` in the unscaled count. -/
theorem real_count_rate_of_nat (f : ℕ → ℝ) (a C : ℝ) (hC : 0 ≤ C)
    (hNat : ∀ᶠ N : ℕ in atTop,
      |f N - (N : ℝ) * a| ≤ C * (N : ℝ) / Real.log (Real.log (N : ℝ)) ^ (1 / 40 : ℝ)) :
    ∀ᶠ X : ℝ in atTop,
      |f ⌊X⌋₊ - X * a| ≤ (C + |a|) * X / Real.log (Real.log X) ^ (1 / 40 : ℝ) := by
  have hFloors : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually hNat,
    hFloors.eventually_ge_atTop (Real.exp (Real.exp 1)), eventually_gt_atTop (1 : ℝ),
    tendsto_logLog_atTop.eventually_ge_atTop 1] with X hNatX hFloor hX hU
  let n : ℝ := (⌊X⌋₊ : ℝ)
  let U := Real.log (Real.log X)
  have hxpos := one_pos.trans hX
  have hnX : n ≤ X := Nat.floor_le hxpos.le
  have hGap : |n - X| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hnX)]
    have hLt : X < n + 1 := Nat.lt_floor_add_one X
    linarith only [hLt]
  have hCenter : |(n - X) * a| ≤ |a| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hGap (abs_nonneg a)
  have hCount : |f ⌊X⌋₊ - n * a| ≤ C * (X / U ^ (1 / 40 : ℝ)) := by
    exact hNatX.trans (by simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left (count_weight_le hFloor hnX) hC)
  have hUnit : 1 ≤ X / U ^ (1 / 40 : ℝ) := by
    apply (one_le_div₀ (Real.rpow_pos_of_pos (one_pos.trans_le hU) _)).mpr
    exact (Real.rpow_le_self_of_one_le hU (by norm_num)).trans
      ((Real.log_le_self (Real.log_pos hX).le).trans (Real.log_le_self hxpos.le))
  calc
    |f ⌊X⌋₊ - X * a| = |(f ⌊X⌋₊ - n * a) + (n - X) * a| := by congr 1; ring
    _ ≤ |f ⌊X⌋₊ - n * a| + |(n - X) * a| := abs_add_le _ _
    _ ≤ C * (X / U ^ (1 / 40 : ℝ)) + |a| * (X / U ^ (1 / 40 : ℝ)) := by
      exact add_le_add hCount (hCenter.trans (le_mul_of_one_le_right (abs_nonneg a) hUnit))
    _ = (C + |a|) * X / U ^ (1 / 40 : ℝ) := by rw [← add_mul, mul_div_assoc]

/-- A rate for the integer density gives the same exponent for the real density
with denominator `X` and with both logarithms evaluated at `X`. -/
theorem real_rate_of_nat (f : ℕ → ℝ) (a C : ℝ) (hC : 0 ≤ C)
    (hNat : ∀ᶠ N : ℕ in atTop,
      |f N / (N : ℝ) - a| ≤ C / Real.log (Real.log (N : ℝ)) ^ (1 / 40 : ℝ)) :
    ∀ᶠ X : ℝ in atTop,
      |f ⌊X⌋₊ / X - a| ≤ (C + |a|) / Real.log (Real.log X) ^ (1 / 40 : ℝ) := by
  have hCountNat : ∀ᶠ N : ℕ in atTop,
      |f N - (N : ℝ) * a| ≤ C * (N : ℝ) / Real.log (Real.log (N : ℝ)) ^ (1 / 40 : ℝ) := by
    filter_upwards [hNat, eventually_gt_atTop (0 : ℕ)] with N hN hpos
    exact (density_bound_iff_count_bound (Nat.cast_pos.mpr hpos)).mp hN
  filter_upwards [real_count_rate_of_nat f a C hC hCountNat, eventually_gt_atTop (0 : ℝ)]
    with X h hx
  exact (density_bound_iff_count_bound hx).mpr h

/-- The real density converges to its center under the stated log-log rate. -/
theorem tendsto_of_real_rate (f : ℕ → ℝ) (a C : ℝ)
    (hRate : ∀ᶠ X : ℝ in atTop,
      |f ⌊X⌋₊ / X - a| ≤ C / Real.log (Real.log X) ^ (1 / 40 : ℝ)) :
    Tendsto (fun X : ℝ => f ⌊X⌋₊ / X) atTop (𝓝 a) := by
  have hDen : Tendsto (fun X : ℝ => Real.log (Real.log X) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 40 : ℝ))).comp tendsto_logLog_atTop
  have hDecay :
      Tendsto (fun X : ℝ => C / Real.log (Real.log X) ^ (1 / 40 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hDen.inv_tendsto_atTop.const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hRate, hDecay.eventually (gt_mem_nhds hε)] with X hX hSmall
  simpa only [Real.dist_eq] using hX.trans_lt hSmall

end EPSCollision
-- ===== END UPSTREAM EPSCollision/Scales.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Tail.lean =====

/-! Eighth moments control collisions whose two endpoints are far apart. -/
namespace EPSCollision
open Finset
noncomputable section

def moment8 (N : ℕ) (u : ℝ) : ℝ := ∑ n ∈ Icc 1 N, |(omega n : ℝ) - u|^8

theorem endpoint_charge {N h m : ℕ} (hm : m ∈ bases N h) (u : ℝ) :
    (h:ℝ)^8 ≤ 256 * (|(omega m:ℝ)-u|^8 + |(omega (m+h):ℝ)-u|^8) := by
  let a := |(omega m:ℝ)-u|
  let b := |(omega (m+h):ℝ)-u|
  have he : (omega m:ℝ) = (h:ℝ) + omega (m+h) := by exact_mod_cast (mem_bases.mp hm).2.2
  have hg : (h:ℝ) ≤ a+b := by
    have ht := abs_sub_le (omega m : ℝ) u (omega (m+h) : ℝ)
    rw [abs_sub_comm u, he, add_sub_cancel_right, abs_of_nonneg (Nat.cast_nonneg h)] at ht
    simpa only [a,b,he] using ht
  change (h:ℝ)^8 ≤ 256*(a^8+b^8)
  by_cases hab : a ≤ b
  · have hle : (h:ℝ) ≤ 2*b := by linarith
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg h) hle 8
    rw [mul_pow] at hp; nlinarith only [hp, show 0 ≤ a^8 by positivity]
  · have hle : (h:ℝ) ≤ 2*a := by linarith
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg h) hle 8
    rw [mul_pow] at hp; nlinarith only [hp, show 0 ≤ b^8 by positivity]

/-- The same centered moment covers both endpoints. Translation of the smaller
endpoint is injective, and the larger endpoints still lie in `[1,N]`. -/
theorem tail_fiber (N h : ℕ) (u : ℝ) :
    ((bases N h).card : ℝ) * (h:ℝ)^8 ≤ 512 * moment8 N u := by
  let f := fun n : ℕ => |(omega n:ℝ)-u|^8
  have sp : bases N h ⊆ Icc 1 N := by
    intro m hm; have := mem_bases.mp hm; exact mem_Icc.mpr (by omega)
  have st : (bases N h).image (·+h) ⊆ Icc 1 N := by
    intro n hn; obtain ⟨m,hm,rfl⟩ := mem_image.mp hn; have := mem_bases.mp hm
    exact mem_Icc.mpr (by omega)
  have ha : (∑ m ∈ bases N h, f m) ≤ moment8 N u :=
    sum_le_sum_of_subset_of_nonneg sp (fun _ _ _ => by dsimp [f]; positivity)
  have hb : (∑ m ∈ bases N h, f (m+h)) ≤ moment8 N u := by
    rw [← sum_image (f := f) (g := (·+h)) (fun _ _ _ _ => Nat.add_right_cancel)]
    exact sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => by dsimp [f]; positivity)
  have hsum := sum_le_sum (s := bases N h) (fun m hm => endpoint_charge hm u)
  change (∑ _m ∈ bases N h, (h:ℝ)^8) ≤ ∑ m ∈ bases N h, 256*(f m+f (m+h)) at hsum
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at hsum
  linarith only [ha,hb,hsum]

theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^8 ≤ 1/x^7 - 1/(x+1)^7 := by
  have hx' : 0 < x+1 := by linarith
  field_simp
  ring_nf
  nlinarith only [hx.le, pow_nonneg hx.le 2, pow_nonneg hx.le 3, pow_nonneg hx.le 4,
    pow_nonneg hx.le 5, pow_nonneg hx.le 6, pow_nonneg hx.le 7]

theorem reciprocal_tail_aux (H : ℕ) (hH : 1 ≤ H) (N : ℕ) (hN : H ≤ N) :
    (∑ h ∈ Ioc H N, 1/(h:ℝ)^8) ≤ 1/(H:ℝ)^7 - 1/(N:ℝ)^7 := by
  induction N, hN using Nat.le_induction with
  | base => rw [Ioc_eq_empty_of_le le_rfl]; simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, Nat.cast_succ]
    have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith only [ih, reciprocal_step hx]

/-- Summed Markov bound with an explicit absolute constant. -/
theorem tail_sum (N H : ℕ) (u : ℝ) (hH : 1 ≤ H) (hN : H ≤ N) :
    (∑ h ∈ Ioc H N, ((bases N h).card:ℝ)) ≤ 512 * moment8 N u / (H:ℝ)^7 := by
  have hM : 0 ≤ moment8 N u := by unfold moment8; positivity
  calc
    _ ≤ ∑ h ∈ Ioc H N, 512 * moment8 N u * (1/(h:ℝ)^8) := by
      apply sum_le_sum; intro h hh
      have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hh).1)
      rw [mul_one_div]; exact (le_div_iff₀ (pow_pos hp 8)).mpr (tail_fiber N h u)
    _ = 512 * moment8 N u * (∑ h ∈ Ioc H N, 1/(h:ℝ)^8) := (mul_sum ..).symm
    _ ≤ 512 * moment8 N u * (1/(H:ℝ)^7) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (reciprocal_tail_aux H hH N hN).trans (sub_le_self _ (by positivity))
    _ = _ := by ring

end
end EPSCollision
-- ===== END UPSTREAM EPSCollision/Tail.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Assembly.lean =====

/-! # Combining short shifts and the moment tail -/

namespace EPSCollision
open Finset Filter
noncomputable section

/-- The interval for the base point can be shortened by `h` at a cost of `h/N`. -/
theorem short_fiber_error {N h : ℕ} {v e : ℝ} (hN : 0 < (N : ℝ))
    (he : |((fullBases N h).card : ℝ) / N - v| ≤ e) :
    |((bases N h).card : ℝ) / N - v| ≤ e + (h : ℝ) / N := by
  obtain ⟨hlo,hhi⟩ := boundary_loss N h
  have hlo' : ((bases N h).card : ℝ) ≤ (fullBases N h).card := by exact_mod_cast hlo
  have hhi' : ((fullBases N h).card : ℝ) ≤ (bases N h).card + (h : ℝ) := by exact_mod_cast hhi
  have hlo'' := div_le_div_of_nonneg_right hlo' hN.le
  have hhi'' := div_le_div_of_nonneg_right hhi' hN.le
  rw [add_div] at hhi''
  obtain ⟨hl,hr⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr,hlo'',hhi'',show (0:ℝ) ≤ h / (N:ℝ) by positivity]

theorem partition_density (N H : ℕ) (hHN : H ≤ N) :
    (collisions N : ℝ) / N =
      (∑ h ∈ Icc 1 H, ((bases N h).card : ℝ) / N) +
      (∑ h ∈ Ioc H N, ((bases N h).card : ℝ)) / N := by
  have hu : Icc 1 N = Icc 1 H ∪ Ioc H N := by
    ext h; simp only [mem_Icc,mem_union,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 H) (Ioc H N) := disjoint_left.mpr (by
    intro h h₁ h₂; exact (not_lt_of_ge (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1)
  rw [collisions_eq_shift_sum, Nat.cast_sum, hu, sum_union hd, add_div, sum_div (Icc 1 H)]

/-- A deterministic bound for the error after splitting the shift sum at `H`. -/
theorem collision_error_split {N H : ℕ} {U e g : ℝ} (hN : 0 < (N : ℝ))
    (hH : 1 ≤ H) (hHN : H ≤ N)
    (hllt : ∀ h ∈ Icc 1 H, |((fullBases N h).card : ℝ) / N - latticeWeight U h| ≤ e)
    (hGauss : |(∑ h ∈ Icc 1 H, latticeWeight U h) - 1/2| ≤ g) :
    |(collisions N : ℝ) / N - 1/2| ≤
      (H:ℝ) * e + (H:ℝ)^2 / N + g + (512 * moment8 N U / (H:ℝ)^7) / N := by
  let s := Icc 1 H
  let d := fun h : ℕ => ((bases N h).card : ℝ)/N - latticeWeight U h
  let T := (∑ h ∈ Ioc H N, ((bases N h).card : ℝ)) / N
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hT' : T ≤ (512 * moment8 N U / (H:ℝ)^7) / N :=
    div_le_div_of_nonneg_right (tail_sum N H U hH hHN) hN.le
  have hS : |∑ h ∈ s, d h| ≤ (H:ℝ) * e + (H:ℝ)^2 / N := calc
    _ ≤ ∑ h ∈ s, |d h| := abs_sum_le_sum_abs d s
    _ ≤ ∑ _h ∈ s, (e + (H:ℝ)/N) := by
      apply sum_le_sum; intro h hh
      refine (short_fiber_error hN (hllt h hh)).trans ?_
      have hle : (h : ℝ) ≤ H := Nat.cast_le.mpr (mem_Icc.mp hh).2
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hle hN.le)
    _ = _ := by simp only [s, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hid : (collisions N : ℝ)/N - 1/2 =
      ((∑ h ∈ s, d h) + ((∑ h ∈ s, latticeWeight U h) - 1/2)) + T := by
    rw [partition_density N H hHN]
    dsimp only [T,d,s]; rw [sum_sub_distrib]; ring
  rw [hid]
  calc
    _ ≤ |(∑ h ∈ s, d h) + ((∑ h ∈ s, latticeWeight U h) - 1/2)| + |T| := abs_add_le ..
    _ ≤ (|∑ h ∈ s, d h| + |(∑ h ∈ s, latticeWeight U h) - 1/2|) + T := by
      exact add_le_add (abs_add_le ..) (abs_of_nonneg hT).le
    _ ≤ _ := by
      exact add_le_add (add_le_add hS hGauss) hT'

/-- An eventual uniform local limit and an eighth central moment imply the integer rate. -/
theorem rate_of_local_limit_and_moment
    (localLimit : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := Real.log (Real.log (N:ℝ))
      ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ Real.exp (c*Real.sqrt U) →
        |((fullBases N h).card:ℝ)/N - latticeWeight U h| ≤ K/U^(5/8:ℝ))
    (moment : ∃ M > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := Real.log (Real.log (N:ℝ)); moment8 N U ≤ M * N * U^4) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      |(collisions N : ℝ) / N - 1/2| ≤ C / Real.log (Real.log (N:ℝ))^(1/40:ℝ) := by
  obtain ⟨c,hc,K,hK,hllt⟩ := localLimit
  obtain ⟨M,hM,hmoment⟩ := moment
  obtain ⟨G,hG,hgauss⟩ := gaussian_half_rate
  have hUtop : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K + 1 + G + 512*M*128, by positivity, ?_⟩
  filter_upwards [hllt, hmoment, hUtop.eventually hgauss,
    tendsto_natCast_atTop_atTop.eventually (cutoff_scales c hc)] with N hloc hm hg hs
  let U := Real.log (Real.log (N:ℝ))
  let H := cutoff U
  let D := U ^ (1/40 : ℝ)
  obtain ⟨hn,hu,hh,hex,hedge,herr,htail⟩ := hs
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hh' : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hD : 1 ≤ D := Real.one_le_rpow hu (by norm_num)
  have hHN : H ≤ N := by
    have hsq : (H:ℝ)^2 / N ≤ 1 := hedge.trans (one_div_le_one_div_of_le zero_lt_one hD |>.trans_eq (div_one _))
    have hhN := (div_le_iff₀ hn').mp hsq
    exact_mod_cast (show (H:ℝ) ≤ N by nlinarith only [hh',hhN, mul_nonneg (sub_nonneg.mpr hh') (Nat.cast_nonneg H)])
  have hsplit := collision_error_split (U:=U) (e:=K/U^(5/8:ℝ)) hn' hh hHN
    (fun h hmem => hloc h (mem_Icc.mp hmem).1 ((Nat.cast_le.mpr (mem_Icc.mp hmem).2).trans hex)) hg
  have hshort : (H:ℝ)*(K/U^(5/8:ℝ)) ≤ K*(1/D) := by
    calc
      _ = K*((H:ℝ)/U^(5/8:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hK.le
  have hlong : (512 * moment8 N U / (H:ℝ)^7) / N ≤ 512*M*(128/D) := calc
    _ ≤ (512 * (M*(N:ℝ)*U^4) / (H:ℝ)^7) / N :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)) hn'.le
    _ = 512*M*(U^4 / (H:ℝ)^7) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  calc
    _ ≤ _ := hsplit
    _ ≤ K*(1/D) + 1/D + G/D + 512*M*(128/D) := by
      exact add_le_add (add_le_add (add_le_add hshort hedge) le_rfl) hlong
    _ = _ := by dsimp only [D,U]; ring

end
end EPSCollision
-- ===== END UPSTREAM EPSCollision/Assembly.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/MomentPositive.lean =====

/-! A finite upper bound for the positive exponential moment of the number of distinct
prime factors, obtained by counting the multiples of each squarefree product. -/

namespace EPSCollision

open Finset

/-- Expand over the prime factors of `n` and extend the sum by zero to all subsets of
primes at most `N`. -/
theorem positive_subset_expansion (n N : ℕ) (hn : n ≤ N) (a : ℝ) :
    (1 + a) ^ n.primeFactors.card = ∑ s ∈ (Nat.primesLE N).powerset,
      if s ⊆ n.primeFactors then a ^ s.card else 0 := by
  classical
  have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hn,
      Nat.prime_of_mem_primeFactors hp⟩
  have hfilter : (Nat.primesLE N).powerset.filter (fun s => s ⊆ n.primeFactors) =
      n.primeFactors.powerset := by
    ext s
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun hs => ⟨hs.trans hsub, hs⟩⟩
  rw [← sum_filter, hfilter]
  simpa only [prod_const] using (prod_one_add (f := fun _ : ℕ => a) n.primeFactors)

/-- A subset of primes occurs among the factors of exactly `N / (∏ p ∈ s, p)` integers
in `[1,N]`, with natural-number division. -/
theorem prime_subset_count (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((Icc 1 N).filter (fun n => s ⊆ n.primeFactors)).card = N / (∏ p ∈ s, p) := by
  classical
  have hfilter : (Icc 1 N).filter (fun n => s ⊆ n.primeFactors) =
      (Ioc 0 N).filter (fun n => (∏ p ∈ s, p) ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hn, hN⟩, hsn⟩
      exact ⟨⟨hn, hN⟩, (prod_dvd_prod_of_subset s n.primeFactors id hsn).trans
        (Nat.prod_primeFactors_dvd n)⟩
    · rintro ⟨⟨hn, hN⟩, hd⟩
      exact ⟨⟨hn, hN⟩, fun p hp => Nat.mem_primeFactors.mpr
        ⟨hs p hp, (dvd_prod_of_mem id hp).trans hd, hn.ne'⟩⟩
  rw [hfilter, Nat.Ioc_filter_dvd_card_eq_div]

/-- The upper exponential moment of the number of distinct prime factors on `[1,N]`. -/
theorem omega_positive_mgf (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ n ∈ Finset.Icc 1 N, (1 + a) ^ n.primeFactors.card) ≤
      (N : ℝ) * Real.exp (a * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
  classical
  let P := Nat.primesLE N
  calc
    (∑ n ∈ Icc 1 N, (1 + a) ^ n.primeFactors.card) =
        ∑ s ∈ P.powerset, ∑ n ∈ Icc 1 N,
          if s ⊆ n.primeFactors then a ^ s.card else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => positive_subset_expansion n N (mem_Icc.mp hn).2 a
    _ ≤ ∑ s ∈ P.powerset, (N : ℝ) * ∏ p ∈ s, a / (p : ℝ) := by
      apply sum_le_sum
      intro s hs
      have hprime (p : ℕ) (hp : p ∈ s) : Nat.Prime p :=
        Nat.prime_of_mem_primesLE ((mem_powerset.mp hs) hp)
      rw [← sum_filter, sum_const, nsmul_eq_mul, prime_subset_count N s hprime,
        prod_div_distrib, prod_const, ← Nat.cast_prod]
      calc
        _ ≤ ((N : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) * a ^ s.card :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (pow_nonneg ha _)
        _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
    _ = (N : ℝ) * ∏ p ∈ P, (1 + a / (p : ℝ)) := by rw [prod_one_add, mul_sum]
    _ ≤ (N : ℝ) * Real.exp (a * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      simpa only [mul_sum, div_eq_mul_inv, one_mul] using
        (Real.prod_one_add_le_exp_sum P (f := fun p => a / (p : ℝ))
          (fun p => div_nonneg ha (Nat.cast_nonneg p)))

end EPSCollision
-- ===== END UPSTREAM EPSCollision/MomentPositive.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/MomentNegative.lean =====
-- verified-only imports (after port)

/-! Exponential estimates for the lower tail of the number of distinct prime factors. -/

namespace EPSCollision

open Finset Real Filter

/-- The constant in the lower-tail exponential estimate is uniform in the tilt `t`. -/
theorem omega_negative_mgf : ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 ≤ t →
    (∑ n ∈ Icc 1 N, exp (-t * (n.primeFactors.card : ℝ))) ≤
      C * N * exp ((exp (-t) - 1) * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hmean⟩ := AllScalesEPSElliott.elementary_halberstam_richert_upper
    (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
      Conjectures.Erdos.EpsModFiveTheta) AllScalesEPSElliott.proved_mertens_input
  refine ⟨C, hC, ?_⟩
  intro N hN t ht
  let g (n : ℕ) := exp (-t * (n.primeFactors.card : ℝ))
  have hg (n : ℕ) (_ : 0 < n) : g n ∈ Set.Icc 0 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (Nat.cast_nonneg _))⟩
  have hmul (a b : ℕ) (_ : 0 < a) (_ : 0 < b) (hab : a.Coprime b) :
      g (a * b) = g a * g b := by
    simp only [g, hab.primeFactors_mul, card_union_of_disjoint hab.disjoint_primeFactors,
      Nat.cast_add, mul_add, exp_add]
  have h := hmean (N : ℝ) (by exact_mod_cast hN) g (by simp [g]) hg hmul
  simp only [AllScalesEPSElliott.primesTo, Nat.floor_natCast] at h
  have hexponent : -(∑ p ∈ Nat.primesLE N, (1 - g p) / (p : ℝ)) =
      (exp (-t) - 1) * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) := calc
    _ = -(∑ p ∈ Nat.primesLE N, (1 - exp (-t)) * (1 / (p : ℝ))) := by
      congr 1
      apply sum_congr rfl
      intro p hp
      simp [g, (Nat.mem_primesLE.mp hp).2.primeFactors, div_eq_mul_inv]
    _ = _ := by rw [← mul_sum]; ring
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [hexponent, one_div, ← div_eq_inv_mul, div_le_iff₀ hNp] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- The reciprocal-prime mass on the full initial segment differs from `log (log N)` by `O(1)`. -/
theorem omega_mertens_center : ∃ D ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    |(∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) - log (log (N : ℝ))| ≤ D := by
  obtain ⟨M, B, hB, hM⟩ := AllScalesEPSElliott.proved_mertens_input.estimate
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨B + |M|, by positivity, ?_⟩
  filter_upwards [hnat.eventually hM, (tendsto_log_atTop.comp hnat).eventually_ge_atTop 1]
    with N hmass hlog
  simp only [Function.comp_apply] at hlog
  simp only [AllScalesEPSElliott.primeMass, AllScalesEPSElliott.primesTo, Nat.floor_natCast] at hmass
  simp only [one_div]
  have hbound : B / log (N : ℝ) ≤ B := by
    exact (div_le_iff₀ (by linarith)).mpr (le_mul_of_one_le_right hB.le hlog)
  calc
    _ = |((∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) - log (log (N : ℝ)) - M) + M| := by
      rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add_left (hmass.trans hbound) _)

end EPSCollision
-- ===== END UPSTREAM EPSCollision/MomentNegative.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Moment.lean =====

/-! The eighth central moment of the number of distinct prime factors on `[1,N]`. -/

namespace EPSCollision

open Finset Filter Real

theorem exp_sub_one_le_linear_sq {s : ℝ} (hs : |s| ≤ 1) :
    exp s - 1 ≤ s + s ^ 2 := by
  have h := (abs_le.mp (Real.exp_bound (n := 2) hs (by decide))).2
  norm_num [sum_range_succ, Nat.factorial, sq_abs] at h
  nlinarith only [h, sq_nonneg s]

theorem centered_exponent_le {s μ U D : ℝ} (hs : |s| ≤ 1) (hμ : 0 ≤ μ)
    (hcenter : |μ - U| ≤ D) (hvar : s ^ 2 * U ≤ 1) :
    (exp s - 1) * μ - s * U ≤ 1 + 2 * D := by
  have hsq : s ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hlin : s * (μ - U) ≤ D := calc
    _ ≤ |s * (μ - U)| := le_abs_self _
    _ = |s| * |μ - U| := abs_mul ..
    _ ≤ 1 * D := mul_le_mul hs hcenter (abs_nonneg _) zero_le_one
    _ = D := one_mul D
  have hquad : s ^ 2 * (μ - U) ≤ D := calc
    _ ≤ s ^ 2 * D := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcenter) (sq_nonneg _)
    _ ≤ 1 * D := mul_le_mul_of_nonneg_right hsq ((abs_nonneg _).trans hcenter)
    _ = D := one_mul D
  have h := mul_le_mul_of_nonneg_right (exp_sub_one_le_linear_sq hs) hμ
  linarith only [h, hlin, hquad, hvar]

/-- Both signs of the exponential tilt are bounded uniformly on the central-moment scale. -/
theorem omega_centered_mgf : ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ s : ℝ,
    |s| ≤ 1 → s ^ 2 * log (log (N : ℝ)) ≤ 1 →
    (∑ n ∈ Icc 1 N, exp (s * ((n.primeFactors.card : ℝ) - log (log (N : ℝ))))) ≤ K * N := by
  obtain ⟨C, hC, hminus⟩ := omega_negative_mgf
  obtain ⟨D, _, hcenter⟩ := omega_mertens_center
  refine ⟨(C + 1) * exp (1 + 2 * D), by positivity, ?_⟩
  filter_upwards [hcenter, eventually_ge_atTop (2 : ℕ)] with N hmass hN
  intro s hs hvar
  let U := log (log (N : ℝ))
  let μ := ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)
  have hμ : 0 ≤ μ := sum_nonneg fun p _ ↦ by positivity
  have hexp : (exp s - 1) * μ - s * U ≤ 1 + 2 * D := centered_exponent_le hs hμ hmass hvar
  have hraw : (∑ n ∈ Icc 1 N, exp (s * (n.primeFactors.card : ℝ))) ≤
      (C + 1) * N * exp ((exp s - 1) * μ) := by
    by_cases hsign : 0 ≤ s
    · have hplus := omega_positive_mgf N (exp s - 1) (sub_nonneg.mpr (one_le_exp_iff.mpr hsign))
      have hpow (k : ℕ) : exp (s * (k : ℝ)) = (1 + (exp s - 1)) ^ k := by
        rw [show 1 + (exp s - 1) = exp s by ring, mul_comm s, exp_nat_mul]
      calc
        _ = ∑ n ∈ Icc 1 N, (1 + (exp s - 1)) ^ n.primeFactors.card :=
          sum_congr rfl fun n _ ↦ hpow n.primeFactors.card
        _ ≤ (N : ℝ) * exp ((exp s - 1) * μ) := hplus
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (Nat.cast_nonneg N) (by linarith)) (exp_pos _).le
    · have hneg := hminus N hN (-s) (by linarith)
      simp only [neg_neg] at hneg
      exact hneg.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (Nat.cast_nonneg N)) (exp_pos _).le
  calc
    _ = (∑ n ∈ Icc 1 N, exp (s * (n.primeFactors.card : ℝ))) * exp (-(s * U)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro n _
      rw [← exp_add]
      change exp (s * ((n.primeFactors.card : ℝ) - U)) = _
      congr 1
      ring
    _ ≤ ((C + 1) * N * exp ((exp s - 1) * μ)) * exp (-(s * U)) :=
      mul_le_mul_of_nonneg_right hraw (exp_pos _).le
    _ = (C + 1) * N * exp ((exp s - 1) * μ - s * U) := by
      rw [sub_eq_add_neg ((exp s - 1) * μ), exp_add, ← mul_assoc]
    _ ≤ (C + 1) * N * exp (1 + 2 * D) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)
    _ = _ := by ring

theorem pow_eight_le_exp_pair (x : ℝ) :
    |x| ^ 8 ≤ (Nat.factorial 8 : ℝ) * (exp x + exp (-x)) := by
  have hfac : 0 < (Nat.factorial 8 : ℝ) := by positivity
  have h := (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp |x| (abs_nonneg _) 8)
  have he : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (exp_pos _).le
  rw [mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left he hfac.le)

/-- The eighth central moment of `ω(n)` on the full arithmetic range is `O(N (log log N)⁴)`. -/
theorem omega_eighth_moment : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
    ∑ n ∈ Finset.Icc 1 N, |(n.primeFactors.card : ℝ) - Real.log (Real.log (N : ℝ))| ^ 8 ≤
      C * N * (Real.log (Real.log (N : ℝ))) ^ 4 := by
  obtain ⟨K, hK, hmgf⟩ := omega_centered_mgf
  have hUtop : Tendsto (fun N : ℕ ↦ log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨2 * (Nat.factorial 8 : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hmgf, hUtop.eventually_ge_atTop 1] with N hmgfN hN
  let U := log (log (N : ℝ))
  let t := (sqrt U)⁻¹
  have hU : 1 ≤ U := hN
  have hroot : 1 ≤ sqrt U := le_sqrt_of_sq_le (by simpa using hU)
  have ht : 0 < t := inv_pos.mpr (zero_lt_one.trans_le hroot)
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ hroot
  have hvar : t ^ 2 * U = 1 := by
    dsimp only [t]
    rw [inv_pow, sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith : U ≠ 0)]
  let v (n : ℕ) := (n.primeFactors.card : ℝ) - U
  have hpos : (∑ n ∈ Icc 1 N, exp (t * v n)) ≤ K * N :=
    hmgfN t (by rwa [abs_of_pos ht]) hvar.le
  have hneg : (∑ n ∈ Icc 1 N, exp (-t * v n)) ≤ K * N :=
    hmgfN (-t) (by rwa [abs_neg, abs_of_pos ht]) (by simpa only [neg_sq] using hvar.le)
  have hscaled : t ^ 8 * (∑ n ∈ Icc 1 N, |v n| ^ 8) ≤ (2 * (Nat.factorial 8 : ℝ) * K) * N := calc
    _ = ∑ n ∈ Icc 1 N, |t * v n| ^ 8 := by simp only [mul_sum, abs_mul, abs_of_pos ht, mul_pow]
    _ ≤ ∑ n ∈ Icc 1 N, (Nat.factorial 8 : ℝ) * (exp (t * v n) + exp (-t * v n)) :=
      sum_le_sum fun n _ ↦ by simpa only [neg_mul] using pow_eight_le_exp_pair (t * v n)
    _ = (Nat.factorial 8 : ℝ) * ((∑ n ∈ Icc 1 N, exp (t * v n)) +
        ∑ n ∈ Icc 1 N, exp (-t * v n)) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ (Nat.factorial 8 : ℝ) * (K * N + K * N) :=
      mul_le_mul_of_nonneg_left (add_le_add hpos hneg) (by positivity)
    _ = _ := by ring
  have hscale : t ^ 8 * U ^ 4 = 1 := calc
    _ = (t ^ 2 * U) ^ 4 := by ring
    _ = 1 := by rw [hvar, one_pow]
  calc
    _ = (t ^ 8 * (∑ n ∈ Icc 1 N, |v n| ^ 8)) * U ^ 4 := by
      change (∑ n ∈ Icc 1 N, |v n| ^ 8) = _
      rw [mul_right_comm, hscale, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hscaled (by positivity : 0 ≤ U ^ 4)

end EPSCollision
-- ===== END UPSTREAM EPSCollision/Moment.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/LocalLimit.lean =====
-- verified-only imports (after port)

/-! # The moving-shift local limit for collision base points -/

namespace EPSCollision

open Filter

/-- In the unique residue class modulo one, the upstream count equals `fullBases`. -/
theorem count_ap_one (N h : ℕ) :
    AllScalesEPSElliott.countDiffOmegaAPShift (N : ℝ) h 1 0 (-(h : ℤ)) =
      (fullBases N h).card := by
  unfold AllScalesEPSElliott.countDiffOmegaAPShift fullBases
  apply congrArg Finset.card
  ext m
  rw [Finset.mem_filter, Finset.mem_filter, Nat.floor_natCast]
  exact and_congr_right fun _ => ⟨And.right, fun hm => ⟨Int.modEq_one, hm⟩⟩

/-- The upstream Gaussian is even, so its value at `-h` is the positive lattice weight. -/
theorem gaussian_neg_shift (U : ℝ) (h : ℕ) :
    AllScalesEPSElliott.gaussianDensity U (-(h : ℤ)) = latticeWeight U h := by
  simp only [AllScalesEPSElliott.gaussianDensity, AllScalesEPSElliott.latticeGaussianMass,
    latticeWeight, Int.cast_neg, Int.cast_natCast, neg_sq]

/-- The moving-shift estimate for full base points, uniformly in `h` up to the stated cutoff. -/
theorem full_count_local_limit :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := Real.log (Real.log (N : ℝ))
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.exp (c * Real.sqrt U) →
        |((fullBases N h).card : ℝ) / (N : ℝ) - latticeWeight U h| ≤ K / U ^ (5 / 8 : ℝ) := by
  obtain ⟨c, hc, K, hK, hX⟩ :=
    AllScalesEPSElliott.all_scales_moving_shift_omega_llt
      (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
        Conjectures.Erdos.EpsModFiveTheta)
      (AllScalesEPSElliott.Community.colemanVKPrimeSumInput_of_community
        Conjectures.Erdos.EpsColemanVkPrimeSum)
      (AllScalesEPSElliott.Community.mrtShortExponentialInput_of_community
        Conjectures.Erdos.EpsMrtShortExponential)
      (AllScalesEPSElliott.Community.oai007Input_of_community
        Conjectures.Erdos.EpsOai007WordwiseTrace
        Conjectures.Erdos.EpsOai007DeletedEnvelope
        Conjectures.Erdos.EpsOai007TruncatedSiteWeight)
      1 (by decide) 0
  refine ⟨c, hc, K, hK, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hX] with N hN
  intro U h hh hupper
  simpa only [Nat.cast_one, one_div, inv_mul_eq_div, count_ap_one, gaussian_neg_shift]
    using hN h hh hupper (-(h : ℤ))

end EPSCollision
-- ===== END UPSTREAM EPSCollision/LocalLimit.lean =====

-- ===== BEGIN UPSTREAM EPSCollision/Main.lean =====

/-! # The collision asymptotic for `n + ω(n)` -/

namespace EPSCollision
open Filter
open scoped Topology

/-- Number of pairs of positive integers `m < n ≤ X` with `m + ω(m) = n + ω(n)`. -/
noncomputable def F (X : ℝ) : ℕ := collisions ⌊X⌋₊

/-- The integer-cutoff estimate, with the two analytic inputs discharged. -/
theorem collision_rate_nat :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      |(collisions N : ℝ) / N - 1 / 2| ≤ C / Real.log (Real.log (N : ℝ)) ^ (1 / 40 : ℝ) :=
  rate_of_local_limit_and_moment full_count_local_limit omega_eighth_moment

/-- Normalized rate for arbitrary real cutoffs. -/
theorem collision_rate :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      |(F X : ℝ) / X - 1 / 2| ≤ C / Real.log (Real.log X) ^ (1 / 40 : ℝ) := by
  obtain ⟨C, hC, hN⟩ := collision_rate_nat
  refine ⟨C + |(1 / 2 : ℝ)|, add_pos_of_pos_of_nonneg hC (abs_nonneg _), ?_⟩
  exact real_rate_of_nat (fun n => (collisions n : ℝ)) (1 / 2) C hC.le hN

/-- The number of collisions is `X/2` with error of order `X/(log log X)^(1/40)`. -/
theorem collision_asymptotic :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      |(F X : ℝ) - X / 2| ≤ C * X / Real.log (Real.log X) ^ (1 / 40 : ℝ) := by
  obtain ⟨C, hC, hRate⟩ := collision_rate
  refine ⟨C, hC, ?_⟩
  filter_upwards [hRate, eventually_gt_atTop (0 : ℝ)] with X hX hx
  calc
    |(F X : ℝ) - X / 2| = |((F X : ℝ) / X - 1 / 2) * X| := by
      congr 1
      field_simp [hx.ne']
    _ = |(F X : ℝ) / X - 1 / 2| * X := by rw [abs_mul, abs_of_pos hx]
    _ ≤ (C / Real.log (Real.log X) ^ (1 / 40 : ℝ)) * X := mul_le_mul_of_nonneg_right hX hx.le
    _ = _ := by ring

/-- The density of pairs counted once, in the order `m < n`, tends to one half. -/
theorem collision_limit :
    Tendsto (fun X : ℝ => (F X : ℝ) / X) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨C, _, hRate⟩ := collision_rate
  exact tendsto_of_real_rate (fun n => (collisions n : ℝ)) (1 / 2) C hRate

end EPSCollision
-- ===== END UPSTREAM EPSCollision/Main.lean =====


-- ===== FROZEN TARGET (from goldbach-cli prepare) =====
theorem Conjectures.CenterManuscripts.EpsCollisionAsymptotic : (by
  classical
  exact let v := fun n : ℕ => n + n.primeFactors.card; let F := fun X : ℝ => ((((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter (fun t => t.1 < t.2 ∧ v t.1 = v t.2)).card : ℝ); (∃ C N : ℝ, 0 < C ∧ ∀ X : ℝ, N ≤ X → |F X - X/2| ≤ C * X / (Real.log (Real.log X))^(1/40 : ℝ)) ∧ Filter.Tendsto (fun X => F X / X) Filter.atTop (nhds (1/2))) := by
  classical
  let v := fun n : ℕ => n + n.primeFactors.card
  let F := fun X : ℝ => ((((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter (fun t => t.1 < t.2 ∧ v t.1 = v t.2)).card : ℝ)
  change (∃ C N : ℝ, 0 < C ∧ ∀ X : ℝ, N ≤ X → |F X - X/2| ≤ C * X / (Real.log (Real.log X))^(1/40 : ℝ)) ∧
    Filter.Tendsto (fun X => F X / X) Filter.atTop (nhds (1/2))
  have hF : F = fun X : ℝ => (EPSCollision.F X : ℝ) := by
    funext X
    simp only [F, v, EPSCollision.F, EPSCollision.collisions, EPSCollision.pairs, EPSCollision.omega]
    rfl
  constructor
  · obtain ⟨C, hC, hRate⟩ := EPSCollision.collision_asymptotic
    rw [Filter.eventually_atTop] at hRate
    obtain ⟨N, hN⟩ := hRate
    exact ⟨C, N, hC, fun X hX => by simpa only [hF] using hN X hX⟩
  · simpa only [hF] using EPSCollision.collision_limit
