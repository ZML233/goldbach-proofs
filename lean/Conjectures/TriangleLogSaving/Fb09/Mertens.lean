import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

noncomputable section

namespace Fb09

open scoped Classical

theorem abel_sum_Ioc (a b : ℕ) (hab : a ≤ b) (c f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc a b, c n * f n =
      (∑ n ∈ Finset.Ioc a b, c n) * f b -
        ∑ k ∈ Finset.Ico a b, (∑ n ∈ Finset.Ioc a k, c n) * (f (k + 1) - f k) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, Finset.sum_Ioc_succ_top hm, Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_Ico_sub_succ (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_Ico_succ_eq_sum_Ioc (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, f (k + 1) = ∑ n ∈ Finset.Ioc a b, f n := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ioc_succ_top hm, ih]

private lemma sum_Ico_eq_sum_Ioc_add_sub (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, f k = (∑ n ∈ Finset.Ioc a b, f n) + f a - f b := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ioc_succ_top hm, ih]
    ring

private lemma sum_Ico_mul_sub_succ (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (k : ℝ) * (f k - f (k + 1)) =
      (a : ℝ) * f a - (b : ℝ) * f b + ∑ n ∈ Finset.Ioc a b, f n := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ioc_succ_top hm, ih]
    push_cast
    ring

private lemma mvt_antitone_bounds {G g : ℝ → ℝ} {L R u v : ℝ}
    (hderiv : ∀ x ∈ Set.Icc L R, HasDerivAt G (g x) x)
    (hanti : AntitoneOn g (Set.Icc L R))
    (hu : L ≤ u) (huv : u ≤ v) (hv : v ≤ R) :
    g v * (v - u) ≤ G v - G u ∧ G v - G u ≤ g u * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hsub : Set.Icc u v ⊆ Set.Icc L R := fun x hx => ⟨le_trans hu hx.1, le_trans hx.2 hv⟩
    have hcont : ContinuousOn G (Set.Icc u v) := fun x hx =>
      (hderiv x (hsub hx)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo u v, HasDerivAt G (g x) x := fun x hx =>
      hderiv x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    rcases exists_hasDerivAt_eq_slope G g hlt hcont hd with ⟨ξ, hξ, hslope⟩
    have hvu : 0 < v - u := sub_pos.mpr hlt
    have hEq : G v - G u = g ξ * (v - u) := by
      have hne : v - u ≠ 0 := ne_of_gt hvu
      rw [hslope, div_mul_cancel₀ _ hne]
    have hξmem : ξ ∈ Set.Icc L R := hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have humem : u ∈ Set.Icc L R := ⟨hu, le_trans huv hv⟩
    have hvmem : v ∈ Set.Icc L R := ⟨le_trans hu huv, hv⟩
    have hlo : g v ≤ g ξ := hanti hξmem hvmem (le_of_lt hξ.2)
    have hhi : g ξ ≤ g u := hanti humem hξmem (le_of_lt hξ.1)
    rw [hEq]
    exact ⟨mul_le_mul_of_nonneg_right hlo (le_of_lt hvu),
      mul_le_mul_of_nonneg_right hhi (le_of_lt hvu)⟩

private lemma sum_Ioc_antitone_approx {G g : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt G (g x) x)
    (hanti : AntitoneOn g (Set.Icc (a : ℝ) (b : ℝ)))
    (hnonneg : 0 ≤ g (b : ℝ)) :
    (∑ n ∈ Finset.Ioc a b, g (n : ℝ)) ≤ G (b : ℝ) - G (a : ℝ) ∧
      G (b : ℝ) - G (a : ℝ) - g (a : ℝ) ≤ ∑ n ∈ Finset.Ioc a b, g (n : ℝ) := by
  have hstep : ∀ k ∈ Finset.Ico a b,
      g (((k + 1 : ℕ) : ℝ)) ≤ G (((k + 1 : ℕ) : ℝ)) - G (k : ℝ) ∧
        G (((k + 1 : ℕ) : ℝ)) - G (k : ℝ) ≤ g (k : ℝ) := by
    intro k hk
    have hka : a ≤ k := (Finset.mem_Ico.mp hk).1
    have hkb : k + 1 ≤ b := (Finset.mem_Ico.mp hk).2
    have hmvt := mvt_antitone_bounds hderiv hanti
      (Nat.cast_le.mpr hka)
      (by push_cast; linarith)
      (Nat.cast_le.mpr hkb)
    have hdiff : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by
      push_cast
      ring
    rw [hdiff, mul_one, mul_one] at hmvt
    exact hmvt
  have hupper : ∑ n ∈ Finset.Ioc a b, g (n : ℝ) ≤ G (b : ℝ) - G (a : ℝ) := by
    calc ∑ n ∈ Finset.Ioc a b, g (n : ℝ)
        = ∑ k ∈ Finset.Ico a b, g (((k + 1 : ℕ) : ℝ)) := (sum_Ico_succ_eq_sum_Ioc a b hab _).symm
      _ ≤ ∑ k ∈ Finset.Ico a b, (G (((k + 1 : ℕ) : ℝ)) - G (k : ℝ)) :=
          Finset.sum_le_sum fun k hk => (hstep k hk).1
      _ = G (b : ℝ) - G (a : ℝ) := sum_Ico_sub_succ a b hab (fun k => G (k : ℝ))
  have hlower : G (b : ℝ) - G (a : ℝ) - g (a : ℝ) ≤ ∑ n ∈ Finset.Ioc a b, g (n : ℝ) := by
    have h1 : G (b : ℝ) - G (a : ℝ) ≤ ∑ k ∈ Finset.Ico a b, g (k : ℝ) := by
      calc G (b : ℝ) - G (a : ℝ)
          = ∑ k ∈ Finset.Ico a b, (G (((k + 1 : ℕ) : ℝ)) - G (k : ℝ)) :=
            (sum_Ico_sub_succ a b hab (fun k => G (k : ℝ))).symm
        _ ≤ ∑ k ∈ Finset.Ico a b, g (k : ℝ) :=
            Finset.sum_le_sum fun k hk => (hstep k hk).2
    rw [sum_Ico_eq_sum_Ioc_add_sub a b hab (fun k => g (k : ℝ))] at h1
    linarith only [h1, hnonneg]
  exact ⟨hupper, hlower⟩

private def primeLog (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

private def thetaErr (k : ℕ) : ℝ :=
  Chebyshev.theta (k : ℝ) - (k : ℝ)

private lemma sum_Ioc_zero_primeLog (k : ℕ) :
    ∑ n ∈ Finset.Ioc 0 k, primeLog n = Chebyshev.theta (k : ℝ) := by
  change ∑ n ∈ Finset.Ioc 0 k, (if Nat.Prime n then Real.log (n : ℝ) else 0) =
    ∑ p ∈ (Finset.Ioc 0 ⌊(k : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ)
  rw [Nat.floor_natCast, Finset.sum_filter]

private lemma sum_Ioc_primeLog (a k : ℕ) (hak : a ≤ k) :
    ∑ n ∈ Finset.Ioc a k, primeLog n = Chebyshev.theta (k : ℝ) - Chebyshev.theta (a : ℝ) := by
  have hcon := Finset.sum_Ioc_consecutive primeLog (Nat.zero_le a) hak
  rw [sum_Ioc_zero_primeLog a, sum_Ioc_zero_primeLog k] at hcon
  linarith only [hcon]

private lemma sum_Ioc_primeLog_sub_one (a k : ℕ) (hak : a ≤ k) :
    ∑ n ∈ Finset.Ioc a k, (primeLog n - 1) = thetaErr k - thetaErr a := by
  rw [Finset.sum_sub_distrib, sum_Ioc_primeLog a k hak, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one, Nat.cast_sub hak]
  unfold thetaErr
  ring

private lemma abel_sum_primeLog_sub (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc a b, primeLog n * f n - ∑ n ∈ Finset.Ioc a b, f n =
      thetaErr b * f b - thetaErr a * f a -
        ∑ k ∈ Finset.Ico a b, thetaErr k * (f (k + 1) - f k) := by
  have h1 : ∑ n ∈ Finset.Ioc a b, primeLog n * f n - ∑ n ∈ Finset.Ioc a b, f n =
      ∑ n ∈ Finset.Ioc a b, (primeLog n - 1) * f n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [h1, abel_sum_Ioc a b hab (fun n => primeLog n - 1) f, sum_Ioc_primeLog_sub_one a b hab]
  have hsum : ∑ k ∈ Finset.Ico a b, (∑ n ∈ Finset.Ioc a k, (primeLog n - 1)) * (f (k + 1) - f k) =
      ∑ k ∈ Finset.Ico a b, thetaErr k * (f (k + 1) - f k) -
        thetaErr a * (f b - f a) := by
    have hcong : ∑ k ∈ Finset.Ico a b,
        (∑ n ∈ Finset.Ioc a k, (primeLog n - 1)) * (f (k + 1) - f k) =
        ∑ k ∈ Finset.Ico a b, (thetaErr k * (f (k + 1) - f k) -
          thetaErr a * (f (k + 1) - f k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [sum_Ioc_primeLog_sub_one a k (Finset.mem_Ico.mp hk).1]
      ring
    rw [hcong, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_sub_succ a b hab f]
  rw [hsum]
  ring

private lemma abs_abel_sum_primeLog_sub_le (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    |∑ n ∈ Finset.Ioc a b, primeLog n * f n - ∑ n ∈ Finset.Ioc a b, f n| ≤
      |thetaErr b| * |f b| + |thetaErr a| * |f a| +
        ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k| := by
  rw [abel_sum_primeLog_sub a b hab f]
  have h1 : |thetaErr b * f b - thetaErr a * f a -
      ∑ k ∈ Finset.Ico a b, thetaErr k * (f (k + 1) - f k)| ≤
      |thetaErr b * f b - thetaErr a * f a| +
        |∑ k ∈ Finset.Ico a b, thetaErr k * (f (k + 1) - f k)| :=
    abs_sub _ _
  have h2 : |thetaErr b * f b - thetaErr a * f a| ≤
      |thetaErr b * f b| + |thetaErr a * f a| :=
    abs_sub _ _
  have h3 : |∑ k ∈ Finset.Ico a b, thetaErr k * (f (k + 1) - f k)| ≤
      ∑ k ∈ Finset.Ico a b, |thetaErr k * (f (k + 1) - f k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h4 : ∑ k ∈ Finset.Ico a b, |thetaErr k * (f (k + 1) - f k)| =
      ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k| := by
    refine Finset.sum_congr rfl fun k _ => abs_mul _ _
  rw [abs_mul, abs_mul] at h2
  rw [h4] at h3
  linarith only [h1, h2, h3]

private lemma exists_thetaErr_div_log_bound :
    ∃ C > 0, ∀ k : ℕ, 2 ≤ k → |thetaErr k| ≤ C * (k : ℝ) / Real.log (k : ℝ) := by
  rcases LixiangAnalyticNumberTheory.PrimeDistribution.abs_theta_sub_id_le_exp with
    ⟨C₀, hC₀, c₀, hc₀, hbound⟩
  refine ⟨2 * C₀ / c₀ ^ 2, by positivity, ?_⟩
  intro k hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by linarith only [hk2]
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hu : 0 ≤ c₀ * Real.sqrt (Real.log (k : ℝ)) := by positivity
  have hexp_ge : (c₀ * Real.sqrt (Real.log (k : ℝ))) ^ 2 / (Nat.factorial 2 : ℝ) ≤
      Real.exp (c₀ * Real.sqrt (Real.log (k : ℝ))) :=
    Real.pow_div_factorial_le_exp _ hu 2
  have hsq : (c₀ * Real.sqrt (Real.log (k : ℝ))) ^ 2 / (Nat.factorial 2 : ℝ) =
      c₀ ^ 2 * Real.log (k : ℝ) / 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hlog)]
    norm_num [Nat.factorial]
  rw [hsq] at hexp_ge
  have hpos_lhs : 0 < c₀ ^ 2 * Real.log (k : ℝ) / 2 := by positivity
  have hexp_inv : Real.exp (-(c₀ * Real.sqrt (Real.log (k : ℝ)))) ≤
      2 / (c₀ ^ 2 * Real.log (k : ℝ)) := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ hpos_lhs hexp_ge
    simpa [inv_div] using hinv
  have htheta : |thetaErr k| ≤ C₀ * (k : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (k : ℝ))) :=
    hbound (k : ℝ) hk2
  have hneg : -c₀ * Real.sqrt (Real.log (k : ℝ)) = -(c₀ * Real.sqrt (Real.log (k : ℝ))) := by
    ring
  rw [hneg] at htheta
  have hmul : C₀ * (k : ℝ) * Real.exp (-(c₀ * Real.sqrt (Real.log (k : ℝ)))) ≤
      C₀ * (k : ℝ) * (2 / (c₀ ^ 2 * Real.log (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_inv (by positivity)
  have heq : C₀ * (k : ℝ) * (2 / (c₀ ^ 2 * Real.log (k : ℝ))) =
      2 * C₀ / c₀ ^ 2 * (k : ℝ) / Real.log (k : ℝ) := by
    field_simp
  exact le_trans htheta (heq ▸ hmul)

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by linarith only [Real.exp_one_lt_d9, hx]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

private lemma hasDerivAt_log_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith only [hx])
  have hlog0 : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have h := (Real.hasDerivAt_log hx0).log hlog0
  convert h using 1
  field_simp

private lemma hasDerivAt_neg_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => -(1 / Real.log t)) (1 / (x * (Real.log x) ^ 2)) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith only [hx])
  have hlog0 : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have h1 : HasDerivAt (fun t => (Real.log t)⁻¹) (-(x⁻¹) / (Real.log x) ^ 2) x :=
    (Real.hasDerivAt_log hx0).inv hlog0
  have h2 := h1.neg
  have hfn : (fun t => -(1 / Real.log t)) = (fun t => -(Real.log t)⁻¹) := by
    ext t
    simp [one_div]
  rw [hfn]
  convert h2 using 1
  field_simp

private lemma antitoneOn_inv_mul_log {L R : ℝ} (hL : 1 < L) :
    AntitoneOn (fun t => 1 / (t * Real.log t)) (Set.Icc L R) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hL hx.1
  have hx0 : 0 < x := by linarith only [hx1]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hprod : x * Real.log x ≤ y * Real.log y :=
    mul_le_mul hxy hlogxy (le_of_lt hlogx) (by linarith only [hx0, hxy])
  exact one_div_le_one_div_of_le (mul_pos hx0 hlogx) hprod

private lemma antitoneOn_inv_mul_log_sq {L R : ℝ} (hL : 1 < L) :
    AntitoneOn (fun t => 1 / (t * (Real.log t) ^ 2)) (Set.Icc L R) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hL hx.1
  have hx0 : 0 < x := by linarith only [hx1]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hsq : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 :=
    sq_le_sq' (by linarith only [hlogx, hlogxy]) hlogxy
  have hprod : x * (Real.log x) ^ 2 ≤ y * (Real.log y) ^ 2 :=
    mul_le_mul hxy hsq (sq_nonneg _) (by linarith only [hx0, hxy])
  exact one_div_le_one_div_of_le (mul_pos hx0 (sq_pos_of_pos hlogx)) hprod

private lemma inv_mul_log_diff_le {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ∧
      1 / ((k : ℝ) * Real.log (k : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hk3]
  have hk1_gt : (1 : ℝ) < (k : ℝ) := by linarith only [hk3]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlogk : 1 ≤ Real.log (k : ℝ) := one_le_log_of_three_le hk3
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk]
  have hlogk1 : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    one_le_log_of_three_le (by push_cast; linarith only [hk3])
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith only [hlogk1]
  have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hkle
  have hnonneg : 0 ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) -
      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    have hprod : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul hkle hlog_le (le_of_lt hlogk_pos) (le_of_lt hk1_pos)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hk0 hlogk_pos) hprod)
  have hlog_diff : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
    have hdiv : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
      (Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk0)).symm
    rw [hdiv]
    have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk0)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hk0)
    have hsimp : (k : ℝ) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) - 1) = 1 := by
      push_cast
      field_simp
      ring
    linarith only [hmul, hsimp]
  have hnum : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have heq : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) =
        Real.log ((k + 1 : ℕ) : ℝ) +
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      push_cast
      ring
    linarith only [heq, hlog_diff, hlogk1]
  have hden : 0 < (k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
    positivity
  have hupper : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
    have h1 : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
          ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      field_simp
    have h2 : (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
        ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
        2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
      field_simp
    rw [h1, ← h2]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
  exact ⟨hnonneg, hupper⟩

private lemma sum_Ico_inv_mul_log_sq_le (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤ 4 := by
  have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) < (a : ℝ) := by linarith only [ha3]
  have hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun t => -(1 / Real.log t)) (1 / (x * (Real.log x) ^ 2)) x := fun x hx =>
    hasDerivAt_neg_inv_log (lt_of_lt_of_le ha1 hx.1)
  have hanti : AntitoneOn (fun t => 1 / (t * (Real.log t) ^ 2)) (Set.Icc (a : ℝ) (b : ℝ)) :=
    antitoneOn_inv_mul_log_sq ha1
  have hterm : ∀ k ∈ Finset.Ico a b,
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
        4 * (-(1 / Real.log (((k + 1 : ℕ) : ℝ))) - -(1 / Real.log (k : ℝ))) := by
    intro k hk
    have hka : a ≤ k := (Finset.mem_Ico.mp hk).1
    have hkb : k + 1 ≤ b := (Finset.mem_Ico.mp hk).2
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans ha hka)
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hk3]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [one_le_log_of_three_le hk3]
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by
      linarith only [one_le_log_of_three_le (by push_cast; linarith only [hk3] : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    have hsq_le : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      push_cast
      nlinarith only [hk3]
    have hlog_twice : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      calc Real.log ((k + 1 : ℕ) : ℝ)
          ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hk1_pos hsq_le
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have hsq_log : (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (k : ℝ)) ^ 2 := by
      nlinarith only [hlog_twice, hlogk_pos, hlogk1_pos]
    have hcomp : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
        4 * (1 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2)) := by
      have h1 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) =
          4 / (((k + 1 : ℕ) : ℝ) * (4 * (Real.log (k : ℝ)) ^ 2)) := by
        field_simp
      have h2 : 4 * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2)) =
          4 / (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2) := by
        ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hk1_pos (sq_pos_of_pos hlogk1_pos))
        (mul_le_mul_of_nonneg_left hsq_log (le_of_lt hk1_pos))
    have hmvt := (mvt_antitone_bounds hderiv hanti
      (Nat.cast_le.mpr hka)
      (by push_cast; linarith)
      (Nat.cast_le.mpr hkb)).1
    have hdiff : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by
      push_cast
      ring
    rw [hdiff, mul_one] at hmvt
    linarith only [hcomp, hmvt]
  have hsum : ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
      4 * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) := by
    calc ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2)
        ≤ ∑ k ∈ Finset.Ico a b,
            4 * (-(1 / Real.log (((k + 1 : ℕ) : ℝ))) - -(1 / Real.log (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = 4 * ∑ k ∈ Finset.Ico a b,
            (-(1 / Real.log (((k + 1 : ℕ) : ℝ))) - -(1 / Real.log (k : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * (-(1 / Real.log (b : ℝ)) - -(1 / Real.log (a : ℝ))) := by
          rw [sum_Ico_sub_succ a b hab (fun k => -(1 / Real.log (k : ℝ)))]
      _ = 4 * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) := by ring
  have hloga : 1 ≤ Real.log (a : ℝ) := one_le_log_of_three_le ha3
  have hlogb : 0 < Real.log (b : ℝ) := by
    have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
    linarith only [one_le_log_of_three_le hb3]
  have hinv_a : 1 / Real.log (a : ℝ) ≤ 1 := div_le_one_of_le₀ hloga (by linarith only [hloga])
  have hinv_b : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
  linarith only [hsum, hinv_a, hinv_b]

private lemma sum_inv_primes_eq_sum_primeLog (a b : ℕ) (ha : 3 ≤ a) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Ioc a b, primeLog n * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold primeLog
  split_ifs with hp
  · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
      have : a < n := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast (by omega : 3 ≤ n)
    have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (by linarith only [one_le_log_of_three_le hn3])
    field_simp
  · simp

private lemma sum_inv_primes_abs_sub :
    ∃ C > 0, ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ C := by
  rcases exists_thetaErr_div_log_bound with ⟨C₁, hC₁, hErr⟩
  refine ⟨10 * C₁ + 1, by positivity, ?_⟩
  intro a b ha hab
  have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have ha1 : (1 : ℝ) < (a : ℝ) := by linarith only [ha3]
  have hloga : 1 ≤ Real.log (a : ℝ) := one_le_log_of_three_le ha3
  have hlogb : 1 ≤ Real.log (b : ℝ) := one_le_log_of_three_le hb3
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hlog_eq : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
    Real.log_div (ne_of_gt (by linarith only [hlogb])) (ne_of_gt (by linarith only [hloga]))
  have happrox := sum_Ioc_antitone_approx hab
    (fun x hx => hasDerivAt_log_log (lt_of_lt_of_le ha1 hx.1))
    (antitoneOn_inv_mul_log ha1)
    (by positivity)
  have hfa_le : 1 / ((a : ℝ) * Real.log (a : ℝ)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) := by nlinarith only [ha3, hloga]
    exact div_le_one_of_le₀ h1 (by linarith only [h1])
  have hriem : |∑ n ∈ Finset.Ioc a b, f n - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 1 := by
    rw [hlog_eq, abs_le]
    constructor <;> linarith only [happrox.1, happrox.2, hfa_le]
  have habel := abs_abel_sum_primeLog_sub_le a b hab f
  have hbd_b : |thetaErr b| * |f b| ≤ C₁ := by
    have hb2 : 2 ≤ b := by omega
    have h1 := hErr b hb2
    have hfb : |f b| = 1 / ((b : ℝ) * Real.log (b : ℝ)) := abs_of_nonneg (by positivity)
    rw [hfb]
    have hmul : |thetaErr b| * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
        (C₁ * (b : ℝ) / Real.log (b : ℝ)) * (1 / ((b : ℝ) * Real.log (b : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsimp : (C₁ * (b : ℝ) / Real.log (b : ℝ)) * (1 / ((b : ℝ) * Real.log (b : ℝ))) =
        C₁ / (Real.log (b : ℝ)) ^ 2 := by
      have hb0 : (b : ℝ) ≠ 0 := by linarith only [hb3]
      field_simp
    have hsq : 1 ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb]
    have hdiv : C₁ / (Real.log (b : ℝ)) ^ 2 ≤ C₁ :=
      div_le_self (le_of_lt hC₁) hsq
    linarith only [hmul, hsimp, hdiv]
  have hbd_a : |thetaErr a| * |f a| ≤ C₁ := by
    have ha2 : 2 ≤ a := by omega
    have h1 := hErr a ha2
    have hfa : |f a| = 1 / ((a : ℝ) * Real.log (a : ℝ)) := abs_of_nonneg (by positivity)
    rw [hfa]
    have hmul : |thetaErr a| * (1 / ((a : ℝ) * Real.log (a : ℝ))) ≤
        (C₁ * (a : ℝ) / Real.log (a : ℝ)) * (1 / ((a : ℝ) * Real.log (a : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsimp : (C₁ * (a : ℝ) / Real.log (a : ℝ)) * (1 / ((a : ℝ) * Real.log (a : ℝ))) =
        C₁ / (Real.log (a : ℝ)) ^ 2 := by
      have ha0 : (a : ℝ) ≠ 0 := by linarith only [ha3]
      field_simp
    have hsq : 1 ≤ (Real.log (a : ℝ)) ^ 2 := by nlinarith only [hloga]
    have hdiv : C₁ / (Real.log (a : ℝ)) ^ 2 ≤ C₁ :=
      div_le_self (le_of_lt hC₁) hsq
    linarith only [hmul, hsimp, hdiv]
  have hsum_err : ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k| ≤ 8 * C₁ := by
    have hterm : ∀ k ∈ Finset.Ico a b,
        |thetaErr k| * |f (k + 1) - f k| ≤
          (2 * C₁) * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
      intro k hk
      have hk3 : 3 ≤ k := le_trans ha (Finset.mem_Ico.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hdiff := inv_mul_log_diff_le hk3
      have habs : |f (k + 1) - f k| = f k - f (k + 1) := by
        rw [abs_sub_comm, abs_of_nonneg hdiff.1]
      rw [habs]
      have hmul : |thetaErr k| * (f k - f (k + 1)) ≤
          (C₁ * (k : ℝ) / Real.log (k : ℝ)) *
            (2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ))) :=
        mul_le_mul (hErr k hk2) hdiff.2 hdiff.1 (by positivity)
      have hsimp : (C₁ * (k : ℝ) / Real.log (k : ℝ)) *
          (2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ))) =
          (2 * C₁) * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
        have hk0 : (k : ℝ) ≠ 0 := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          linarith only [this]
        field_simp
      linarith only [hmul, hsimp]
    calc ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k|
        ≤ ∑ k ∈ Finset.Ico a b,
            (2 * C₁) * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (2 * C₁) * ∑ k ∈ Finset.Ico a b,
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C₁) * 4 :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_log_sq_le a b ha hab) (by positivity)
      _ = 8 * C₁ := by ring
  rw [sum_inv_primes_eq_sum_primeLog a b ha]
  have htri : |∑ n ∈ Finset.Ioc a b, primeLog n * f n -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤
      |∑ n ∈ Finset.Ioc a b, primeLog n * f n - ∑ n ∈ Finset.Ioc a b, f n| +
        |∑ n ∈ Finset.Ioc a b, f n - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| := by
    have hsplit : ∑ n ∈ Finset.Ioc a b, primeLog n * f n -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
        (∑ n ∈ Finset.Ioc a b, primeLog n * f n - ∑ n ∈ Finset.Ioc a b, f n) +
          (∑ n ∈ Finset.Ioc a b, f n - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith only [htri, habel, hbd_b, hbd_a, hsum_err, hriem]

theorem sum_inv_primes_lower :
    ∃ C > 0, ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      Real.log (Real.log b / Real.log a) - C ≤
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p := by
  rcases sum_inv_primes_abs_sub with ⟨C, hC, h⟩
  refine ⟨C, hC, fun a b ha hab => ?_⟩
  have habs := abs_le.mp (h a b ha hab)
  linarith only [habs.1]

theorem sum_inv_primes_upper :
    ∃ C > 0, ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log b / Real.log a) + C := by
  rcases sum_inv_primes_abs_sub with ⟨C, hC, h⟩
  refine ⟨C, hC, fun a b ha hab => ?_⟩
  have habs := abs_le.mp (h a b ha hab)
  linarith only [habs.2]

private def weightG (L t : ℝ) : ℝ :=
  Real.log (Real.log t) - Real.log (L - Real.log t)

private def weightg (L t : ℝ) : ℝ :=
  L / (t * Real.log t * (L - Real.log t))

private lemma hasDerivAt_weightG {L x : ℝ} (hx1 : 1 < x) (hxL : Real.log x < L) :
    HasDerivAt (weightG L) (weightg L x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith only [hx1])
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hsub : 0 < L - Real.log x := sub_pos.mpr hxL
  have h1 : HasDerivAt (fun t => Real.log (Real.log t)) (x⁻¹ / Real.log x) x :=
    (Real.hasDerivAt_log hx0).log (ne_of_gt hlogx)
  have h2 : HasDerivAt (fun t => L - Real.log t) (-x⁻¹) x := by
    convert (hasDerivAt_const x L).sub (Real.hasDerivAt_log hx0) using 1
    ring
  have h3 : HasDerivAt (fun t => Real.log (L - Real.log t)) ((-x⁻¹) / (L - Real.log x)) x :=
    h2.log (ne_of_gt hsub)
  have h4 := h1.sub h3
  unfold weightG weightg
  convert h4 using 1
  have hlogx_ne : Real.log x ≠ 0 := ne_of_gt hlogx
  have hsub_ne : L - Real.log x ≠ 0 := ne_of_gt hsub
  field_simp
  ring

private lemma antitoneOn_weightg {L a b : ℝ} (hL : 0 < L) (ha : 1 < a)
    (hb : ∀ x ∈ Set.Icc a b, Real.log x ≤ L / 2) :
    AntitoneOn (weightg L) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
  have hx0 : 0 < x := by linarith only [hx1]
  have hy0 : 0 < y := by linarith only [hx0, hxy]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hlogx_hi : Real.log x ≤ L / 2 := hb x hx
  have hlogy_hi : Real.log y ≤ L / 2 := hb y hy
  have hsubx : 0 < L - Real.log x := by linarith only [hL, hlogx_hi]
  have hquad : Real.log x * (L - Real.log x) ≤ Real.log y * (L - Real.log y) := by
    nlinarith only [hlogxy, hlogx_hi, hlogy_hi]
  have hprod : x * Real.log x * (L - Real.log x) ≤ y * Real.log y * (L - Real.log y) := by
    have hmul := mul_le_mul hxy hquad (mul_nonneg (le_of_lt hlogx) (le_of_lt hsubx)) (le_of_lt hy0)
    linarith only [hmul]
  have hdenx : 0 < x * Real.log x * (L - Real.log x) := by positivity
  unfold weightg
  exact div_le_div_of_nonneg_left (le_of_lt hL) hdenx hprod

private lemma weightg_le_sixteen_div {L t : ℝ} (hL : 0 < L) (ht0 : 0 < t)
    (htlo : L / 8 ≤ Real.log t) (hthi : Real.log t ≤ L / 2) :
    weightg L t ≤ 16 / (t * L) := by
  have hsub : L / 2 ≤ L - Real.log t := by linarith only [hthi]
  have hden_lo : t * (L / 8) * (L / 2) ≤ t * Real.log t * (L - Real.log t) := by
    have h1 : (L / 8) * (L / 2) ≤ Real.log t * (L - Real.log t) :=
      mul_le_mul htlo hsub (by positivity) (by linarith only [hL, htlo])
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt ht0)
    linarith only [h2]
  have hpos : 0 < t * (L / 8) * (L / 2) := by positivity
  have hdiv := div_le_div_of_nonneg_left (le_of_lt hL) hpos hden_lo
  have heq : L / (t * (L / 8) * (L / 2)) = 16 / (t * L) := by
    field_simp
    ring
  unfold weightg
  linarith only [hdiv, heq]

private lemma weightG_sub_le_log_eight {L a b : ℝ} (hL : 0 < L)
    (halo : L / 8 ≤ Real.log a) (haL : Real.log a < L)
    (hb0 : 0 < Real.log b) (hbhi : Real.log b ≤ L / 2) :
    weightG L b - weightG L a ≤ Real.log 8 := by
  have hGb : weightG L b ≤ 0 := by
    unfold weightG
    have hle : Real.log b ≤ L - Real.log b := by linarith only [hbhi]
    have hlog := Real.log_le_log hb0 hle
    linarith only [hlog]
  have hGa : -Real.log 8 ≤ weightG L a := by
    unfold weightG
    have h1 : Real.log (L / 8) ≤ Real.log (Real.log a) :=
      Real.log_le_log (by positivity) halo
    have h2 : Real.log (L - Real.log a) ≤ Real.log L :=
      Real.log_le_log (sub_pos.mpr haL) (by linarith only [hL, halo])
    have hdiv : Real.log (L / 8) = Real.log L - Real.log 8 :=
      Real.log_div (ne_of_gt hL) (by norm_num)
    linarith only [h1, h2, hdiv]
  linarith only [hGb, hGa]

private lemma weightG_rpow_sub (α β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    weightG (Real.log (n : ℝ)) ((n : ℝ) ^ β) - weightG (Real.log (n : ℝ)) ((n : ℝ) ^ α) =
      Real.log ((β / (1 - β)) / (α / (1 - α))) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn2]
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn2])
  have hLne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hL
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hGb : weightG (Real.log (n : ℝ)) ((n : ℝ) ^ β) = Real.log (β / (1 - β)) := by
    unfold weightG
    rw [Real.log_rpow hn0]
    have hsub : Real.log (n : ℝ) - β * Real.log (n : ℝ) = (1 - β) * Real.log (n : ℝ) := by ring
    rw [hsub, Real.log_mul (ne_of_gt hβ) hLne, Real.log_mul (ne_of_gt h1b) hLne,
      Real.log_div (ne_of_gt hβ) (ne_of_gt h1b)]
    ring
  have hGa : weightG (Real.log (n : ℝ)) ((n : ℝ) ^ α) = Real.log (α / (1 - α)) := by
    unfold weightG
    rw [Real.log_rpow hn0]
    have hsub : Real.log (n : ℝ) - α * Real.log (n : ℝ) = (1 - α) * Real.log (n : ℝ) := by ring
    rw [hsub, Real.log_mul (ne_of_gt hα) hLne, Real.log_mul (ne_of_gt h1a) hLne,
      Real.log_div (ne_of_gt hα) (ne_of_gt h1a)]
    ring
  rw [hGb, hGa, Real.log_div (ne_of_gt (div_pos hβ h1b)) (ne_of_gt (div_pos hα h1a))]

private lemma sum_weighted_primes_eq_sum_primeLog {n a b : ℕ} (ha : 3 ≤ a)
    (hb : b < n) :
    (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) * Real.log (n : ℝ) =
      ∑ m ∈ Finset.Ioc a b, primeLog m * weightg (Real.log (n : ℝ)) (m : ℝ) := by
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold primeLog weightg
  split_ifs with hp
  · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
      have : a < m := (Finset.mem_Ioc.mp hm).1
      exact_mod_cast (by omega : 3 ≤ m)
    have hmn : (m : ℝ) < (n : ℝ) := by
      have : m ≤ b := (Finset.mem_Ioc.mp hm).2
      exact_mod_cast (lt_of_le_of_lt this hb)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hm3, hmn]
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith only [hm3]
    have hlogm : Real.log (m : ℝ) ≠ 0 := ne_of_gt (by linarith only [one_le_log_of_three_le hm3])
    rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hm0)]
    field_simp
  · simp

private lemma weighted_log_bound_of_hyp (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hErr : ∀ k : ℕ, 2 ≤ k → |thetaErr k| ≤ C₁ * (k : ℝ) / Real.log (k : ℝ))
    (α β : ℝ) (hα : 1 / 4 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    {n : ℕ} (hn : 3 ≤ n)
    (ha3 : 3 ≤ ⌊(n : ℝ) ^ α⌋₊)
    (hab : ⌊(n : ℝ) ^ α⌋₊ ≤ ⌊(n : ℝ) ^ β⌋₊)
    (ha_lo : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ))
    (hb_hi : ((⌊(n : ℝ) ^ β⌋₊ : ℝ) + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 2)) :
    |(∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ β⌋₊).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) * Real.log (n : ℝ) -
      Real.log ((β / (1 - β)) / (α / (1 - α)))| ≤
      (8 * C₁ * (48 + Real.log 8) + 32) / Real.log (n : ℝ) := by
  set a : ℕ := ⌊(n : ℝ) ^ α⌋₊
  set b : ℕ := ⌊(n : ℝ) ^ β⌋₊
  set L : ℝ := Real.log (n : ℝ)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn3]
  have hL1 : 1 ≤ L := one_le_log_of_three_le hn3
  have hL0 : 0 < L := by linarith only [hL1]
  have ha3R : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
  have ha1R : (1 : ℝ) < (a : ℝ) := by linarith only [ha3R]
  have ha0R : (0 : ℝ) < (a : ℝ) := by linarith only [ha3R]
  have hb0R : (0 : ℝ) < (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith only [ha0R, this]
  have hlog_x_bounds : ∀ x ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1),
      L / 8 ≤ Real.log x ∧ Real.log x ≤ L / 2 := by
    intro x hx
    have hlo : L / 8 ≤ Real.log x := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ x := le_trans ha_lo hx.1
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) h1
      rw [Real.log_rpow hn0] at h2
      linarith only [h2]
    have hhi : Real.log x ≤ L / 2 := by
      have h1 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := le_trans hx.2 hb_hi
      have h2 := Real.log_le_log (by linarith only [ha0R, hx.1]) h1
      rw [Real.log_rpow hn0] at h2
      linarith only [h2]
    exact ⟨hlo, hhi⟩
  have hderiv : ∀ x ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1),
      HasDerivAt (weightG L) (weightg L x) x := by
    intro x hx
    have hhi := (hlog_x_bounds x hx).2
    exact hasDerivAt_weightG (lt_of_lt_of_le ha1R hx.1) (by linarith only [hL0, hhi])
  have hanti : AntitoneOn (weightg L) (Set.Icc (a : ℝ) ((b : ℝ) + 1)) :=
    antitoneOn_weightg hL0 ha1R (fun x hx => (hlog_x_bounds x hx).2)
  have hsub_ab : Set.Icc (a : ℝ) (b : ℝ) ⊆ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
    fun x hx => ⟨hx.1, by linarith only [hx.2]⟩
  have ha_mem : (a : ℝ) ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
    ⟨le_rfl, by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith only [this]⟩
  have hb_mem : (b : ℝ) ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
    ⟨Nat.cast_le.mpr hab, by linarith⟩
  have hloga_lo : L / 8 ≤ Real.log (a : ℝ) := (hlog_x_bounds (a : ℝ) ha_mem).1
  have hloga_hi : Real.log (a : ℝ) ≤ L / 2 := (hlog_x_bounds (a : ℝ) ha_mem).2
  have hlogb_lo : L / 8 ≤ Real.log (b : ℝ) := (hlog_x_bounds (b : ℝ) hb_mem).1
  have hlogb_hi : Real.log (b : ℝ) ≤ L / 2 := (hlog_x_bounds (b : ℝ) hb_mem).2
  have hga_le : weightg L (a : ℝ) ≤ 16 / ((a : ℝ) * L) :=
    weightg_le_sixteen_div hL0 ha0R hloga_lo hloga_hi
  have hgb_le : weightg L (b : ℝ) ≤ 16 / ((b : ℝ) * L) :=
    weightg_le_sixteen_div hL0 hb0R hlogb_lo hlogb_hi
  have hga_div : weightg L (a : ℝ) ≤ 16 / L := by
    have h1 : 16 / ((a : ℝ) * L) ≤ 16 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by nlinarith only [ha3R, hL0])
    linarith only [hga_le, h1]
  have hga_nonneg : 0 ≤ weightg L (a : ℝ) := by
    unfold weightg
    have : 0 < L - Real.log (a : ℝ) := by linarith only [hL0, hloga_hi]
    have : 0 < Real.log (a : ℝ) := by linarith only [hL0, hloga_lo]
    positivity
  have hgb_nonneg : 0 ≤ weightg L (b : ℝ) := by
    unfold weightg
    have : 0 < L - Real.log (b : ℝ) := by linarith only [hL0, hlogb_hi]
    have : 0 < Real.log (b : ℝ) := by linarith only [hL0, hlogb_lo]
    positivity
  have hbn : b < n := by
    have hsq : (b : ℝ) < (n : ℝ) := by
      have hr : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hn3]) (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith only [hb_hi, hr]
    exact_mod_cast hsq
  let f : ℕ → ℝ := fun m => weightg L (m : ℝ)
  have hriem_pair := sum_Ioc_antitone_approx hab
    (fun x hx => hderiv x (hsub_ab hx))
    (hanti.mono hsub_ab)
    hgb_nonneg
  have hpiece2 : |∑ m ∈ Finset.Ioc a b, f m - (weightG L (b : ℝ) - weightG L (a : ℝ))| ≤
      16 / L := by
    rw [abs_le]
    constructor <;> linarith only [hriem_pair.1, hriem_pair.2, hga_div]
  have hna_lo : (a : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hnb_lo : (b : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
  have hna_hi : (n : ℝ) ^ α < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnb_hi : (n : ℝ) ^ β < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hna_le_nb : (n : ℝ) ^ α ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hn3]) (le_of_lt hαβ)
  have hmvt_a := mvt_antitone_bounds hderiv hanti le_rfl hna_lo
    (le_of_lt (lt_of_le_of_lt hna_le_nb hnb_hi))
  have hmvt_b := mvt_antitone_bounds hderiv hanti (Nat.cast_le.mpr hab) hnb_lo (le_of_lt hnb_hi)
  have hga_na_nonneg : 0 ≤ weightg L ((n : ℝ) ^ α) := by
    have hmem : (n : ℝ) ^ α ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
      ⟨hna_lo, le_of_lt (lt_of_le_of_lt hna_le_nb hnb_hi)⟩
    have hlo := (hlog_x_bounds _ hmem).1
    have hhi := (hlog_x_bounds _ hmem).2
    unfold weightg
    have : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
    have : 0 < Real.log ((n : ℝ) ^ α) := by linarith only [hL0, hlo]
    have : 0 < L - Real.log ((n : ℝ) ^ α) := by linarith only [hL0, hhi]
    positivity
  have hgb_nb_nonneg : 0 ≤ weightg L ((n : ℝ) ^ β) := by
    have hmem : (n : ℝ) ^ β ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
      ⟨le_trans hna_lo hna_le_nb, le_of_lt hnb_hi⟩
    have hlo := (hlog_x_bounds _ hmem).1
    have hhi := (hlog_x_bounds _ hmem).2
    unfold weightg
    have : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn0 _
    have : 0 < Real.log ((n : ℝ) ^ β) := by linarith only [hL0, hlo]
    have : 0 < L - Real.log ((n : ℝ) ^ β) := by linarith only [hL0, hhi]
    positivity
  have hGa_diff_lo : 0 ≤ weightG L ((n : ℝ) ^ α) - weightG L (a : ℝ) := by
    have : 0 ≤ weightg L ((n : ℝ) ^ α) * ((n : ℝ) ^ α - (a : ℝ)) :=
      mul_nonneg hga_na_nonneg (sub_nonneg.mpr hna_lo)
    linarith only [hmvt_a.1, this]
  have hGa_diff_hi : weightG L ((n : ℝ) ^ α) - weightG L (a : ℝ) ≤ 16 / L := by
    have h1 : weightg L (a : ℝ) * ((n : ℝ) ^ α - (a : ℝ)) ≤ weightg L (a : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hna_hi]) hga_nonneg
    linarith only [hmvt_a.2, h1, hga_div]
  have hGb_diff_lo : 0 ≤ weightG L ((n : ℝ) ^ β) - weightG L (b : ℝ) := by
    have : 0 ≤ weightg L ((n : ℝ) ^ β) * ((n : ℝ) ^ β - (b : ℝ)) :=
      mul_nonneg hgb_nb_nonneg (sub_nonneg.mpr hnb_lo)
    linarith only [hmvt_b.1, this]
  have hGb_diff_hi : weightG L ((n : ℝ) ^ β) - weightG L (b : ℝ) ≤ 16 / L := by
    have hgb_le_ga : weightg L (b : ℝ) ≤ weightg L (a : ℝ) :=
      hanti ha_mem hb_mem (Nat.cast_le.mpr hab)
    have h1 : weightg L (b : ℝ) * ((n : ℝ) ^ β - (b : ℝ)) ≤ weightg L (b : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hnb_hi]) hgb_nonneg
    linarith only [hmvt_b.2, h1, hgb_le_ga, hga_div]
  have htarget_eq : weightG L ((n : ℝ) ^ β) - weightG L ((n : ℝ) ^ α) =
      Real.log ((β / (1 - β)) / (α / (1 - α))) :=
    weightG_rpow_sub α β (by linarith only [hα]) (by linarith only [hαβ, hβ])
      (by linarith only [hα, hαβ]) (by linarith only [hβ]) (by omega)
  have hpiece3 : |(weightG L (b : ℝ) - weightG L (a : ℝ)) -
      Real.log ((β / (1 - β)) / (α / (1 - α)))| ≤ 16 / L := by
    rw [← htarget_eq, abs_le]
    constructor <;> linarith only [hGa_diff_lo, hGa_diff_hi, hGb_diff_lo, hGb_diff_hi]
  have hC1_div_loga : C₁ / Real.log (a : ℝ) ≤ 8 * C₁ / L := by
    have h1 := div_le_div_of_nonneg_left (le_of_lt hC₁) (by positivity : 0 < L / 8) hloga_lo
    have heq : C₁ / (L / 8) = 8 * C₁ / L := by ring
    linarith only [h1, heq]
  have hErr_unif : ∀ k : ℕ, a ≤ k → |thetaErr k| ≤ (8 * C₁ / L) * (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by omega
    have h1 := hErr k hk2
    have hlog_ak : Real.log (a : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log ha0R (Nat.cast_le.mpr hk)
    have h2 : C₁ / Real.log (k : ℝ) ≤ C₁ / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hC₁) (by linarith only [hL0, hloga_lo]) hlog_ak
    have h3 : C₁ * (k : ℝ) / Real.log (k : ℝ) = (C₁ / Real.log (k : ℝ)) * (k : ℝ) := by ring
    have h4 : (C₁ / Real.log (k : ℝ)) * (k : ℝ) ≤ (8 * C₁ / L) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans h2 hC1_div_loga) (Nat.cast_nonneg k)
    linarith only [h1, h3, h4]
  have ha_fa : (a : ℝ) * f a ≤ 16 := by
    have h1 : (a : ℝ) * weightg L (a : ℝ) ≤ (a : ℝ) * (16 / ((a : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left hga_le (le_of_lt ha0R)
    have h2 : (a : ℝ) * (16 / ((a : ℝ) * L)) = 16 / L := by
      have : (a : ℝ) ≠ 0 := ne_of_gt ha0R
      field_simp
    have h3 : 16 / L ≤ 16 := div_le_self (by norm_num) hL1
    linarith only [h1, h2, h3]
  have hb_fb : (b : ℝ) * f b ≤ 16 := by
    have h1 : (b : ℝ) * weightg L (b : ℝ) ≤ (b : ℝ) * (16 / ((b : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left hgb_le (le_of_lt hb0R)
    have h2 : (b : ℝ) * (16 / ((b : ℝ) * L)) = 16 / L := by
      have : (b : ℝ) ≠ 0 := ne_of_gt hb0R
      field_simp
    have h3 : 16 / L ≤ 16 := div_le_self (by norm_num) hL1
    linarith only [h1, h2, h3]
  have hbd_a : |thetaErr a| * |f a| ≤ (8 * C₁ / L) * 16 := by
    rw [abs_of_nonneg hga_nonneg]
    have h1 := mul_le_mul_of_nonneg_right (hErr_unif a le_rfl) hga_nonneg
    have h2 : (8 * C₁ / L) * (a : ℝ) * f a = (8 * C₁ / L) * ((a : ℝ) * f a) := by ring
    have h3 := mul_le_mul_of_nonneg_left ha_fa (by positivity : 0 ≤ 8 * C₁ / L)
    linarith only [h1, h2, h3]
  have hbd_b : |thetaErr b| * |f b| ≤ (8 * C₁ / L) * 16 := by
    rw [abs_of_nonneg hgb_nonneg]
    have h1 := mul_le_mul_of_nonneg_right (hErr_unif b hab) hgb_nonneg
    have h2 : (8 * C₁ / L) * (b : ℝ) * f b = (8 * C₁ / L) * ((b : ℝ) * f b) := by ring
    have h3 := mul_le_mul_of_nonneg_left hb_fb (by positivity : 0 ≤ 8 * C₁ / L)
    linarith only [h1, h2, h3]
  have hsum_err : ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k| ≤
      (8 * C₁ / L) * (16 + Real.log 8) := by
    have hterm : ∀ k ∈ Finset.Ico a b,
        |thetaErr k| * |f (k + 1) - f k| ≤
          (8 * C₁ / L) * ((k : ℝ) * (f k - f (k + 1))) := by
      intro k hk
      have hka : a ≤ k := (Finset.mem_Ico.mp hk).1
      have hkb : k + 1 ≤ b := (Finset.mem_Ico.mp hk).2
      have hkm : (k : ℝ) ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
        ⟨Nat.cast_le.mpr hka, by have : (k : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega); linarith only [this]⟩
      have hk1m : (((k + 1 : ℕ) : ℝ)) ∈ Set.Icc (a : ℝ) ((b : ℝ) + 1) :=
        ⟨Nat.cast_le.mpr (by omega), by have : (((k + 1 : ℕ) : ℝ)) ≤ (b : ℝ) := Nat.cast_le.mpr hkb; linarith only [this]⟩
      have hfk_ge : f (k + 1) ≤ f k := hanti hkm hk1m (by push_cast; linarith)
      have hdiff_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr hfk_ge
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      have h1 := mul_le_mul_of_nonneg_right (hErr_unif k hka) hdiff_nn
      linarith only [h1]
    have hG_le : weightG L (b : ℝ) - weightG L (a : ℝ) ≤ Real.log 8 :=
      weightG_sub_le_log_eight hL0 hloga_lo (by linarith only [hL0, hloga_hi])
        (by linarith only [hL0, hlogb_lo]) hlogb_hi
    have hinner : (a : ℝ) * f a - (b : ℝ) * f b + ∑ m ∈ Finset.Ioc a b, f m ≤ 16 + Real.log 8 := by
      have hbfb_nn : 0 ≤ (b : ℝ) * f b := mul_nonneg (le_of_lt hb0R) hgb_nonneg
      linarith only [ha_fa, hbfb_nn, hriem_pair.1, hG_le]
    calc ∑ k ∈ Finset.Ico a b, |thetaErr k| * |f (k + 1) - f k|
        ≤ ∑ k ∈ Finset.Ico a b, (8 * C₁ / L) * ((k : ℝ) * (f k - f (k + 1))) :=
          Finset.sum_le_sum hterm
      _ = (8 * C₁ / L) * ∑ k ∈ Finset.Ico a b, (k : ℝ) * (f k - f (k + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (8 * C₁ / L) * ((a : ℝ) * f a - (b : ℝ) * f b + ∑ m ∈ Finset.Ioc a b, f m) := by
          rw [sum_Ico_mul_sub_succ a b hab f]
      _ ≤ (8 * C₁ / L) * (16 + Real.log 8) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
  have hpiece1 : |∑ m ∈ Finset.Ioc a b, primeLog m * f m - ∑ m ∈ Finset.Ioc a b, f m| ≤
      (8 * C₁ / L) * (48 + Real.log 8) := by
    have habel := abs_abel_sum_primeLog_sub_le a b hab f
    linarith only [habel, hbd_a, hbd_b, hsum_err]
  rw [sum_weighted_primes_eq_sum_primeLog ha3 hbn]
  have htri : |∑ m ∈ Finset.Ioc a b, primeLog m * f m -
      Real.log ((β / (1 - β)) / (α / (1 - α)))| ≤
      |∑ m ∈ Finset.Ioc a b, primeLog m * f m - ∑ m ∈ Finset.Ioc a b, f m| +
        |∑ m ∈ Finset.Ioc a b, f m - (weightG L (b : ℝ) - weightG L (a : ℝ))| +
        |(weightG L (b : ℝ) - weightG L (a : ℝ)) - Real.log ((β / (1 - β)) / (α / (1 - α)))| := by
    have h1 : ∑ m ∈ Finset.Ioc a b, primeLog m * f m -
        Real.log ((β / (1 - β)) / (α / (1 - α))) =
        ((∑ m ∈ Finset.Ioc a b, primeLog m * f m - ∑ m ∈ Finset.Ioc a b, f m) +
          (∑ m ∈ Finset.Ioc a b, f m - (weightG L (b : ℝ) - weightG L (a : ℝ)))) +
          ((weightG L (b : ℝ) - weightG L (a : ℝ)) - Real.log ((β / (1 - β)) / (α / (1 - α)))) := by
      ring
    rw [h1]
    have h2 := abs_add_le
      ((∑ m ∈ Finset.Ioc a b, primeLog m * f m - ∑ m ∈ Finset.Ioc a b, f m) +
        (∑ m ∈ Finset.Ioc a b, f m - (weightG L (b : ℝ) - weightG L (a : ℝ))))
      ((weightG L (b : ℝ) - weightG L (a : ℝ)) - Real.log ((β / (1 - β)) / (α / (1 - α))))
    have h3 := abs_add_le
      (∑ m ∈ Finset.Ioc a b, primeLog m * f m - ∑ m ∈ Finset.Ioc a b, f m)
      (∑ m ∈ Finset.Ioc a b, f m - (weightG L (b : ℝ) - weightG L (a : ℝ)))
    linarith only [h2, h3]
  have hrhs : (8 * C₁ / L) * (48 + Real.log 8) + 16 / L + 16 / L =
      (8 * C₁ * (48 + Real.log 8) + 32) / L := by
    ring
  linarith only [htri, hpiece1, hpiece2, hpiece3, hrhs]

theorem sum_inv_primes_weighted_log (α β : ℝ) (hα : 1 / 4 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      |(∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ β⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) * Real.log (n : ℝ) -
        Real.log ((β / (1 - β)) / (α / (1 - α)))| ≤ ε := by
  rcases exists_thetaErr_div_log_bound with ⟨C₁, hC₁, hErr⟩
  set K : ℝ := 8 * C₁ * (48 + Real.log 8) + 32
  have hK : 0 < K := by
    have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    positivity
  have h_ge256 : ∀ᶠ n : ℕ in Filter.atTop, 256 ≤ n := Filter.eventually_ge_atTop 256
  have h_log_large : ∀ᶠ n : ℕ in Filter.atTop, K / ε ≤ Real.log (n : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop (K / ε))
  have h_hi : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have ht1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 - β))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith only [hβ])).comp tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 2))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hsum : Filter.Tendsto
        (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 - β)) + (n : ℝ) ^ (-((1 : ℝ) / 2)))
        Filter.atTop (nhds (0 + 0)) := ht1.add ht2
    rw [zero_add] at hsum
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (-(1 / 2 - β)) + (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 :=
      hsum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn_le hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul := mul_le_mul_of_nonneg_right hn_le
      (le_of_lt (Real.rpow_pos_of_pos hn0 ((1 : ℝ) / 2)))
    rw [one_mul, add_mul, ← Real.rpow_add hn0, ← Real.rpow_add hn0] at hmul
    have hexp1 : -(1 / 2 - β) + 1 / 2 = β := by ring
    have hexp2 : -((1 : ℝ) / 2) + 1 / 2 = 0 := by ring
    rw [hexp1, hexp2, Real.rpow_zero] at hmul
    exact hmul
  filter_upwards [h_ge256, h_log_large, h_hi] with n hn256 hlog_n hhi
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hy2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h256 : ((2 : ℝ) ^ (8 : ℝ)) ≤ (n : ℝ) := by
      have h1 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
      have h2 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      linarith only [h1, h2]
    have hr := Real.rpow_le_rpow (by positivity) h256 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
    norm_num at hr
    exact hr
  have hy_sq : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn0)]
    norm_num
  have hna_ge_quarter : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn1 hα
  have ha_lo : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ α)
    have hstep : (n : ℝ) ^ ((1 : ℝ) / 8) + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← hy_sq]
      nlinarith only [hy2]
    linarith only [hfl, hstep, hna_ge_quarter]
  have ha3 : 3 ≤ ⌊(n : ℝ) ^ α⌋₊ := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ α := by
      have : (4 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith only [hy2]
      linarith only [this, hy_sq, hna_ge_quarter]
    exact Nat.le_floor (by norm_num; linarith only [h4])
  have hab : ⌊(n : ℝ) ^ α⌋₊ ≤ ⌊(n : ℝ) ^ β⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (le_of_lt hαβ))
  have hb_hi : ((⌊(n : ℝ) ^ β⌋₊ : ℝ) + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hfl : (⌊(n : ℝ) ^ β⌋₊ : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
    linarith only [hfl, hhi]
  have hmain := weighted_log_bound_of_hyp C₁ hC₁ hErr α β hα hαβ hβ hn3 ha3 hab ha_lo hb_hi
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv : K / Real.log (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hL_pos]
    have h1 := (div_le_iff₀ hε).mp hlog_n
    linarith only [h1]
  exact le_trans hmain hdiv

end Fb09
