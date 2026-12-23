import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

noncomputable section

namespace Fb09.Sharp

open scoped Classical

private lemma exp_sub_one_le {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith only [this]
  have hpos : 0 < 1 - x := by linarith only [hx1]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' hpos).mpr hmul
  have h3 : 1 / (1 - x) - 1 ≤ x + 2 * x ^ 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith only [hx1]
  linarith only [h2, h3]

private lemma sub_sq_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith only [this]
  have hpos : 0 < 1 + x := by linarith only [hx0]
  have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hx0]
  linarith only [h2, h3]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith only [this]
  have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc
      (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith only [hmul]

private lemma log_div_le_sub_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (v / u) ≤ (v - u) / u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  have hEq : v / u - 1 = (v - u) / u := by field_simp [hu.ne']
  linarith only [h, hEq]

private lemma sub_div_le_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / v ≤ Real.log (v / u) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hlog : Real.log (u / v) = -Real.log (v / u) := by
    rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']
    ring
  have hEq : u / v - 1 = -((v - u) / v) := by
    field_simp [hv.ne']
    ring
  linarith only [h, hlog, hEq]

private lemma exp_neg_le_div_pow_four {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 24 / y ^ 4 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 4
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  rw [hfac] at h
  have hy4 : 0 < y ^ 4 / 24 := by positivity
  calc
    Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, inv_eq_one_div]
    _ ≤ 1 / (y ^ 4 / 24) := one_div_le_one_div_of_le hy4 h
    _ = 24 / y ^ 4 := by rw [one_div_div]

private lemma sum_Ico_sub_eq_sub (f : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ico M N, (f (m + 1) - f m) = f N - f M := by
  refine Nat.le_induction ?_ ?_ N hMN
  · simp
  · intro k hMk ih
    rw [Finset.sum_Ico_succ_top hMk, ih]
    ring

private lemma sum_Ioc_filter_eq_sum_Ico {P : ℕ → Prop} [DecidablePred P]
    (b : ℕ → ℝ) (hb : Monotone b) (g : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ i ∈ Finset.Ico M N, ∑ p ∈ (Finset.Ioc ⌊b i⌋₊ ⌊b (i + 1)⌋₊).filter P, g p =
      ∑ p ∈ (Finset.Ioc ⌊b M⌋₊ ⌊b N⌋₊).filter P, g p := by
  refine Nat.le_induction ?_ ?_ N hMN
  · simp
  · intro k hMk ih
    rw [Finset.sum_Ico_succ_top hMk, ih]
    have hdisj :
        Disjoint ((Finset.Ioc ⌊b M⌋₊ ⌊b k⌋₊).filter P)
          ((Finset.Ioc ⌊b k⌋₊ ⌊b (k + 1)⌋₊).filter P) :=
      (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_union hdisj, ← Finset.filter_union,
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.floor_mono (hb hMk))
        (Nat.floor_mono (hb (Nat.le_succ k)))]

private lemma theta_sub_eq_sum_Ioc {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  have hdisj :
      Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) :=
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion :
      (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma sum_inv_primes_le_theta_sub {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      (Chebyshev.theta b - Chebyshev.theta a) / (a * Real.log a) := by
  rw [theta_sub_eq_sum_Ioc hab, Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hpIoc : p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := (Finset.mem_filter.mp hp).1
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hap : a < (p : ℝ) := (Nat.floor_lt ha0).mp (Finset.mem_Ioc.mp hpIoc).1
  have hpPos : (0 : ℝ) < (p : ℝ) := by linarith only [ha, hap]
  have hlogA : 0 < Real.log a := Real.log_pos ha
  have hlogP : Real.log a < Real.log (p : ℝ) := Real.log_lt_log (by linarith only [ha]) hap
  have hlogPpos : 0 < Real.log (p : ℝ) := by linarith only [hlogA, hlogP]
  have hmul : a * Real.log a ≤ (p : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul hap.le hlogP.le hlogA.le hpPos.le
  calc
    1 / (p : ℝ) = Real.log (p : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
      field_simp [hpPos.ne', hlogPpos.ne']
    _ ≤ Real.log (p : ℝ) / (a * Real.log a) :=
      div_le_div_of_nonneg_left hlogPpos.le (mul_pos (by linarith only [ha]) hlogA) hmul

private lemma theta_sub_le_sum_inv_primes {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (Chebyshev.theta b - Chebyshev.theta a) / (b * Real.log b) ≤
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
  rw [theta_sub_eq_sum_Ioc hab, Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hpIoc : p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := (Finset.mem_filter.mp hp).1
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hb0 : 0 ≤ b := by linarith only [ha, hab]
  have hap : a < (p : ℝ) := (Nat.floor_lt ha0).mp (Finset.mem_Ioc.mp hpIoc).1
  have hpb : (p : ℝ) ≤ b := (Nat.le_floor_iff hb0).mp (Finset.mem_Ioc.mp hpIoc).2
  have hpPos : (0 : ℝ) < (p : ℝ) := by linarith only [ha, hap]
  have hlogA : 0 < Real.log a := Real.log_pos ha
  have hlogP : Real.log a < Real.log (p : ℝ) := Real.log_lt_log (by linarith only [ha]) hap
  have hlogPpos : 0 < Real.log (p : ℝ) := by linarith only [hlogA, hlogP]
  have hlogPb : Real.log (p : ℝ) ≤ Real.log b := Real.log_le_log hpPos hpb
  have hmul : (p : ℝ) * Real.log (p : ℝ) ≤ b * Real.log b :=
    mul_le_mul hpb hlogPb hlogPpos.le hb0
  calc
    Real.log (p : ℝ) / (b * Real.log b) ≤ Real.log (p : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) :=
      div_le_div_of_nonneg_left hlogPpos.le (mul_pos hpPos hlogPpos) hmul
    _ = 1 / (p : ℝ) := by field_simp [hpPos.ne', hlogPpos.ne']

private def gridU (m : ℕ) : ℝ := Real.sqrt (m : ℝ)

private def gridT (m : ℕ) : ℝ := Real.exp (gridU m)

private lemma gridU_mono : Monotone gridU := by
  intro i j hij
  exact Real.sqrt_le_sqrt (by exact_mod_cast hij)

private lemma gridT_mono : Monotone gridT := by
  intro i j hij
  exact Real.exp_le_exp.mpr (gridU_mono hij)

private lemma one_le_gridU {m : ℕ} (hm : 1 ≤ m) : 1 ≤ gridU m := by
  unfold gridU
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hm

private lemma two_le_gridT {m : ℕ} (hm : 1 ≤ m) : 2 ≤ gridT m := by
  have hu : 1 ≤ gridU m := one_le_gridU hm
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith only [this]
  exact he.trans (Real.exp_le_exp.mpr hu)

private lemma gridU_sub_mul_add (m : ℕ) :
    (gridU (m + 1) - gridU m) * (gridU (m + 1) + gridU m) = 1 := by
  unfold gridU
  have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have h2 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith only [h1, h2]

private lemma gridU_sub_pos (m : ℕ) : 0 < gridU (m + 1) - gridU m := by
  unfold gridU
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hsq : Real.sqrt (m : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_lt_sqrt (by positivity) hlt
  linarith only [hsq]

private lemma gridU_sub_le {m : ℕ} (hm : 1 ≤ m) :
    gridU (m + 1) - gridU m ≤ 1 / (2 * gridU m) := by
  have hu : 0 < gridU m := lt_of_lt_of_le zero_lt_one (one_le_gridU hm)
  have hle : gridU m ≤ gridU (m + 1) := gridU_mono (Nat.le_succ m)
  have hsum : 2 * gridU m ≤ gridU (m + 1) + gridU m := by linarith only [hle]
  have hprod := gridU_sub_mul_add m
  have hsumPos : 0 < gridU (m + 1) + gridU m := by linarith only [hu, hle]
  have hEq : gridU (m + 1) - gridU m = 1 / (gridU (m + 1) + gridU m) :=
    eq_one_div_of_mul_eq_one_left hprod
  rw [hEq]
  exact one_div_le_one_div_of_le (by linarith only [hu]) hsum

private lemma inv_four_mul_le_inv_gridU_sub {m : ℕ} (hm : 1 ≤ m) :
    1 / (4 * (m : ℝ) * gridU m) ≤ 1 / gridU m - 1 / gridU (m + 1) := by
  have hu : 0 < gridU m := lt_of_lt_of_le zero_lt_one (one_le_gridU hm)
  have hle : gridU m ≤ gridU (m + 1) := gridU_mono (Nat.le_succ m)
  have hu1 : 0 < gridU (m + 1) := lt_of_lt_of_le hu hle
  have hsumPos : 0 < gridU (m + 1) + gridU m := by linarith only [hu, hu1]
  have hEq :
      1 / gridU m - 1 / gridU (m + 1) =
        1 / (gridU m * gridU (m + 1) * (gridU (m + 1) + gridU m)) := by
    have hprod := gridU_sub_mul_add m
    field_simp [hu.ne', hu1.ne', hsumPos.ne']
    linarith only [hprod]
  rw [hEq]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq1 : gridU (m + 1) * gridU (m + 1) = (m : ℝ) + 1 := by
    unfold gridU
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hprod_le : gridU (m + 1) * gridU m ≤ (m : ℝ) + 1 := by
    calc
      gridU (m + 1) * gridU m ≤ gridU (m + 1) * gridU (m + 1) :=
        mul_le_mul_of_nonneg_left hle hu1.le
      _ = (m : ℝ) + 1 := hsq1
  have hdenom :
      gridU m * gridU (m + 1) * (gridU (m + 1) + gridU m) ≤ 4 * (m : ℝ) * gridU m := by
    have hstep : gridU (m + 1) * (gridU (m + 1) + gridU m) ≤ 4 * (m : ℝ) := by
      nlinarith only [hsq1, hprod_le, hmR]
    nlinarith only [hstep, hu]
  exact one_div_le_one_div_of_le (by positivity) hdenom

private lemma exp_neg_sqrt_gridU_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-c * Real.sqrt (gridU m)) / gridU m ≤
      (96 / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by
  have hu : 0 < gridU m := lt_of_lt_of_le zero_lt_one (one_le_gridU hm)
  have hy : 0 < c * Real.sqrt (gridU m) := mul_pos hc (Real.sqrt_pos.mpr hu)
  have hexp : Real.exp (-(c * Real.sqrt (gridU m))) ≤ 24 / (c * Real.sqrt (gridU m)) ^ 4 :=
    exp_neg_le_div_pow_four hy
  have hpow : (c * Real.sqrt (gridU m)) ^ 4 = c ^ 4 * (m : ℝ) := by
    have h1 : (Real.sqrt (gridU m)) ^ 4 = (gridU m) ^ 2 := by
      calc
        (Real.sqrt (gridU m)) ^ 4 = ((Real.sqrt (gridU m)) ^ 2) ^ 2 := by ring
        _ = (gridU m) ^ 2 := by rw [Real.sq_sqrt hu.le]
    have h2 : (gridU m) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    rw [mul_pow, h1, h2]
  rw [hpow] at hexp
  have hneg : -c * Real.sqrt (gridU m) = -(c * Real.sqrt (gridU m)) := by ring
  rw [hneg]
  have hstep1 :
      Real.exp (-(c * Real.sqrt (gridU m))) / gridU m ≤
        (96 / c ^ 4) * (1 / (4 * (m : ℝ) * gridU m)) := by
    have hdiv := div_le_div_of_nonneg_right hexp hu.le
    have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hEq :
        24 / (c ^ 4 * (m : ℝ)) / gridU m = (96 / c ^ 4) * (1 / (4 * (m : ℝ) * gridU m)) := by
      field_simp [hc.ne', hmPos.ne', hu.ne']
      ring
    linarith only [hdiv, hEq]
  exact hstep1.trans
    (mul_le_mul_of_nonneg_left (inv_four_mul_le_inv_gridU_sub hm) (by positivity))

private lemma delta_sq_div_gridU_le {m : ℕ} (hm : 1 ≤ m) :
    (gridU (m + 1) - gridU m) ^ 2 / gridU m ≤ 1 / gridU m - 1 / gridU (m + 1) := by
  have hu : 0 < gridU m := lt_of_lt_of_le zero_lt_one (one_le_gridU hm)
  have hd0 : 0 ≤ gridU (m + 1) - gridU m := (gridU_sub_pos m).le
  have hd : gridU (m + 1) - gridU m ≤ 1 / (2 * gridU m) := gridU_sub_le hm
  have hsq : (gridU (m + 1) - gridU m) ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
    have h1 : (gridU (m + 1) - gridU m) ^ 2 ≤ (1 / (2 * gridU m)) ^ 2 :=
      pow_le_pow_left₀ hd0 hd 2
    have h2 : (gridU m) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    have h3 : (1 / (2 * gridU m)) ^ 2 = 1 / (4 * (m : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, h2]
      norm_num
    linarith only [h1, h3]
  have hdiv : (gridU (m + 1) - gridU m) ^ 2 / gridU m ≤ 1 / (4 * (m : ℝ) * gridU m) := by
    calc
      (gridU (m + 1) - gridU m) ^ 2 / gridU m ≤ (1 / (4 * (m : ℝ))) / gridU m :=
        div_le_div_of_nonneg_right hsq hu.le
      _ = 1 / (4 * (m : ℝ) * gridU m) := by rw [div_div]
  exact hdiv.trans (inv_four_mul_le_inv_gridU_sub hm)

private lemma theta_grid_diff_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)))
    {m : ℕ} (hm : 1 ≤ m) :
    |(Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m)) -
        (gridT (m + 1) - gridT m)| ≤
      2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) := by
  have h1 := hθ (gridT (m + 1)) (two_le_gridT (Nat.le_succ_of_le hm))
  have h2 := hθ (gridT m) (two_le_gridT hm)
  have hlog1 : Real.log (gridT (m + 1)) = gridU (m + 1) := Real.log_exp _
  have hlog2 : Real.log (gridT m) = gridU m := Real.log_exp _
  rw [hlog1] at h1
  rw [hlog2] at h2
  have hexp_le : Real.exp (-c * Real.sqrt (gridU (m + 1))) ≤ Real.exp (-c * Real.sqrt (gridU m)) := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt (gridU m) ≤ Real.sqrt (gridU (m + 1)) :=
      Real.sqrt_le_sqrt (gridU_mono (Nat.le_succ m))
    nlinarith only [hc, hsq]
  have ht_le : gridT m ≤ gridT (m + 1) := gridT_mono (Nat.le_succ m)
  have ht1_pos : 0 < gridT (m + 1) := Real.exp_pos _
  have h1' : |Chebyshev.theta (gridT (m + 1)) - gridT (m + 1)| ≤
      C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) :=
    h1.trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC.le ht1_pos.le))
  have h2' : |Chebyshev.theta (gridT m) - gridT m| ≤
      C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) :=
    h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht_le hC.le) (Real.exp_pos _).le)
  have htri :
      |(Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m)) -
          (gridT (m + 1) - gridT m)| ≤
        |Chebyshev.theta (gridT (m + 1)) - gridT (m + 1)| +
          |Chebyshev.theta (gridT m) - gridT m| := by
    have hEq :
        (Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m)) -
            (gridT (m + 1) - gridT m) =
          (Chebyshev.theta (gridT (m + 1)) - gridT (m + 1)) -
            (Chebyshev.theta (gridT m) - gridT m) := by ring
    rw [hEq]
    exact abs_sub _ _
  linarith only [htri, h1', h2']

private lemma grid_block_upper {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)))
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ioc ⌊gridT m⌋₊ ⌊gridT (m + 1)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      (Real.log (gridU (m + 1)) - Real.log (gridU m)) +
        (3 + 384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by
  have hu : 1 ≤ gridU m := one_le_gridU hm
  have huPos : 0 < gridU m := by linarith only [hu]
  have hu1 : 1 ≤ gridU (m + 1) := one_le_gridU (Nat.le_succ_of_le hm)
  have hu1Pos : 0 < gridU (m + 1) := by linarith only [hu1]
  have ht_ge : 1 < gridT m := lt_of_lt_of_le one_lt_two (two_le_gridT hm)
  have htPos : 0 < gridT m := Real.exp_pos _
  have hbase := sum_inv_primes_le_theta_sub ht_ge (gridT_mono (Nat.le_succ m))
  rw [show Real.log (gridT m) = gridU m from Real.log_exp _] at hbase
  have hdiff := (abs_le.mp (theta_grid_diff_bound hC hc hθ hm)).2
  set d := gridU (m + 1) - gridU m
  have hdHalf : d ≤ 1 / 2 := by
    have := gridU_sub_le hm
    have hinv : 1 / (2 * gridU m) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith only [hu])
    linarith only [this, hinv]
  have hratio : gridT (m + 1) / gridT m = Real.exp d := by
    unfold gridT
    rw [← Real.exp_sub]
  have hmain : (gridT (m + 1) - gridT m) / (gridT m * gridU m) ≤
      (Real.log (gridU (m + 1)) - Real.log (gridU m)) + 3 * (d ^ 2 / gridU m) := by
    have hEq1 : (gridT (m + 1) - gridT m) / (gridT m * gridU m) = (Real.exp d - 1) / gridU m := by
      have h1 : gridT (m + 1) - gridT m = gridT m * (Real.exp d - 1) := by
        rw [← hratio]
        field_simp [htPos.ne']
      rw [h1]
      field_simp [htPos.ne', huPos.ne']
    have hexp := exp_sub_one_le hdHalf
    have hlog := sub_div_le_log_div huPos hu1Pos
    rw [Real.log_div hu1Pos.ne' huPos.ne'] at hlog
    have hgap : d / gridU m - d / gridU (m + 1) ≤ d ^ 2 / gridU m := by
      have hEq2 : d / gridU m - d / gridU (m + 1) = d ^ 2 / (gridU m * gridU (m + 1)) := by
        have hdEq : d = gridU (m + 1) - gridU m := rfl
        field_simp [huPos.ne', hu1Pos.ne']
        nlinarith only [hdEq]
      rw [hEq2]
      exact div_le_div_of_nonneg_left (sq_nonneg d) huPos (by nlinarith only [huPos, hu1])
    have hdiv : (Real.exp d - 1) / gridU m ≤ d / gridU m + 2 * (d ^ 2 / gridU m) := by
      have h2 := div_le_div_of_nonneg_right hexp huPos.le
      have hEq3 : (d + 2 * d ^ 2) / gridU m = d / gridU m + 2 * (d ^ 2 / gridU m) := by ring
      linarith only [h2, hEq3]
    linarith only [hEq1, hdiv, hlog, hgap]
  have herr :
      2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) / (gridT m * gridU m) ≤
        (384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by
    have hEq :
        2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) / (gridT m * gridU m) =
          2 * C * Real.exp d * (Real.exp (-c * Real.sqrt (gridU m)) / gridU m) := by
      rw [← hratio]
      field_simp [htPos.ne', huPos.ne']
    rw [hEq]
    have hexpD : Real.exp d ≤ 2 := (Real.exp_le_exp.mpr hdHalf).trans exp_half_le_two
    have hstep1 :
        2 * C * Real.exp d * (Real.exp (-c * Real.sqrt (gridU m)) / gridU m) ≤
          4 * C * (Real.exp (-c * Real.sqrt (gridU m)) / gridU m) := by
      have hpos : 0 ≤ Real.exp (-c * Real.sqrt (gridU m)) / gridU m := by positivity
      have hcoef : 2 * C * Real.exp d ≤ 4 * C := by nlinarith only [hC, hexpD]
      exact mul_le_mul_of_nonneg_right hcoef hpos
    have hstep2 := mul_le_mul_of_nonneg_left (exp_neg_sqrt_gridU_le hc hm) (by positivity : (0 : ℝ) ≤ 4 * C)
    have hEq2 : 4 * C * ((96 / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1))) =
        (384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by ring
    linarith only [hstep1, hstep2, hEq2]
  have hsplit :
      (Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m)) / (gridT m * gridU m) ≤
        (gridT (m + 1) - gridT m) / (gridT m * gridU m) +
          2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) / (gridT m * gridU m) := by
    have hnum :
        Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m) ≤
          (gridT (m + 1) - gridT m) +
            2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) := by
      linarith only [hdiff]
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos htPos huPos).le
    rw [add_div] at hdiv
    exact hdiv
  have hdelta := delta_sq_div_gridU_le hm
  linarith only [hbase, hsplit, hmain, herr, hdelta]

private lemma grid_block_lower {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)))
    {m : ℕ} (hm : 1 ≤ m) :
    (Real.log (gridU (m + 1)) - Real.log (gridU m)) -
        (3 + 384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) ≤
      ∑ p ∈ (Finset.Ioc ⌊gridT m⌋₊ ⌊gridT (m + 1)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
  have hu : 1 ≤ gridU m := one_le_gridU hm
  have huPos : 0 < gridU m := by linarith only [hu]
  have hu1 : 1 ≤ gridU (m + 1) := one_le_gridU (Nat.le_succ_of_le hm)
  have hu1Pos : 0 < gridU (m + 1) := by linarith only [hu1]
  have hule : gridU m ≤ gridU (m + 1) := gridU_mono (Nat.le_succ m)
  have ht_ge : 1 < gridT m := lt_of_lt_of_le one_lt_two (two_le_gridT hm)
  have ht1Pos : 0 < gridT (m + 1) := Real.exp_pos _
  have hbase := theta_sub_le_sum_inv_primes ht_ge (gridT_mono (Nat.le_succ m))
  rw [show Real.log (gridT (m + 1)) = gridU (m + 1) from Real.log_exp _] at hbase
  have hdiff := (abs_le.mp (theta_grid_diff_bound hC hc hθ hm)).1
  set d := gridU (m + 1) - gridU m
  have hd0 : 0 < d := gridU_sub_pos m
  have hratio : gridT m / gridT (m + 1) = Real.exp (-d) := by
    unfold gridT
    rw [← Real.exp_sub]
    congr 1
    ring
  have hmain :
      (Real.log (gridU (m + 1)) - Real.log (gridU m)) - 2 * (d ^ 2 / gridU m) ≤
        (gridT (m + 1) - gridT m) / (gridT (m + 1) * gridU (m + 1)) := by
    have hEq1 :
        (gridT (m + 1) - gridT m) / (gridT (m + 1) * gridU (m + 1)) =
          (1 - Real.exp (-d)) / gridU (m + 1) := by
      have h1 : gridT (m + 1) - gridT m = gridT (m + 1) * (1 - Real.exp (-d)) := by
        rw [← hratio]
        field_simp [ht1Pos.ne']
      rw [h1]
      field_simp [ht1Pos.ne', hu1Pos.ne']
    have hexp := sub_sq_le_one_sub_exp_neg hd0.le
    have hlog := log_div_le_sub_div huPos hu1Pos
    rw [Real.log_div hu1Pos.ne' huPos.ne'] at hlog
    have hgap : d / gridU m - d / gridU (m + 1) ≤ d ^ 2 / gridU m := by
      have hEq2 : d / gridU m - d / gridU (m + 1) = d ^ 2 / (gridU m * gridU (m + 1)) := by
        have hdEq : d = gridU (m + 1) - gridU m := rfl
        field_simp [huPos.ne', hu1Pos.ne']
        nlinarith only [hdEq]
      rw [hEq2]
      exact div_le_div_of_nonneg_left (sq_nonneg d) huPos (by nlinarith only [huPos, hu1])
    have hdsq : d ^ 2 / gridU (m + 1) ≤ d ^ 2 / gridU m :=
      div_le_div_of_nonneg_left (sq_nonneg d) huPos hule
    have hdiv : d / gridU (m + 1) - d ^ 2 / gridU (m + 1) ≤ (1 - Real.exp (-d)) / gridU (m + 1) := by
      have h2 := div_le_div_of_nonneg_right hexp hu1Pos.le
      rw [sub_div] at h2
      exact h2
    linarith only [hEq1, hdiv, hlog, hgap, hdsq]
  have herr :
      2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) / (gridT (m + 1) * gridU (m + 1)) ≤
        (384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by
    have hEq :
        2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) /
            (gridT (m + 1) * gridU (m + 1)) =
          2 * C * (Real.exp (-c * Real.sqrt (gridU m)) / gridU (m + 1)) := by
      field_simp [ht1Pos.ne', hu1Pos.ne']
    rw [hEq]
    have hdiv :
        Real.exp (-c * Real.sqrt (gridU m)) / gridU (m + 1) ≤
          Real.exp (-c * Real.sqrt (gridU m)) / gridU m :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le huPos hule
    have hstep1 :
        2 * C * (Real.exp (-c * Real.sqrt (gridU m)) / gridU (m + 1)) ≤
          2 * C * ((96 / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1))) :=
      mul_le_mul_of_nonneg_left (hdiv.trans (exp_neg_sqrt_gridU_le hc hm)) (by positivity)
    have hdiff_nonneg : 0 ≤ 1 / gridU m - 1 / gridU (m + 1) := by
      have := one_div_le_one_div_of_le huPos hule
      linarith only [this]
    have hcoef : 2 * C * (96 / c ^ 4) ≤ 384 * C / c ^ 4 := by
      have hc4 : 0 < c ^ 4 := by positivity
      have hpos : 0 ≤ C / c ^ 4 := div_nonneg hC.le hc4.le
      have hEq1 : 2 * C * (96 / c ^ 4) = 192 * (C / c ^ 4) := by ring
      have hEq2 : 384 * C / c ^ 4 = 384 * (C / c ^ 4) := by ring
      linarith only [hpos, hEq1, hEq2]
    have hstep2 :
        2 * C * ((96 / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1))) ≤
          (384 * C / c ^ 4) * (1 / gridU m - 1 / gridU (m + 1)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hdiff_nonneg
    exact hstep1.trans hstep2
  have hsplit :
      (gridT (m + 1) - gridT m) / (gridT (m + 1) * gridU (m + 1)) -
          2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) /
            (gridT (m + 1) * gridU (m + 1)) ≤
        (Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m)) /
          (gridT (m + 1) * gridU (m + 1)) := by
    have hnum :
        (gridT (m + 1) - gridT m) -
            2 * C * gridT (m + 1) * Real.exp (-c * Real.sqrt (gridU m)) ≤
          Chebyshev.theta (gridT (m + 1)) - Chebyshev.theta (gridT m) := by
      linarith only [hdiff]
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos ht1Pos hu1Pos).le
    rw [sub_div] at hdiv
    exact hdiv
  have hdelta := delta_sq_div_gridU_le hm
  have hdelta_nonneg : 0 ≤ d ^ 2 / gridU m := by positivity
  linarith only [hbase, hsplit, hmain, herr, hdelta, hdelta_nonneg]

private lemma grid_sum_asymp :
    ∃ K₀ > 0, ∀ M N : ℕ, 1 ≤ M → M ≤ N →
      |∑ p ∈ (Finset.Ioc ⌊gridT M⌋₊ ⌊gridT N⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
        Real.log (gridU N / gridU M)| ≤ K₀ / gridU M := by
  obtain ⟨C, hC, c, hc, hθ⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.abs_theta_sub_id_le_exp
  refine ⟨3 + 384 * C / c ^ 4, by positivity, ?_⟩
  intro M N hM hMN
  set K₀ := 3 + 384 * C / c ^ 4
  have hK₀ : 0 < K₀ := by positivity
  have huM : 0 < gridU M := lt_of_lt_of_le zero_lt_one (one_le_gridU hM)
  have huN : 0 < gridU N := lt_of_lt_of_le zero_lt_one (one_le_gridU (hM.trans hMN))
  have hpart := sum_Ioc_filter_eq_sum_Ico (P := Nat.Prime) gridT gridT_mono (fun p => 1 / (p : ℝ)) hMN
  have htel1 := sum_Ico_sub_eq_sub (fun m => Real.log (gridU m)) hMN
  have htel2 := sum_Ico_sub_eq_sub (fun m => -(1 / gridU m)) hMN
  have htel2' : ∑ m ∈ Finset.Ico M N, (1 / gridU m - 1 / gridU (m + 1)) = 1 / gridU M - 1 / gridU N := by
    have hEq :
        ∑ m ∈ Finset.Ico M N, (1 / gridU m - 1 / gridU (m + 1)) =
          ∑ m ∈ Finset.Ico M N, (-(1 / gridU (m + 1)) - -(1 / gridU m)) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      ring
    rw [hEq, htel2]
    ring
  have hlogEq : Real.log (gridU N / gridU M) = Real.log (gridU N) - Real.log (gridU M) :=
    Real.log_div huN.ne' huM.ne'
  have hupper :
      ∑ p ∈ (Finset.Ioc ⌊gridT M⌋₊ ⌊gridT N⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
        Real.log (gridU N / gridU M) + K₀ * (1 / gridU M - 1 / gridU N) := by
    rw [← hpart, hlogEq, ← htel1, ← htel2', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro m hm
    exact grid_block_upper hC hc hθ (hM.trans (Finset.mem_Ico.mp hm).1)
  have hlower :
      Real.log (gridU N / gridU M) - K₀ * (1 / gridU M - 1 / gridU N) ≤
        ∑ p ∈ (Finset.Ioc ⌊gridT M⌋₊ ⌊gridT N⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [← hpart, hlogEq, ← htel1, ← htel2', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro m hm
    exact grid_block_lower hC hc hθ (hM.trans (Finset.mem_Ico.mp hm).1)
  have herr_le : K₀ * (1 / gridU M - 1 / gridU N) ≤ K₀ / gridU M := by
    have hinvN : 0 ≤ 1 / gridU N := by positivity
    have hEq : K₀ * (1 / gridU M - 1 / gridU N) = K₀ / gridU M - K₀ * (1 / gridU N) := by ring
    nlinarith only [hK₀, hinvN, hEq]
  rw [abs_le]
  constructor <;> linarith only [hupper, hlower, herr_le]

private lemma log_gridU_succ_div_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (gridU (m + 1) / gridU m) ≤ 1 / (2 * gridU m) := by
  have hu : 1 ≤ gridU m := one_le_gridU hm
  have huPos : 0 < gridU m := by linarith only [hu]
  have hu1Pos : 0 < gridU (m + 1) := lt_of_lt_of_le huPos (gridU_mono (Nat.le_succ m))
  have h1 := log_div_le_sub_div huPos hu1Pos
  have h2 := gridU_sub_le hm
  have h3 : (gridU (m + 1) - gridU m) / gridU m ≤ 1 / (2 * gridU m) := by
    calc
      (gridU (m + 1) - gridU m) / gridU m ≤ (1 / (2 * gridU m)) / gridU m :=
        div_le_div_of_nonneg_right h2 huPos.le
      _ ≤ 1 / (2 * gridU m) := div_le_self (by positivity) hu
  linarith only [h1, h3]

private lemma sum_inv_primes_asymp_ge_three :
    ∃ K₁ > 0, ∀ a b : ℝ, 3 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
        Real.log (Real.log b / Real.log a)| ≤ K₁ / Real.log a := by
  obtain ⟨K₀, hK₀, hgrid⟩ := grid_sum_asymp
  refine ⟨2 * (K₀ + 1), by positivity, ?_⟩
  intro a b ha hab
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith only [this]
  have hlogA : 1 < Real.log a := by
    have h1 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
    rw [Real.log_exp] at h1
    exact h1.trans_le (Real.log_le_log (by norm_num) ha)
  have hlogApos : 0 < Real.log a := by linarith only [hlogA]
  have hlogB : Real.log a ≤ Real.log b := Real.log_le_log (by linarith only [ha]) hab
  have hlogBpos : 0 < Real.log b := by linarith only [hlogApos, hlogB]
  set M := ⌊(Real.log a) ^ 2⌋₊
  set N := ⌊(Real.log b) ^ 2⌋₊
  have hM : 1 ≤ M := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hlt : (Real.log a) ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one ((Real.log a) ^ 2)
    rw [h0, Nat.cast_zero] at hlt
    nlinarith only [hlogA, hlt]
  have hMN : M ≤ N := Nat.floor_mono (pow_le_pow_left₀ hlogApos.le hlogB 2)
  have hN : 1 ≤ N := hM.trans hMN
  have huM_le : gridU M ≤ Real.log a := by
    unfold gridU
    rw [Real.sqrt_le_left hlogApos.le]
    exact Nat.floor_le (sq_nonneg _)
  have hlogA_lt : Real.log a < gridU (M + 1) := by
    unfold gridU
    rw [Real.lt_sqrt hlogApos.le]
    have := Nat.lt_floor_add_one ((Real.log a) ^ 2)
    push_cast
    linarith only [this]
  have huN_le : gridU N ≤ Real.log b := by
    unfold gridU
    rw [Real.sqrt_le_left hlogBpos.le]
    exact Nat.floor_le (sq_nonneg _)
  have hlogB_lt : Real.log b < gridU (N + 1) := by
    unfold gridU
    rw [Real.lt_sqrt hlogBpos.le]
    have := Nat.lt_floor_add_one ((Real.log b) ^ 2)
    push_cast
    linarith only [this]
  have htM_le : gridT M ≤ a := by
    calc
      gridT M = Real.exp (gridU M) := rfl
      _ ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr huM_le
      _ = a := Real.exp_log (by linarith only [ha])
  have ha_lt : a < gridT (M + 1) := by
    calc
      a = Real.exp (Real.log a) := (Real.exp_log (by linarith only [ha])).symm
      _ < Real.exp (gridU (M + 1)) := Real.exp_lt_exp.mpr hlogA_lt
      _ = gridT (M + 1) := rfl
  have htN_le : gridT N ≤ b := by
    calc
      gridT N = Real.exp (gridU N) := rfl
      _ ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr huN_le
      _ = b := Real.exp_log (by linarith only [ha, hab])
  have hb_lt : b < gridT (N + 1) := by
    calc
      b = Real.exp (Real.log b) := (Real.exp_log (by linarith only [ha, hab])).symm
      _ < Real.exp (gridU (N + 1)) := Real.exp_lt_exp.mpr hlogB_lt
      _ = gridT (N + 1) := rfl
  have huM_pos : 0 < gridU M := lt_of_lt_of_le zero_lt_one (one_le_gridU hM)
  have huN_pos : 0 < gridU N := lt_of_lt_of_le zero_lt_one (one_le_gridU hN)
  have huM1_pos : 0 < gridU (M + 1) := lt_of_lt_of_le zero_lt_one (one_le_gridU (Nat.le_succ_of_le hM))
  have huN1_pos : 0 < gridU (N + 1) := lt_of_lt_of_le zero_lt_one (one_le_gridU (Nat.le_succ_of_le hN))
  have hinv_uM : 1 / gridU M ≤ 2 / Real.log a := by
    have hlt := Nat.lt_floor_add_one ((Real.log a) ^ 2)
    have hM2 : (Real.log a) ^ 2 ≤ 4 * (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith only [hlt, hM1]
    have hsq : (gridU M) ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
    have hle2 : Real.log a ≤ 2 * gridU M := by
      nlinarith only [hM2, hsq, hlogApos, huM_pos]
    rw [div_le_div_iff₀ huM_pos hlogApos]
    linarith only [hle2]
  have hlogErr :
      Real.log (gridU (N + 1) / gridU N) + Real.log (gridU (M + 1) / gridU M) ≤ 1 / gridU M := by
    have h1 := log_gridU_succ_div_le hN
    have h2 := log_gridU_succ_div_le hM
    have h3 : 1 / (2 * gridU N) ≤ 1 / (2 * gridU M) :=
      one_div_le_one_div_of_le (by linarith only [huM_pos])
        (by linarith only [gridU_mono hMN])
    have hEq : 1 / (2 * gridU M) + 1 / (2 * gridU M) = 1 / gridU M := by ring
    linarith only [h1, h2, h3, hEq]
  rw [abs_le]
  constructor
  · by_cases hcase : M + 1 ≤ N
    · have hsub :
          (Finset.Ioc ⌊gridT (M + 1)⌋₊ ⌊gridT N⌋₊).filter Nat.Prime ⊆
            (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpIoc, hprime⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hprime⟩
        · exact lt_of_le_of_lt (Nat.floor_mono ha_lt.le) (Finset.mem_Ioc.mp hpIoc).1
        · exact (Finset.mem_Ioc.mp hpIoc).2.trans (Nat.floor_mono htN_le)
      have hsum_le :
          ∑ p ∈ (Finset.Ioc ⌊gridT (M + 1)⌋₊ ⌊gridT N⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
            ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hg := (abs_le.mp (hgrid (M + 1) N (Nat.le_succ_of_le hM) hcase)).1
      have hK_le : K₀ / gridU (M + 1) ≤ K₀ / gridU M :=
        div_le_div_of_nonneg_left hK₀.le huM_pos (gridU_mono (Nat.le_succ M))
      have hlogDiff :
          Real.log (Real.log b / Real.log a) - Real.log (gridU N / gridU (M + 1)) ≤ 1 / gridU M := by
        have hEq :
            Real.log (Real.log b / Real.log a) - Real.log (gridU N / gridU (M + 1)) =
              Real.log (Real.log b / gridU N) + Real.log (gridU (M + 1) / Real.log a) := by
          rw [Real.log_div hlogBpos.ne' hlogApos.ne', Real.log_div huN_pos.ne' huM1_pos.ne',
            Real.log_div hlogBpos.ne' huN_pos.ne', Real.log_div huM1_pos.ne' hlogApos.ne']
          ring
        have hb1 : Real.log (Real.log b / gridU N) ≤ Real.log (gridU (N + 1) / gridU N) :=
          Real.log_le_log (div_pos hlogBpos huN_pos)
            (div_le_div_of_nonneg_right hlogB_lt.le huN_pos.le)
        have ha1 : Real.log (gridU (M + 1) / Real.log a) ≤ Real.log (gridU (M + 1) / gridU M) :=
          Real.log_le_log (div_pos huM1_pos hlogApos)
            (div_le_div_of_nonneg_left huM1_pos.le huM_pos huM_le)
        linarith only [hEq, hb1, ha1, hlogErr]
      have htot : (K₀ + 1) / gridU M ≤ 2 * (K₀ + 1) / Real.log a := by
        have h1 := mul_le_mul_of_nonneg_left hinv_uM (by linarith only [hK₀] : 0 ≤ K₀ + 1)
        have hEq1 : (K₀ + 1) * (1 / gridU M) = (K₀ + 1) / gridU M := by ring
        have hEq2 : (K₀ + 1) * (2 / Real.log a) = 2 * (K₀ + 1) / Real.log a := by ring
        linarith only [h1, hEq1, hEq2]
      have hEq3 : K₀ / gridU M + 1 / gridU M = (K₀ + 1) / gridU M := by ring
      linarith only [hsum_le, hg, hK_le, hlogDiff, htot, hEq3]
    · have hMN_eq : M = N := by omega
      have hsum_nonneg :
          0 ≤ ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hlogB_le : Real.log b < gridU (M + 1) := by simpa [hMN_eq] using hlogB_lt
      have hlog_small : Real.log (Real.log b / Real.log a) ≤ 1 / gridU M := by
        have h1 : Real.log (Real.log b / Real.log a) ≤ Real.log (gridU (M + 1) / gridU M) :=
          Real.log_le_log (div_pos hlogBpos hlogApos)
            (div_le_div₀ huM1_pos.le hlogB_le.le huM_pos huM_le)
        have h2 := log_gridU_succ_div_le hM
        have h3 : 1 / (2 * gridU M) ≤ 1 / gridU M := by
          have : 0 < 1 / gridU M := by positivity
          have hEq : 1 / (2 * gridU M) = (1 / 2) * (1 / gridU M) := by ring
          linarith only [this, hEq]
        linarith only [h1, h2, h3]
      have htot : 1 / gridU M ≤ 2 * (K₀ + 1) / Real.log a := by
        have h1 : 2 / Real.log a ≤ 2 * (K₀ + 1) / Real.log a :=
          div_le_div_of_nonneg_right (by linarith only [hK₀]) hlogApos.le
        linarith only [hinv_uM, h1]
      linarith only [hsum_nonneg, hlog_small, htot]
  · have hsub :
        (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime ⊆
          (Finset.Ioc ⌊gridT M⌋₊ ⌊gridT (N + 1)⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpIoc, hprime⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hprime⟩
      · exact lt_of_le_of_lt (Nat.floor_mono htM_le) (Finset.mem_Ioc.mp hpIoc).1
      · exact (Finset.mem_Ioc.mp hpIoc).2.trans (Nat.floor_mono hb_lt.le)
    have hsum_le :
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
          ∑ p ∈ (Finset.Ioc ⌊gridT M⌋₊ ⌊gridT (N + 1)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hg := (abs_le.mp (hgrid M (N + 1) hM (Nat.le_succ_of_le hMN))).2
    have hlogDiff :
        Real.log (gridU (N + 1) / gridU M) - Real.log (Real.log b / Real.log a) ≤ 1 / gridU M := by
      have hEq :
          Real.log (gridU (N + 1) / gridU M) - Real.log (Real.log b / Real.log a) =
            Real.log (gridU (N + 1) / Real.log b) + Real.log (Real.log a / gridU M) := by
        rw [Real.log_div huN1_pos.ne' huM_pos.ne', Real.log_div hlogBpos.ne' hlogApos.ne',
          Real.log_div huN1_pos.ne' hlogBpos.ne', Real.log_div hlogApos.ne' huM_pos.ne']
        ring
      have hb1 : Real.log (gridU (N + 1) / Real.log b) ≤ Real.log (gridU (N + 1) / gridU N) :=
        Real.log_le_log (div_pos huN1_pos hlogBpos)
          (div_le_div_of_nonneg_left huN1_pos.le huN_pos huN_le)
      have ha1 : Real.log (Real.log a / gridU M) ≤ Real.log (gridU (M + 1) / gridU M) :=
        Real.log_le_log (div_pos hlogApos huM_pos)
          (div_le_div_of_nonneg_right hlogA_lt.le huM_pos.le)
      linarith only [hEq, hb1, ha1, hlogErr]
    have htot : (K₀ + 1) / gridU M ≤ 2 * (K₀ + 1) / Real.log a := by
      have h1 := mul_le_mul_of_nonneg_left hinv_uM (by linarith only [hK₀] : 0 ≤ K₀ + 1)
      have hEq1 : (K₀ + 1) * (1 / gridU M) = (K₀ + 1) / gridU M := by ring
      have hEq2 : (K₀ + 1) * (2 / Real.log a) = 2 * (K₀ + 1) / Real.log a := by ring
      linarith only [h1, hEq1, hEq2]
    have hEq3 : K₀ / gridU M + 1 / gridU M = (K₀ + 1) / gridU M := by ring
    linarith only [hsum_le, hg, hlogDiff, htot, hEq3]

private lemma sum_inv_primes_small_le_one {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 1 := by
  have hsub : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime ⊆ {3} := by
    intro p hp
    have hpIoc := (Finset.mem_filter.mp hp).1
    have h2 : 2 ≤ ⌊a⌋₊ := (Nat.le_floor_iff (by linarith only [ha])).mpr (by norm_num; linarith only [ha])
    have h3 : ⌊b⌋₊ ≤ 3 := by
      have hlt : ⌊b⌋₊ < 4 := (Nat.floor_lt (by linarith only [ha, hab])).mpr (by norm_num; linarith only [hb])
      omega
    have hp1 := (Finset.mem_Ioc.mp hpIoc).1
    have hp2 := (Finset.mem_Ioc.mp hpIoc).2
    have hp3 : p = 3 := by omega
    simp [hp3]
  calc
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))
      ≤ ∑ p ∈ ({3} : Finset ℕ), (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by norm_num

theorem sum_inv_primes_asymp :
    ∃ C > 0, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
        Real.log (Real.log b / Real.log a)| ≤ C / Real.log a := by
  obtain ⟨K₁, hK₁, h3⟩ := sum_inv_primes_asymp_ge_three
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log zero_lt_two (by norm_num)
  have hL : 0 ≤ Real.log (Real.log 3 / Real.log 2) :=
    Real.log_nonneg ((one_le_div hlog2).mpr hlog23)
  set C := max K₁ (Real.log 3 * (1 + Real.log (Real.log 3 / Real.log 2) + K₁ / Real.log 3))
  have hC : 0 < C := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro a b ha hab
  have hlogA : 0 < Real.log a := lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two ha)
  have hlogB : 0 < Real.log b := lt_of_lt_of_le hlogA (Real.log_le_log (by linarith only [ha]) hab)
  by_cases ha3 : 3 ≤ a
  · exact (h3 a b ha3 hab).trans (div_le_div_of_nonneg_right (le_max_left _ _) hlogA.le)
  · have ha3' : a < 3 := lt_of_not_ge ha3
    have hlogA3 : Real.log a ≤ Real.log 3 := Real.log_le_log (by linarith only [ha]) ha3'.le
    have hCdiv :
        1 + Real.log (Real.log 3 / Real.log 2) + K₁ / Real.log 3 ≤ C / Real.log a := by
      have h1 :
          Real.log 3 * (1 + Real.log (Real.log 3 / Real.log 2) + K₁ / Real.log 3) ≤ C :=
        le_max_right _ _
      have h2 :
          1 + Real.log (Real.log 3 / Real.log 2) + K₁ / Real.log 3 ≤ C / Real.log 3 :=
        (le_div_iff₀' hlog3).mpr h1
      exact h2.trans (div_le_div_of_nonneg_left hC.le hlogA hlogA3)
    by_cases hb3 : b ≤ 3
    · have hsum0 : 0 ≤ ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hsum1 := sum_inv_primes_small_le_one ha hab hb3
      have hlog0 : 0 ≤ Real.log (Real.log b / Real.log a) :=
        Real.log_nonneg ((one_le_div hlogA).mpr (Real.log_le_log (by linarith only [ha]) hab))
      have hlog1 : Real.log (Real.log b / Real.log a) ≤ Real.log (Real.log 3 / Real.log 2) :=
        Real.log_le_log (div_pos hlogB hlogA)
          (div_le_div₀ hlog3.le (Real.log_le_log (by linarith only [ha, hab]) hb3) hlog2
            (Real.log_le_log zero_lt_two ha))
      have hK3 : 0 ≤ K₁ / Real.log 3 := div_nonneg hK₁.le hlog3.le
      rw [abs_le]
      constructor <;> linarith only [hsum0, hsum1, hlog0, hlog1, hCdiv, hK3]
    · have hb3' : 3 < b := lt_of_not_ge hb3
      have hdisj :
          Disjoint ((Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime)
            ((Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime) :=
        (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsplitSum :
          ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) =
            ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) +
              ∑ p ∈ (Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
        rw [← Finset.sum_union hdisj, ← Finset.filter_union,
          Finset.Ioc_union_Ioc_eq_Ioc (Nat.floor_mono ha3'.le) (Nat.floor_mono hb3'.le)]
      have hsplitLog :
          Real.log (Real.log b / Real.log a) =
            Real.log (Real.log 3 / Real.log a) + Real.log (Real.log b / Real.log 3) := by
        rw [Real.log_div hlogB.ne' hlogA.ne', Real.log_div hlog3.ne' hlogA.ne',
          Real.log_div hlogB.ne' hlog3.ne']
        ring
      have hpart1 :
          |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
              Real.log (Real.log 3 / Real.log a)| ≤
            1 + Real.log (Real.log 3 / Real.log 2) := by
        have hsum0 : 0 ≤ ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have hsum1 := sum_inv_primes_small_le_one ha ha3'.le le_rfl
        have hlog0 : 0 ≤ Real.log (Real.log 3 / Real.log a) :=
          Real.log_nonneg ((one_le_div hlogA).mpr hlogA3)
        have hlog1 : Real.log (Real.log 3 / Real.log a) ≤ Real.log (Real.log 3 / Real.log 2) :=
          Real.log_le_log (div_pos hlog3 hlogA)
            (div_le_div_of_nonneg_left hlog3.le hlog2 (Real.log_le_log zero_lt_two ha))
        rw [abs_le]
        constructor <;> linarith only [hsum0, hsum1, hlog0, hlog1]
      have hpart2 := h3 3 b le_rfl hb3'.le
      have htri :
          |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
              Real.log (Real.log b / Real.log a)| ≤
            |∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
                Real.log (Real.log 3 / Real.log a)| +
              |∑ p ∈ (Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
                Real.log (Real.log b / Real.log 3)| := by
        rw [hsplitSum, hsplitLog]
        have hEq :
            (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) +
                ∑ p ∈ (Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
              (Real.log (Real.log 3 / Real.log a) + Real.log (Real.log b / Real.log 3)) =
            (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊(3 : ℝ)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
                Real.log (Real.log 3 / Real.log a)) +
              (∑ p ∈ (Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) -
                Real.log (Real.log b / Real.log 3)) := by ring
        rw [hEq]
        exact abs_add_le _ _
      linarith only [htri, hpart1, hpart2, hCdiv]

theorem sum_inv_primes_lower :
    ∃ C > 0, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      Real.log (Real.log b / Real.log a) - C ≤
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
  obtain ⟨C₀, hC₀, h⟩ := sum_inv_primes_asymp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2, div_pos hC₀ hlog2, ?_⟩
  intro a b ha hab
  have h1 := (abs_le.mp (h a b ha hab)).1
  have h2 : C₀ / Real.log a ≤ C₀ / Real.log 2 :=
    div_le_div_of_nonneg_left hC₀.le hlog2 (Real.log_le_log zero_lt_two ha)
  linarith only [h1, h2]

theorem sum_inv_primes_upper :
    ∃ C > 0, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + C := by
  obtain ⟨C₀, hC₀, h⟩ := sum_inv_primes_asymp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2, div_pos hC₀ hlog2, ?_⟩
  intro a b ha hab
  have h1 := (abs_le.mp (h a b ha hab)).2
  have h2 : C₀ / Real.log a ≤ C₀ / Real.log 2 :=
    div_le_div_of_nonneg_left hC₀.le hlog2 (Real.log_le_log zero_lt_two ha)
  linarith only [h1, h2]

private lemma weighted_step_upper {α β u v : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hαu : α ≤ u) (huv : u < v) (hvβ : v ≤ β) :
    Real.log (v / u) / (1 - v) ≤
      (Real.log (v / (1 - v)) - Real.log (u / (1 - u))) +
        (v - u) ^ 2 * (1 / (α ^ 2 * (1 - β)) + 1 / (1 - β) ^ 2) := by
  have hu : 0 < u := lt_of_lt_of_le hα hαu
  have hv : 0 < v := lt_trans hu huv
  have h1v : 0 < 1 - v := by linarith only [hvβ, hβ]
  have h1u : 0 < 1 - u := by linarith only [huv, h1v]
  have h1β : 0 < 1 - β := by linarith only [hβ]
  set h := v - u
  have hh : 0 < h := by linarith only [huv]
  have hstep1 : Real.log (v / u) / (1 - v) ≤ h / (u * (1 - v)) := by
    calc
      Real.log (v / u) / (1 - v) ≤ (h / u) / (1 - v) :=
        div_le_div_of_nonneg_right (log_div_le_sub_div hu hv) h1v.le
      _ = h / (u * (1 - v)) := by rw [div_div]
  have hEq :
      h / (u * (1 - v)) - (h / v + h / (1 - u)) =
        h ^ 2 / (u * v * (1 - v)) + h ^ 2 / ((1 - v) * (1 - u)) := by
    have hhEq : h = v - u := rfl
    field_simp [hu.ne', hv.ne', h1v.ne', h1u.ne']
    nlinarith only [hhEq]
  have hbd1 : h ^ 2 / (u * v * (1 - v)) ≤ h ^ 2 / (α ^ 2 * (1 - β)) := by
    refine div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) ?_
    have huv_ge : α ^ 2 ≤ u * v := by
      nlinarith only [hα, hαu, huv]
    have h1v_ge : 1 - β ≤ 1 - v := by linarith only [hvβ]
    exact mul_le_mul huv_ge h1v_ge h1β.le (mul_nonneg hu.le hv.le)
  have hbd2 : h ^ 2 / ((1 - v) * (1 - u)) ≤ h ^ 2 / (1 - β) ^ 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) ?_
    have h1v_ge : 1 - β ≤ 1 - v := by linarith only [hvβ]
    have h1u_ge : 1 - β ≤ 1 - u := by linarith only [huv, hvβ]
    nlinarith only [h1β, h1v_ge, h1u_ge]
  have hlog1 : h / v ≤ Real.log (v / u) := sub_div_le_log_div hu hv
  have hlog2 : h / (1 - u) ≤ Real.log ((1 - u) / (1 - v)) := by
    have htmp := sub_div_le_log_div h1v h1u
    have hEq2 : (1 - u) - (1 - v) = h := by ring
    rw [hEq2] at htmp
    exact htmp
  have hlogSum :
      Real.log (v / u) + Real.log ((1 - u) / (1 - v)) =
        Real.log (v / (1 - v)) - Real.log (u / (1 - u)) := by
    rw [Real.log_div hv.ne' hu.ne', Real.log_div h1u.ne' h1v.ne',
      Real.log_div hv.ne' h1v.ne', Real.log_div hu.ne' h1u.ne']
    ring
  have hEq3 :
      h ^ 2 / (α ^ 2 * (1 - β)) + h ^ 2 / (1 - β) ^ 2 =
        h ^ 2 * (1 / (α ^ 2 * (1 - β)) + 1 / (1 - β) ^ 2) := by ring
  linarith only [hstep1, hEq, hbd1, hbd2, hlog1, hlog2, hlogSum, hEq3]

private lemma weighted_step_lower {α β u v : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hαu : α ≤ u) (huv : u < v) (hvβ : v ≤ β) :
    (Real.log (v / (1 - v)) - Real.log (u / (1 - u))) -
        (v - u) ^ 2 * (1 / (α ^ 2 * (1 - β)) + 1 / (1 - β) ^ 2) ≤
      Real.log (v / u) / (1 - u) := by
  have hu : 0 < u := lt_of_lt_of_le hα hαu
  have hv : 0 < v := lt_trans hu huv
  have h1v : 0 < 1 - v := by linarith only [hvβ, hβ]
  have h1u : 0 < 1 - u := by linarith only [huv, h1v]
  have h1β : 0 < 1 - β := by linarith only [hβ]
  set h := v - u
  have hstep1 : h / (v * (1 - u)) ≤ Real.log (v / u) / (1 - u) := by
    calc
      h / (v * (1 - u)) = (h / v) / (1 - u) := by rw [div_div]
      _ ≤ Real.log (v / u) / (1 - u) :=
        div_le_div_of_nonneg_right (sub_div_le_log_div hu hv) h1u.le
  have hEq :
      (h / u + h / (1 - v)) - h / (v * (1 - u)) =
        h ^ 2 / (u * v * (1 - u)) + h ^ 2 / ((1 - v) * (1 - u)) := by
    have hhEq : h = v - u := rfl
    field_simp [hu.ne', hv.ne', h1v.ne', h1u.ne']
    nlinarith only [hhEq]
  have hbd1 : h ^ 2 / (u * v * (1 - u)) ≤ h ^ 2 / (α ^ 2 * (1 - β)) := by
    refine div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) ?_
    have huv_ge : α ^ 2 ≤ u * v := by nlinarith only [hα, hαu, huv]
    have h1u_ge : 1 - β ≤ 1 - u := by linarith only [huv, hvβ]
    exact mul_le_mul huv_ge h1u_ge h1β.le (mul_nonneg hu.le hv.le)
  have hbd2 : h ^ 2 / ((1 - v) * (1 - u)) ≤ h ^ 2 / (1 - β) ^ 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) ?_
    have h1v_ge : 1 - β ≤ 1 - v := by linarith only [hvβ]
    have h1u_ge : 1 - β ≤ 1 - u := by linarith only [huv, hvβ]
    nlinarith only [h1β, h1v_ge, h1u_ge]
  have hlog1 : Real.log (v / u) ≤ h / u := log_div_le_sub_div hu hv
  have hlog2 : Real.log ((1 - u) / (1 - v)) ≤ h / (1 - v) := by
    have htmp := log_div_le_sub_div h1v h1u
    have hEq2 : (1 - u) - (1 - v) = h := by ring
    rw [hEq2] at htmp
    exact htmp
  have hlogSum :
      Real.log (v / u) + Real.log ((1 - u) / (1 - v)) =
        Real.log (v / (1 - v)) - Real.log (u / (1 - u)) := by
    rw [Real.log_div hv.ne' hu.ne', Real.log_div h1u.ne' h1v.ne',
      Real.log_div hv.ne' h1v.ne', Real.log_div hu.ne' h1u.ne']
    ring
  have hEq3 :
      h ^ 2 / (α ^ 2 * (1 - β)) + h ^ 2 / (1 - β) ^ 2 =
        h ^ 2 * (1 / (α ^ 2 * (1 - β)) + 1 / (1 - β) ^ 2) := by ring
  linarith only [hstep1, hEq, hbd1, hbd2, hlog1, hlog2, hlogSum, hEq3]

private lemma weighted_subinterval_bounds {x u v : ℝ} (hx1 : 1 < x)
    (huv : u ≤ v) (hv1 : v < 1) :
    (∑ p ∈ (Finset.Ioc ⌊x ^ u⌋₊ ⌊x ^ v⌋₊).filter Nat.Prime, (1 / (p : ℝ))) /
        ((1 - u) * Real.log x) ≤
      ∑ p ∈ (Finset.Ioc ⌊x ^ u⌋₊ ⌊x ^ v⌋₊).filter Nat.Prime,
        1 / ((p : ℝ) * Real.log (x / (p : ℝ))) ∧
    ∑ p ∈ (Finset.Ioc ⌊x ^ u⌋₊ ⌊x ^ v⌋₊).filter Nat.Prime,
        1 / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
      (∑ p ∈ (Finset.Ioc ⌊x ^ u⌋₊ ⌊x ^ v⌋₊).filter Nat.Prime, (1 / (p : ℝ))) /
        ((1 - v) * Real.log x) := by
  have hx0 : 0 < x := by linarith only [hx1]
  have hL : 0 < Real.log x := Real.log_pos hx1
  have h1v : 0 < 1 - v := by linarith only [hv1]
  have h1u : 0 < 1 - u := by linarith only [huv, h1v]
  have hxuPos : 0 < x ^ u := Real.rpow_pos_of_pos hx0 u
  have hxvPos : 0 < x ^ v := Real.rpow_pos_of_pos hx0 v
  constructor
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum ?_
    intro p hp
    have hpIoc := (Finset.mem_filter.mp hp).1
    have hlo : x ^ u < (p : ℝ) := (Nat.floor_lt hxuPos.le).mp (Finset.mem_Ioc.mp hpIoc).1
    have hhi : (p : ℝ) ≤ x ^ v := (Nat.le_floor_iff hxvPos.le).mp (Finset.mem_Ioc.mp hpIoc).2
    have hpPos : (0 : ℝ) < (p : ℝ) := lt_trans hxuPos hlo
    have hlogP_lo : u * Real.log x < Real.log (p : ℝ) := by
      have := Real.log_lt_log hxuPos hlo
      rwa [Real.log_rpow hx0] at this
    have hlogP_hi : Real.log (p : ℝ) ≤ v * Real.log x := by
      have := Real.log_le_log hpPos hhi
      rwa [Real.log_rpow hx0] at this
    have hlogXP : Real.log (x / (p : ℝ)) = Real.log x - Real.log (p : ℝ) :=
      Real.log_div hx0.ne' hpPos.ne'
    have hlogXP_pos : 0 < Real.log (x / (p : ℝ)) := by
      rw [hlogXP]
      nlinarith only [hL, h1v, hlogP_hi]
    have hlogXP_le : Real.log (x / (p : ℝ)) ≤ (1 - u) * Real.log x := by
      rw [hlogXP]
      linarith only [hlogP_lo]
    calc
      1 / (p : ℝ) / ((1 - u) * Real.log x) = 1 / ((p : ℝ) * ((1 - u) * Real.log x)) := by
        rw [div_div]
      _ ≤ 1 / ((p : ℝ) * Real.log (x / (p : ℝ))) :=
        one_div_le_one_div_of_le (mul_pos hpPos hlogXP_pos)
          (mul_le_mul_of_nonneg_left hlogXP_le hpPos.le)
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum ?_
    intro p hp
    have hpIoc := (Finset.mem_filter.mp hp).1
    have hlo : x ^ u < (p : ℝ) := (Nat.floor_lt hxuPos.le).mp (Finset.mem_Ioc.mp hpIoc).1
    have hhi : (p : ℝ) ≤ x ^ v := (Nat.le_floor_iff hxvPos.le).mp (Finset.mem_Ioc.mp hpIoc).2
    have hpPos : (0 : ℝ) < (p : ℝ) := lt_trans hxuPos hlo
    have hlogP_hi : Real.log (p : ℝ) ≤ v * Real.log x := by
      have := Real.log_le_log hpPos hhi
      rwa [Real.log_rpow hx0] at this
    have hlogXP : Real.log (x / (p : ℝ)) = Real.log x - Real.log (p : ℝ) :=
      Real.log_div hx0.ne' hpPos.ne'
    have hlogXP_ge : (1 - v) * Real.log x ≤ Real.log (x / (p : ℝ)) := by
      rw [hlogXP]
      linarith only [hlogP_hi]
    calc
      1 / ((p : ℝ) * Real.log (x / (p : ℝ)))
        ≤ 1 / ((p : ℝ) * ((1 - v) * Real.log x)) :=
          one_div_le_one_div_of_le (mul_pos hpPos (mul_pos h1v hL))
            (mul_le_mul_of_nonneg_left hlogXP_ge hpPos.le)
      _ = 1 / (p : ℝ) / ((1 - v) * Real.log x) := by rw [div_div]

theorem sum_inv_primes_weighted_log_bound (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → 2 ≤ x ^ α →
      |∑ p ∈ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime,
          1 / ((p : ℝ) * Real.log (x / (p : ℝ))) -
        Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log x| ≤
          C / (Real.log x * Real.sqrt (Real.log x)) := by
  obtain ⟨C₀, hC₀, hMert⟩ := sum_inv_primes_asymp
  have h1β : 0 < 1 - β := by linarith only [hβ]
  have h1α : 0 < 1 - α := by linarith only [hαβ, hβ]
  set M := 1 / (α ^ 2 * (1 - β)) + 1 / (1 - β) ^ 2
  set C := 2 * (β - α) ^ 2 * M + 2 * C₀ / (α * (1 - β))
  have hMpos : 0 < M := by positivity
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  intro x hxpos hxα
  set L := Real.log x
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have hL_ge : Real.log 2 ≤ α * L := by
    have h1 := Real.log_le_log zero_lt_two hxα
    rwa [Real.log_rpow hxpos] at h1
  have hL_half : (1 / 2 : ℝ) < L := by
    have hα1 : α < 1 := lt_trans hαβ hβ
    nlinarith only [hlog2, hL_ge, hα, hα1]
  have hLpos : 0 < L := by linarith only [hL_half]
  have hx1 : 1 < x := (Real.log_pos_iff hxpos.le).mp hLpos
  have hsqLpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsqL_half : (1 / 2 : ℝ) < Real.sqrt L := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hL_half]
  set K : ℕ := max 1 ⌊Real.sqrt L⌋₊
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt L := by
    have h1 : (1 : ℝ) ≤ 2 * Real.sqrt L := by linarith only [hsqL_half]
    have h2 : (⌊Real.sqrt L⌋₊ : ℝ) ≤ 2 * Real.sqrt L := by
      have := Nat.floor_le hsqLpos.le
      linarith only [this, hsqLpos]
    have hmax : (K : ℝ) = max (1 : ℝ) (⌊Real.sqrt L⌋₊ : ℝ) := by
      simp [K]
    rw [hmax]
    exact max_le h1 h2
  have hinvK_le : 1 / (K : ℝ) ≤ 2 / Real.sqrt L := by
    have hlt : Real.sqrt L < (⌊Real.sqrt L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hleK : (⌊Real.sqrt L⌋₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 ⌊Real.sqrt L⌋₊
    have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h2K : Real.sqrt L ≤ 2 * (K : ℝ) := by linarith only [hlt, hleK, h1K]
    rw [div_le_div_iff₀ hKpos hsqLpos]
    linarith only [h2K]
  set h : ℝ := (β - α) / (K : ℝ)
  have hhPos : 0 < h := div_pos (by linarith only [hαβ]) hKpos
  let u : ℕ → ℝ := fun i => α + (i : ℝ) * h
  let a : ℕ → ℝ := fun i => x ^ (u i)
  have ha_mono : Monotone a := by
    intro i j hij
    exact Real.rpow_le_rpow_of_exponent_le hx1.le
      (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hhPos.le) α)
  have hu0 : u 0 = α := by simp [u]
  have huK : u K = β := by
    dsimp only [u]
    have : (K : ℝ) * h = β - α := mul_div_cancel₀ (β - α) hKpos.ne'
    linarith only [this]
  have ha0 : a 0 = x ^ α := by simp [a, hu0]
  have haK : a K = x ^ β := by simp [a, huK]
  have hpart := sum_Ioc_filter_eq_sum_Ico (P := Nat.Prime) a ha_mono
    (fun p => 1 / ((p : ℝ) * Real.log (x / (p : ℝ)))) (Nat.zero_le K)
  rw [ha0, haK] at hpart
  let F : ℝ → ℝ := fun t => Real.log (t / (1 - t))
  have hF_tel : ∑ i ∈ Finset.Ico 0 K, (F (u (i + 1)) - F (u i)) / L =
      Real.log ((β * (1 - α)) / (α * (1 - β))) / L := by
    rw [← Finset.sum_div, sum_Ico_sub_eq_sub (fun i => F (u i)) (Nat.zero_le K), hu0, huK]
    congr 1
    dsimp only [F]
    have hEq :
        Real.log (β / (1 - β)) - Real.log (α / (1 - α)) =
          Real.log ((β / (1 - β)) / (α / (1 - α))) :=
      (Real.log_div (div_pos (lt_trans hα hαβ) h1β).ne' (div_pos hα h1α).ne').symm
    rw [hEq]
    congr 1
    field_simp [hα.ne', h1β.ne', h1α.ne']
  set E := h ^ 2 * M / L + C₀ / (α * (1 - β) * L ^ 2)
  have hE_sum : ∑ _i ∈ Finset.Ico 0 K, E ≤ C / (L * Real.sqrt L) := by
    rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    have hterm1 : (K : ℝ) * (h ^ 2 * M / L) ≤ 2 * (β - α) ^ 2 * M / (L * Real.sqrt L) := by
      have hEq1 : (K : ℝ) * (h ^ 2 * M / L) = ((β - α) ^ 2 * M / L) * (1 / (K : ℝ)) := by
        dsimp only [h]
        field_simp [hKpos.ne', hLpos.ne']
      rw [hEq1]
      calc
        ((β - α) ^ 2 * M / L) * (1 / (K : ℝ))
          ≤ ((β - α) ^ 2 * M / L) * (2 / Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hinvK_le (by positivity)
        _ = 2 * (β - α) ^ 2 * M / (L * Real.sqrt L) := by ring
    have hterm2 :
        (K : ℝ) * (C₀ / (α * (1 - β) * L ^ 2)) ≤
          2 * C₀ / (α * (1 - β)) / (L * Real.sqrt L) := by
      have h1 := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ C₀ / (α * (1 - β) * L ^ 2))
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
      have hEq2 :
          2 * Real.sqrt L * (C₀ / (α * (1 - β) * L ^ 2)) =
            2 * C₀ / (α * (1 - β)) / (L * Real.sqrt L) := by
        field_simp [hα.ne', h1β.ne', hLpos.ne', hsqLpos.ne']
        nlinarith only [hsq]
      linarith only [h1, hEq2]
    have hEqC :
        2 * (β - α) ^ 2 * M / (L * Real.sqrt L) +
            2 * C₀ / (α * (1 - β)) / (L * Real.sqrt L) =
          C / (L * Real.sqrt L) := by
      dsimp only [C]
      ring
    have hEqL : (K : ℝ) * E = (K : ℝ) * (h ^ 2 * M / L) + (K : ℝ) * (C₀ / (α * (1 - β) * L ^ 2)) := by
      dsimp only [E]
      ring
    linarith only [hEqL, hterm1, hterm2, hEqC]
  have hstep : ∀ i ∈ Finset.Ico 0 K,
      (F (u (i + 1)) - F (u i)) / L - E ≤
        ∑ p ∈ (Finset.Ioc ⌊a i⌋₊ ⌊a (i + 1)⌋₊).filter Nat.Prime,
          1 / ((p : ℝ) * Real.log (x / (p : ℝ))) ∧
      ∑ p ∈ (Finset.Ioc ⌊a i⌋₊ ⌊a (i + 1)⌋₊).filter Nat.Prime,
          1 / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
        (F (u (i + 1)) - F (u i)) / L + E := by
    intro i hi
    have hiK : i < K := (Finset.mem_Ico.mp hi).2
    have hαu : α ≤ u i := by
      dsimp only [u]
      have : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hhPos.le
      linarith only [this]
    have huv : u i < u (i + 1) := by
      dsimp only [u]
      push_cast
      linarith only [hhPos]
    have hvβ : u (i + 1) ≤ β := by
      have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hiK
      have h1 : ((i + 1 : ℕ) : ℝ) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hi1 hhPos.le
      have h2 : (K : ℝ) * h = β - α := mul_div_cancel₀ (β - α) hKpos.ne'
      dsimp only [u]
      linarith only [h1, h2]
    have hui1_lt1 : u (i + 1) < 1 := lt_of_le_of_lt hvβ hβ
    have h1ui1 : 0 < 1 - u (i + 1) := by linarith only [hui1_lt1]
    have h1ui : 0 < 1 - u i := by linarith only [huv, h1ui1]
    have hai_ge2 : 2 ≤ a i := hxα.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hαu)
    have hai_le : a i ≤ a (i + 1) := ha_mono (Nat.le_succ i)
    have hsub := weighted_subinterval_bounds hx1 huv.le hui1_lt1
    have hmert := hMert (a i) (a (i + 1)) hai_ge2 hai_le
    have hlogAi : Real.log (a i) = u i * L := Real.log_rpow hxpos (u i)
    have hlogAi1 : Real.log (a (i + 1)) = u (i + 1) * L := Real.log_rpow hxpos (u (i + 1))
    have hlogRatio : Real.log (Real.log (a (i + 1)) / Real.log (a i)) =
        Real.log (u (i + 1) / u i) := by
      rw [hlogAi, hlogAi1, mul_div_mul_right _ _ hLpos.ne']
    rw [hlogRatio, hlogAi] at hmert
    have hmertLo := (abs_le.mp hmert).1
    have hmertHi := (abs_le.mp hmert).2
    have hC0_le : C₀ / (u i * L) ≤ C₀ / (α * L) :=
      div_le_div_of_nonneg_left hC₀.le (mul_pos hα hLpos)
        (mul_le_mul_of_nonneg_right hαu hLpos.le)
    have hdiff_u : u (i + 1) - u i = h := by
      dsimp only [u]
      push_cast
      ring
    constructor
    · have h1 :
          (Real.log (u (i + 1) / u i) - C₀ / (α * L)) / ((1 - u i) * L) ≤
            (∑ p ∈ (Finset.Ioc ⌊a i⌋₊ ⌊a (i + 1)⌋₊).filter Nat.Prime, (1 / (p : ℝ))) /
              ((1 - u i) * L) :=
        div_le_div_of_nonneg_right (by linarith only [hmertLo, hC0_le]) (mul_pos h1ui hLpos).le
      have h2 := weighted_step_lower hα hβ hαu huv hvβ
      rw [hdiff_u] at h2
      have h2' := div_le_div_of_nonneg_right h2 hLpos.le
      have h3 :
          C₀ / (α * L) / ((1 - u i) * L) ≤ C₀ / (α * (1 - β) * L ^ 2) := by
        have hEq1 : C₀ / (α * L) / ((1 - u i) * L) = C₀ / (α * (1 - u i) * L ^ 2) := by
          field_simp [hα.ne', h1ui.ne', hLpos.ne']
        rw [hEq1]
        refine div_le_div_of_nonneg_left hC₀.le (by positivity) ?_
        have h1ui_ge : 1 - β ≤ 1 - u i := by linarith only [huv, hvβ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ui_ge hα.le) (sq_nonneg L)
      have hEqA :
          (Real.log (u (i + 1) / u i) - C₀ / (α * L)) / ((1 - u i) * L) =
            Real.log (u (i + 1) / u i) / (1 - u i) / L - C₀ / (α * L) / ((1 - u i) * L) := by
        field_simp [h1ui.ne', hLpos.ne']
      have hEqB :
          ((F (u (i + 1)) - F (u i)) - h ^ 2 * M) / L =
            (F (u (i + 1)) - F (u i)) / L - h ^ 2 * M / L := by ring
      have hEqE : E = h ^ 2 * M / L + C₀ / (α * (1 - β) * L ^ 2) := rfl
      linarith only [hsub.1, h1, h2', h3, hEqA, hEqB, hEqE]
    · have h1 :
          (∑ p ∈ (Finset.Ioc ⌊a i⌋₊ ⌊a (i + 1)⌋₊).filter Nat.Prime, (1 / (p : ℝ))) /
              ((1 - u (i + 1)) * L) ≤
            (Real.log (u (i + 1) / u i) + C₀ / (α * L)) / ((1 - u (i + 1)) * L) :=
        div_le_div_of_nonneg_right (by linarith only [hmertHi, hC0_le]) (mul_pos h1ui1 hLpos).le
      have h2 := weighted_step_upper hα hβ hαu huv hvβ
      rw [hdiff_u] at h2
      have h2' := div_le_div_of_nonneg_right h2 hLpos.le
      have h3 :
          C₀ / (α * L) / ((1 - u (i + 1)) * L) ≤ C₀ / (α * (1 - β) * L ^ 2) := by
        have hEq1 : C₀ / (α * L) / ((1 - u (i + 1)) * L) = C₀ / (α * (1 - u (i + 1)) * L ^ 2) := by
          field_simp [hα.ne', h1ui1.ne', hLpos.ne']
        rw [hEq1]
        refine div_le_div_of_nonneg_left hC₀.le (by positivity) ?_
        have h1ui1_ge : 1 - β ≤ 1 - u (i + 1) := by linarith only [hvβ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ui1_ge hα.le) (sq_nonneg L)
      have hEqA :
          (Real.log (u (i + 1) / u i) + C₀ / (α * L)) / ((1 - u (i + 1)) * L) =
            Real.log (u (i + 1) / u i) / (1 - u (i + 1)) / L +
              C₀ / (α * L) / ((1 - u (i + 1)) * L) := by
        field_simp [h1ui1.ne', hLpos.ne']
      have hEqB :
          ((F (u (i + 1)) - F (u i)) + h ^ 2 * M) / L =
            (F (u (i + 1)) - F (u i)) / L + h ^ 2 * M / L := by ring
      have hEqE : E = h ^ 2 * M / L + C₀ / (α * (1 - β) * L ^ 2) := rfl
      linarith only [hsub.2, h1, h2', h3, hEqA, hEqB, hEqE]
  rw [abs_le]
  constructor
  · have hlo :
        ∑ i ∈ Finset.Ico 0 K, ((F (u (i + 1)) - F (u i)) / L - E) ≤
          ∑ p ∈ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime,
            1 / ((p : ℝ) * Real.log (x / (p : ℝ))) := by
      rw [← hpart]
      exact Finset.sum_le_sum (fun i hi => (hstep i hi).1)
    rw [Finset.sum_sub_distrib, hF_tel] at hlo
    linarith only [hlo, hE_sum]
  · have hhi :
        ∑ p ∈ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime,
            1 / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
          ∑ i ∈ Finset.Ico 0 K, ((F (u (i + 1)) - F (u i)) / L + E) := by
      rw [← hpart]
      exact Finset.sum_le_sum (fun i hi => (hstep i hi).2)
    rw [Finset.sum_add_distrib, hF_tel] at hhi
    linarith only [hhi, hE_sum]

theorem sum_inv_primes_weighted_log (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ β⌋₊).filter Nat.Prime,
          1 / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))) -
        Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (n : ℝ)| ≤
          ε / Real.log (n : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := sum_inv_primes_weighted_log_bound α β hα hαβ hβ
  intro ε hε
  set X₀ : ℝ := max (Real.exp (Real.log 2 / α)) (Real.exp ((C / ε) ^ 2))
  refine ⟨⌈X₀⌉₊ + 1, ?_⟩
  intro n hn
  have hn_gt : X₀ < (n : ℝ) := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [h1, h2]
  have hX0_pos : 0 < X₀ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hX0_pos hn_gt
  have hlog_ge1 : Real.log 2 / α ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (Real.log 2 / α) ≤ (n : ℝ) := (le_max_left _ _).trans hn_gt.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hnα : 2 ≤ (n : ℝ) ^ α := by
    have h1 : Real.log 2 ≤ α * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_ge1 hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    have h2 : Real.log 2 ≤ Real.log ((n : ℝ) ^ α) := by
      rwa [Real.log_rpow hn_pos]
    have h3 := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log zero_lt_two, Real.exp_log (Real.rpow_pos_of_pos hn_pos α)] at h3
  have hlog_ge2 : (C / ε) ^ 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp ((C / ε) ^ 2) ≤ (n : ℝ) := (le_max_right _ _).trans hn_gt.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hsq : C / ε ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (div_nonneg hC.le hε.le) (le_trans (sq_nonneg _) hlog_ge2)]
    exact hlog_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) hα) hlog_ge1
  have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hCsq : C / Real.sqrt (Real.log (n : ℝ)) ≤ ε := by
    rw [div_le_iff₀ hsq_pos]
    have := mul_le_mul_of_nonneg_left hsq hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hmain := hbd (n : ℝ) hn_pos hnα
  have herr : C / (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤ ε / Real.log (n : ℝ) := by
    calc
      C / (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
        = (C / Real.sqrt (Real.log (n : ℝ))) / Real.log (n : ℝ) := by
          field_simp [hlog_pos.ne', hsq_pos.ne']
      _ ≤ ε / Real.log (n : ℝ) := div_le_div_of_nonneg_right hCsq hlog_pos.le
  exact hmain.trans herr

private lemma filter_hit_primes_eq_Ioc {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2) =
      (Finset.Ioc ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ⌊(n : ℝ) ^ ((2 : ℝ) / 5)⌋₊).filter Nat.Prime := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, hprime, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, hprime⟩
    · rw [Nat.floor_lt (Real.rpow_nonneg hnPos.le _)]
      have h1R : (n : ℝ) < (p : ℝ) ^ (3 : ℕ) := by exact_mod_cast h1
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hlt : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) := by
        linarith only [h1R, hpow]
      exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hnPos.le _) (Nat.cast_nonneg p) (by norm_num)).mp hlt
    · rw [Nat.le_floor_iff (Real.rpow_nonneg hnPos.le _)]
      have h2R : (p : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := by exact_mod_cast h2
      have hpow : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hle : (p : ℝ) ^ (5 : ℕ) ≤ ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) := by
        linarith only [h2R, hpow]
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) (Real.rpow_nonneg hnPos.le _) (by norm_num)).mp hle
  · rintro ⟨⟨h1, h2⟩, hprime⟩
    have hlo : (n : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hnPos.le _)).mp h1
    have hhi : (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) :=
      (Nat.le_floor_iff (Real.rpow_nonneg hnPos.le _)).mp h2
    have hpn : p ≤ n := by
      have hle : (p : ℝ) ≤ (n : ℝ) := by
        calc
          (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := hhi
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact_mod_cast hle
    refine ⟨⟨hprime.two_le, hpn⟩, hprime, ?_, ?_⟩
    · have hpow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hlt : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hlo (Real.rpow_nonneg hnPos.le _) (by norm_num)
      rw [hpow] at hlt
      exact_mod_cast hlt
    · have hpow : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hle : (p : ℝ) ^ (5 : ℕ) ≤ ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hhi 5
      rw [hpow] at hle
      exact_mod_cast hle

private lemma filter_B0_primes_eq_Ioc {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ n ^ 2 < p ^ 5 ∧ p ^ 2 ≤ n) =
      (Finset.Ioc ⌊(n : ℝ) ^ ((2 : ℝ) / 5)⌋₊ ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊).filter Nat.Prime := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, hprime, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, hprime⟩
    · rw [Nat.floor_lt (Real.rpow_nonneg hnPos.le _)]
      have h1R : (n : ℝ) ^ (2 : ℕ) < (p : ℝ) ^ (5 : ℕ) := by exact_mod_cast h1
      have hpow : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hlt : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) < (p : ℝ) ^ (5 : ℕ) := by
        linarith only [h1R, hpow]
      exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hnPos.le _) (Nat.cast_nonneg p) (by norm_num)).mp hlt
    · rw [Nat.le_floor_iff (Real.rpow_nonneg hnPos.le _)]
      have h2R : (p : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast h2
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hle : (p : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
        linarith only [h2R, hpow]
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) (Real.rpow_nonneg hnPos.le _) (by norm_num)).mp hle
  · rintro ⟨⟨h1, h2⟩, hprime⟩
    have hlo : (n : ℝ) ^ ((2 : ℝ) / 5) < (p : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hnPos.le _)).mp h1
    have hhi : (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (Nat.le_floor_iff (Real.rpow_nonneg hnPos.le _)).mp h2
    have hpn : p ≤ n := by
      have hle : (p : ℝ) ≤ (n : ℝ) := by
        calc
          (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hhi
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact_mod_cast hle
    refine ⟨⟨hprime.two_le, hpn⟩, hprime, ?_, ?_⟩
    · have hpow : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hlt : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) < (p : ℝ) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hlo (Real.rpow_nonneg hnPos.le _) (by norm_num)
      rw [hpow] at hlt
      exact_mod_cast hlt
    · have hpow : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        norm_num
      have hle : (p : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hhi 2
      rw [hpow] at hle
      exact_mod_cast hle

theorem sum_inv_primes_weighted_log_hit :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |∑ p ∈ (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2),
          1 / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))) -
        Real.log (4 / 3) / Real.log (n : ℝ)| ≤ ε / Real.log (n : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := sum_inv_primes_weighted_log (1 / 3) (2 / 5)
    (by norm_num) (by norm_num) (by norm_num) ε hε
  refine ⟨max 1 N₀, ?_⟩
  intro n hn
  rw [filter_hit_primes_eq_Ioc ((le_max_left 1 N₀).trans hn)]
  have hconst : ((2 / 5 : ℝ) * (1 - 1 / 3)) / ((1 / 3) * (1 - 2 / 5)) = 4 / 3 := by norm_num
  have hmain := hN₀ n ((le_max_right 1 N₀).trans hn)
  rwa [hconst] at hmain

theorem sum_inv_primes_weighted_log_B0 :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |∑ p ∈ (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ n ^ 2 < p ^ 5 ∧ p ^ 2 ≤ n),
          1 / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))) -
        Real.log (3 / 2) / Real.log (n : ℝ)| ≤ ε / Real.log (n : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := sum_inv_primes_weighted_log (2 / 5) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ε hε
  refine ⟨max 1 N₀, ?_⟩
  intro n hn
  rw [filter_B0_primes_eq_Ioc ((le_max_left 1 N₀).trans hn)]
  have hconst : ((1 / 2 : ℝ) * (1 - 2 / 5)) / ((2 / 5) * (1 - 1 / 2)) = 3 / 2 := by norm_num
  have hmain := hN₀ n ((le_max_right 1 N₀).trans hn)
  rwa [hconst] at hmain

private lemma neg_sub_two_sq_le_log_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith only [hx1]
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x)
  rw [Real.log_div one_ne_zero h1x.ne', Real.log_one, zero_sub] at hlog
  have h2 : 1 / (1 - x) - 1 ≤ x + 2 * x ^ 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ h1x]
    nlinarith only [hx1]
  linarith only [hlog, h2]

private lemma sum_inv_prime_sq_le_one (a b : ℝ) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ) ^ 2) ≤ 1 := by
  set M := max 2 (⌊b⌋₊ + 1)
  have hsub : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime ⊆ Finset.Ico 2 M := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hprime⟩
    refine Finset.mem_Ico.mpr ⟨hprime.two_le, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hpIoc).2) (le_max_right 2 _)
  have h1 :
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Ico 2 M, (1 / (n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  let f : ℕ → ℝ := fun k => -(1 / ((k : ℝ) - 1))
  have h2 : ∑ n ∈ Finset.Ico 2 M, (1 / (n : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Ico 2 M, (f (n + 1) - f n) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith only [hn2]
    have hn1Pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2]
    have hEq : f (n + 1) - f n = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      dsimp only [f]
      push_cast
      field_simp [hnPos.ne', hn1Pos.ne']
      ring
    rw [hEq]
    refine one_div_le_one_div_of_le (mul_pos hn1Pos hnPos) ?_
    nlinarith only [hnPos]
  have htel := sum_Ico_sub_eq_sub f (le_max_left 2 (⌊b⌋₊ + 1))
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 2 (⌊b⌋₊ + 1)
  have h3 : f M - f 2 ≤ 1 := by
    dsimp only [f]
    have hM1 : 0 < (M : ℝ) - 1 := by linarith only [hM2]
    have hinv : 0 ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one hM1.le
    have hf2 : -(1 / ((2 : ℝ) - 1)) = -1 := by norm_num
    linarith only [hinv, hf2]
  linarith only [h1, h2, htel, h3]

theorem prod_one_sub_inv_prime_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      c₁ * (Real.log a / Real.log b) ≤
        ∏ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
        c₂ * (Real.log a / Real.log b) := by
  obtain ⟨C₁, _, hlo⟩ := sum_inv_primes_lower
  obtain ⟨C₂, _, hhi⟩ := sum_inv_primes_upper
  refine ⟨Real.exp (-(C₂ + 2)), Real.exp_pos _, Real.exp C₁, Real.exp_pos _, ?_⟩
  intro a b ha hab
  set S := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hlogA : 0 < Real.log a := Real.log_pos (by linarith only [ha])
  have hlogB : 0 < Real.log b := lt_of_lt_of_le hlogA (Real.log_le_log (by linarith only [ha]) hab)
  have hprod_eq :
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) = Real.exp (∑ p ∈ S, Real.log (1 - 1 / (p : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
      linarith only [this]
    exact (Real.exp_log hpos).symm
  have hratio_eq : Real.exp (-Real.log (Real.log b / Real.log a)) = Real.log a / Real.log b := by
    rw [Real.exp_neg, Real.exp_log (div_pos hlogB hlogA), inv_div]
  constructor
  · have hsum_ge :
        -(∑ p ∈ S, (1 / (p : ℝ))) - 2 * (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤
          ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum ?_
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hx1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
      have hterm := neg_sub_two_sq_le_log_one_sub hx1
      have hsq : 2 * (1 / (p : ℝ)) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
      linarith only [hterm, hsq]
    have hsq1 : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 := sum_inv_prime_sq_le_one a b
    have hup := hhi a b ha hab
    have hexp_arg :
        -(C₂ + 2) + (-Real.log (Real.log b / Real.log a)) ≤
          ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) := by
      linarith only [hsum_ge, hsq1, hup]
    rw [hprod_eq]
    calc
      Real.exp (-(C₂ + 2)) * (Real.log a / Real.log b)
        = Real.exp (-(C₂ + 2) + (-Real.log (Real.log b / Real.log a))) := by
          rw [Real.exp_add, hratio_eq]
      _ ≤ Real.exp (∑ p ∈ S, Real.log (1 - 1 / (p : ℝ))) := Real.exp_le_exp.mpr hexp_arg
  · have hsum_le :
        ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) ≤ -(∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum ?_
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
        linarith only [this]
      have hterm := Real.log_le_sub_one_of_pos hpos
      linarith only [hterm]
    have hdn := hlo a b ha hab
    have hexp_arg :
        ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) ≤ C₁ + (-Real.log (Real.log b / Real.log a)) := by
      linarith only [hsum_le, hdn]
    rw [hprod_eq]
    calc
      Real.exp (∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)))
        ≤ Real.exp (C₁ + (-Real.log (Real.log b / Real.log a))) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp C₁ * (Real.log a / Real.log b) := by rw [Real.exp_add, hratio_eq]

end Fb09.Sharp
