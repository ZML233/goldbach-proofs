import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

private lemma real_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hsle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hga0 : 0 ≤ g a := le_trans ha0 hale
    nlinarith

private lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := real_prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) h1
  simpa using h

private lemma telescope_prod (k : ℕ) :
    ∏ n ∈ Finset.Ico 3 (k + 3), (1 - 1 / ((n : ℝ) - 1) ^ 2) =
      ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 3 ≤ k + 3 := by omega
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.prod_Ico_succ_top hle, ih]
    have hsub : ((k + 3 : ℕ) : ℝ) - 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hsub]
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma twin_prime_const_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let h : ℕ → ℝ := fun n => if 3 ≤ n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1
  have hh_nonneg : ∀ n : ℕ, 0 ≤ h n := by
    intro n
    dsimp [h]
    split_ifs with hn
    · have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    · norm_num
  have hh_le_one : ∀ n : ℕ, h n ≤ 1 := by
    intro n
    dsimp [h]
    split_ifs with hn
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
      linarith
    · rfl
  have hh_le_f : ∀ n : ℕ, h n ≤ f n := by
    intro n
    dsimp [h, f]
    split_ifs with h1 h2 h2
    · rfl
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
      linarith
    · omega
    · rfl
  have hfin : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let k : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range (k + 3) := by
      intro p hp
      rw [Finset.mem_range]
      have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
      omega
    have h1 : ∏ p ∈ Finset.range (k + 3), h p ≤ ∏ p ∈ s, h p := by
      rw [← Finset.prod_sdiff hsub]
      have hsd : ∏ p ∈ Finset.range (k + 3) \ s, h p ≤ 1 :=
        real_prod_le_one (fun p _ => hh_nonneg p) (fun p _ => hh_le_one p)
      have hs_nonneg : 0 ≤ ∏ p ∈ s, h p := Finset.prod_nonneg (fun p _ => hh_nonneg p)
      nlinarith
    have h2 : ∏ p ∈ s, h p ≤ ∏ p ∈ s, f p :=
      real_prod_le_prod (fun p _ => hh_nonneg p) (fun p _ => hh_le_f p)
    have hrange : ∏ p ∈ Finset.range (k + 3), h p =
        ∏ n ∈ Finset.Ico 3 (k + 3), (1 - 1 / ((n : ℝ) - 1) ^ 2) := by
      have hsplit : Finset.range (k + 3) = Finset.range 3 ∪ Finset.Ico 3 (k + 3) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (k + 3)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_range] at hn1
        simp only [Finset.mem_Ico] at hn2
        omega
      rw [hsplit, Finset.prod_union hdisj]
      have hleft : ∏ n ∈ Finset.range 3, h n = 1 := by
        apply Finset.prod_eq_one
        intro n hn
        simp only [Finset.mem_range] at hn
        dsimp [h]
        split_ifs with h3
        · omega
        · rfl
      rw [hleft, one_mul]
      apply Finset.prod_congr rfl
      intro n hn
      simp only [Finset.mem_Ico] at hn
      dsimp [h]
      split_ifs with h3
      · rfl
      · omega
    have hhalf : (1 / 2 : ℝ) ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    calc (1 / 2 : ℝ)
        ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := hhalf
      _ = ∏ n ∈ Finset.Ico 3 (k + 3), (1 - 1 / ((n : ℝ) - 1) ^ 2) := (telescope_prod k).symm
      _ = ∏ p ∈ Finset.range (k + 3), h p := hrange.symm
      _ ≤ ∏ p ∈ s, h p := h1
      _ ≤ ∏ p ∈ s, f p := h2
  change (1 / 2 : ℝ) ≤ ∏' p : ℕ, f p
  by_cases hM : Multipliable f
  · exact ge_of_tendsto' hM.hasProd hfin
  · rw [tprod_eq_one_of_not_multipliable hM]
    norm_num

private lemma log_sq_rpow_bound {ε' δ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ) (hδ6 : δ < 1 / 6) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ N : ℕ, M₀ ≤ N →
      (N : ℝ) ^ (1 - δ) + Real.sqrt (N : ℝ) ≤ ε' * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  let B : ℝ := max 1 (32 / (ε' * δ ^ 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let M₀ : ℕ := max 3 (Nat.ceil (B ^ (2 / δ)))
  refine ⟨M₀, le_max_left _ _, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hlog_bound : Real.log (N : ℝ) ≤ (4 / δ) * (N : ℝ) ^ (δ / 4) := by
    have hpow_pos : 0 < (N : ℝ) ^ (δ / 4) := Real.rpow_pos_of_pos hNpos _
    have h1 : Real.log ((N : ℝ) ^ (δ / 4)) ≤ (N : ℝ) ^ (δ / 4) - 1 :=
      Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hNpos] at h1
    have h2 : (δ / 4) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by linarith
    have h3 : (4 / δ) * ((δ / 4) * Real.log (N : ℝ)) ≤ (4 / δ) * (N : ℝ) ^ (δ / 4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hcancel : (4 / δ) * ((δ / 4) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
      field_simp
    linarith
  have hlog_sq_bound : (Real.log (N : ℝ)) ^ 2 ≤ (16 / δ ^ 2) * (N : ℝ) ^ (δ / 2) := by
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ ((4 / δ) * (N : ℝ) ^ (δ / 4)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_bound 2
    have hrpow : ((N : ℝ) ^ (δ / 4)) ^ 2 = (N : ℝ) ^ (δ / 2) := by
      rw [sq, ← Real.rpow_add hNpos]
      congr 1
      ring
    calc (Real.log (N : ℝ)) ^ 2
        ≤ ((4 / δ) * (N : ℝ) ^ (δ / 4)) ^ 2 := hsq
      _ = (16 / δ ^ 2) * ((N : ℝ) ^ (δ / 4)) ^ 2 := by ring
      _ = (16 / δ ^ 2) * (N : ℝ) ^ (δ / 2) := by rw [hrpow]
  have hN_ge_Bpow : B ^ (2 / δ) ≤ (N : ℝ) := by
    have hceil : Nat.ceil (B ^ (2 / δ)) ≤ N := le_trans (le_max_right _ _) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hpow_ge_B : 32 / (ε' * δ ^ 2) ≤ (N : ℝ) ^ (δ / 2) := by
    have h1 : (B ^ (2 / δ)) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow (by positivity) hN_ge_Bpow (by positivity)
    have h2 : (B ^ (2 / δ)) ^ (δ / 2) = B := by
      rw [← Real.rpow_mul hBpos.le]
      have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [h2] at h1
    exact le_trans (le_max_right _ _) h1
  have h2log : 2 * (Real.log (N : ℝ)) ^ 2 ≤ ε' * (N : ℝ) ^ δ := by
    have h1 : 32 / δ ^ 2 ≤ ε' * (N : ℝ) ^ (δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge_B hε'.le
      have hcancel : ε' * (32 / (ε' * δ ^ 2)) = 32 / δ ^ 2 := by field_simp
      linarith
    have h2 : (32 / δ ^ 2) * (N : ℝ) ^ (δ / 2) ≤
        (ε' * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ δ := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    calc 2 * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * ((16 / δ ^ 2) * (N : ℝ) ^ (δ / 2)) := by linarith
      _ = (32 / δ ^ 2) * (N : ℝ) ^ (δ / 2) := by ring
      _ ≤ (ε' * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (δ / 2) := h2
      _ = ε' * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2)) := by ring
      _ = ε' * (N : ℝ) ^ δ := by rw [h3]
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hmain : 2 * (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ 2 ≤ ε' * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h2log (show 0 ≤ (N : ℝ) ^ (1 - δ) by positivity)
    have hrpow : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      simp
    calc 2 * (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ (1 - δ) * (2 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (1 - δ) * (ε' * (N : ℝ) ^ δ) := hmul
      _ = ε' * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
      _ = ε' * (N : ℝ) := by rw [hrpow]
  have hdiv : 2 * (N : ℝ) ^ (1 - δ) ≤ ε' * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ hlog_sq_pos]
    exact hmain
  linarith

private lemma foldr_two_eval {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    max (([x, y].foldr
      (fun z (F : ℝ → ℝ) (t : ℝ) => F (t + z) - F (t - z))
      (fun t : ℝ => (max t 0) ^ 2)) 0) 0 = 4 * x * y := by
  have hfold :
      ([x, y].foldr
        (fun z (F : ℝ → ℝ) (t : ℝ) => F (t + z) - F (t - z))
        (fun t : ℝ => (max t 0) ^ 2)) 0 =
      ((max ((0 + x) + y) 0) ^ 2 - (max ((0 + x) - y) 0) ^ 2) -
        ((max ((0 - x) + y) 0) ^ 2 - (max ((0 - x) - y) 0) ^ 2) := rfl
  rw [hfold]
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ (0 + x) + y),
      max_eq_right (by linarith : (0 + x) - y ≤ (0 : ℝ)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (0 - x) + y),
      max_eq_right (by linarith : (0 - x) - y ≤ (0 : ℝ))]
  have hval : ((0 + x) + y) ^ 2 - 0 ^ 2 - (((0 - x) + y) ^ 2 - 0 ^ 2) = 4 * x * y := by ring
  rw [hval, max_eq_left (by positivity : (0 : ℝ) ≤ 4 * x * y)]

private lemma ap_swap_sum (N : ℕ) (J : Finset ℕ) (hJ : ∀ n ∈ J, 2 ≤ n ∧ n < N) (F : ℕ → ℝ) :
    ∑ d ∈ Finset.Ico 1 N, F d * ((J.filter (fun n => d ∣ n)).card : ℝ) =
      ∑ n ∈ J, ∑ d ∈ n.divisors, F d := by
  classical
  have h1 : ∀ d ∈ Finset.Ico 1 N,
      F d * ((J.filter (fun n => d ∣ n)).card : ℝ) =
      ∑ n ∈ J, if d ∣ n then F d else 0 := by
    intro d _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have ⟨hn2, hnN⟩ := hJ n hn
  have hn0 : n ≠ 0 := by omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hn0⟩
  · rintro ⟨hd, _⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨hd_pos, lt_of_le_of_lt hd_le hnN⟩, hd⟩

private lemma part1_support :
    let g := fun t : ℝ => -2 * t * (1 - t)
    let Q := fun t : ℝ => (max t 0) ^ 2
    let P := fun t : ℝ => (-3 * Q (1 - 4 * t) + 8 * Q (1 - 3 * t) - 5 * Q (1 - 2 * t)) / 2
    let R := fun t : ℝ => g t - P t
    (∀ t : ℝ, t ≤ 1 / 4 → R t = 0) ∧ (∀ t : ℝ, 1 / 2 ≤ t → P t = 0) := by
  constructor
  · intro t ht
    dsimp only
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 4 * t),
        max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 3 * t),
        max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
    ring
  · intro t ht
    dsimp only
    rw [max_eq_right (by linarith : 1 - 4 * t ≤ (0 : ℝ)),
        max_eq_right (by linarith : 1 - 3 * t ≤ (0 : ℝ)),
        max_eq_right (by linarith : 1 - 2 * t ≤ (0 : ℝ))]
    ring

private lemma part2_finite_bound
    (N : ℕ) (hN3 : 3 ≤ N) (δ : ℝ) (hδ0 : 0 < δ) (hδ6 : δ < 1 / 6)
    (J : Finset ℕ) (hJ : ∀ n ∈ J, 2 ≤ n ∧ n < N)
    (S : ℕ → ℝ)
    (hS_nonneg : ∀ n ∈ J, 0 ≤ S n)
    (hS_pq : ∀ n ∈ J, ∀ p q : ℕ, p.Prime → q.Prime → n = p * q →
      S n = if p = q then 2 * (Real.log (p : ℝ) / Real.log (N : ℝ)) *
          (1 - Real.log (p : ℝ) / Real.log (N : ℝ))
        else 4 * (Real.log (p : ℝ) / Real.log (N : ℝ)) *
          (Real.log (q : ℝ) / Real.log (N : ℝ))) :
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t + x) - F (t - x)) (fun t : ℝ => (max t 0) ^ 2)) 0) 0
    let a := fun n : ℕ =>
      if ¬ n.Prime ∧ n.minFac ^ 3 < N ∧ N ≤ n.minFac ^ 4 then (1 / 2 : ℝ) else 0
    (1 - 6 * δ) * (∑ n ∈ J, if (X n).length = 2 then b n - a n else 0) ≤
      (∑ n ∈ J, S n) - (∑ n ∈ J, if (X n).length = 2 then a n else 0) +
        (N : ℝ) ^ (1 - δ) + Real.sqrt (N : ℝ) := by
  classical
  dsimp only
  let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))
  let b := fun n : ℕ => max (((X n).foldr
    (fun x (F : ℝ → ℝ) (t : ℝ) => F (t + x) - F (t - x)) (fun t : ℝ => (max t 0) ^ 2)) 0) 0
  let a := fun n : ℕ =>
    if ¬ n.Prime ∧ n.minFac ^ 3 < N ∧ N ≤ n.minFac ^ 4 then (1 / 2 : ℝ) else 0
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  let I_small := J.filter (fun n => (X n).length = 2 ∧ ¬ (∃ p, n = p * p) ∧ (n : ℝ) < (N : ℝ) ^ (1 - δ))
  let I_sq := J.filter (fun n => (X n).length = 2 ∧ ∃ p, n = p * p)
  let L := fun n : ℕ => if (X n).length = 2 then (1 - 6 * δ) * (b n - a n) + a n else 0
  have hpt : ∀ n ∈ J,
      L n ≤ S n + (if n ∈ I_small then (1 : ℝ) else 0) + (if n ∈ I_sq then (1 : ℝ) else 0) := by
    intro n hn
    have ⟨hn2, hnN⟩ := hJ n hn
    have hn0 : n ≠ 0 := by omega
    have hSn_nonneg : 0 ≤ S n := hS_nonneg n hn
    dsimp [L]
    split_ifs with hlen hsm hsq hsq
    all_goals try (have : False := by simp only [I_small, I_sq, Finset.mem_filter] at *; tauto)
    · -- Impossible: both in I_small and I_sq
      simp only [I_small, I_sq, Finset.mem_filter] at hsm hsq
      exact False.elim (hsm.2.2.1 hsq.2.2)
    · -- hlen, hsm, ¬ hsq
      have hlen_list : n.primeFactorsList.length = 2 := by simpa [X] using hlen
      rcases List.length_eq_two.mp hlen_list with ⟨p, q, hpq_list⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hn_eq : n = p * q := by
        have hprod := Nat.prod_primeFactorsList hn0
        rw [hpq_list] at hprod
        simpa using hprod.symm
      have hp_le_q : p ≤ q := by
        have hsort := Nat.primeFactorsList_sorted n
        rw [hpq_list] at hsort
        exact (by simpa using hsort : p ≤ q ∧ _).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_prime.one_lt)
      have hlogn_eq : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        rw [hn_eq]; push_cast; exact Real.log_mul hp_pos.ne' hq_pos.ne'
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      let x := Real.log (p : ℝ) / Real.log (n : ℝ)
      let y := Real.log (q : ℝ) / Real.log (n : ℝ)
      have hxy_sum : x + y = 1 := by
        dsimp [x, y]; rw [← add_div, ← hlogn_eq, div_self hlogn_pos.ne']
      have hx_pos : 0 < x := div_pos hlogp_pos hlogn_pos
      have hy_pos : 0 < y := div_pos hlogq_pos hlogn_pos
      have hx_le_y : x ≤ y := div_le_div_of_nonneg_right
        (Real.log_le_log hp_pos (by exact_mod_cast hp_le_q)) hlogn_pos.le
      have hX_eq : X n = [x, y] := by
        dsimp [X, x, y]; rw [hpq_list]; rfl
      have hbn_eq : b n = 4 * x * y := by
        dsimp [b]; rw [hX_eq]; exact foldr_two_eval hx_pos hy_pos hx_le_y
      have hbn_le_one : b n ≤ 1 := by rw [hbn_eq]; nlinarith [sq_nonneg (y - x), hxy_sum]
      have han_le_half : a n ≤ 1 / 2 := by dsimp [a]; split_ifs <;> norm_num
      nlinarith
    · -- hlen, ¬ hsm, hsq
      have hlen_list : n.primeFactorsList.length = 2 := by simpa [X] using hlen
      rcases List.length_eq_two.mp hlen_list with ⟨p, q, hpq_list⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hn_eq : n = p * q := by
        have hprod := Nat.prod_primeFactorsList hn0
        rw [hpq_list] at hprod
        simpa using hprod.symm
      have hp_le_q : p ≤ q := by
        have hsort := Nat.primeFactorsList_sorted n
        rw [hpq_list] at hsort
        exact (by simpa using hsort : p ≤ q ∧ _).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_prime.one_lt)
      have hlogn_eq : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        rw [hn_eq]; push_cast; exact Real.log_mul hp_pos.ne' hq_pos.ne'
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      let x := Real.log (p : ℝ) / Real.log (n : ℝ)
      let y := Real.log (q : ℝ) / Real.log (n : ℝ)
      have hxy_sum : x + y = 1 := by
        dsimp [x, y]; rw [← add_div, ← hlogn_eq, div_self hlogn_pos.ne']
      have hx_pos : 0 < x := div_pos hlogp_pos hlogn_pos
      have hy_pos : 0 < y := div_pos hlogq_pos hlogn_pos
      have hx_le_y : x ≤ y := div_le_div_of_nonneg_right
        (Real.log_le_log hp_pos (by exact_mod_cast hp_le_q)) hlogn_pos.le
      have hX_eq : X n = [x, y] := by
        dsimp [X, x, y]; rw [hpq_list]; rfl
      have hbn_eq : b n = 4 * x * y := by
        dsimp [b]; rw [hX_eq]; exact foldr_two_eval hx_pos hy_pos hx_le_y
      have hbn_le_one : b n ≤ 1 := by rw [hbn_eq]; nlinarith [sq_nonneg (y - x), hxy_sum]
      have han_le_half : a n ≤ 1 / 2 := by dsimp [a]; split_ifs <;> norm_num
      nlinarith
    · -- hlen, ¬ hsm, ¬ hsq: large distinct semiprime
      have hnsq : ¬ ∃ r, n = r * r := by
        intro hr
        exact hsq (Finset.mem_filter.mpr ⟨hn, hlen, hr⟩)
      have hge : (N : ℝ) ^ (1 - δ) ≤ (n : ℝ) := by
        by_contra hlt
        exact hsm (Finset.mem_filter.mpr ⟨hn, hlen, hnsq, not_le.mp hlt⟩)
      have hlen_list : n.primeFactorsList.length = 2 := by simpa [X] using hlen
      rcases List.length_eq_two.mp hlen_list with ⟨p, q, hpq_list⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq_list]; simp)
      have hn_eq : n = p * q := by
        have hprod := Nat.prod_primeFactorsList hn0
        rw [hpq_list] at hprod
        simpa using hprod.symm
      have hp_le_q : p ≤ q := by
        have hsort := Nat.primeFactorsList_sorted n
        rw [hpq_list] at hsort
        exact (by simpa using hsort : p ≤ q ∧ _).1
      have hp_ne_q : p ≠ q := by
        intro heq
        exact hnsq ⟨p, by rw [hn_eq, heq]⟩
      have hminFac : n.minFac = p := by
        have hn1 : n ≠ 1 := by omega
        have hmf_prime : n.minFac.Prime := Nat.minFac_prime hn1
        have hmf_dvd : n.minFac ∣ p * q := hn_eq ▸ Nat.minFac_dvd n
        have hmf_cases : n.minFac = p ∨ n.minFac = q := by
          rcases hmf_prime.dvd_mul.mp hmf_dvd with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hmf_prime hp_prime).mp h)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hmf_prime hq_prime).mp h)
        have hmf_le : n.minFac ≤ p :=
          Nat.minFac_le_of_dvd hp_prime.two_le (hn_eq ▸ dvd_mul_right p q)
        omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_prime.one_lt)
      have hlogn_eq : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        rw [hn_eq]; push_cast; exact Real.log_mul hp_pos.ne' hq_pos.ne'
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      let x := Real.log (p : ℝ) / Real.log (n : ℝ)
      let y := Real.log (q : ℝ) / Real.log (n : ℝ)
      have hxy_sum : x + y = 1 := by
        dsimp [x, y]; rw [← add_div, ← hlogn_eq, div_self hlogn_pos.ne']
      have hx_pos : 0 < x := div_pos hlogp_pos hlogn_pos
      have hy_pos : 0 < y := div_pos hlogq_pos hlogn_pos
      have hx_le_y : x ≤ y := div_le_div_of_nonneg_right
        (Real.log_le_log hp_pos (by exact_mod_cast hp_le_q)) hlogn_pos.le
      have hX_eq : X n = [x, y] := by
        dsimp [X, x, y]; rw [hpq_list]; rfl
      have hbn_eq : b n = 4 * x * y := by
        dsimp [b]; rw [hX_eq]; exact foldr_two_eval hx_pos hy_pos hx_le_y
      have hbn_nonneg : 0 ≤ b n := by rw [hbn_eq]; positivity
      have hSn_eq : S n = 4 * (Real.log (p : ℝ) / Real.log (N : ℝ)) *
          (Real.log (q : ℝ) / Real.log (N : ℝ)) := by
        have hloc := hS_pq n hn p q hp_prime hq_prime hn_eq
        simp only [hp_ne_q, ↓reduceIte] at hloc
        exact hloc
      have hSn_factor : S n = b n * (Real.log (n : ℝ) / Real.log (N : ℝ)) ^ 2 := by
        rw [hSn_eq, hbn_eq]
        dsimp [x, y]
        field_simp [hlogn_pos.ne', hlogN_pos.ne']
      have hlog_ge : (1 - δ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
        have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hNpos _
        have h1 := Real.log_le_log hpow_pos hge
        rwa [Real.log_rpow hNpos] at h1
      have hratio : 1 - δ ≤ Real.log (n : ℝ) / Real.log (N : ℝ) :=
        (le_div_iff₀ hlogN_pos).mpr hlog_ge
      have hratio_sq : 1 - 2 * δ ≤ (Real.log (n : ℝ) / Real.log (N : ℝ)) ^ 2 := by
        have hsq' : (1 - δ) ^ 2 ≤ (Real.log (n : ℝ) / Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hratio 2
        nlinarith
      have hSn_ge : (1 - 2 * δ) * b n ≤ S n := by
        rw [hSn_factor]
        have := mul_le_mul_of_nonneg_left hratio_sq hbn_nonneg
        linarith
      have h3a_le_2b : 3 * a n ≤ 2 * b n := by
        dsimp [a]
        split_ifs with ha
        · have hN_le_p4 : N ≤ p ^ 4 := by rw [← hminFac]; exact ha.2.2
          have hn_lt_p4 : (n : ℝ) < (p : ℝ) ^ 4 := by
            have : n < p ^ 4 := lt_of_lt_of_le hnN hN_le_p4
            exact_mod_cast this
          have hlogn_lt : Real.log (n : ℝ) < 4 * Real.log (p : ℝ) := by
            have h1 := Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) hn_lt_p4
            rw [Real.log_pow] at h1
            simpa using h1
          have hx_gt : 1 / 4 < x := by
            dsimp [x]
            rw [div_lt_div_iff₀ (by norm_num) hlogn_pos]
            linarith
          have hx_le_half : x ≤ 1 / 2 := by linarith
          have hbn_ge : 3 / 4 ≤ b n := by
            rw [hbn_eq, show y = 1 - x by linarith]
            nlinarith
          linarith
        · linarith
      have hrew : (1 - 6 * δ) * (b n - a n) + a n =
          (1 - 2 * δ) * b n + 2 * δ * (3 * a n - 2 * b n) := by ring
      rw [hrew]
      nlinarith
    · -- ¬ hlen, hsm, hsq
      linarith
    · -- ¬ hlen, hsm, ¬ hsq
      linarith
    · -- ¬ hlen, ¬ hsm, hsq
      linarith
    · -- ¬ hlen, ¬ hsm, ¬ hsq
      linarith
  have hcard_small : (I_small.card : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    let M_sm := Nat.floor ((N : ℝ) ^ (1 - δ))
    have hsub : I_small ⊆ Finset.Icc 1 M_sm := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have ⟨hn2, _⟩ := hJ n hn'.1
      have hn_lt : (n : ℝ) < (N : ℝ) ^ (1 - δ) := hn'.2.2.2
      rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hn_lt.le⟩
    have hcard_nat : I_small.card ≤ M_sm := by
      calc I_small.card
          ≤ (Finset.Icc 1 M_sm).card := Finset.card_le_card hsub
        _ = M_sm := by simp
    calc (I_small.card : ℝ)
        ≤ (M_sm : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (N : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
  have hcard_sq : (I_sq.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    let M_sq := Nat.floor (Real.sqrt (N : ℝ))
    have hsub : I_sq ⊆ (Finset.Icc 1 M_sq).image (fun p => p * p) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have ⟨hn2, hnN⟩ := hJ n hn'.1
      rcases hn'.2.2 with ⟨p, rfl⟩
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hp0
        have : p = 0 := by omega
        subst this
        omega
      · apply Nat.le_floor
        have hsq_le : (p : ℝ) ^ 2 ≤ (N : ℝ) := by
          have : p * p ≤ N := le_of_lt hnN
          have hcast : ((p * p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          simpa [sq] using hcast
        calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq_le
    have hcard_nat : I_sq.card ≤ M_sq := by
      calc I_sq.card
          ≤ ((Finset.Icc 1 M_sq).image (fun p => p * p)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 M_sq).card := Finset.card_image_le
        _ = M_sq := by simp
    calc (I_sq.card : ℝ)
        ≤ (M_sq : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsum_L : ∑ n ∈ J, L n =
      (1 - 6 * δ) * (∑ n ∈ J, if (X n).length = 2 then b n - a n else 0) +
      (∑ n ∈ J, if (X n).length = 2 then a n else 0) := by
    dsimp [L]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have hsum_small : (∑ n ∈ J, if n ∈ I_small then (1 : ℝ) else 0) = (I_small.card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  have hsum_sq : (∑ n ∈ J, if n ∈ I_sq then (1 : ℝ) else 0) = (I_sq.card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  have hsum_ineq := Finset.sum_le_sum hpt
  rw [hsum_L, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_small, hsum_sq] at hsum_ineq
  linarith

private lemma part3_asymptotic (fP fRA fW : ℕ → ℝ)
    (htr : ∀ N : ℕ, 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ < 1 / 6 →
      (1 - 6 * δ) * fW N ≤ fP N + fRA N + (N : ℝ) ^ (1 - δ) + Real.sqrt (N : ℝ)) :
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let Y := fun N : ℕ =>
      2 * C * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        N / (Real.log N) ^ 2
    let upper := fun (f : ℕ → ℝ) (c : ℝ) => ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → f N ≤ (c + ε) * Y N
    upper fP 2 → upper fRA 0.2466 → upper fW 2.2466 := by
  dsimp only
  intro hP hRA ε hε
  let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let Y := fun N : ℕ =>
    2 * C * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      N / (Real.log N) ^ 2
  let ε' : ℝ := ε / 6
  have hε' : 0 < ε' := by positivity
  let δ : ℝ := min (1 / 12) (ε / (12 * (2.2466 + ε)))
  have hδ0 : 0 < δ := by
    apply lt_min (by norm_num)
    positivity
  have hδ6 : δ < 1 / 6 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1m6δ_pos : 0 < 1 - 6 * δ := by linarith
  rcases hP ε' hε' with ⟨M_P, hM_P⟩
  rcases hRA ε' hε' with ⟨M_RA, hM_RA⟩
  rcases log_sq_rpow_bound hε' hδ0 hδ6 with ⟨M₀, hM₀3, hM₀⟩
  refine ⟨max M₀ (max M_P M_RA), fun N hN hEven => ?_⟩
  have hN_M₀ : M₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_MP : M_P ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_MRA : M_RA ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans hM₀3 hN_M₀
  have hC_ge : (1 / 2 : ℝ) ≤ C := twin_prime_const_ge_half
  have hprod_ge : (1 : ℝ) ≤
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply real_one_le_prod
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [one_le_div (by linarith)]
    linarith
  have hY_ge : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ Y N := by
    dsimp [Y]
    have hcoeff : (1 : ℝ) ≤
        2 * C * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      nlinarith
    have hbase_nonneg : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    have hrew : 2 * C * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        (2 * C * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
    rw [hrew]
    nlinarith
  have hY_nonneg : 0 ≤ Y N := le_trans (by positivity) hY_ge
  have htrN := htr N hN3 δ hδ0 hδ6
  have hPN := hM_P N hN_MP hEven
  have hRAN := hM_RA N hN_MRA hEven
  have herr : (N : ℝ) ^ (1 - δ) + Real.sqrt (N : ℝ) ≤ ε' * Y N :=
    le_trans (hM₀ N hN_M₀) (mul_le_mul_of_nonneg_left hY_ge hε'.le)
  have hδ_bound : 6 * δ * (2.2466 + ε) ≤ ε / 2 := by
    have hδ_le : δ ≤ ε / (12 * (2.2466 + ε)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hδ_le (show 0 ≤ 6 * (2.2466 + ε) by positivity)
    have hcalc : ε / (12 * (2.2466 + ε)) * (6 * (2.2466 + ε)) = ε / 2 := by
      have : (2.2466 : ℝ) + ε ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have hcomb : (1 - 6 * δ) * fW N ≤ (2.2466 + 3 * ε') * Y N := by linarith
  have hcoeff_le : 2.2466 + 3 * ε' ≤ (1 - 6 * δ) * (2.2466 + ε) := by
    dsimp [ε']
    linarith
  have hfinal : (1 - 6 * δ) * fW N ≤ (1 - 6 * δ) * ((2.2466 + ε) * Y N) := by
    have := mul_le_mul_of_nonneg_right hcoeff_le hY_nonneg
    linarith
  exact le_of_mul_le_mul_left hfinal h1m6δ_pos

theorem Conjectures.Goldbach.RoughSemiprimeModulusTransfer : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    let Q := fun t : ℝ => (max t 0)^2
    let P := fun t : ℝ => (-3*Q (1-4*t) + 8*Q (1-3*t) - 5*Q (1-2*t))/2
    let R := fun t : ℝ => g t - P t
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let D := fun N d : ℕ => (((I N).filter (fun n => d ∣ n)).card : ℝ)
    let AP := fun (f : ℝ → ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) * f (u N d) * D N d
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let A := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then a N n else 0
    let W := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then b n - a N n else 0
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let upper := fun (f : ℕ → ℝ) (c : ℝ) => ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → f N ≤ (c+ε)*Y N
    localLaw →
      ((∀ t : ℝ, t ≤ 1/4 → R t = 0) ∧ (∀ t : ℝ, 1/2 ≤ t → P t = 0)) ∧
      (∀ N : ℕ, 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ < 1/6 →
        (1-6*δ)*W N ≤ AP P N + AP R N - A N + (N:ℝ)^(1-δ) + Real.sqrt (N:ℝ)) ∧
      (upper (AP P) 2 → upper (fun N : ℕ => AP R N - A N) 0.2466 → upper W 2.2466)) := by
  classical
  dsimp only
  intro hLocal
  have hPart2 :
      ∀ N : ℕ, 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ < 1 / 6 →
        (1 - 6 * δ) *
          (∑ n ∈ (Finset.Ico 2 N).filter (fun n => (N - n).Prime),
            if (n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))).length = 2
            then max (((n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))).foldr
              (fun x (F : ℝ → ℝ) (t : ℝ) => F (t + x) - F (t - x))
              (fun t : ℝ => (max t 0) ^ 2)) 0) 0 -
              (if ¬ n.Prime ∧ n.minFac ^ 3 < N ∧ N ≤ n.minFac ^ 4 then (1 / 2 : ℝ) else 0)
            else 0) ≤
          (∑ d ∈ Finset.Ico 1 N,
            (ArithmeticFunction.moebius d : ℝ) *
              ((-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
                8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
                5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
              ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ)) +
          (∑ d ∈ Finset.Ico 1 N,
            (ArithmeticFunction.moebius d : ℝ) *
              (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
                (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
                 8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
                 5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
              ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ)) -
          (∑ n ∈ (Finset.Ico 2 N).filter (fun n => (N - n).Prime),
            if (n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))).length = 2
            then (if ¬ n.Prime ∧ n.minFac ^ 3 < N ∧ N ≤ n.minFac ^ 4 then (1 / 2 : ℝ) else 0)
            else 0) +
          (N : ℝ) ^ (1 - δ) + Real.sqrt (N : ℝ) := by
    intro N hN3 δ hδ0 hδ6
    have hJ : ∀ n ∈ (Finset.Ico 2 N).filter (fun n => (N - n).Prime), 2 ≤ n ∧ n < N := by
      intro n hn
      exact Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have hAP_eq :
        (∑ d ∈ Finset.Ico 1 N,
          (ArithmeticFunction.moebius d : ℝ) *
            ((-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
              8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
              5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
            ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ)) +
        (∑ d ∈ Finset.Ico 1 N,
          (ArithmeticFunction.moebius d : ℝ) *
            (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
              (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
               8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
               5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
            ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ)) =
        ∑ n ∈ (Finset.Ico 2 N).filter (fun n => (N - n).Prime),
          ∑ d ∈ n.divisors,
            (ArithmeticFunction.moebius d : ℝ) *
              (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ d ∈ Finset.Ico 1 N,
          (ArithmeticFunction.moebius d : ℝ) *
            ((-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
              8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
              5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
            ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ) +
          (ArithmeticFunction.moebius d : ℝ) *
            (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ)) -
              (-3 * (max (1 - 4 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 +
               8 * (max (1 - 3 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2 -
               5 * (max (1 - 2 * (Real.log (d : ℝ) / Real.log (N : ℝ))) 0) ^ 2) / 2) *
            ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ) =
          (ArithmeticFunction.moebius d : ℝ) *
            (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ))) *
            ((((Finset.Ico 2 N).filter (fun n => (N - n).Prime)).filter (fun n => d ∣ n)).card : ℝ) := by
        intro d _
        ring
      rw [Finset.sum_congr rfl hcomb]
      exact ap_swap_sum N ((Finset.Ico 2 N).filter (fun n => (N - n).Prime)) hJ
        (fun d => (ArithmeticFunction.moebius d : ℝ) *
          (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ))))
    rw [hAP_eq]
    exact part2_finite_bound N hN3 δ hδ0 hδ6
      ((Finset.Ico 2 N).filter (fun n => (N - n).Prime)) hJ
      (fun n => ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (-2 * (Real.log (d : ℝ) / Real.log (N : ℝ)) * (1 - Real.log (d : ℝ) / Real.log (N : ℝ))))
      (fun n hn => (hLocal N n (hJ n hn).1 (hJ n hn).2).2.1)
      (fun n hn p q hp hq hnpq => (hLocal N n (hJ n hn).1 (hJ n hn).2).2.2 p q hp hq hnpq)
  refine ⟨part1_support, hPart2, ?_⟩
  exact part3_asymptotic _ _ _ (fun N hN3 δ hδ0 hδ6 => by
    have h := hPart2 N hN3 δ hδ0 hδ6
    linarith)
