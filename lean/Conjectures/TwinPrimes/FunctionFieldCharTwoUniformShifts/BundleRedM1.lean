import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedDivisor

/- RedM1 -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/SymmetricVaughan.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



noncomputable def redCost {F : Type*} [Field F] [Finite F] (h : F[X]) (r : ℝ) : ℝ :=
  ∏' P : primes F, (1 + eulerTail h r P)
/-! ## §5. Main-term convergence (`M₁`, `T₃`, `2 * M₁ - T₃`) and Region 4A bound -/

section MainTermAndRegion4A

section AbelAndGeom

/-- Exact 1D Abel summation identity:
`∑_{k=0}^L (n - k) x_k = (n - L) X_L + ∑_{d=0}^{L-1} X_d`, where `X_d = ∑_{k=0}^d x_k`. -/
lemma abel_sum_linear (x : ℕ → ℝ) (n : ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (n - (k : ℝ)) * x k =
      (n - (L : ℝ)) * (∑ k ∈ Finset.range (L + 1), x k) +
      ∑ d ∈ Finset.range L, ∑ k ∈ Finset.range (d + 1), x k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ (fun k ↦ (n - (k : ℝ)) * x k) (L + 1), ih,
      Finset.sum_range_succ (fun d ↦ ∑ k ∈ Finset.range (d + 1), x k) L,
      Finset.sum_range_succ x (L + 1)]
    push_cast
    ring

/-- Exact 2D Abel summation identity for `∑_{k₁ ≤ L} ∑_{k₂ ≤ L} (n - k₁)(n - k₂) b(k₁, k₂)`. -/
lemma abel_sum_bilinear (b : ℕ → ℕ → ℝ) (n : ℝ) (L : ℕ) :
    let K := fun d₁ d₂ ↦
      ∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂
    ∑ k₁ ∈ Finset.range (L + 1), ∑ k₂ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
      (n - (L : ℝ)) ^ 2 * K L L +
      (n - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, K d₁ L) +
      (n - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, K L d₂) +
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, K d₁ d₂ := by
  intro K
  have hinner : ∀ k₁ : ℕ,
      ∑ k₂ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
        (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * (∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) +
          ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂) := by
    intro k₁
    have h1 : ∑ k₂ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
        (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), (n - (k₂ : ℝ)) * b k₁ k₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [h1, abel_sum_linear (b k₁) n L]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  have hA : ∑ k₁ ∈ Finset.range (L + 1),
      (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) =
      (n - (L : ℝ)) ^ 2 * K L L + (n - (L : ℝ)) * ∑ d₁ ∈ Finset.range L, K d₁ L := by
    have h1 : ∑ k₁ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) =
        (n - (L : ℝ)) * ∑ k₁ ∈ Finset.range (L + 1),
          (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ by ring
    rw [h1, abel_sum_linear (fun k₁ ↦ ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) n L]
    simp only [K]
    ring
  have hB : ∑ k₁ ∈ Finset.range (L + 1),
      (n - (k₁ : ℝ)) * ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
      (n - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, K L d₂) +
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, K d₁ d₂ := by
    have h1 : ∑ k₁ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
        ∑ d₂ ∈ Finset.range L, ∑ k₁ ∈ Finset.range (L + 1),
          (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ d₂ ∈ Finset.range L,
        ∑ k₁ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
          (n - (L : ℝ)) * K L d₂ + ∑ d₁ ∈ Finset.range L, K d₁ d₂ := fun d₂ _ ↦
      abel_sum_linear (fun k₁ ↦ ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂) n L
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hA, hB]
  ring

/-- 2D finite difference recovery of `b(d₁, d₂)` from its cumulative sums `K`. -/
lemma fin_diff_bilinear (b : ℕ → ℕ → ℝ) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    let K := fun i j ↦
      ∑ k₁ ∈ Finset.range (i + 1), ∑ k₂ ∈ Finset.range (j + 1), b k₁ k₂
    b d₁ d₂ = K d₁ d₂ - K (d₁ - 1) d₂ - K d₁ (d₂ - 1) + K (d₁ - 1) (d₂ - 1) := by
  intro K
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  simp only [K, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ (fun k₁ ↦ ∑ k₂ ∈ Finset.range (m₂ + 1 + 1), b k₁ k₂) (m₁ + 1),
    Finset.sum_range_succ (fun k₁ ↦ ∑ k₂ ∈ Finset.range (m₂ + 1), b k₁ k₂) (m₁ + 1),
    Finset.sum_range_succ (fun k₂ ↦ b (m₁ + 1) k₂) (m₂ + 1)]
  have hdiff : ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₂ ∈ Finset.range (m₂ + 1 + 1), b k₁ k₂ =
      (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₂ ∈ Finset.range (m₂ + 1), b k₁ k₂) +
      ∑ k₁ ∈ Finset.range (m₁ + 1), b k₁ (m₂ + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_range_succ (fun k₂ ↦ b k₁ k₂) (m₂ + 1)
  rw [hdiff]
  ring

/-- 1D geometric series with modified `k = 0` term. -/
lemma summable_and_tsum_nat_of_zero_and_geom {F : ℕ → ℝ} {c a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (h0 : F 0 = 1) (hsucc : ∀ k : ℕ, F (k + 1) = c * a ^ (k + 1)) :
    Summable F ∧ ∑' k : ℕ, F k = 1 + c * (a / (1 - a)) := by
  have hgeom : Summable fun k : ℕ ↦ a ^ k := summable_geometric_of_lt_one ha0 ha1
  have hsucc_sum : Summable fun k : ℕ ↦ F (k + 1) := by
    have h1 : Summable fun k : ℕ ↦ (c * a) * a ^ k := hgeom.mul_left (c * a)
    exact h1.congr fun k ↦ by rw [hsucc k, pow_succ']; ring
  have hsum : Summable F := (summable_nat_add_iff 1).mp hsucc_sum
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, h0]
  congr 1
  calc ∑' k : ℕ, F (k + 1)
      = ∑' k : ℕ, (c * a) * a ^ k := tsum_congr fun k ↦ by rw [hsucc k, pow_succ']; ring
    _ = (c * a) * ∑' k : ℕ, a ^ k := tsum_mul_left
    _ = (c * a) * (1 - a)⁻¹ := by rw [tsum_geometric_of_lt_one ha0 ha1]
    _ = c * (a / (1 - a)) := by ring

/-- 2D geometric series on `ℕ × ℕ` vanishing on the axes except `(0, 0)`. -/
lemma summable_and_tsum_nat_prod_of_corner_and_geom {F : ℕ × ℕ → ℝ} {c a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h00 : F (0, 0) = 1)
    (h_l0 : ∀ e₁ : ℕ, F (e₁ + 1, 0) = 0)
    (h_0r : ∀ e₂ : ℕ, F (0, e₂ + 1) = 0)
    (h_pos : ∀ e₁ e₂ : ℕ, F (e₁ + 1, e₂ + 1) = c * a ^ (e₁ + 1) * b ^ (e₂ + 1)) :
    Summable F ∧ ∑' p : ℕ × ℕ, F p = 1 + c * (a / (1 - a)) * (b / (1 - b)) := by
  have hga : Summable fun k : ℕ ↦ a ^ k := summable_geometric_of_lt_one ha0 ha1
  have hgb : Summable fun k : ℕ ↦ b ^ k := summable_geometric_of_lt_one hb0 hb1
  have hab_prod : Summable fun p : ℕ × ℕ ↦ (|c| + 1) * (a ^ p.1 * b ^ p.2) :=
    (hga.mul_of_nonneg hgb (fun _ ↦ pow_nonneg ha0 _) (fun _ ↦ pow_nonneg hb0 _)).mul_left (|c| + 1)
  have hsum_abs : Summable fun p : ℕ × ℕ ↦ |F p| := by
    refine hab_prod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun ⟨e₁, e₂⟩ ↦ ?_
    cases e₁ with
    | zero =>
      cases e₂ with
      | zero =>
        rw [h00, abs_one, pow_zero, pow_zero, mul_one, mul_one]
        linarith [abs_nonneg c]
      | succ e₂ =>
        rw [h_0r e₂, abs_zero]
        positivity
    | succ e₁ =>
      cases e₂ with
      | zero =>
        rw [h_l0 e₁, abs_zero]
        positivity
      | succ e₂ =>
        rw [h_pos e₁ e₂, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 _),
          abs_of_nonneg (pow_nonneg hb0 _)]
        have hnonneg : 0 ≤ a ^ (e₁ + 1) * b ^ (e₂ + 1) :=
          mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)
        nlinarith
  have hsum : Summable F := hsum_abs.of_abs
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  have hinner_val : ∀ e₁ : ℕ, (∑' e₂ : ℕ, F (e₁, e₂)) =
      if e₁ = 0 then 1 else c * a ^ e₁ * (b / (1 - b)) := by
    intro e₁
    have hinner_sum : Summable fun e₂ : ℕ ↦ F (e₁, e₂) := hsum.prod_factor e₁
    cases e₁ with
    | zero =>
      simp only [↓reduceIte]
      rw [hinner_sum.tsum_eq_zero_add, h00]
      have h0 : (∑' e₂ : ℕ, F (0, e₂ + 1)) = 0 := by simp [h_0r]
      rw [h0, add_zero]
    | succ e₁ =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hinner_sum.tsum_eq_zero_add, h_l0 e₁, zero_add]
      calc ∑' e₂ : ℕ, F (e₁ + 1, e₂ + 1)
          = ∑' e₂ : ℕ, (c * a ^ (e₁ + 1) * b) * b ^ e₂ :=
            tsum_congr fun e₂ ↦ by rw [h_pos e₁ e₂, pow_succ']; ring
        _ = (c * a ^ (e₁ + 1) * b) * ∑' e₂ : ℕ, b ^ e₂ := tsum_mul_left
        _ = (c * a ^ (e₁ + 1) * b) * (1 - b)⁻¹ := by rw [tsum_geometric_of_lt_one hb0 hb1]
        _ = c * a ^ (e₁ + 1) * (b / (1 - b)) := by ring
  rw [tsum_congr hinner_val]
  have hres := summable_and_tsum_nat_of_zero_and_geom
    (F := fun e₁ : ℕ ↦ if e₁ = 0 then (1 : ℝ) else c * a ^ e₁ * (b / (1 - b)))
    (c := c * (b / (1 - b))) (a := a) ha0 ha1 (by simp)
    (fun k ↦ by simp only [Nat.succ_ne_zero, ↓reduceIte]; ring)
  rw [hres.2]
  ring

/-- Elementary polynomial-vs-exponential bound: for any `1 < b`, there exists `C ≥ 0` such that
`(n + 1)^2 ≤ C * b^n` for all `n : ℕ`. -/
lemma exists_sq_le_mul_pow {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 ≤ C * b ^ n := by
  have hb0 : 0 ≤ b := by linarith
  have hsqrt_gt : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hb
  set s := Real.sqrt b - 1
  have hs_pos : 0 < s := by linarith
  refine ⟨(1 + 1 / s) ^ 2, by positivity, fun n ↦ ?_⟩
  have hbern : 1 + (n : ℝ) * s ≤ (Real.sqrt b) ^ n := by
    have h1 := one_add_mul_le_pow (a := s) (by linarith) n
    simpa [s] using h1
  have hlin : (n : ℝ) + 1 ≤ (1 + 1 / s) * (Real.sqrt b) ^ n := by
    have hpow_ge : 1 ≤ (Real.sqrt b) ^ n := one_le_pow₀ hsqrt_gt.le
    have hn_le : (n : ℝ) ≤ (1 / s) * (Real.sqrt b) ^ n := by
      have h1 : (n : ℝ) * s ≤ (Real.sqrt b) ^ n := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hs_pos]
      exact h1
    linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((1 + 1 / s) * (Real.sqrt b) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have hpow_sq : ((Real.sqrt b) ^ n) ^ 2 = b ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb0]
  calc ((n : ℝ) + 1) ^ 2
      ≤ ((1 + 1 / s) * (Real.sqrt b) ^ n) ^ 2 := hsq
    _ = (1 + 1 / s) ^ 2 * ((Real.sqrt b) ^ n) ^ 2 := mul_pow _ _ 2
    _ = (1 + 1 / s) ^ 2 * b ^ n := by rw [hpow_sq]

end AbelAndGeom

section MainTermM1

variable {F : Type*} [Field F] [Finite F]

/-- Main-term contribution `M₁` coming from `T₁` (and identically `T₂`) in the Symmetric Vaughan
decomposition at cutoff `L`. -/
noncomputable def M1Term (L n : ℕ) (h : F[X]) : ℝ :=
  ∑ da ∈ Finset.range (L + 1),
    ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      if IsCoprime a h then
        (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) / (polyTotient a : ℝ) * (Nat.card F : ℝ) ^ n
      else 0

/-- Local arithmetic function `f_M1(a) = 1_{(a, h)=1} μ(a) / φ(a)`. -/
noncomputable def fM1 (h a : F[X]) : ℝ :=
  if IsCoprime a h then (moebius a : ℝ) / (polyTotient a : ℝ) else 0

/-- Degree-`d` sum `c_M1(d) = ∑_{a ∈ ℳ_d} f_M1(a)`. -/
noncomputable def cM1 (h : F[X]) (d : ℕ) : ℝ :=
  ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset, fM1 h a

/-- Dirichlet convolution `g_M1(m) = ∑_{a ∣ m} f_M1(a) / ‖m / a‖`. -/
noncomputable def gM1 (h m : F[X]) : ℝ :=
  ∑ a ∈ monicDivisors m, fM1 h a / ‖m / a‖

/-- Cumulative sum `G_M1(d) = ∑_{m ∈ ℳ_d} g_M1(m)`. -/
noncomputable def GM1 (h : F[X]) (d : ℕ) : ℝ :=
  ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, gM1 h m

lemma M1Term_eq_mul_pow (L n : ℕ) (h : F[X]) :
    M1Term (F := F) L n h =
      (∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) *
        (Nat.card F : ℝ) ^ n := by
  rw [M1Term, Finset.sum_mul]
  refine Finset.sum_congr rfl fun da _ ↦ ?_
  rw [cM1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fM1]
  split_ifs <;> ring

lemma GM1_eq_sum_cM1 (h : F[X]) (d : ℕ) :
    GM1 h d = ∑ k ∈ Finset.range (d + 1), cM1 h k := by
  rw [GM1]
  have h1 := sum_monicOfDegree_sum_monicDivisors (F := F) d (fun a b ↦ fM1 h a / ‖b‖)
  change ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset,
      ∑ a ∈ monicDivisors m, fM1 h a / ‖m / a‖ = _
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cM1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d - k) :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hb : ∀ b ∈ (monicOfDegree_finite (F := F) (d - k)).toFinset,
      fM1 h a / ‖b‖ = fM1 h a / (Nat.card F : ℝ) ^ (d - k) := by
    intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    rw [norm_eq_pow_natDegree hb.1.ne_zero, hb.2]
  rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
    Nat.cast_pow]
  field_simp [hqpos.ne']

omit [Finite F] in
lemma fM1_one (h : F[X]) : fM1 h 1 = 1 := by
  simp [fM1, isCoprime_one_left, polyTotient_one]

omit [Finite F] in
lemma fM1_mul_of_isRelPrime (h : F[X]) {a b : F[X]} (hab : IsRelPrime a b) :
    fM1 h (a * b) = fM1 h a * fM1 h b := by
  have hcop_ab : IsCoprime a b := isCoprime_iff_isRelPrime_poly.mpr hab
  rw [fM1, fM1, fM1, IsCoprime.mul_left_iff]
  by_cases ha : IsCoprime a h <;> by_cases hb : IsCoprime b h
  · simp only [ha, hb, and_self, ↓reduceIte, hab.moebius_mul,
      polyTotient_mul_of_isCoprime hcop_ab]
    push_cast
    ring
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

lemma gM1_one (h : F[X]) : gM1 h 1 = 1 := by
  rw [gM1, monicDivisors_one, Finset.sum_singleton, EuclideanDomain.div_self one_ne_zero,
    fM1_one, norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero, div_one]

lemma norm_mul_of_ne_zero {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a * b‖ = ‖a‖ * ‖b‖ := by
  rw [norm_eq_pow_natDegree (mul_ne_zero ha hb), norm_eq_pow_natDegree ha,
    norm_eq_pow_natDegree hb, Polynomial.natDegree_mul ha hb, pow_add]

lemma gM1_mul_of_isRelPrime (h : F[X]) {a b : F[X]} (ha : a.Monic) (hb : b.Monic)
    (hab : IsRelPrime a b) :
    gM1 h (a * b) = gM1 h a * gM1 h b := by
  rw [gM1, gM1, gM1, sum_monicDivisors_mul_of_isRelPrime ha hb hab, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mem_monicDivisors ha.ne_zero] at hu
  rw [mem_monicDivisors hb.ne_zero] at hv
  have huv_rel : IsRelPrime u v := (hab.of_dvd_left hu.2).of_dvd_right hv.2
  have hdiv : (a * b) / (u * v) = (a / u) * (b / v) := by
    apply mul_left_cancel₀ (mul_ne_zero hu.1.ne_zero hv.1.ne_zero)
    rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu.1.ne_zero hv.1.ne_zero)
      (mul_dvd_mul hu.2 hv.2)]
    calc a * b
        = (u * (a / u)) * (v * (b / v)) := by
          rw [EuclideanDomain.mul_div_cancel' hu.1.ne_zero hu.2,
            EuclideanDomain.mul_div_cancel' hv.1.ne_zero hv.2]
      _ = u * v * (a / u * (b / v)) := by ring
  have hau_ne : a / u ≠ 0 := (monic_div_of_dvd ha hu.1 hu.2).ne_zero
  have hbv_ne : b / v ≠ 0 := (monic_div_of_dvd hb hv.1 hv.2).ne_zero
  rw [fM1_mul_of_isRelPrime h huv_rel, hdiv, norm_mul_of_ne_zero hau_ne hbv_ne]
  ring

set_option maxHeartbeats 2000000 in
lemma gM1_eq_finsuppProd (h : F[X]) (e : primes F →₀ ℕ) :
    gM1 h (monicEquivFinsupp.symm e).1 =
      finsuppProd (fun (P : primes F) (k : ℕ) ↦ gM1 h ((P : F[X]) ^ k)) e := by
  induction e using Finsupp.induction with
  | zero =>
    rw [finsuppProd_zero]
    change gM1 h (∏ P ∈ (0 : primes F →₀ ℕ).support, (P : F[X]) ^ (0 : primes F →₀ ℕ) P) = 1
    simp [gM1_one]
  | single_add P k e hP hk ih =>
    have he_eq : (monicEquivFinsupp.symm (Finsupp.single P k + e)).1 =
        (P : F[X]) ^ k * (monicEquivFinsupp.symm e).1 := by
      simp only [monicEquivFinsupp_symm_apply]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have hrel : IsRelPrime ((P : F[X]) ^ k) (monicEquivFinsupp.symm e).1 := by
      refine (P.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hP ?_).pow_left
      rw [monicEquivFinsupp_symm_apply, Finsupp.prod] at hdvd
      obtain ⟨Q, hQmem, hPQ⟩ := P.2.2.prime.exists_mem_finset_dvd hdvd
      have hPQ' : (P : F[X]) ∣ (Q : F[X]) := P.2.2.prime.dvd_of_dvd_pow hPQ
      have hEq : (P : F[X]) = Q :=
        Polynomial.eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 hPQ')
      rwa [Subtype.ext hEq]
    rw [he_eq, gM1_mul_of_isRelPrime h (P.2.1.pow k) (monicEquivFinsupp.symm e).2 hrel, ih]
    have h0 : ∀ Q : primes F, gM1 h ((Q : F[X]) ^ 0) = 1 := fun _ ↦ by
      rw [pow_zero]; exact gM1_one h
    have hsub : (Finsupp.single P k + e).support ⊆ insert P e.support := by
      intro Q hQ
      have hmem := Finsupp.support_add hQ
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hQP : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        exact hQP ▸ Finset.mem_insert_self P e.support
      · exact Finset.mem_insert_of_mem h2
    rw [finsuppProd_eq_prod_of_support_subset (φ := fun (Q : primes F) (m : ℕ) ↦ gM1 h ((Q : F[X]) ^ m)) h0 hsub,
      Finset.prod_insert hP, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.notMem_support_iff.mp hP, add_zero,
      finsuppProd_eq_prod_of_support_subset (φ := fun (Q : primes F) (m : ℕ) ↦ gM1 h ((Q : F[X]) ^ m)) h0 Finset.Subset.rfl]
    congr 1
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hQP : P ≠ Q := fun hEq ↦ hP (hEq ▸ hQ)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQP.symm, zero_add]

lemma gM1_prime_pow (h : F[X]) (P : primes F) {k : ℕ} (hk : 1 ≤ k) :
    gM1 h ((P : F[X]) ^ k) =
      if (P : F[X]) ∣ h then ‖P‖⁻¹ ^ k else -(‖P‖⁻¹ ^ k / (‖P‖ - 1)) := by
  have hP : (P : F[X]) ∈ primes F := P.2
  rw [gM1, monicDivisors_prime_pow hP k,
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range k',
      fM1 h ((P : F[X]) ^ (j + 1 + 1)) / ‖(P : F[X]) ^ (k' + 1) / (P : F[X]) ^ (j + 1 + 1)‖ =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmu0 : moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := by
      refine moebius_of_not_squarefree fun hsq ↦ ?_
      have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
        rw [← sq]; exact pow_dvd_pow _ (by omega)
      exact hP.2.not_isUnit (hsq _ hP2)
    simp [fM1, hmu0]
  rw [hrest, zero_add, pow_zero, pow_one, fM1_one]
  have hdiv1 : (P : F[X]) ^ (k' + 1) / 1 = (P : F[X]) ^ (k' + 1) := by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : (P : F[X]) ^ (k' + 1) / (P : F[X]) = (P : F[X]) ^ k' := by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero k')),
      pow_succ']
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  rw [hdiv1, hdivP, hnorm_pow (k' + 1), hnorm_pow k']
  have hPnorm_pos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  have hPsub_pos : (0 : ℝ) < ‖P‖ - 1 := by linarith [two_le_norm_primes P]
  by_cases hPh : (P : F[X]) ∣ h
  · have hncop : ¬ IsCoprime (P : F[X]) h := fun hcop ↦
      hP.2.not_isUnit (hcop.isRelPrime (dvd_refl _) hPh)
    simp only [hPh, ↓reduceIte, fM1, hncop, zero_div, zero_add, one_div, inv_pow]
  · have hcop : IsCoprime (P : F[X]) h :=
      isCoprime_iff_isRelPrime_poly.mpr (hP.2.isRelPrime_iff_not_dvd.mpr hPh)
    simp only [hPh, ↓reduceIte, fM1, hcop, hP.2.moebius_eq, polyTotient_prime hP]
    have hq_ge : 1 ≤ Nat.card F ^ (P : F[X]).natDegree :=
      Nat.one_le_pow _ _ Nat.card_pos
    have hphi_cast : ((Nat.card F ^ (P : F[X]).natDegree - 1 : ℕ) : ℝ) = ‖P‖ - 1 := by
      rw [Nat.cast_sub hq_ge, Nat.cast_pow, Nat.cast_one]
      change (Nat.card F : ℝ) ^ (P : F[X]).natDegree - 1 = ‖(P : F[X])‖ - 1
      rw [norm_eq_pow_natDegree hP.1.ne_zero]
    rw [hphi_cast, Int.cast_neg, Int.cast_one, inv_pow, pow_succ']
    field_simp [hPnorm_pos.ne', hPsub_pos.ne']
    ring

lemma tsum_gM1_prime_pow (h : F[X]) (P : primes F) :
    Summable (fun k : ℕ ↦ gM1 h ((P : F[X]) ^ k)) ∧
    ∑' k : ℕ, gM1 h ((P : F[X]) ^ k) = singularFactor h P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hinv0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hinv1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0 : gM1 h ((P : F[X]) ^ 0) = 1 := by rw [pow_zero]; exact gM1_one h
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have h1sub : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  rw [singularFactor_eq_ite]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom (F := fun k ↦ gM1 h ((P : F[X]) ^ k))
      (c := 1) (a := ‖P‖⁻¹) hinv0 hinv1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte, one_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom (F := fun k ↦ gM1 h ((P : F[X]) ^ k))
      (c := -(1 / (‖P‖ - 1))) (a := ‖P‖⁻¹) hinv0 hinv1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte]
        rw [pow_succ']
        ring
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring

lemma tsum_abs_gM1_prime_pow_mul_pow (h : F[X]) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F)
    (P : primes F) :
    Summable (fun k : ℕ ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree)) ∧
    ∑' k : ℕ, |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree) =
      1 + eulerTail h r P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hnorm : ‖P‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree := by
    change ‖(P : F[X])‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree
    exact norm_eq_pow_natDegree (primes_ne_zero P)
  set a : ℝ := r ^ (P : F[X]).natDegree / ‖P‖
  have ha0 : 0 ≤ a := div_nonneg (pow_nonneg hr0 _) hPpos.le
  have ha1 : a < 1 := by
    rw [div_lt_one hPpos, hnorm]
    exact pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
  have hPr_sub : (0 : ℝ) < ‖P‖ - r ^ (P : F[X]).natDegree := by
    rw [hnorm]
    linarith [pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne']
  have h1suba : 1 - a = (‖P‖ - r ^ (P : F[X]).natDegree) / ‖P‖ := by
    simp only [a]; field_simp [hPpos.ne']
  have h0 : |gM1 h ((P : F[X]) ^ 0)| * r ^ (0 * (P : F[X]).natDegree) = 1 := by
    rw [pow_zero, zero_mul, pow_zero, mul_one, gM1_one, abs_one]
  have hpow_mul : ∀ k : ℕ, ‖P‖⁻¹ ^ k * r ^ (k * (P : F[X]).natDegree) = a ^ k := fun k ↦ by
    rw [mul_comm k, pow_mul, ← mul_pow, inv_mul_eq_div]
  rw [eulerTail]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom
      (F := fun k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree))
      (c := 1) (a := a) ha0 ha1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hPpos.le) _), one_mul, hpow_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne']
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom
      (F := fun k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree))
      (c := 1 / (‖P‖ - 1)) (a := a) ha0 ha1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte, abs_neg,
          abs_of_nonneg (div_nonneg (pow_nonneg (inv_nonneg.mpr hPpos.le) _) hPsub.le)]
        calc ‖P‖⁻¹ ^ (k + 1) / (‖P‖ - 1) * r ^ ((k + 1) * (P : F[X]).natDegree)
            = 1 / (‖P‖ - 1) * (‖P‖⁻¹ ^ (k + 1) * r ^ ((k + 1) * (P : F[X]).natDegree)) := by ring
          _ = 1 / (‖P‖ - 1) * a ^ (k + 1) := by rw [hpow_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']

lemma summable_abs_gM1_mul_pow {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable (fun m : {m : F[X] // m.Monic} ↦ |gM1 h m.1| * r ^ m.1.natDegree) ∧
    (∑' m : {m : F[X] // m.Monic}, |gM1 h m.1| * r ^ m.1.natDegree) = redCost h r := by
  let φ : primes F → ℕ → ℝ :=
    fun P k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by
    simp [φ, gM1_one]
  have hnonneg : ∀ P k, 0 ≤ φ P k := fun P k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have habs : ∀ P : primes F, Summable fun k : ℕ ↦ |φ P k| := fun P ↦ by
    have h1 := (tsum_abs_gM1_prime_pow_mul_pow h hr0 hr P).1
    exact h1.congr fun k ↦ (abs_of_nonneg (hnonneg P k)).symm
  have htail : Summable fun P : primes F ↦ (∑' k : ℕ, |φ P k|) - 1 := by
    refine (summable_eulerTail hh hr0 hr).congr fun P ↦ ?_
    have h2 := (tsum_abs_gM1_prime_pow_mul_pow h hr0 hr P).2
    have habs_eq : (∑' k : ℕ, |φ P k|) = ∑' k : ℕ, φ P k :=
      tsum_congr fun k ↦ abs_of_nonneg (hnonneg P k)
    rw [habs_eq]
    linarith
  have hsum_e : Summable fun e : primes F →₀ ℕ ↦ |finsuppProd φ e| :=
    summable_abs_finsuppProd h0 habs htail
  have hcongr : ∀ e : primes F →₀ ℕ,
      |finsuppProd φ e| =
        |gM1 h (monicEquivFinsupp.symm e).1| * r ^ (monicEquivFinsupp.symm e).1.natDegree := by
    intro e
    have he_nonneg : 0 ≤ finsuppProd φ e :=
      Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)
    rw [abs_of_nonneg he_nonneg, finsuppProd, gM1_eq_finsuppProd h e, finsuppProd,
      Finsupp.prod, Finsupp.prod, Finset.abs_prod, monicEquivFinsupp_symm_natDegree, Finsupp.sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hsum_e' : Summable fun e : primes F →₀ ℕ ↦
      |gM1 h (monicEquivFinsupp.symm e).1| * r ^ (monicEquivFinsupp.symm e).1.natDegree :=
    hsum_e.congr hcongr
  refine ⟨?_, ?_⟩
  · exact (hsum_e'.comp_injective monicEquivFinsupp.injective).congr fun m ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · rw [← Equiv.tsum_eq monicEquivFinsupp.symm]
    refine Eq.trans ?_ ((tsum_finsuppProd_eq_tprod h0 habs htail).trans ?_)
    · apply tsum_congr
      intro e
      exact (hcongr e).symm.trans (abs_of_nonneg
        (Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)))
    · exact tprod_congr fun P ↦ (tsum_abs_gM1_prime_pow_mul_pow h hr0 hr P).2

lemma summable_and_tsum_GM1_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    Summable (GM1 (F := F) h) ∧ ∑' d : ℕ, GM1 (F := F) h d = 𝔖_q h := by
  have hq_gt : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  let φ : primes F → ℕ → ℝ := fun P k ↦ gM1 h ((P : F[X]) ^ k)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, gM1_one]
  have habs : ∀ P : primes F, Summable fun k : ℕ ↦ |φ P k| := fun P ↦ by
    have h1 := (tsum_abs_gM1_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).1
    simpa [φ] using h1
  have htail : Summable fun P : primes F ↦ (∑' k : ℕ, |φ P k|) - 1 := by
    refine (summable_eulerTail hh (r := 1) zero_le_one hq_gt).congr fun P ↦ ?_
    have h2 := (tsum_abs_gM1_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).2
    simp only [one_pow, mul_one] at h2
    change eulerTail h 1 P = (∑' k : ℕ, |gM1 h ((P : F[X]) ^ k)|) - 1
    linarith
  have hsum_e : Summable fun e : primes F →₀ ℕ ↦ finsuppProd φ e :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  have hsum_m : Summable fun m : {m : F[X] // m.Monic} ↦ gM1 h m.1 := by
    have h1 : Summable fun e : primes F →₀ ℕ ↦ gM1 h (monicEquivFinsupp.symm e).1 :=
      hsum_e.congr fun e ↦ (gM1_eq_finsuppProd h e).symm
    exact (h1.comp_injective monicEquivFinsupp.injective).congr fun m ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hdeg := summable_and_tsum_monicPoly_by_degree hsum_m
  refine ⟨hdeg.1, ?_⟩
  calc ∑' d : ℕ, GM1 (F := F) h d
      = ∑' m : {m : F[X] // m.Monic}, gM1 h m.1 := hdeg.2
    _ = ∑' e : primes F →₀ ℕ, gM1 h (monicEquivFinsupp.symm e).1 :=
        (Equiv.tsum_eq monicEquivFinsupp.symm (fun m ↦ gM1 h m.1)).symm
    _ = ∑' e : primes F →₀ ℕ, finsuppProd φ e := tsum_congr (gM1_eq_finsuppProd h)
    _ = ∏' P : primes F, ∑' k : ℕ, φ P k := tsum_finsuppProd_eq_tprod h0 habs htail
    _ = ∏' P : primes F, singularFactor h P :=
        tprod_congr fun P ↦ (tsum_gM1_prime_pow h P).2
    _ = 𝔖_q h := by unfold 𝔖_q singularFactor; rfl

/-- General exponential convergence of `M₁` to `𝔖_q h * q ^ n` for any `1 ≤ r < |F|`. -/
theorem M1_sub_singularSeries_le_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ C = redCost h r ∧ ∀ n L : ℕ, L ≤ n →
      |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hsum_w := (summable_abs_gM1_mul_pow hh hr0 hr).1
  have hdeg_w := summable_and_tsum_monicPoly_by_degree
    (f := fun m ↦ |gM1 h m| * r ^ m.natDegree) hsum_w
  set C : ℝ := ∑' m : {m : F[X] // m.Monic}, |gM1 h m.1| * r ^ m.1.natDegree
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have hGM1 := summable_and_tsum_GM1_eq_singularSeries (F := F) hh
  have hsum_abs_GM1 : Summable fun d : ℕ ↦ |GM1 (F := F) h d| := by
    refine hdeg_w.1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun d ↦ ?_
    rw [GM1]
    calc |∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, gM1 h m|
        ≤ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr1)
  refine ⟨C, hC0, (summable_abs_gM1_mul_pow hh hr0 hr).2, fun n L hLn ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  have hdiff_factor : M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n =
      ((∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h) *
        (Nat.card F : ℝ) ^ n := by
    rw [M1Term_eq_mul_pow]; ring
  rw [hdiff_factor, abs_mul, abs_of_nonneg hq_nonneg]
  -- Apply 1D Abel summation
  have habel := abel_sum_linear (cM1 (F := F) h) (n : ℝ) L
  simp_rw [← GM1_eq_sum_cM1 h] at habel
  have hsplit := hGM1.1.sum_add_tsum_nat_add L
  rw [hGM1.2] at hsplit
  have hsub_eq : (∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h =
      ((n : ℝ) - (L : ℝ)) * GM1 h L - ∑' d : ℕ, GM1 h (d + L) := by
    linarith
  have hshift_abs : Summable fun d : ℕ ↦ |GM1 (F := F) h (d + L)| :=
    (summable_nat_add_iff (f := fun d : ℕ ↦ |GM1 (F := F) h d|) L).mpr hsum_abs_GM1
  have htail_le : ∑' d : ℕ, |GM1 h (d + L)| ≤ C / r ^ L := by
    have hshift_w : Summable fun d : ℕ ↦
        ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree :=
      (summable_nat_add_iff (f := fun d : ℕ ↦
        ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree) L).mpr
        hdeg_w.1
    have hrL_pos : 0 < r ^ L := pow_pos hrpos L
    rw [le_div_iff₀ hrL_pos, mul_comm, ← tsum_mul_left]
    have hterm_le : ∀ d : ℕ, r ^ L * |GM1 h (d + L)| ≤
        ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree := by
      intro d
      rw [GM1]
      calc r ^ L * |∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, gM1 h m|
          ≤ r ^ L * ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hrL_pos.le
        _ = ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ L := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Set.Finite.mem_toFinset] at hm
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by rw [hm.2]; omega))
              (abs_nonneg _)
    calc ∑' d : ℕ, r ^ L * |GM1 h (d + L)|
        ≤ ∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset,
            |gM1 h m| * r ^ m.natDegree :=
          Summable.tsum_le_tsum hterm_le (hshift_abs.mul_left _) hshift_w
      _ ≤ ∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset,
            |gM1 h m| * r ^ m.natDegree := by
          have hsp := hdeg_w.1.sum_add_tsum_nat_add L
          have hfin_nn : 0 ≤ ∑ d ∈ Finset.range L,
              ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
          linarith
      _ = C := hdeg_w.2
  have hGL_le : |GM1 h L| ≤ C / r ^ L := by
    have h0le : |GM1 h (0 + L)| ≤ ∑' d : ℕ, |GM1 h (d + L)| :=
      hshift_abs.le_tsum 0 (fun _ _ ↦ abs_nonneg _)
    rw [zero_add] at h0le
    exact h0le.trans htail_le
  have htail_abs : |∑' d : ℕ, GM1 h (d + L)| ≤ C / r ^ L :=
    (abs_tsum_le_tsum_abs hshift_abs).trans htail_le
  have hnL_nn : (0 : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
    linarith
  have hcoeff_le : |(∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h| ≤
      C * ((n : ℝ) + 1) / r ^ L := by
    rw [hsub_eq]
    calc |((n : ℝ) - (L : ℝ)) * GM1 h L - ∑' d : ℕ, GM1 h (d + L)|
        ≤ |((n : ℝ) - (L : ℝ)) * GM1 h L| + |∑' d : ℕ, GM1 h (d + L)| := abs_sub _ _
      _ = ((n : ℝ) - (L : ℝ)) * |GM1 h L| + |∑' d : ℕ, GM1 h (d + L)| := by
          rw [abs_mul, abs_of_nonneg hnL_nn]
      _ ≤ ((n : ℝ) - (L : ℝ)) * (C / r ^ L) + (C / r ^ L) := by
          gcongr
      _ = C * ((n : ℝ) - (L : ℝ) + 1) / r ^ L := by ring
      _ ≤ C * ((n : ℝ) + 1) / r ^ L := by
          have hrL_pos : 0 < r ^ L := pow_pos hrpos L
          have h1 : (n : ℝ) - (L : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) hrL_pos.le
  calc |(∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h| *
          (Nat.card F : ℝ) ^ n
      ≤ (C * ((n : ℝ) + 1) / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- Helper: `q ^ n / (Real.sqrt q) ^ L = q ^ ((n : ℝ) - (L : ℝ) / 2)`. -/
lemma pow_div_sqrt_pow_eq_rpow {q : ℝ} (hq : 0 < q) (n L : ℕ) :
    q ^ n / (Real.sqrt q) ^ L = q ^ ((n : ℝ) - (L : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) L,
    ← Real.rpow_mul hq.le, ← Real.rpow_natCast q n, ← Real.rpow_sub hq]
  ring_nf

/-- Main-term convergence of `M₁` at `r = √q`:
`|M₁ - 𝔖_q h * q ^ n| ≤ C * (n + 1) * q ^ (n - L / 2)` for all `L ≤ n`. -/
theorem M1_sub_singularSeries_le {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ C = redCost h (Real.sqrt (Nat.card F)) ∧ ∀ n L : ℕ, L ≤ n →
      |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, heq, hC⟩ := M1_sub_singularSeries_le_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, heq, fun n L hLn ↦ ?_⟩
  have h1 := hC n L hLn
  calc |M1Term (F := F) L n h - 𝔖_q h * q ^ n|
      ≤ C * ((n : ℝ) + 1) * q ^ n / (Real.sqrt q) ^ L := h1
    _ = C * ((n : ℝ) + 1) * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]

end MainTermM1

end MainTermAndRegion4A

end ChowlaAndTwinPrimeOverFqT
end
