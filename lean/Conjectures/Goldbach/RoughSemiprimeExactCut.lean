import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

private noncomputable def R_fn (t : ℝ) : ℝ :=
  -2 * t * (1 - t) -
    (-3 * (max (1 - 4 * t) 0) ^ 2 + 8 * (max (1 - 3 * t) 0) ^ 2 - 5 * (max (1 - 2 * t) 0) ^ 2) / 2

private lemma R_zero : R_fn 0 = 0 := by
  unfold R_fn
  norm_num

private lemma R_of_ge_half {t : ℝ} (ht : 1 / 2 ≤ t) : R_fn t = -2 * t * (1 - t) := by
  unfold R_fn
  rw [max_eq_right (by linarith : 1 - 4 * t ≤ 0),
      max_eq_right (by linarith : 1 - 3 * t ≤ 0),
      max_eq_right (by linarith : 1 - 2 * t ≤ 0)]
  ring

private lemma R_of_third_half {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 1 / 2) :
    R_fn t = -2 * t * (1 - t) + 5 / 2 * (1 - 2 * t) ^ 2 := by
  unfold R_fn
  rw [max_eq_right (by linarith : 1 - 4 * t ≤ 0),
      max_eq_right (by linarith : 1 - 3 * t ≤ 0),
      max_eq_left (by linarith : 0 ≤ 1 - 2 * t)]
  ring

private lemma R_of_quarter_third {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 3) :
    R_fn t = -3 / 2 + 12 * t - 24 * t ^ 2 := by
  unfold R_fn
  rw [max_eq_right (by linarith : 1 - 4 * t ≤ 0),
      max_eq_left (by linarith : 0 ≤ 1 - 3 * t),
      max_eq_left (by linarith : 0 ≤ 1 - 2 * t)]
  ring

private lemma divisors_prime_mul_self {p : ℕ} (hp : p.Prime) :
    (p * p).divisors = {1, p, p * p} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hpow : d ∣ p ^ 2 := by simpa [pow_two] using hd
    rcases (Nat.dvd_prime_pow hp).mp hpow with ⟨k, hk, rfl⟩
    interval_cases k
    · left; norm_num
    · right; left; norm_num
    · right; right; ring
  · rintro (h | h | h)
    · rw [h]; exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hp.ne_zero⟩
    · rw [h]; exact ⟨dvd_mul_right p p, mul_ne_zero hp.ne_zero hp.ne_zero⟩
    · rw [h]; exact ⟨dvd_refl _, mul_ne_zero hp.ne_zero hp.ne_zero⟩

private lemma divisors_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).divisors = {1, p, q, p * q} := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨k, rfl⟩
      have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      rcases (Nat.dvd_prime hq).mp hkq with rfl | rfl
      · right; left; ring
      · right; right; right; rfl
    · have hcop_pd : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
      have hdq : d ∣ q := hcop_pd.symm.dvd_of_dvd_mul_left hd
      rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
      · left; rfl
      · right; right; left; rfl
  · rintro (h | h | h | h)
    · rw [h]; exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [h]; exact ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [h]; exact ⟨dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [h]; exact ⟨dvd_refl _, mul_ne_zero hp.ne_zero hq.ne_zero⟩

theorem Conjectures.Goldbach.RoughSemiprimeExactCut : (by
  classical
  exact
    let R := fun t : ℝ => -2*t*(1-t) -
      (-3*(max (1-4*t) 0)^2 + 8*(max (1-3*t) 0)^2 - 5*(max (1-2*t) 0)^2)/2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let F := fun N n : ℕ => ∑ d ∈ n.divisors, μ d * R (u N d)
    let θ := (5 + Real.sqrt 3)/22
    let H := fun x y : ℝ => R (x+y) - R x - R y - 1/2
    let P := fun x : ℝ => 22*x^2-10*x+1
    (∀ x y : ℝ, 1/4 ≤ x → x < 1/3 → x ≤ y → x+y ≤ 1 →
       H x y ≤ P x - 4*x*(1-x-y) ∧
       (H x y = P x - 4*x*(1-x-y) ↔ 1/2 ≤ y)) ∧
    (∀ x : ℝ, 1/4 ≤ x → x < 1/3 →
      ((∀ y : ℝ, x ≤ y → x+y ≤ 1 → H x y ≤ 0) ↔ x ≤ θ)) ∧
    (∀ N p q : ℕ, p.Prime → q.Prime → p ≤ q → p*q < N → p^3 < N → N ≤ p^4 →
       (p = q → F N (p*q) - 1/2 ≤ -1/3) ∧
       (p ≠ q → F N (p*q) - 1/2 = H (u N p) (u N q)) ∧
       (u N p ≤ θ → F N (p*q) - 1/2 ≤ 0))) := by
  dsimp only
  let R := R_fn
  let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
  let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
  let F := fun N n : ℕ => ∑ d ∈ n.divisors, μ d * R (u N d)
  let θ := (5 + Real.sqrt 3) / 22
  let H := fun x y : ℝ => R (x + y) - R x - R y - 1 / 2
  let P := fun x : ℝ => 22 * x ^ 2 - 10 * x + 1
  have hpart1 : ∀ x y : ℝ, 1 / 4 ≤ x → x < 1 / 3 → x ≤ y → x + y ≤ 1 →
      H x y ≤ P x - 4 * x * (1 - x - y) ∧ (H x y = P x - 4 * x * (1 - x - y) ↔ 1 / 2 ≤ y) := by
    intro x y hx1 hx2 hxy hsum
    have hRxy : R (x + y) = -2 * (x + y) * (1 - (x + y)) := R_of_ge_half (by linarith)
    have hRx : R x = -3 / 2 + 12 * x - 24 * x ^ 2 := R_of_quarter_third hx1 (le_of_lt hx2)
    by_cases hy2 : 1 / 2 ≤ y
    · have hRy : R y = -2 * y * (1 - y) := R_of_ge_half hy2
      have heq : H x y = P x - 4 * x * (1 - x - y) := by
        simp only [H, P, hRxy, hRx, hRy]
        ring
      exact ⟨le_of_eq heq, ⟨fun _ => hy2, fun _ => heq⟩⟩
    · push_neg at hy2
      have hlt : H x y < P x - 4 * x * (1 - x - y) := by
        by_cases hy3 : 1 / 3 ≤ y
        · have hRy : R y = -2 * y * (1 - y) + 5 / 2 * (1 - 2 * y) ^ 2 :=
            R_of_third_half hy3 (le_of_lt hy2)
          have hdiff : P x - 4 * x * (1 - x - y) - H x y = 5 / 2 * (1 - 2 * y) ^ 2 := by
            simp only [H, P, hRxy, hRx, hRy]
            ring
          have hpos : 0 < 5 / 2 * (1 - 2 * y) ^ 2 := by nlinarith
          linarith
        · push_neg at hy3
          have hRy : R y = -3 / 2 + 12 * y - 24 * y ^ 2 :=
            R_of_quarter_third (by linarith) (le_of_lt hy3)
          have hdiff : P x - 4 * x * (1 - x - y) - H x y = -26 * y ^ 2 + 14 * y - 3 / 2 := by
            simp only [H, P, hRxy, hRx, hRy]
            ring
          have hpos : 0 < -26 * y ^ 2 + 14 * y - 3 / 2 := by nlinarith
          linarith
      exact ⟨le_of_lt hlt, ⟨fun h => absurd h (ne_of_lt hlt), fun h => absurd h (not_le_of_gt hy2)⟩⟩
  have hP_iff : ∀ x : ℝ, 1 / 4 ≤ x → x < 1 / 3 → (P x ≤ 0 ↔ x ≤ θ) := by
    intro x hx1 _
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hfac : 22 * P x = (22 * x - 5 + Real.sqrt 3) * (22 * x - 5 - Real.sqrt 3) := by
      simp only [P]
      nlinarith
    have hpos1 : 0 < 22 * x - 5 + Real.sqrt 3 := by linarith
    constructor
    · intro hPx
      have hprod : (22 * x - 5 + Real.sqrt 3) * (22 * x - 5 - Real.sqrt 3) ≤ 0 := by linarith
      have hle : 22 * x - 5 - Real.sqrt 3 ≤ 0 := by nlinarith
      simp only [θ]; linarith
    · intro hxθ
      have hle : 22 * x - 5 - Real.sqrt 3 ≤ 0 := by simp only [θ] at hxθ; linarith
      have hprod : (22 * x - 5 + Real.sqrt 3) * (22 * x - 5 - Real.sqrt 3) ≤ 0 := by nlinarith
      linarith
  have hpart2 : ∀ x : ℝ, 1 / 4 ≤ x → x < 1 / 3 →
      ((∀ y : ℝ, x ≤ y → x + y ≤ 1 → H x y ≤ 0) ↔ x ≤ θ) := by
    intro x hx1 hx2
    constructor
    · intro hall
      have h1mx := hall (1 - x) (by linarith) (by linarith)
      have heq := (hpart1 x (1 - x) hx1 hx2 (by linarith) (by linarith)).2.mpr (by linarith)
      have hPx : P x ≤ 0 := by linarith
      exact (hP_iff x hx1 hx2).mp hPx
    · intro hxθ y hxy hsum
      have hPx : P x ≤ 0 := (hP_iff x hx1 hx2).mpr hxθ
      have hle := (hpart1 x y hx1 hx2 hxy hsum).1
      nlinarith
  refine ⟨hpart1, hpart2, ?_⟩
  intro N p q hp hq hpq hpqN hp3 hNp4
  have hp2 : 2 ≤ p := hp.two_le
  have hN9 : 9 ≤ N := by
    have : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hup_lo : 1 / 4 ≤ u N p := by
    simp only [u]
    rw [le_div_iff₀ hlogN_pos]
    have h1 : Real.log (N : ℝ) ≤ Real.log ((p : ℝ) ^ 4) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNp4)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hup_hi : u N p < 1 / 3 := by
    simp only [u]
    rw [div_lt_iff₀ hlogN_pos]
    have h1 : Real.log ((p : ℝ) ^ 3) < Real.log (N : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hp3)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hupq : u N p ≤ u N q := by
    simp only [u]
    apply div_le_div_of_nonneg_right _ (le_of_lt hlogN_pos)
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
  have husum_eq : u N (p * q) = u N p + u N q := by
    simp only [u]
    push_cast
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)]
    ring
  have husum_le : u N p + u N q ≤ 1 := by
    rw [← husum_eq]
    simp only [u]
    rw [div_le_one hlogN_pos]
    exact Real.log_le_log (by exact_mod_cast Nat.mul_pos hp.pos hq.pos) (by exact_mod_cast hpqN.le)
  have hsame : p = q → F N (p * q) - 1 / 2 ≤ -1 / 3 := by
    intro hpeq
    subst hpeq
    have hdiv := divisors_prime_mul_self hp
    have h1ne : (1 : ℕ) ≠ p := hp.ne_one.symm
    have h1ne2 : (1 : ℕ) ≠ p * p := by nlinarith
    have hpne2 : p ≠ p * p := by nlinarith
    have hF_eq : F N (p * p) = μ 1 * R (u N 1) + μ p * R (u N p) + μ (p * p) * R (u N (p * p)) := by
      simp only [F, hdiv]
      rw [Finset.sum_insert (by simp [h1ne, h1ne2]),
          Finset.sum_insert (by simp [hpne2]),
          Finset.sum_singleton]
      ring
    have hmu1 : μ 1 = 1 := by simp [μ]
    have hmup : μ p = -1 := by simp [μ, ArithmeticFunction.moebius_apply_prime hp]
    have hmupp : μ (p * p) = 0 := by
      have hnsq : ¬ Squarefree (p * p) := fun h => hp.not_isUnit (h p (dvd_refl _))
      simp [μ, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    have hu1 : u N 1 = 0 := by simp [u]
    have hRp : R (u N p) = -3 / 2 + 12 * u N p - 24 * (u N p) ^ 2 :=
      R_of_quarter_third hup_lo (le_of_lt hup_hi)
    rw [hF_eq, hmu1, hmup, hmupp, hu1, hRp]
    have hR0 : R 0 = 0 := R_zero
    rw [hR0]
    nlinarith
  have hdiff : p ≠ q → F N (p * q) - 1 / 2 = H (u N p) (u N q) := by
    intro hpneq
    have hdiv := divisors_prime_mul_prime hp hq hpneq
    have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpneq
    have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
    have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm
    have h1pq : (1 : ℕ) ≠ p * q := by nlinarith [hq.two_le]
    have hppq : p ≠ p * q := by nlinarith [hq.two_le]
    have hqpq : q ≠ p * q := by nlinarith [hq.two_le]
    have hF_eq : F N (p * q) = μ 1 * R (u N 1) + μ p * R (u N p) + μ q * R (u N q) +
        μ (p * q) * R (u N (p * q)) := by
      simp only [F, hdiv]
      rw [Finset.sum_insert (by simp [h1p, h1q, h1pq]),
          Finset.sum_insert (by simp [hpneq, hppq]),
          Finset.sum_insert (by simp [hqpq]),
          Finset.sum_singleton]
      ring
    have hmu1 : μ 1 = 1 := by simp [μ]
    have hmup : μ p = -1 := by simp [μ, ArithmeticFunction.moebius_apply_prime hp]
    have hmuq : μ q = -1 := by simp [μ, ArithmeticFunction.moebius_apply_prime hq]
    have hmupq : μ (p * q) = 1 := by
      simp only [μ]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp,
          ArithmeticFunction.moebius_apply_prime hq]
      norm_num
    have hu1 : u N 1 = 0 := by simp [u]
    rw [hF_eq, hmu1, hmup, hmuq, hmupq, hu1, husum_eq]
    have hR0 : R 0 = 0 := R_zero
    rw [hR0]
    simp only [H]
    ring
  refine ⟨hsame, hdiff, ?_⟩
  intro hleθ
  change F N (p * q) - 1 / 2 ≤ 0
  by_cases hpeq : p = q
  · linarith [hsame hpeq]
  · rw [hdiff hpeq]
    exact (hpart2 (u N p) hup_lo hup_hi).mpr hleθ (u N q) hupq husum_le
