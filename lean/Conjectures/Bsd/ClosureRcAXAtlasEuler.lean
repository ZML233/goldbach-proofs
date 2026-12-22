import Mathlib

namespace ClosureRcAXAtlasEulerProof

private def localSum (α β : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => α * localSum α β k + β ^ (k + 1)

private lemma exists_local_roots (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ)
    (htr4 : ∀ q, trace q ^ 2 ≤ 4 * (q : ℤ))
    (hbad : ∀ q, ¬ good q → |trace q| ≤ 1)
    (q : Nat.Primes) :
    ∃ α β : ℂ,
      α + β = (trace q : ℂ) ∧
      α * β = ((if good q then (q : ℤ) else 0 : ℤ) : ℂ) ∧
      ‖α‖ ≤ Real.sqrt (q : ℝ) ∧
      ‖β‖ ≤ Real.sqrt (q : ℝ) := by
  by_cases hq : good q
  · let x : ℝ := (trace q : ℝ) / 2
    let d : ℝ := 4 * (q : ℝ) - (trace q : ℝ) ^ 2
    have hd : 0 ≤ d := by
      have h1 : ((trace q ^ 2 : ℤ) : ℝ) ≤ ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast htr4 q
      push_cast at h1
      linarith
    let y : ℝ := Real.sqrt d / 2
    have hxy : x * x + y * y = (q : ℝ) := by
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd
      dsimp only [x, y]
      nlinarith
    refine ⟨⟨x, y⟩, ⟨x, -y⟩, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [x]
    · simp only [hq, ↓reduceIte, Int.cast_natCast]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.natCast_re]
        linarith
      · simp only [Complex.mul_im, Complex.natCast_im]
        ring
    · rw [Complex.norm_def, Complex.normSq_mk, hxy]
    · rw [Complex.norm_def, Complex.normSq_mk]
      have hxy' : x * x + -y * -y = (q : ℝ) := by linarith
      rw [hxy']
  · refine ⟨(trace q : ℂ), 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hq]
    · have hb : |(trace q : ℝ)| ≤ 1 := by exact_mod_cast hbad q hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.prop.one_lt.le
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        simpa using Real.sqrt_le_sqrt hq1
      have hnorm : ‖(trace q : ℂ)‖ = |(trace q : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · rw [norm_zero]
      exact Real.sqrt_nonneg _

private lemma pp_eq_localSum_pair (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ)
    (hpp0 : ∀ q, pp q 0 = 1)
    (hpp1 : ∀ q, pp q 1 = trace q)
    (hpprec : ∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k)
    (q : Nat.Primes) {α β : ℂ}
    (hadd : α + β = (trace q : ℂ))
    (hmul : α * β = ((if good q then (q : ℤ) else 0 : ℤ) : ℂ)) :
    ∀ k : ℕ, (pp q k : ℂ) = localSum α β k ∧ (pp q (k + 1) : ℂ) = localSum α β (k + 1) := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [hpp0, localSum]
    · simp only [zero_add, hpp1, localSum, pow_one, mul_one, ← hadd]
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hrec : (pp q (k + 2) : ℂ) =
        (trace q : ℂ) * (pp q (k + 1) : ℂ) -
          ((if good q then (q : ℤ) else 0 : ℤ) : ℂ) * (pp q k : ℂ) := by
      rw [hpprec]
      push_cast
      rfl
    rw [hrec, ← hadd, ← hmul, ih0, ih1]
    simp only [localSum]
    ring

private lemma norm_localSum_le {α β : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r) :
    ∀ k : ℕ, ‖localSum α β k‖ ≤ (k + 1 : ℝ) * r ^ k := by
  intro k
  induction k with
  | zero =>
    simp [localSum]
  | succ k ih =>
    simp only [localSum]
    calc
      ‖α * localSum α β k + β ^ (k + 1)‖
        ≤ ‖α * localSum α β k‖ + ‖β ^ (k + 1)‖ := norm_add_le _ _
      _ = ‖α‖ * ‖localSum α β k‖ + ‖β‖ ^ (k + 1) := by rw [norm_mul, norm_pow]
      _ ≤ r * ((k + 1 : ℝ) * r ^ k) + r ^ (k + 1) := by
        refine add_le_add ?_ (pow_le_pow_left₀ (norm_nonneg _) hβ (k + 1))
        exact mul_le_mul hα ih (norm_nonneg _) hr
      _ = ((k + 1 : ℕ) + 1 : ℝ) * r ^ (k + 1) := by
        push_cast
        ring

private lemma norm_pp_le (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ)
    (htr4 : ∀ q, trace q ^ 2 ≤ 4 * (q : ℤ))
    (hbad : ∀ q, ¬ good q → |trace q| ≤ 1)
    (hpp0 : ∀ q, pp q 0 = 1)
    (hpp1 : ∀ q, pp q 1 = trace q)
    (hpprec : ∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k)
    (q : Nat.Primes) (k : ℕ) :
    ‖(pp q k : ℂ)‖ ≤ (k + 1 : ℝ) * Real.sqrt (q : ℝ) ^ k := by
  obtain ⟨α, β, hadd, hmul, hα, hβ⟩ := exists_local_roots good trace htr4 hbad q
  have hpp := (pp_eq_localSum_pair good trace pp hpp0 hpp1 hpprec q hadd hmul k).1
  rw [hpp]
  exact norm_localSum_le (Real.sqrt_nonneg _) hα hβ k

private lemma hasFiniteMulSupport_pp (pp : Nat.Primes → ℕ → ℤ)
    (hpp0 : ∀ q, pp q 0 = 1) (n : ℕ) :
    Function.HasFiniteMulSupport (fun q : Nat.Primes => (pp q (n.factorization (q : ℕ)) : ℂ)) := by
  have hinj : Function.Injective (fun q : Nat.Primes => (q : ℕ)) := fun _ _ h => Subtype.ext h
  refine ((n.factorization.support.finite_toSet).preimage hinj.injOn).subset ?_
  intro q hq
  have hq_ne : (pp q (n.factorization (q : ℕ)) : ℂ) ≠ 1 := hq
  simp only [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, hpp0, Int.cast_one] at hq_ne
  exact hq_ne rfl

private noncomputable def tuneFn (pp : Nat.Primes → ℕ → ℤ) (n : ℕ) : ℂ :=
  ((if n = 0 then (0 : ℤ) else (∏ᶠ q : Nat.Primes, pp q (n.factorization q))) : ℂ)

private lemma tuneFn_zero (pp : Nat.Primes → ℕ → ℤ) : tuneFn pp 0 = 0 := by
  simp [tuneFn]

private lemma tuneFn_one (pp : Nat.Primes → ℕ → ℤ) (hpp0 : ∀ q, pp q 0 = 1) :
    tuneFn pp 1 = 1 := by
  unfold tuneFn
  simp only [one_ne_zero, ↓reduceIte, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, hpp0,
    finprod_one, Int.cast_one]

private lemma tuneFn_prime_pow (pp : Nat.Primes → ℕ → ℤ) (hpp0 : ∀ q, pp q 0 = 1)
    (q : Nat.Primes) (k : ℕ) :
    tuneFn pp ((q : ℕ) ^ k) = (pp q k : ℂ) := by
  have hne : (q : ℕ) ^ k ≠ 0 := pow_ne_zero k q.prop.ne_zero
  unfold tuneFn
  simp only [hne, ↓reduceIte]
  have hfac : ((q : ℕ) ^ k).factorization = Finsupp.single (q : ℕ) k :=
    Nat.Prime.factorization_pow q.prop
  rw [finprod_eq_single (fun q' : Nat.Primes => (pp q' (((q : ℕ) ^ k).factorization (q' : ℕ)) : ℂ)) q]
  · simp [hfac]
  · intro q' hq'
    have hval : (q' : ℕ) ≠ (q : ℕ) := fun h => hq' (Subtype.ext h)
    simp [hfac, hval, hpp0]

private lemma tuneFn_mul_of_coprime (pp : Nat.Primes → ℕ → ℤ) (hpp0 : ∀ q, pp q 0 = 1)
    {m n : ℕ} (hmn : Nat.Coprime m n) :
    tuneFn pp (m * n) = tuneFn pp m * tuneFn pp n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tuneFn]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tuneFn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  unfold tuneFn
  simp only [hmn0, hm, hn, ↓reduceIte]
  have hpoint : ∀ q : Nat.Primes,
      (pp q ((m * n).factorization (q : ℕ)) : ℂ) =
        (pp q (m.factorization (q : ℕ)) : ℂ) * (pp q (n.factorization (q : ℕ)) : ℂ) := by
    intro q
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    by_cases hqm : m.factorization (q : ℕ) = 0
    · simp [hqm, hpp0]
    · have hqn : n.factorization (q : ℕ) = 0 := by
        by_contra hqn
        have hdvd_m : (q : ℕ) ∣ m := Nat.dvd_of_factorization_pos hqm
        have hdvd_n : (q : ℕ) ∣ n := Nat.dvd_of_factorization_pos hqn
        have hdvd_gcd : (q : ℕ) ∣ Nat.gcd m n := Nat.dvd_gcd hdvd_m hdvd_n
        rw [hmn.gcd_eq_one] at hdvd_gcd
        exact q.prop.not_dvd_one hdvd_gcd
      simp [hqn, hpp0]
  have hcongr : (fun q : Nat.Primes => (pp q ((m * n).factorization (q : ℕ)) : ℂ)) =
      (fun q : Nat.Primes =>
        (pp q (m.factorization (q : ℕ)) : ℂ) * (pp q (n.factorization (q : ℕ)) : ℂ)) :=
    funext hpoint
  rw [hcongr]
  exact finprod_mul_distrib (hasFiniteMulSupport_pp pp hpp0 m) (hasFiniteMulSupport_pp pp hpp0 n)

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), sqrt_pow_nonneg hx k, pow_succ]

private lemma norm_tuneFn_le (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ)
    (htr4 : ∀ q, trace q ^ 2 ≤ 4 * (q : ℤ))
    (hbad : ∀ q, ¬ good q → |trace q| ≤ 1)
    (hpp0 : ∀ q, pp q 0 = 1)
    (hpp1 : ∀ q, pp q 1 = trace q)
    (hpprec : ∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k) :
    ∀ n : ℕ, ‖tuneFn pp n‖ ≤ (n.divisors.card : ℝ) * Real.sqrt (n : ℝ) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_
  · simp [tuneFn_zero]
  · intro p k hp
    let q : Nat.Primes := ⟨p, hp⟩
    have h1 : tuneFn pp (p ^ k) = (pp q k : ℂ) := tuneFn_prime_pow pp hpp0 q k
    rw [h1]
    have h2 := norm_pp_le good trace pp htr4 hbad hpp0 hpp1 hpprec q k
    have hdiv : (p ^ k).divisors.card = k + 1 := by
      simp [Nat.divisors_prime_pow hp]
    have hsqrt : Real.sqrt ((p ^ k : ℕ) : ℝ) = Real.sqrt (p : ℝ) ^ k := by
      rw [Nat.cast_pow, sqrt_pow_nonneg (Nat.cast_nonneg p)]
    rw [hdiv, Nat.cast_add, Nat.cast_one, hsqrt]
    exact h2
  · intro a b _ _ hab iha ihb
    rw [tuneFn_mul_of_coprime pp hpp0 hab, norm_mul]
    have hnonneg_a : 0 ≤ (a.divisors.card : ℝ) * Real.sqrt (a : ℝ) := by positivity
    calc
      ‖tuneFn pp a‖ * ‖tuneFn pp b‖
        ≤ ((a.divisors.card : ℝ) * Real.sqrt (a : ℝ)) *
            ((b.divisors.card : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul iha ihb (norm_nonneg _) hnonneg_a
      _ = ((a.divisors.card * b.divisors.card : ℕ) : ℝ) *
            (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
          push_cast
          ring
      _ = ((a * b).divisors.card : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) := by
          rw [hab.card_divisors_mul]
          push_cast
          rw [Real.sqrt_mul (Nat.cast_nonneg a)]

private lemma card_divisorsAntidiagonal_eq {n : ℕ} (hn : n ≠ 0) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
  · intro p₁ hp₁ p₂ hp₂ h1
    rw [Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have hne1 : p₁.1 ≠ 0 := fun h => hp₁.2 (by rw [← hp₁.1, h, zero_mul])
    have h2 : p₁.2 = p₂.2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne1) (by rw [hp₁.1, ← hp₂.1, h1])
    exact Prod.ext h1 h2
  · intro d hd
    refine ⟨(d, n / d), ?_, rfl⟩
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn⟩

private lemma summable_norm_term_tuneFn (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ)
    (htr4 : ∀ q, trace q ^ 2 ≤ 4 * (q : ℤ))
    (hbad : ∀ q, ¬ good q → |trace q| ≤ 1)
    (hpp0 : ∀ q, pp q 0 = 1)
    (hpp1 : ∀ q, pp q 1 = trace q)
    (hpprec : ∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun n : ℕ => ‖LSeries.term (tuneFn pp) s n‖) := by
  let g : ℕ → ℂ := fun n => (Real.sqrt (n : ℝ) : ℂ)
  have hg : LSeriesSummable g s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2) hs ⟨1, fun n _ => ?_⟩
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  have hgg : LSeriesSummable (LSeries.convolution g g) s := LSeriesSummable.convolution hg hg
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgg.norm
  refine LSeries.norm_term_le s ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tuneFn_zero]
  · have hconv : LSeries.convolution g g n =
        (n.divisors.card : ℂ) * (Real.sqrt (n : ℝ) : ℂ) := by
      rw [LSeries.convolution_def]
      dsimp only [g]
      have hterm : ∀ p ∈ n.divisorsAntidiagonal,
          (Real.sqrt (p.1 : ℝ) : ℂ) * (Real.sqrt (p.2 : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) := by
        intro p hp
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg p.1), ← Nat.cast_mul, hp.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_divisorsAntidiagonal_eq hn]
    rw [hconv, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact norm_tuneFn_le good trace pp htr4 hbad hpp0 hpp1 hpprec n

private lemma norm_root_mul_cpow_lt_one {w : ℂ} {q : Nat.Primes} {s : ℂ}
    (hw : ‖w‖ ≤ Real.sqrt (q : ℝ)) (hs : 3 / 2 < s.re) :
    ‖w * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr q.prop.pos
  have hq_one : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr q.prop.one_lt
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos q.prop.pos, Complex.neg_re]
  have hcpow_nonneg : 0 ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg hq_pos.le _
  calc
    ‖w‖ * (q : ℝ) ^ (-s.re)
      ≤ Real.sqrt (q : ℝ) * (q : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hw hcpow_nonneg
    _ = (q : ℝ) ^ ((1 : ℝ) / 2 + -s.re) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_one (by linarith)

private lemma local_euler_factor (good : Nat.Primes → Prop) [DecidablePred good]
    (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ)
    (htr4 : ∀ q, trace q ^ 2 ≤ 4 * (q : ℤ))
    (hbad : ∀ q, ¬ good q → |trace q| ≤ 1)
    (hpp0 : ∀ q, pp q 0 = 1)
    (hpp1 : ∀ q, pp q 1 = trace q)
    (hpprec : ∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k)
    {s : ℂ} (hs : 3 / 2 < s.re)
    (hsum : Summable (fun n : ℕ => ‖LSeries.term (tuneFn pp) s n‖))
    (q : Nat.Primes) :
    (∑' e : ℕ, LSeries.term (tuneFn pp) s ((q : ℕ) ^ e)) =
      ((1 - Polynomial.C (trace q) * Polynomial.X +
          Polynomial.C (if good q then (q : ℤ) else 0) * Polynomial.X ^ 2).eval₂
        (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)))⁻¹ := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  obtain ⟨α, β, hadd, hmul, hα, hβ⟩ := exists_local_roots good trace htr4 hbad q
  let z : ℂ := (q : ℂ) ^ (-s)
  let F : ℕ → ℂ := fun e => localSum α β e * z ^ e
  have hterm_eq : ∀ e : ℕ, LSeries.term (tuneFn pp) s ((q : ℕ) ^ e) = F e := by
    intro e
    rw [LSeries.term_def₀ (tuneFn_zero pp), tuneFn_prime_pow pp hpp0 q e,
      (pp_eq_localSum_pair good trace pp hpp0 hpp1 hpprec q hadd hmul e).1]
    have hpow : (((q : ℕ) ^ e : ℕ) : ℂ) ^ (-s) = z ^ e :=
      map_pow (riemannZetaSummandHom hs0) (q : ℕ) e
    rw [hpow]
  have hF : Summable F := by
    have hsub : Summable (fun e : ℕ => LSeries.term (tuneFn pp) s ((q : ℕ) ^ e)) :=
      hsum.of_norm.comp_injective (Nat.pow_right_injective q.prop.one_lt)
    exact hsub.congr hterm_eq
  have hβz_lt : ‖β * z‖ < 1 := norm_root_mul_cpow_lt_one hβ hs
  have hβz_sum : Summable (fun e : ℕ => (β * z) ^ e) :=
    summable_geometric_of_norm_lt_one hβz_lt
  have h1β : 1 - β * z ≠ 0 := by
    intro h0
    have h1 : β * z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hβz_lt
    exact lt_irrefl _ hβz_lt
  have hF_step : ∀ e : ℕ, F (e + 1) = (α * z) * F e + (β * z) * (β * z) ^ e := by
    intro e
    dsimp only [F, localSum]
    ring
  have hS_eq : (∑' e : ℕ, F e) =
      1 + ((α * z) * (∑' e : ℕ, F e) + (β * z) * (1 - β * z)⁻¹) := by
    conv_lhs => rw [hF.tsum_eq_zero_add]
    have h0 : F 0 = 1 := by simp [F, localSum]
    rw [h0]
    congr 1
    simp_rw [hF_step]
    rw [(hF.mul_left (α * z)).tsum_add (hβz_sum.mul_left (β * z)),
      tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hβz_lt]
  have hmul1 : (1 - β * z) * ((β * z) * (1 - β * z)⁻¹) = β * z := by
    rw [mul_comm (β * z), ← mul_assoc, mul_inv_cancel₀ h1β, one_mul]
  let S : ℂ := ∑' e : ℕ, F e
  have hfact : ((1 - α * z) * (1 - β * z)) * S = 1 := by
    change S = 1 + ((α * z) * S + (β * z) * (1 - β * z)⁻¹) at hS_eq
    have hstep1 : (1 - β * z) * S =
        (1 - β * z) * 1 + (1 - β * z) * ((α * z) * S) +
          (1 - β * z) * ((β * z) * (1 - β * z)⁻¹) := by
      have h := congr_arg ((1 - β * z) * ·) hS_eq
      linear_combination h
    rw [hmul1] at hstep1
    linear_combination hstep1
  let P : ℂ := (1 - Polynomial.C (trace q) * Polynomial.X +
      Polynomial.C (if good q then (q : ℤ) else 0) * Polynomial.X ^ 2).eval₂
    (Int.castRingHom ℂ) z
  have hP_eq : P = (1 - α * z) * (1 - β * z) := by
    dsimp only [P]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow,
      Int.coe_castRingHom]
    change 1 - (trace q : ℂ) * z + ((if good q then (q : ℤ) else 0 : ℤ) : ℂ) * z ^ 2 =
      (1 - α * z) * (1 - β * z)
    rw [← hadd, ← hmul]
    ring
  have hPS : P * S = 1 := by rw [hP_eq, hfact]
  have hP_ne : P ≠ 0 := fun h0 => one_ne_zero (by rw [← hPS, h0, zero_mul])
  have hS_inv : S = P⁻¹ := by
    calc
      S = P⁻¹ * (P * S) := by rw [← mul_assoc, inv_mul_cancel₀ hP_ne, one_mul]
      _ = P⁻¹ := by rw [hPS, mul_one]
  simp_rw [hterm_eq]
  exact hS_inv

end ClosureRcAXAtlasEulerProof

theorem Conjectures.Bsd.ClosureRcAXAtlasEuler : (by classical exact (∀ (good : Nat.Primes → Prop) (trace : Nat.Primes → ℤ) (pp : Nat.Primes → ℕ → ℤ), (∀ᶠ q in Filter.cofinite, good q) → (∀ q, trace q ^ 2 ≤ 4 * (q : ℤ)) → (∀ q, ¬ good q → |trace q| ≤ 1) → (∀ q, pp q 0 = 1) → (∀ q, pp q 1 = trace q) → (∀ q k, pp q (k + 2) = trace q * pp q (k + 1) - (if good q then (q : ℤ) else 0) * pp q k) → let det : Nat.Primes → ℤ := fun q => if good q then (q : ℤ) else 0; let poly : Nat.Primes → Polynomial ℤ := fun q => 1 - Polynomial.C (trace q) * Polynomial.X + Polynomial.C (det q) * Polynomial.X ^ 2; let tune : ℕ → ℂ := fun n => ((if n = 0 then (0 : ℤ) else (∏ᶠ q : Nat.Primes, pp q (n.factorization q))) : ℂ); ∀ (s : ℂ), 3 / 2 < s.re → HasProd (fun q : Nat.Primes => ((poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)))⁻¹) (LSeries tune s))) := by
  classical
  intro good trace pp _ htr4 hbad hpp0 hpp1 hpprec det poly tune s hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  have htune_eq : tune = ClosureRcAXAtlasEulerProof.tuneFn pp := rfl
  rw [htune_eq]
  have hf0 : LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s 0 = 0 :=
    LSeries.term_zero _ _
  have hf1 : LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s 1 = 1 := by
    simp [LSeries.term_of_ne_zero, ClosureRcAXAtlasEulerProof.tuneFn_one pp hpp0]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s (m * n) =
        LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s m *
          LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s n := by
    intro m n hmn
    simp only [LSeries.term_def₀ (ClosureRcAXAtlasEulerProof.tuneFn_zero pp)]
    rw [ClosureRcAXAtlasEulerProof.tuneFn_mul_of_coprime pp hpp0 hmn]
    have hpow : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) :=
      map_mul (riemannZetaSummandHom hs0) m n
    rw [hpow]
    ring
  have hsum : Summable (fun n : ℕ => ‖LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s n‖) :=
    ClosureRcAXAtlasEulerProof.summable_norm_term_tuneFn
      good trace pp htr4 hbad hpp0 hpp1 hpprec hs
  have heuler := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
  have hloc : (fun q : Nat.Primes =>
      ∑' e : ℕ, LSeries.term (ClosureRcAXAtlasEulerProof.tuneFn pp) s ((q : ℕ) ^ e)) =
      (fun q : Nat.Primes => ((poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)))⁻¹) := by
    funext q
    exact ClosureRcAXAtlasEulerProof.local_euler_factor
      good trace pp htr4 hbad hpp0 hpp1 hpprec hs hsum q
  rw [← hloc]
  exact heuler
