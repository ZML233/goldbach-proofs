import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Defs
import Conjectures.Goldbach.FixedEvenMangoldtPrimePowerConvolutionProduct

open Finset
open scoped Classical
noncomputable section
namespace QRank
open ArithmeticFunction

-- Convolution, step and vanish are adapted from GoldbachConvolution in
-- Conjectures.Goldbach.FixedEvenMangoldtPrimePowerConvolutionProduct.
private theorem convolution (k n : ℕ) :
    (Λ ^ (k + 1)) n = ∑ d ∈ n.divisors, Λ d * (Λ ^ k) (n / d) := by
  rw [pow_succ', ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => Λ i * (Λ ^ k) j)]

private theorem step (k n : ℕ) :
    (Λ ^ (k + 1)) n =
      ∑ d ∈ n.divisors.filter IsPrimePow, Λ d * (Λ ^ k) (n / d) := by
  rw [convolution]
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi h
  have h' : ¬IsPrimePow i := fun e => h (mem_filter.mpr ⟨hi, e⟩)
  rw [vonMangoldt_eq_zero_iff.mpr h', zero_mul]

private theorem vanish {k n : ℕ} (h : n ≤ k) : (Λ ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this]
  | succ k ih =>
    rw [step]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdn, hpp⟩ := mem_filter.mp hd
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdn).2) hpp.one_lt
    rw [ih (show n / d ≤ k by omega), mul_zero]

private theorem pow_nn (j n : ℕ) : 0 ≤ (Λ ^ j) n := by
  induction j generalizing n with
  | zero =>
    by_cases hn : n = 1
    · simp [hn]
    · simp [one_apply_ne hn]
  | succ k ih =>
    rw [convolution]
    exact sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (ih _)

private def raw (g : ℕ → ℝ) (k n : ℕ) :=
  ∑ d ∈ n.divisors, Λ d * g d * (Λ ^ k) (n / d)

private theorem square_step (k : ℕ) (ih : ∀ m : ℕ, Squarefree m →
    (Λ ^ k) m = if m.primeFactors.card = k then
      (k.factorial : ℝ) * ∏ p ∈ m.primeFactors, Real.log p else 0)
    (n : ℕ) (hs : Squarefree n) (g : ℕ → ℝ) :
    raw g k n = if n.primeFactors.card = k + 1 then
      (k.factorial : ℝ) * (∏ p ∈ n.primeFactors, Real.log p) *
      ∑ p ∈ n.primeFactors, g p else 0 := by
  have step1 : raw g k n = ∑ p ∈ n.primeFactors, Λ p * g p * (Λ ^ k) (n / p) := by
    unfold raw
    rw [Nat.primeFactors_eq_to_filter_divisors_prime]
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd h
    have he : ¬IsPrimePow d := fun hpp => h (mem_filter.mpr ⟨hd,
      Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd), hpp⟩⟩)
    rw [vonMangoldt_eq_zero_iff.mpr he, zero_mul, zero_mul]
  rw [step1]
  have term (p : ℕ) (hp : p ∈ n.primeFactors) :
      Λ p * g p * (Λ ^ k) (n / p) = if n.primeFactors.card = k + 1 then
        (k.factorial : ℝ) * (∏ q ∈ n.primeFactors, Real.log q) * g p else 0 := by
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hq := Nat.primeFactors_div_gcd hs hpp.ne_zero
    rw [Nat.gcd_eq_right hd, hpp.primeFactors, sdiff_singleton_eq_erase] at hq
    have hc := card_pos.mpr (show n.primeFactors.Nonempty from ⟨p, hp⟩)
    rw [vonMangoldt_apply_prime hpp, ih _ (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)),
      hq, card_erase_of_mem hp, if_congr (show n.primeFactors.card - 1 = k ↔
        n.primeFactors.card = k + 1 by omega) rfl rfl]
    split
    · rw [← mul_prod_erase _ (fun q : ℕ => Real.log q) hp]
      ring
    · ring
  rw [sum_congr rfl term]
  split <;> simp_all only [ite_true, ite_false, mul_sum, sum_const_zero]

private theorem square_pow (k m : ℕ) (hs : Squarefree m) :
    (Λ ^ k) m = if m.primeFactors.card = k then
      (k.factorial : ℝ) * ∏ p ∈ m.primeFactors, Real.log p else 0 := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 1
    · simp [hm]
    · simp [one_apply_ne hm, Nat.primeFactors_eq_empty, hs.ne_zero, hm]
  | succ k ih =>
    have h := square_step k ih m hs (fun _ => 1)
    simp only [raw, mul_one, sum_const, nsmul_eq_mul] at h
    rw [convolution, h]
    split
    · rename_i he
      rw [he, Nat.factorial_succ, Nat.cast_mul]
      ring
    · rfl

private def T (N n j : ℕ) (g : ℕ → ℝ) :=
  raw g (j-1) n / (((j-1).factorial : ℝ) * L N^j)

private def scaled (N n : ℕ) (f : ℕ → ℝ → ℝ) (j p : ℕ) :=
  (L N / L n)^j * f j (Real.log p / L n)

private theorem U_eq {N n : ℕ} (hL : 0 < L N) (hs : Squarefree n)
    (f : ℕ → ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    U f j n = T N n j (scaled N n f j) := by
  unfold U T
  rw [square_step _ (square_pow _) n hs, Nat.sub_add_cancel hj]
  split
  · rename_i he
    unfold scaled L
    rw [prod_div_distrib, prod_const, he, ← mul_sum, div_pow]
    have hfac : (0 : ℝ) < (j - 1).factorial := by positivity
    unfold L at hL
    field_simp
  · rw [zero_div]

private theorem T_sub (N n j : ℕ) (g h : ℕ → ℝ) :
    T N n j g - T N n j h = T N n j (fun d => g d - h d) := by
  unfold T raw
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro d _
  ring

private def b (N n j : ℕ) :=
  4 ^ j * (Λ ^ j) n / ((j.factorial : ℝ) * L N ^ j)

private theorem b_sum {N n : ℕ} (hn : 1 < n) (hL : 0 < L N) (hle : L n ≤ L N)
    (hnN : n ≤ N) :
    4 * (∑ j ∈ J N, b N n j) ≤ Real.exp 8 * H N n := by
  have hbudget : 1 / 2 + Real.log n / (2 * L N) ≤ 1 := by
    have h : Real.log n / (2 * L N) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by unfold L at *; linarith)
    linarith
  have hb := (Conjectures.Goldbach.FixedEvenMangoldtPrimePowerConvolutionProduct
    n (2 * L N) (1 / 2) 8 hn (by positivity) (by norm_num) (by norm_num) hbudget).2.2
  have hex : ∑ j ∈ J n, b N n j = ∑ j ∈ J N, b N n j := by
    apply sum_subset (Icc_subset_Icc le_rfl hnN)
    intro j hj hj'
    simp only [mem_Icc] at hj hj'
    simp [b, vanish (show n ≤ j by omega)]
  rw [← hex, mul_sum]
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · apply sum_congr rfl
    intro j _
    unfold b
    rw [pow_succ, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, mul_pow]
    field_simp
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [Nat.support_factorization]
    have hw (p : ℕ) (hp : p ∈ n.primeFactors) :
        0 ≤ 4 * Real.log p / L N := by
      have hlog := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos)
      positivity
    have he (p : ℕ) : 8 * Real.log p / (2 * L N) = 4 * Real.log p / L N := by ring
    simp_rw [he]
    have hnn (p : ℕ) (hp : p ∈ n.primeFactors) :
        0 ≤ 1 - Real.exp (-(4 * Real.log p / L N)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw p hp)))
    refine (mul_le_of_le_one_left (prod_nonneg hnn)
      (sub_le_self _ (Real.exp_pos _).le)).trans ?_
    apply prod_le_prod₀ hnn
    intro p _
    exact le_min (sub_le_self _ (Real.exp_pos _).le)
      (by linarith [Real.one_sub_le_exp_neg (4 * Real.log p / L N)])

private def budget (j : ℕ) := (2 + 2 * (j : ℝ)) * (5 / 4 : ℝ)^j

private theorem budget_le (j : ℕ) :
    (2 : ℝ)^j * budget j * j ≤ 32 * 4^j := by
  have hh : 1 + (j : ℝ) * (1 / 4) ≤ (5 / 4 : ℝ)^j := by
    convert one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 4 by norm_num) j using 1
    norm_num
  have hp : (2 + 2 * (j : ℝ)) * j ≤ 32 * ((5 / 4 : ℝ)^j)^2 := by
    have hx := pow_le_pow_left₀ (by positivity) hh 2
    nlinarith
  calc
    _ = 2^j * ((2 + 2 * (j : ℝ)) * j) * (5 / 4)^j := by unfold budget; ring
    _ ≤ 2^j * (32 * ((5 / 4 : ℝ)^j)^2) * (5 / 4)^j := by gcongr
    _ = 32 * (2 * (5 / 4 : ℝ)^3)^j := by rw [mul_pow, ← pow_mul _ 3 j, mul_comm 3, pow_mul]; ring
    _ ≤ _ := by gcongr; norm_num

private theorem raw_bound {n k : ℕ} (g : ℕ → ℝ) (M : ℝ)
    (hg : ∀ d ∈ n.divisors, |g d| ≤ M) :
    |raw g k n| ≤ M * (Λ ^ (k + 1)) n := by
  rw [raw, convolution, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (pow_nn _ _)]
  calc
    _ ≤ Λ d * M * (Λ ^ k) (n / d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg d hd) vonMangoldt_nonneg)
        (pow_nn _ _)
    _ = _ := by ring

private theorem point_bound {N n j : ℕ} (hL : 0 < L N) (hj : 1 ≤ j)
    (g : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hg : ∀ d ∈ n.divisors, |g d| ≤ M * budget j) :
    2^j * |T N n j g| ≤ 32 * M * b N n j := by
  have h := raw_bound (k := j-1) g _ hg
  rw [Nat.sub_add_cancel hj] at h
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hfac : (j.factorial : ℝ) = j * ((j - 1).factorial : ℝ) := by
    exact_mod_cast (show j.factorial = j * (j-1).factorial by
      simpa only [Nat.sub_add_cancel hj] using Nat.factorial_succ (j-1))
  have hk : (0 : ℝ) < (j-1).factorial := by positivity
  unfold T b
  rw [abs_div, abs_of_pos (show 0 < ((j-1).factorial : ℝ) * L N^j by positivity), hfac]
  field_simp
  have ha := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^j * j by positivity)
  have hb := mul_le_mul_of_nonneg_right (budget_le j) (mul_nonneg hM (pow_nn j n))
  linarith

private theorem row_bound {N n : ℕ} (hn : 1 < n) (hL : 0 < L N) (hle : L n ≤ L N)
    (hnN : n ≤ N) (F : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ j ∈ J N, ∃ g : ℕ → ℝ, F j = T N n j g ∧
      ∀ d ∈ n.divisors, |g d| ≤ M * budget j) :
    row N F ≤ 8 * Real.exp 8 * M * H N n := by
  calc
    row N F ≤ ∑ j ∈ J N, 32 * M * b N n j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨g, he, hg⟩ := hf j hj
      rw [he]
      exact point_bound hL (mem_Icc.mp hj).1 g M hM hg
    _ = 8 * M * (4 * ∑ j ∈ J N, b N n j) := by rw [← mul_sum]; ring
    _ ≤ 8 * M * (Real.exp 8 * H N n) :=
      mul_le_mul_of_nonneg_left (b_sum hn hL hle hnN) (by positivity)
    _ = _ := by ring

private theorem f_le {N j : ℕ} {f : ℕ → ℝ → ℝ} (hf : ok N f)
    (hj : j ∈ J N) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |f j x| ≤ 2 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have h0 := (le_mul_of_one_le_left (abs_nonneg (f j 0)) h1).trans (hf j hj).1
  have h := (hf j hj).2 x hx 0 (by simp)
  rw [sub_zero, abs_of_nonneg hx.1] at h
  linarith [abs_sub_abs_le_abs_sub (f j x) (f j 0), hx.2]

private theorem scale_change (j : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hc : 4 * y ≤ 5 * x) :
    |1 - (y / x)^j| ≤ (5 / 4 : ℝ)^j * j * ((y - x) / y) := by
  have hy := hx.trans_le hxy
  have ha : 1 ≤ y / x := (one_le_div hx).mpr hxy
  have hd : 0 ≤ (y - x) / y := div_nonneg (sub_nonneg.mpr hxy) hy.le
  have hb : y / x ≤ 5 / 4 := (div_le_iff₀ hx).mpr (by linarith)
  have hp := one_add_mul_le_pow (show -2 ≤ x / y - 1 by
    linarith [div_pos hx hy]) j
  rw [show 1 + (x / y - 1) = x / y by ring] at hp
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ (y / x)^j by positivity)
  rw [← mul_pow, show y / x * (x / y) = 1 by field_simp, one_pow,
    show x / y - 1 = -((y-x)/y) by field_simp; ring] at hm
  rw [abs_of_nonpos (sub_nonpos.mpr (one_le_pow₀ ha))]
  calc
    _ ≤ (y / x)^j * j * ((y - x) / y) := by linarith
    _ ≤ _ := by gcongr

private theorem arg_mem {n d : ℕ} (hd : d ∈ n.divisors) {x : ℝ}
    (hx : 0 < x) (hle : L n ≤ x) : Real.log d / x ∈ Set.Icc (0:ℝ) 1 := by
  have hd1 : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)
  have hdn : (d:ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
  exact ⟨div_nonneg (Real.log_nonneg hd1) hx.le,
    (div_le_one hx).mpr ((Real.log_le_log (by linarith) hdn).trans hle)⟩

private theorem diff_le {N n d j : ℕ} {f : ℕ → ℝ → ℝ} (hf : ok N f)
    (hj : j ∈ J N) (hd : d ∈ n.divisors) (hx : 0 < L n) (hle : L n ≤ L N)
    (hc : 4 * L N ≤ 5 * L n) :
    |f j (Real.log d / L N) - scaled N n f j d| ≤
      ((L N - L n) / L N) * budget j := by
  have hy := hx.trans_le hle
  have hd0 : 0 ≤ (L N - L n) / L N := div_nonneg (sub_nonneg.mpr hle) hy.le
  have ha := arg_mem hd hx le_rfl
  have hb := arg_mem hd hy hle
  have hdiff := (hf j hj).2 _ hb _ ha
  have he : Real.log d / L N - Real.log d / L n =
      -(Real.log d / L n * ((L N - L n) / L N)) := by field_simp; ring
  rw [he, abs_neg, abs_of_nonneg (mul_nonneg ha.1 hd0)] at hdiff
  have hstep := hdiff.trans (mul_le_of_le_one_left hd0 ha.2)
  let a := f j (Real.log d / L n)
  let b' := f j (Real.log d / L N)
  let t := (L N / L n)^j
  let δ := (L N - L n) / L N
  change |b' - t * a| ≤ δ * budget j
  calc
    _ = |(b' - a) + (1 - t) * a| := by congr 1; ring
    _ ≤ |b' - a| + |(1 - t) * a| := abs_add_le _ _
    _ ≤ δ + ((5 / 4 : ℝ)^j * j * δ) * 2 := by
      rw [abs_mul]
      exact add_le_add hstep (mul_le_mul (scale_change j _ _ hx hle hc)
        (f_le hf hj ha) (abs_nonneg _) (by unfold δ; positivity))
    _ ≤ δ * (2 * (5 / 4 : ℝ)^j) + ((5 / 4 : ℝ)^j * j * δ) * 2 := by
      have hp : 1 ≤ (5 / 4 : ℝ)^j := one_le_pow₀ (by norm_num)
      exact add_le_add_left (le_mul_of_one_le_right hd0 (by linarith)) _
    _ = _ := by unfold budget; ring

theorem rankRows : ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 2 ≤ n → n ≤ N →
    ∀ f : ℕ → ℝ → ℝ, ok N f →
    row N (fun j => R N f j n) ≤ C * H N n ∧
    (Squarefree n → 4 * L N ≤ 5 * Real.log n →
      row N (fun j => U f j n) ≤ C * H N n ∧
      row N (fun j => R N f j n - U f j n) ≤
        C * ((L N - Real.log n) / L N) * H N n) := by
  refine ⟨8 * Real.exp 8, by positivity, ?_⟩
  intro N n hn hnN f hf
  have hx : 0 < L n := Real.log_pos (by exact_mod_cast hn)
  have hle : L n ≤ L N := Real.log_le_log (by positivity) (by exact_mod_cast hnN)
  have hy := hx.trans_le hle
  have hp (j : ℕ) : 1 ≤ (5 / 4 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hb (j : ℕ) : (5 / 4 : ℝ)^j * 2 ≤ 1 * budget j := by
    unfold budget
    rw [one_mul, mul_comm _ (2:ℝ)]
    gcongr
    simp
  constructor
  · rw [← mul_one (8 * Real.exp 8)]
    apply row_bound hn hy hle hnN _ _ zero_le_one
    intro j hj
    refine ⟨fun d => f j (Real.log d / L N), rfl, ?_⟩
    intro d hd
    exact (f_le hf hj (arg_mem hd hy hle)).trans
      ((le_mul_of_one_le_left (by norm_num) (hp j)).trans (hb j))
  intro hs hc
  constructor
  · rw [← mul_one (8 * Real.exp 8)]
    apply row_bound hn hy hle hnN _ _ zero_le_one
    intro j hj
    refine ⟨scaled N n f j, U_eq hy hs f (mem_Icc.mp hj).1, ?_⟩
    intro d hd
    unfold scaled
    rw [abs_mul, abs_of_pos (show 0 < (L N / L n)^j by positivity)]
    have ht : L N / L n ≤ 5 / 4 := (div_le_iff₀ hx).mpr (by change 4 * L N ≤ 5 * L n at hc; linarith)
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) ht j)
      (f_le hf hj (arg_mem hd hx le_rfl)) (abs_nonneg _) (by positivity)).trans (hb j)
  · apply row_bound hn hy hle hnN _ _ (div_nonneg (sub_nonneg.mpr hle) hy.le)
    intro j hj
    refine ⟨fun d => f j (Real.log d / L N) - scaled N n f j d, ?_,
      fun _ hd => diff_le hf hj hd hx hle hc⟩
    rw [U_eq hy hs f (mem_Icc.mp hj).1, ← T_sub]
    rfl

end QRank
