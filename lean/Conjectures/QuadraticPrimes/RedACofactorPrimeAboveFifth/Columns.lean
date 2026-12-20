import Conjectures.QuadraticPrimes.RedASquarefreeLargeFactorCofactor

/- Marked prime factors and the distribution of squarefree divisor columns. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

def dens (k : ℕ) := (rho k : ℝ) / (k : ℝ)
def total (X : ℕ) := fixedIntegral * (X : ℝ)
def rowSum (y X : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ Ioc X (2 * X), sfWeight y X n * f n

def divides (k n : ℕ) : ℝ := if k ∣ n^2+1 then 1 else 0

lemma total_pos {X : ℕ} (hx : 0 < X) : 0 < total X :=
  mul_pos fixedIntegral_pos (by exact_mod_cast hx)

lemma dens_nn (k : ℕ) : 0 ≤ dens k := by unfold dens; positivity

lemma dens_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q) :
    dens (p*q) = dens p * dens q := by
  unfold dens
  rw [rho_mul hp.pos hq.pos ((Nat.coprime_primes hp hq).mpr hneq),
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

lemma divides_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q) (n : ℕ) :
    divides p n * divides q n = divides (p*q) n := by
  have hc := (Nat.coprime_primes hp hq).mpr hneq
  have hiff : p * q ∣ n ^ 2 + 1 ↔ p ∣ n ^ 2 + 1 ∧ q ∣ n ^ 2 + 1 :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [divides, hiff]
  split_ifs <;> first | norm_num1; done | tauto

lemma short_error (y : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X k : ℕ, 0 < k → k ≤ X →
    k.Coprime (sfMod y) →
    |rowSum y X (divides k) - total X * dens k| ≤ C * (rho k : ℝ) := by
  let c := shortPoissonConstant fixedWindow 2
  have hc : 0 ≤ c := shortPoissonConstant_nonneg fixedWindow 2
  let A := ∑ i ∈ sfIndexSet y, (sfTermMod i : ℝ) ^ 3
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have hal := sfAlpha_pos y
  refine ⟨(sfAlpha y)⁻¹ * (c * A), by positivity, ?_⟩
  intro X k hk hkX hcop
  have hx : 0 < X := hk.trans_le hkX
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have he : rowSum y X (divides k) = sfCount y (X : ℝ) k := by
    rw [sfCount_eq_nat_block_sfWeight hx hcop]
    simp only [rowSum, divides, mul_ite, mul_one, mul_zero]
  rw [he, dens, total, ← mul_div_assoc]
  change |abs_realRootWindowError (sfFam y) X ((sfFam y).mass * X) k| ≤ _
  rw [sfError_eq_sum_discrepancy hx' hk hcop, abs_mul, abs_of_pos (inv_pos.mpr hal), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [show c * A * (rho k : ℝ) = ∑ i ∈ sfIndexSet y,
      c * (rho k : ℝ) * (sfTermMod i : ℝ)^3 by unfold A; rw [← Finset.mul_sum]; ring]
  refine sum_le_sum fun i hi => ?_
  have hpr := sfTerm_props hi
  have hcq := sfTerm_coprime_of_coprime_sfMod hi hcop
  rw [abs_mul, hpr.2.2.2.2, one_mul]
  have hdisc := classSmoothedDiscrepancy_short_le (by omega : 0 < sfTermMod i)
    hk hpr.2.1 fixedWindow 2 hx'
  rw [branchRoots_card_eq_rho_of_coprime (by omega : 0 < sfTermMod i)
    hk hpr.2.1 hpr.2.2.1 hcq] at hdisc
  refine (Complex.abs_re_le_norm _).trans (hdisc.trans ?_)
  have hr : (((sfTermMod i * k : ℕ) : ℝ) / X) ≤ (sfTermMod i : ℝ) := by
    rw [Nat.cast_mul, div_le_iff₀ hx']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkX) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3)
    (mul_nonneg hc (Nat.cast_nonneg _))

def accurate (y X : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → (k : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) → k.Coprime (sfMod y) →
    (1 - 1/100000) * total X * dens k ≤ rowSum y X (divides k) ∧
    rowSum y X (divides k) ≤ (1 + 1/100000) * total X * dens k

theorem eventually_accurate (y : ℕ) : ∀ᶠ X : ℕ in atTop, accurate y X := by
  obtain ⟨C, hC, herr⟩ := short_error y
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (200000 * C)] with X hx hbig
  change 200000 * C ≤ (X : ℝ) ^ (1 / 100 : ℝ) at hbig
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := by linarith
  intro k hk hkX hc
  have hkX' := hkX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (show (99 / 100 : ℝ) ≤ 1 by norm_num))
  rw [Real.rpow_one] at hkX'
  have he := abs_le.mp (herr X k hk (by exact_mod_cast hkX') hc)
  have hcmp : C * (rho k : ℝ) ≤ total X * dens k / 100000 := by
    have hmul := mul_le_mul hbig hkX (Nat.cast_nonneg k) (by positivity)
    rw [← Real.rpow_add hx0, show (1 / 100 + 99 / 100 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hmul
    have hit : 1 / 2 * (X : ℝ) ≤ total X :=
      mul_le_mul_of_nonneg_right fixedIntegral_bounds.1 hx0.le
    have h := mul_le_mul_of_nonneg_right (show 100000 * C * k ≤ total X by linarith)
      (Nat.cast_nonneg (α := ℝ) (rho k))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    unfold dens
    rw [← mul_div_assoc, ← div_mul_eq_div_div, le_div_iff₀ (by positivity)]
    linarith only [h]
  constructor <;> linarith only [he.1, he.2, hcmp]

def remTerm (y X k : ℕ) := rowSum y X (divides k) - total X * dens k

lemma remTerm_eq {y X k : ℕ} (hx : 0 < X) (hcop : k.Coprime (sfMod y)) :
    remTerm y X k = abs_realRootWindowError (sfFam y) X ((sfFam y).mass * X) k := by
  have he : rowSum y X (divides k) = sfCount y (X : ℝ) k := by
    rw [sfCount_eq_nat_block_sfWeight hx hcop]
    simp only [rowSum, divides, mul_ite, mul_one, mul_zero]
  rw [remTerm, he, dens, total, ← mul_div_assoc]
  rfl

def loss : ℝ := 1/10000000

lemma box_exponents {X M N : ℝ} (hx : 1 < X) (hn : 1 ≤ N) (hmn : N ≤ M)
    (hm : M ≤ X ^ (999999/1000000 : ℝ)) (hq : N ≤ X ^ (1/4 : ℝ)) :
    Real.log (M * N) / Real.log (2 * X) - 1 + loss ≤ Real.log N / Real.log (2 * X) ∧
    Real.log N / Real.log (2 * X) ≤
      (2 - Real.log (M * N) / Real.log (2 * X)) / 3 - 2 * loss / 3 := by
  have hp : 0 < N := by linarith
  have hp' : 0 < M := hp.trans_le hmn
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  have h2 : Real.log X ≤ Real.log (2*X) := Real.log_le_log hx0 (by linarith)
  have h2p : 0 < Real.log (2*X) := hl.trans_le h2
  have hM := Real.log_le_log hp' hm
  have hN := Real.log_le_log hp hq
  rw [Real.log_rpow hx0] at hM hN
  rw [Real.log_mul hp'.ne' hp.ne']
  unfold loss
  constructor <;> field_simp <;> linarith

def bilinear (y X : ℕ) (S T : Finset ℕ) (c d : ℕ → ℝ) : ℝ :=
  ∑ m ∈ S, ∑ q ∈ T, c m * d q * remTerm y X (m * q)

theorem box_bound (y : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ M N : ℝ, 1 ≤ N → N ≤ M → 2*(X:ℝ) ≤ M*N →
      M ≤ (X:ℝ) ^ (999999/1000000 : ℝ) → N ≤ (X:ℝ) ^ (1/4 : ℝ) →
      ∀ (S T : Finset ℕ) (c d : ℕ → ℝ),
        (∀ m ∈ S, (m : ℝ) ∈ Set.Ioc M (2*M) ∧ m.Coprime (sfMod y) ∧
          |c m| ≤ (m.divisors.card : ℝ)^2) →
        (∀ q ∈ T, (q : ℝ) ∈ Set.Ioc N (2*N) ∧ q.Coprime (sfMod y) ∧ Squarefree q ∧ |d q| ≤ 1) →
        |bilinear y X S T c d| ≤ (X:ℝ) ^ (1 - loss/32) := by
  have ht := sf_typeII_power y (ν := loss) (by norm_num [loss]) (by norm_num [loss])
  filter_upwards [eventually_gt_atTop (1 : ℕ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht]
    with X hx h
  intro M N hn hmn hp hm hq S T c d hS hT
  obtain ⟨ha,hb⟩ := box_exponents (by exact_mod_cast hx : 1 < (X : ℝ)) hn hmn hm hq
  have hres := h M N hn hmn hp ha hb S T (fun m h => (hS m h).1)
    (fun q h => ⟨(hT q h).2.2.1, (hT q h).1.1.le, (hT q h).1.2⟩)
    (fun m => (c m : ℂ)) (fun q => (d q : ℂ))
    (fun m h => by simpa only [Complex.norm_real, Real.norm_eq_abs, one_mul] using (hS m h).2.2)
    (fun q h => by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hT q h).2.2.2)
  have heq : (bilinear y X S T c d : ℂ) = ∑ m ∈ S, ∑ q ∈ T,
      (c m : ℂ) * d q * (abs_realRootWindowError (sfFam y) X ((sfFam y).mass * X) (m*q) : ℂ) := by
    simp only [bilinear, Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro m hm'
    apply sum_congr rfl
    intro q hq'
    rw [remTerm_eq (by omega) ((hS m hm').2.1.mul_left (hT q hq').2.1)]
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at hres
  exact hres

def bin (m : ℕ) := Nat.log 2 (m-1)
def scale (i : ℕ) : ℝ := 2^i
def blocks (X : ℕ) := range (Nat.log 2 X + 1)
def sect (S : Finset ℕ) (i : ℕ) := S.filter (fun m => bin m = i)

lemma bin_mem {m X : ℕ} (h : m ≤ X) : bin m ∈ blocks X :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le m 1).trans h)))

lemma le_X_of_pow {m X : ℕ} {r : ℝ} (hx : 0 < X) (h : (m : ℝ) ≤ (X:ℝ)^r) (hr : r ≤ 1) :
    m ≤ X := by
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hu := h.trans (Real.rpow_le_rpow_of_exponent_le hx1 hr)
  rw [Real.rpow_one] at hu
  exact_mod_cast hu

lemma in_bin {m i : ℕ} (hm : 1 < m) (hi : bin m = i) : (m:ℝ) ∈ Set.Ioc (scale i) (2 * scale i) := by
  subst i
  have hl : 2 ^ bin m ≤ m-1 := Nat.pow_log_le_self 2 (by omega)
  have hu : m-1 < 2^(bin m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ, mul_comm] at hu
  unfold scale
  exact ⟨by exact_mod_cast (show 2 ^ bin m < m by omega),
    by exact_mod_cast (show m ≤ 2 * 2 ^ bin m by omega)⟩

lemma bi_split {X y : ℕ} {S T : Finset ℕ} (c d : ℕ → ℝ)
    (hs : ∀ m ∈ S, m ≤ X) (ht : ∀ q ∈ T, q ≤ X) :
    bilinear y X S T c d = ∑ i ∈ blocks X, ∑ j ∈ blocks X, bilinear y X (sect S i) (sect T j) c d := by
  unfold bilinear sect
  rw [← sum_fiberwise_of_maps_to (g := bin) (t := blocks X) (fun m hm => bin_mem (hs m hm))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := blocks X)]
  apply sum_congr rfl
  intro m _
  exact (sum_fiberwise_of_maps_to (g := bin) (t := blocks X) (fun q hq => bin_mem (ht q hq)) _).symm

lemma blocks_le {X : ℕ} (hx : 2 ≤ X) : ((blocks X).card : ℝ) ≤ 4 * Real.log X := by
  have h2 := Real.log_two_gt_d9
  have hh : (2:ℝ) ^ Nat.log 2 X ≤ X := by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hl
  have h0 := Real.log_le_log (by norm_num) (by exact_mod_cast hx : (2:ℝ) ≤ X)
  have ha := mul_le_mul_of_nonneg_left (by linarith only [h2] : 1/2 ≤ Real.log 2)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
  unfold blocks
  rw [card_range, Nat.cast_add, Nat.cast_one]
  linarith only [ha,hl,h0,h2]

def supported (y X : ℕ) (S T : Finset ℕ) (c d : ℕ → ℝ) : Prop :=
  (∀ m ∈ S, 1 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ (999999/1000000 : ℝ) ∧ m.Coprime (sfMod y) ∧
     |c m| ≤ (m.divisors.card : ℝ)^2) ∧
  (∀ q ∈ T, 1 < q ∧ (q:ℝ) ≤ (X:ℝ) ^ (1/4 : ℝ) ∧ q.Coprime (sfMod y) ∧
     Squarefree q ∧ |d q| ≤ 1) ∧
  (∀ m ∈ S, ∀ q ∈ T, 8*(X:ℝ) ≤ (m:ℝ) * q)

lemma box_order {X m q M N : ℝ} (hx : 1 < X) (hn : N ≤ X ^ (1/4:ℝ)) (hnp : 1 ≤ N)
    (hm : m ≤ 2*M) (hM : 0 < M) (hq : q ≤ 2*N) (hq0 : 0 ≤ q) (hmq : 8*X ≤ m*q) :
    N ≤ M ∧ 2*X ≤ M*N := by
  have hp := mul_le_mul hm hq hq0 (by positivity)
  have hb : 2 * X ≤ M*N := by linarith only [hp, hmq]
  refine ⟨?_,hb⟩
  have hu : N*N ≤ X := by
    calc N*N ≤ X ^ (1/4:ℝ) * X ^ (1/4:ℝ) :=
            mul_self_le_mul_self (by linarith) hn
       _ = X ^ (1/2 : ℝ) := by rw [← Real.rpow_add (by linarith : 0 < X)]; norm_num
       _ ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/2:ℝ) ≤ 1)
  exact le_of_mul_le_mul_right (hu.trans (by linarith only [hx,hb])) (by linarith)

theorem bilinear_bound (y : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ S T c d, supported y X S T c d →
    |bilinear y X S T c d| ≤ (4 * Real.log X)^2 * (X:ℝ) ^ (1 - loss/32) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), box_bound y] with X hx hbox
  intro S T c d h
  obtain ⟨hs,ht,hst⟩ := h
  have hx0 : 0 < X := by omega
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hx
  rw [bi_split c d (fun m hm => le_X_of_pow hx0 (hs m hm).2.1 (by norm_num))
    (fun q hq => le_X_of_pow hx0 (ht q hq).2.1 (by norm_num))]
  have hblock (i j : ℕ) : |bilinear y X (sect S i) (sect T j) c d| ≤ (X:ℝ) ^ (1 - loss/32) := by
    rcases (sect S i).eq_empty_or_nonempty with he | ⟨m,hm⟩
    · rw [he, bilinear, sum_empty, abs_zero]; positivity
    rcases (sect T j).eq_empty_or_nonempty with he | ⟨q,hq⟩
    · rw [he, bilinear]; simp only [sum_empty, sum_const_zero,abs_zero]; positivity
    obtain ⟨hmS,hm'⟩ := mem_filter.mp hm
    obtain ⟨hqT,hq'⟩ := mem_filter.mp hq
    have hmI := in_bin (hs m hmS).1 hm'
    have hqI := in_bin (ht q hqT).1 hq'
    have hn : 1 ≤ scale j := one_le_pow₀ (by norm_num)
    have hM := hmI.1.le.trans (hs m hmS).2.1
    have hN := hqI.1.le.trans (ht q hqT).2.1
    obtain ⟨h₁,h₂⟩ := box_order hx1 hN hn hmI.2 (by unfold scale; positivity)
      hqI.2 (Nat.cast_nonneg _) (hst m hmS q hqT)
    apply hbox _ _ hn h₁ h₂ hM hN
    · intro m hm
      obtain ⟨hs',hi⟩ := mem_filter.mp hm
      exact ⟨in_bin (hs m hs').1 hi, (hs m hs').2.2⟩
    · intro q hq
      obtain ⟨ht',hj⟩ := mem_filter.mp hq
      exact ⟨in_bin (ht q ht').1 hj, (ht q ht').2.2⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu : (∑ i ∈ blocks X, |∑ j ∈ blocks X, bilinear y X (sect S i) (sect T j) c d|) ≤
      ∑ _i ∈ blocks X, ∑ _j ∈ blocks X, (X:ℝ) ^ (1 - loss/32) :=
    sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hblock i j)
  refine hu.trans ?_
  rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (blocks_le hx) 2) (by positivity)

lemma edge_error (y : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X k : ℕ, 0 < k → k ≤ 8 * X →
    k.Coprime (sfMod y) →
    |rowSum y X (divides k) - total X * dens k| ≤ C * (rho k : ℝ) := by
  let c := shortPoissonConstant fixedWindow 2
  have hc : 0 ≤ c := shortPoissonConstant_nonneg fixedWindow 2
  let A := ∑ i ∈ sfIndexSet y, ((sfTermMod i : ℝ) * 8) ^ 3
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have hal := sfAlpha_pos y
  refine ⟨(sfAlpha y)⁻¹ * (c * A), by positivity, ?_⟩
  intro X k hk hkX hcop
  have hx : 0 < X := by omega
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have he : rowSum y X (divides k) = sfCount y (X : ℝ) k := by
    rw [sfCount_eq_nat_block_sfWeight hx hcop]
    simp only [rowSum, divides, mul_ite, mul_one, mul_zero]
  rw [he, dens, total, ← mul_div_assoc]
  change |abs_realRootWindowError (sfFam y) X ((sfFam y).mass * X) k| ≤ _
  rw [sfError_eq_sum_discrepancy hx' hk hcop, abs_mul, abs_of_pos (inv_pos.mpr hal), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [show c * A * (rho k : ℝ) = ∑ i ∈ sfIndexSet y,
      c * (rho k : ℝ) * ((sfTermMod i : ℝ) * 8)^3 by unfold A; rw [← Finset.mul_sum]; ring]
  refine sum_le_sum fun i hi => ?_
  have hpr := sfTerm_props hi
  have hcq := sfTerm_coprime_of_coprime_sfMod hi hcop
  rw [abs_mul, hpr.2.2.2.2, one_mul]
  have hdisc := classSmoothedDiscrepancy_short_le (by omega : 0 < sfTermMod i)
    hk hpr.2.1 fixedWindow 2 hx'
  rw [branchRoots_card_eq_rho_of_coprime (by omega : 0 < sfTermMod i)
    hk hpr.2.1 hpr.2.2.1 hcq] at hdisc
  refine (Complex.abs_re_le_norm _).trans (hdisc.trans ?_)
  have hr : (((sfTermMod i * k : ℕ) : ℝ) / X) ≤ (sfTermMod i : ℝ) * 8 := by
    rw [Nat.cast_mul, div_le_iff₀ hx', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkX) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3)
    (mul_nonneg hc (Nat.cast_nonneg _))

def edgeCost (X : ℕ) (C : ℝ) (c : ℕ → ℝ) (m q : ℕ) : ℝ :=
  if m*q ≤ 8*X then C * |c m| * (rho m : ℝ) else 0

lemma edgeCost_nn {C : ℝ} (hc : 0 ≤ C) (X m q : ℕ) (c : ℕ → ℝ) :
    0 ≤ edgeCost X C c m q := by unfold edgeCost; split <;> positivity

lemma marker_count {X m : ℕ} (hx : 1 < X) (hm : 0 < m) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ)) :
    ((T.filter fun q => m*q ≤ 8*X).card : ℝ) ≤
      40 * Real.log 4 / Real.log X * (X:ℝ) / m := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hl := Real.log_pos hx'
  let R : ℝ := 8 * (X:ℝ) / m
  let P := T.filter (fun q => m*q ≤ 8*X)
  have hsub : P ⊆ (Ioc 0 ⌊R⌋₊).filter Nat.Prime := by
    intro q hq
    obtain ⟨ht,hd⟩ := mem_filter.mp hq
    have hp := (hT q ht).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor ?_⟩,hp⟩
    rw [show R = 8 * (X : ℝ) / m from rfl, le_div_iff₀ hm0, mul_comm]
    exact_mod_cast hd
  have hsum : (P.card:ℝ) * (1 / 5 * Real.log X) ≤ Real.log 4 * R := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (by unfold R; positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b := ∑ q ∈ P, Real.log (q:ℝ)) (sum_le_sum ?_) ?_
    · intro q hq
      rw [← Real.log_rpow hx0]
      exact Real.log_le_log (by positivity) (hT q (mem_filter.mp hq).1).2
    · exact sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => Real.log_natCast_nonneg q)
  change (P.card : ℝ) ≤ _
  unfold R at hsum
  field_simp at hsum ⊢
  linarith

def normWeight (S : Finset ℕ) (c : ℕ → ℝ) := ∑ m ∈ S, |c m| * dens m

lemma edgeCost_sum {X : ℕ} {C : ℝ} (hx : 1 < X) (hc : 0 ≤ C)
    {S T : Finset ℕ} (hs : ∀ m ∈ S, 0 < m)
    (ht : ∀ q ∈ T, q.Prime ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ)) (c : ℕ → ℝ) :
    ∑ m ∈ S, ∑ q ∈ T, edgeCost X C c m q ≤
      (C * (40 * Real.log 4 / Real.log X) * X) * normWeight S c := by
  unfold normWeight
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  unfold edgeCost
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (marker_count hx (hs m hm) ht) (by positivity)).trans_eq ?_
  unfold dens
  ring

structure Admissible (y X : ℕ) (S T : Finset ℕ) (c d : ℕ → ℝ) : Prop where
  long : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ (999999/1000000 : ℝ) ∧ m.Coprime (sfMod y) ∧
     |c m| ≤ (m.divisors.card : ℝ)^2
  short : ∀ q ∈ T, q.Prime ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (X:ℝ) ^ (1/4 : ℝ) ∧
      q.Coprime (sfMod y) ∧ |d q| ≤ 1

lemma lo_bin {m i : ℕ} (hm : 0 < m) (hi : bin m = i) : (m:ℝ) ∈ Set.Icc (scale i) (2 * scale i) := by
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h|h
  · subst m i
    norm_num [bin,scale]
  exact ⟨(in_bin h hi).1.le, (in_bin h hi).2⟩

lemma pair_cost {y X : ℕ} {S T : Finset ℕ} {c d : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ k : ℕ, 0 < k → k ≤ 8 * X → k.Coprime (sfMod y) → |remTerm y X k| ≤ C * (rho k:ℝ))
    (ha : Admissible y X S T c d) {m q : ℕ} (hm : m ∈ S) (hq : q ∈ T) (h : m*q ≤ 8*X) :
    |c m * d q * remTerm y X (m*q)| ≤ edgeCost X (2*C) c m q := by
  obtain ⟨hm0,_,hmc,_⟩ := ha.long m hm
  obtain ⟨hqp,_,_,hqc,hd⟩ := ha.short q hq
  have hρ : (rho (m*q) : ℝ) ≤ 2 * (rho m:ℝ) := by
    have h1 := rho_prime_mul_add hqp hm0
    have h2 := Nat.mul_le_mul_right (rho m) (rho_prime_le_two hqp)
    rw [mul_comm m q]
    exact_mod_cast (show rho (q*m) ≤ 2*rho m by omega)
  have hh := (he (m*q) (Nat.mul_pos hm0 hqp.pos) h (hmc.mul_left hqc)).trans
    (mul_le_mul_of_nonneg_left hρ hC)
  rw [abs_mul,abs_mul,edgeCost,ite_eq_left h]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hh (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma sum_split {X : ℕ} {S T : Finset ℕ} (f : ℕ → ℕ → ℝ)
    (hs : ∀ m ∈ S, m ≤ X) (ht : ∀ q ∈ T, q ≤ X) :
    ∑ i ∈ blocks X, ∑ j ∈ blocks X, ∑ m ∈ sect S i, ∑ q ∈ sect T j, f m q =
    ∑ m ∈ S, ∑ q ∈ T, f m q := by
  unfold sect
  rw [← sum_fiberwise_of_maps_to (s := S) (g := bin) (t := blocks X) (fun m hm => bin_mem (hs m hm))
    (fun m => ∑ q ∈ T, f m q)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := blocks X)]
  apply sum_congr rfl
  intro m _
  exact sum_fiberwise_of_maps_to (g := bin) (t := blocks X) (fun q hq => bin_mem (ht q hq)) _

lemma box_alt {X M N : ℝ} (hx : 1 < X) (hn : N ≤ X ^ (1/4:ℝ)) (hnp : 1 ≤ N)
    (hmq : 2*X ≤ M*N) : N ≤ M ∧ 1 < M := by
  have hu : N*N ≤ X := by
    calc N*N ≤ X ^ (1/4:ℝ) * X ^ (1/4:ℝ) :=
            mul_self_le_mul_self (by linarith) hn
       _ = X ^ (1/2 : ℝ) := by rw [← Real.rpow_add (by linarith : 0 < X)]; norm_num
       _ ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/2:ℝ) ≤ 1)
  have hnm : N < M := lt_of_mul_lt_mul_right (hu.trans_lt (by linarith only [hx,hmq])) (by linarith)
  exact ⟨hnm.le, hnp.trans_lt hnm⟩

def E (X : ℕ) := (4 * Real.log (X:ℝ))^2 * (X:ℝ) ^ (1 - loss/32)

set_option maxHeartbeats 700000 in
theorem weighted_bound (y : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ S T c d,
    Admissible y X S T c d →
    |bilinear y X S T c d| ≤ E X + (C / Real.log X * X) * normWeight S c := by
  obtain ⟨C,hC,he⟩ := edge_error y
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2*C*(40*Real.log 4), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), box_bound y] with X hx hbox
  intro S T c d ha
  have hx0 : 0 < X := by omega
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hx
  have hmX : ∀ m ∈ S, m ≤ X := fun m hm => le_X_of_pow hx0 (ha.long m hm).2.1 (by norm_num)
  have hqX : ∀ q ∈ T, q ≤ X := fun q hq => le_X_of_pow hx0 (ha.short q hq).2.2.1 (by norm_num)
  have hc := edgeCost_sum hx (by positivity : 0 ≤ 2*C) (fun m (hm : m ∈ S) => (ha.long m hm).1)
    (fun q (hq : q ∈ T) => ⟨(ha.short q hq).1, (ha.short q hq).2.1⟩) c
  let charge (i j : ℕ) := ∑ m ∈ sect S i, ∑ q ∈ sect T j, edgeCost X (2*C) c m q
  let e := (X:ℝ) ^ (1 - loss/32)
  have hblock (i j : ℕ) : |bilinear y X (sect S i) (sect T j) c d| ≤ e + charge i j := by
    have hc0 : 0 ≤ charge i j :=
      sum_nonneg fun m _ => sum_nonneg fun q _ => edgeCost_nn (by positivity) _ _ _ _
    by_cases hmn : 2*(X:ℝ) ≤ scale i * scale j
    · apply le_add_of_le_of_nonneg _ hc0
      rcases (sect S i).eq_empty_or_nonempty with he | ⟨m,hm⟩
      · rw [he, bilinear, sum_empty, abs_zero]; unfold e; positivity
      rcases (sect T j).eq_empty_or_nonempty with he | ⟨q,hq⟩
      · rw [he, bilinear]; simp only [sum_empty, sum_const_zero,abs_zero]; unfold e; positivity
      obtain ⟨hmS,hm'⟩ := mem_filter.mp hm
      obtain ⟨hqT,hq'⟩ := mem_filter.mp hq
      have hmI := lo_bin (ha.long m hmS).1 hm'
      have hqI := in_bin (ha.short q hqT).1.one_lt hq'
      have hn : 1 ≤ scale j := one_le_pow₀ (by norm_num)
      have hM := hmI.1.trans (ha.long m hmS).2.1
      have hN := hqI.1.le.trans (ha.short q hqT).2.2.1
      obtain ⟨h₁,h₂⟩ := box_alt hx1 hN hn hmn
      apply hbox _ _ hn h₁ hmn hM hN
      · intro m hm
        obtain ⟨hs',hi⟩ := mem_filter.mp hm
        have hm1 := h₂.trans_le (lo_bin (ha.long m hs').1 hi).1
        exact ⟨in_bin (by exact_mod_cast hm1) hi, (ha.long m hs').2.2⟩
      · intro q hq
        obtain ⟨ht',hj⟩ := mem_filter.mp hq
        obtain ⟨hp,_,_,hcop,habs⟩ := ha.short q ht'
        exact ⟨in_bin hp.one_lt hj, hcop, hp.squarefree, habs⟩
    · apply le_add_of_nonneg_of_le (by unfold e; positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
      obtain ⟨hs',hi⟩ := mem_filter.mp hm
      obtain ⟨ht',hj⟩ := mem_filter.mp hq
      apply pair_cost hC (he X) ha hs' ht'
      have hp := mul_le_mul (lo_bin (ha.long m hs').1 hi).2 (in_bin (ha.short q ht').1.one_lt hj).2
        (Nat.cast_nonneg _) (by unfold scale; positivity)
      exact_mod_cast (show (m:ℝ)*q ≤ 8*(X:ℝ) by linarith only [hp,hmn])
  rw [bi_split c d hmX hqX]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu : (∑ i ∈ blocks X, |∑ j ∈ blocks X, bilinear y X (sect S i) (sect T j) c d|) ≤
      ∑ i ∈ blocks X, ∑ j ∈ blocks X, (e + charge i j) :=
    sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hblock i j)
  refine hu.trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_assoc, ← sq]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (blocks_le hx) 2) (by unfold e; positivity)
  · unfold charge
    rw [sum_split _ hmX hqX]
    exact hc.trans_eq (by ring)

lemma error_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, E X ≤ ε * total X := by
  let a := loss / 32
  have ha : 0 < a := by norm_num [a,loss]
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ht.eventually_lt_const (show 0 < ε * fixedIntegral * a^2 / 16 from
      div_pos (mul_pos (mul_pos hε fixedIntegral_pos) (by positivity)) (by norm_num))] with X hx hg
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx
  change (Real.log ((X:ℝ)^a))^2 / (1*(X:ℝ)^a+0) < _ at hg
  rw [one_mul, add_zero, Real.log_rpow hx0, div_lt_iff₀ (by positivity)] at hg
  change (4 * Real.log (X:ℝ))^2 * (X:ℝ)^(1-a) ≤ ε * total X
  have he : (4 * Real.log (X:ℝ))^2 ≤ ε * fixedIntegral * (X:ℝ)^a := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [hg]
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one, total, mul_assoc]

theorem error_estimate (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S T c d, Admissible y X S T c d →
      |bilinear y X S T c d| ≤ ε * total X * (1 + normWeight S c) := by
  obtain ⟨C,hC,h⟩ := weighted_bound y
  have hpos : 0 < ε * fixedIntegral := mul_pos hε fixedIntegral_pos
  filter_upwards [eventually_ge_atTop (2 : ℕ), h, error_small hε,
    ((Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (C / (ε * fixedIntegral))] with X hx h hh hL
  intro S T c d ha
  have hl := Real.log_pos (by exact_mod_cast hx : 1 < (X:ℝ))
  change C / (ε * fixedIntegral) ≤ Real.log X at hL
  have hle : C / Real.log X ≤ ε * fixedIntegral := by
    rw [div_le_iff₀ hl, mul_comm]
    exact (div_le_iff₀ hpos).mp hL
  refine (h S T c d ha).trans ?_
  rw [mul_add, mul_one]
  refine add_le_add hh (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold total
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (dens_nn m)

def massNorm (T : Finset ℕ) (d : ℕ → ℝ) := ∑ q ∈ T, d q * dens q

lemma conditional_identity {X y : ℕ} {S T : Finset ℕ} {c d : ℕ → ℝ}
    (ha : Admissible y X S T c d) (hc : ∀ m ∈ S, ∀ q ∈ T, m.Coprime q) :
    (∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q))) -
      (massNorm S c * massNorm T d) * total X =
        bilinear y X S T c d := by
  rw [massNorm, massNorm, sum_mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, bilinear]
  refine sum_congr rfl fun m hm => sum_congr rfl fun q hq => ?_
  unfold remTerm dens
  rw [rho_mul (ha.long m hm).1 (ha.short q hq).1.pos (hc m hm q hq),
      Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
  ring

theorem conditional_mean (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S T c d, Admissible y X S T c d →
      (∀ m ∈ S, ∀ q ∈ T, m.Coprime q) →
      |(∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q))) -
        (massNorm S c * massNorm T d) * total X| ≤ ε * total X * (1 + normWeight S c) := by
  filter_upwards [error_estimate y hε] with X h
  intro S T c d ha hc
  rw [conditional_identity ha hc]
  exact h S T c d ha

def primes (a b : ℝ) (X : ℕ) : Finset ℕ :=
  (Ioc ⌊(X : ℝ) ^ a⌋₊ ⌊(X : ℝ) ^ b⌋₊).filter Nat.Prime

def markers (X : ℕ) := primes (201/1000) (49/100) X
def small (X : ℕ) := primes (1/100) (19/100) X
def score (X p : ℕ) := Real.log (p : ℝ) / Real.log (X : ℝ)
def u (X : ℕ) := ∑ p ∈ markers X, dens p
def v (X : ℕ) := ∑ p ∈ small X, dens p * score X p

lemma mem_primes {a b : ℝ} {X p : ℕ} (h : p ∈ primes a b X) :
    p.Prime ∧ (X : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ b := by
  obtain ⟨h, hp⟩ := mem_filter.mp h
  obtain ⟨hl, hu⟩ := mem_Ioc.mp h
  exact ⟨hp, (Nat.floor_lt (by positivity)).mp hl,
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma marker_mem {X p : ℕ} (h : p ∈ markers X) :
    p.Prime ∧ (X : ℝ) ^ (201/1000 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (49/100 : ℝ) :=
  mem_primes h

lemma small_mem {X p : ℕ} (h : p ∈ small X) :
    p.Prime ∧ (X : ℝ) ^ (1/100 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (19/100 : ℝ) :=
  mem_primes h

lemma score_nn (X p : ℕ) : 0 ≤ score X p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma small_lt_marker {X p q : ℕ} (hx : 1 ≤ X) (hp : p ∈ small X) (hq : q ∈ markers X) : p < q := by
  have he := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ X by exact_mod_cast hx)
    (show (19/100 : ℝ) ≤ 201/1000 by norm_num)
  exact_mod_cast ((small_mem hp).2.2.trans he).trans_lt (marker_mem hq).2.1

theorem u_bounds : ∀ᶠ X : ℕ in atTop, 87/100 ≤ u X ∧ u X ≤ 92/100 := by
  let r : ℝ := 49 / 100 / (201 / 1000)
  have hlo : 87/100 < Real.log r := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (r / 2)⁻¹ by norm_num [r])
    rw [Real.log_inv, Real.log_div (by norm_num [r]) (by norm_num)] at hh
    norm_num [r] at hh ⊢
    linarith [Real.log_two_gt_d9]
  have hhi : Real.log r < 92/100 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < r / 2 by norm_num [r])
    rw [Real.log_div (by norm_num [r]) (by norm_num)] at hh
    norm_num [r] at hh ⊢
    linarith [Real.log_two_lt_d9]
  have ht : Tendsto u atTop (nhds (Real.log r)) :=
    (tendsto_root_prime_reciprocal_on_powers (a := 201/1000) (b := 49/100)
      (by norm_num) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (lt_mem_nhds hlo), ht.eventually (gt_mem_nhds hhi)] with X ha hb
  exact ⟨ha.le, hb.le⟩

theorem v_lower : ∀ᶠ X : ℕ in atTop, 17/100 ≤ v X := by
  obtain ⟨C, hC, hm⟩ := root_sieve_log_error
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp ht).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (200*C)] with X hx hbig hlog
  have hx1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0 : ℝ) < X := by linarith
  have hl := Real.log_pos hx1
  change 200 * C ≤ Real.log (X : ℝ) at hlog
  let a := (X : ℝ) ^ (1/100 : ℝ)
  let b := (X : ℝ) ^ (19/100 : ℝ)
  change 2 ≤ a at hbig
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have he : rootSieveLogPrefix b - rootSieveLogPrefix a =
      ∑ p ∈ small X, rootSievePrimeDensity p * Real.log (p : ℝ) := by
    have hU : Icc (0 : ℕ) ⌊a⌋₊ ∪ Ioc ⌊a⌋₊ ⌊b⌋₊ = Icc 0 ⌊b⌋₊ := by
      have := Nat.floor_mono hab
      ext p
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc (0 : ℕ) ⌊a⌋₊) (Ioc ⌊a⌋₊ ⌊b⌋₊) :=
      Finset.disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
    unfold rootSieveLogPrefix small primes
    rw [← hU, Finset.sum_union hd, add_sub_cancel_left, Finset.sum_filter]
    rfl
  have hlower : 17/100 * Real.log X ≤ rootSieveLogPrefix b - rootSieveLogPrefix a := by
    have h1 := (abs_le.mp (hm a hbig)).2
    have h2 := (abs_le.mp (hm b (hbig.trans hab))).1
    have ha : Real.log a = 1/100 * Real.log X := Real.log_rpow hx0 _
    have hb : Real.log b = 19/100 * Real.log X := Real.log_rpow hx0 _
    linarith
  rw [he] at hlower
  unfold v score
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [le_div_iff₀ hl]
  apply hlower.trans
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg (rho p))
    (by exact_mod_cast (small_mem hp).1.pos : (0 : ℝ) < p) (by linarith)

theorem marker_size : ∀ᶠ X : ℕ in atTop, ∀ q ∈ markers X, q ≤ X ∧ 2 * X < q ^ 5 := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1/200 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop 2] with X hx htX
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := by linarith
  change 2 ≤ (X : ℝ) ^ (1/200 : ℝ) at htX
  intro q hq
  obtain ⟨hp, hl, hu⟩ := marker_mem hq
  constructor
  · have hh := hu.trans (Real.rpow_le_rpow_of_exponent_le hx1 (show (49 / 100 : ℝ) ≤ 1 by norm_num))
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  · have hh := pow_lt_pow_left₀ hl (by positivity) (show 5 ≠ 0 by decide)
    rw [← Real.rpow_mul_natCast hx0.le, show (201/1000 * ((5:ℕ):ℝ)) = 1/200 + 1 by norm_num,
      Real.rpow_add hx0, Real.rpow_one] at hh
    exact_mod_cast (mul_le_mul_of_nonneg_right htX hx0.le).trans_lt hh

structure Strip where
  a : ℝ
  b : ℝ
  ha : 1/5 < a
  hab : a < b
  hb : b ≤ 1/4

namespace Strip

variable (A : Strip)

def set (X : ℕ) := primes A.a A.b X
def mass (X : ℕ) := ∑ q ∈ A.set X, dens q
def limit : ℝ := Real.log (A.b / A.a)

lemma a_pos : 0 < A.a := (by norm_num : (0:ℝ) < 1/5).trans A.ha

theorem limit_pos : 0 < A.limit := Real.log_pos ((one_lt_div A.a_pos).mpr A.hab)

theorem lower : ∀ᶠ X : ℕ in atTop, A.limit / 2 ≤ A.mass X := by
  have ht : Tendsto A.mass atTop (nhds A.limit) :=
    (tendsto_root_prime_reciprocal_on_powers A.a_pos A.hab.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (ht.eventually_const_lt (half_lt_self A.limit_pos)).mono fun _ h => h.le

lemma bounds {X q : ℕ} (hx : 1 < X) (h : q ∈ A.set X) :
    q.Prime ∧ (X:ℝ)^(1/5:ℝ) ≤ q ∧ (q:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
  obtain ⟨hp,hl,hu⟩ := mem_primes h
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  exact ⟨hp,(Real.rpow_le_rpow_of_exponent_le hx1 A.ha.le).trans hl.le,
    hu.trans (Real.rpow_le_rpow_of_exponent_le hx1 A.hb)⟩

lemma coprime (y : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ A.set X, q.Coprime (sfMod y) := by
  have ht := (tendsto_rpow_atTop A.a_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (sfMod y)] with X hx
  intro q hq
  obtain ⟨hp,hl,_⟩ := mem_primes hq
  exact hp.coprime_iff_not_dvd.mpr fun hd =>
    (hx.trans_lt hl).not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (sfMod_pos y) hd))

lemma eventual_transfer {a b : ℕ} {t : ℝ} (hb : 0 < b) (ht : (a : ℝ) < t * b) :
    ∀ᶠ X : ℕ in atTop, ∀ n p : ℕ, n ≤ 2 * X → (X : ℝ) ^ t < (p : ℝ) → n ^ a < p ^ b := by
  have hgap := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (sub_pos.mpr ht)).eventually_ge_atTop ((2 : ℝ) ^ a))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgap] with X hx hg
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hx
  intro n p hnp hpx
  have hnr : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hnp
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hnr (Nat.cast_nonneg (α := ℝ) a)
  have h2 : (2 * (X : ℝ)) ^ (a : ℝ) ≤ ((X : ℝ) ^ t) ^ (b : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul hx0.le]
    exact (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hx0.le (a : ℝ))).trans_eq (by
      rw [← Real.rpow_add hx0, sub_add_cancel])
  have h3 : ((X : ℝ) ^ t) ^ (b : ℝ) < (p : ℝ) ^ (b : ℝ) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hx0.le _) hpx (by exact_mod_cast hb)
  have h := (h1.trans h2).trans_lt h3
  rw [Real.rpow_natCast, Real.rpow_natCast] at h
  exact_mod_cast h

theorem sizes :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ A.set X, q ≤ X ∧ 2 * X < q ^ 5 := by
  have h : (↑(1:ℕ):ℝ) < A.a * (↑(5:ℕ):ℝ) := by push_cast; linarith only [A.ha]
  filter_upwards [eventually_gt_atTop (1:ℕ), eventual_transfer (by decide : 0 < 5) h] with X hx hT
  intro q hq
  have hu := (A.bounds hx hq).2.2.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx.le : (1:ℝ) ≤ X) (by norm_num : (1/4:ℝ) ≤ 1))
  rw [Real.rpow_one] at hu
  exact ⟨by exact_mod_cast hu, by simpa only [pow_one] using hT (2*X) q le_rfl (mem_primes hq).2.1⟩

end Strip

lemma log_sum_le (k : ℕ) : ∑ p ∈ k.primeFactors, Real.log (p:ℝ) ≤ Real.log (k:ℝ) := by
  have h := Real.log_nat_eq_sum_factorization k
  simp only [Finsupp.sum, Nat.support_factorization] at h
  rw [h]
  apply Finset.sum_le_sum
  intro p hp
  have h1 : (1 : ℝ) ≤ (k.factorization p : ℝ) := by
    exact_mod_cast factorization_pos_of_mem hp
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg p)

lemma card_dividing {X k : ℕ} (hx : 1 < X) (hk : 0 < k) (hkx : k ≤ X)
    {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime ∧ (X:ℝ) ^ (1/5:ℝ) ≤ q) :
    ((T.filter (fun q => q ∣ k)).card : ℝ) ≤ 5 := by
  have hxr : (1:ℝ) < X := by exact_mod_cast hx
  have hlog := Real.log_pos hxr
  let R := T.filter (fun q => q ∣ k)
  have hsub : R ⊆ k.primeFactors := by
    intro q hq
    obtain ⟨h,d⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(ht q h).1,d,hk.ne'⟩
  have he : (R.card:ℝ) * (1/5 * Real.log X) ≤ Real.log X := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (Real.log_le_log (by exact_mod_cast hk : (0:ℝ) < k) (by exact_mod_cast hkx))
    apply le_trans _ (log_sum_le k)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.log_natCast_nonneg i))
    apply sum_le_sum
    intro q h
    rw [← Real.log_rpow (zero_lt_one.trans hxr)]
    exact Real.log_le_log (by positivity) (ht q (mem_filter.mp h).1).2
  change (R.card:ℝ) ≤ 5
  apply le_of_mul_le_mul_right _ hlog
  linarith only [he]

lemma dens_mono_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    dens (m*p) ≤ dens m * dens p := by
  have h := rho_prime_mul_add hp hm
  unfold dens
  rw [Nat.cast_mul, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm m p,mul_comm (rho m:ℝ)]
  exact_mod_cast (show rho (p*m) ≤ rho p * rho m by omega)

lemma prime_dens_small {X q : ℕ} (hq : q.Prime) (hl : (X:ℝ)^(1/5:ℝ) ≤ q) (hx : 1 < X) :
    dens q ≤ 2 / (X:ℝ)^(1/5:ℝ) := by
  exact div_le_div₀ (by norm_num) (by exact_mod_cast rho_prime_le_two hq)
    (by positivity) hl

namespace Strip
variable (A : Strip)

theorem prime_overlap {X m : ℕ} (hx : 1 < X) (hm : 0 < m) (hmx : m ≤ X) :
    |(∑ q ∈ A.set X, dens (m*q)) - dens m * A.mass X| ≤ dens m * (10/(X:ℝ)^(1/5:ℝ)) := by
  let T := (A.set X).filter (fun q => q ∣ m)
  have ht : (T.card:ℝ) ≤ 5 := card_dividing hx hm hmx fun q hq =>
    ⟨(A.bounds hx hq).1,(A.bounds hx hq).2.1⟩
  have h (q : ℕ) (hq : q ∈ A.set X) :
      |dens (m*q) - dens m * dens q| ≤
        if q ∣ m then dens m * (2 / (X:ℝ)^(1/5:ℝ)) else 0 := by
    obtain ⟨hp,hl,_⟩ := A.bounds hx hq
    split
    next _ =>
      rw [abs_of_nonpos (sub_nonpos.mpr (dens_mono_prime hp hm)), neg_sub]
      exact (sub_le_self _ (dens_nn _)).trans
        (mul_le_mul_of_nonneg_left (prime_dens_small hp hl hx) (dens_nn m))
    next hd =>
      have hc := (hp.coprime_iff_not_dvd.mpr hd).symm
      rw [dens,dens,dens, rho_mul hm hp.pos hc, Nat.cast_mul,Nat.cast_mul, div_mul_div_comm,
        sub_self, abs_zero]
  rw [mass,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp := dens_nn m
  exact (mul_le_mul_of_nonneg_right ht (show 0 ≤ dens m * (2 / (X:ℝ)^(1/5:ℝ))
    by positivity)).trans_eq (by ring)

def obs (y X : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ m ∈ S, ∑ q ∈ A.set X, c m * rowSum y X (divides (m*q))

lemma observation_error {X y : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} (hx : 1 < X)
    (ha : Admissible y X S (A.set X) c (fun _ => 1)) :
    |A.obs y X S c - massNorm S c * A.mass X * total X -
      bilinear y X S (A.set X) c (fun _ => 1)| ≤
      normWeight S c * (10/(X:ℝ)^(1/5:ℝ)) * total X := by
  unfold obs massNorm bilinear normWeight
  simp only [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨h0,hu,_⟩ := ha.long m hm
  have hmx := hu.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
    (by norm_num : (999999/1000000:ℝ) ≤ 1))
  rw [Real.rpow_one] at hmx
  have he := A.prime_overlap hx h0 (by exact_mod_cast hmx)
  simp only [remTerm, mul_one, mul_sub, sum_sub_distrib, ← mul_sum]
  have hid (a b : ℝ) :
      c m * a - c m * dens m * A.mass X * total X - (c m * a - c m * (total X * b)) =
      c m * (b - dens m * A.mass X) * total X := by ring
  rw [hid]
  rw [abs_mul,abs_mul,abs_of_pos (total_pos (by omega : 0 < X))]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring))
    (total_pos (by omega : 0 < X)).le

theorem observed_average (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S c, Admissible y X S (A.set X) c (fun _ => 1) →
      normWeight S c ≤ 1 →
      |A.obs y X S c - massNorm S c * A.mass X * total X| ≤ ε * total X := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ), error_estimate y (by positivity : 0 < ε/4),
    ht.eventually_ge_atTop (20/ε)] with X hx he hh
  intro S c ha hn
  have hT := total_pos (by omega : 0 < X)
  have hf : 10/(X:ℝ)^(1/5:ℝ) ≤ ε/2 := by
    change 20 / ε ≤ (X:ℝ)^(1/5:ℝ) at hh
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hε).mp hh]
  have hr := mul_le_mul hn hf (by positivity) zero_le_one
  have hb := A.observation_error hx ha
  have h := he _ _ _ _ ha
  rw [abs_le] at hb h ⊢
  constructor <;> linarith only [hb.1,hb.2,h.1,h.2,mul_le_mul_of_nonneg_right hr hT.le,
    mul_le_mul_of_nonneg_left hn (mul_pos hε hT).le]

end Strip

private theorem exists_prime_sq_dvd_of_not_squarefree {m : ℕ} (hm : 0 < m) (hnsq : ¬ Squarefree m) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ m := by
  unfold Squarefree at hnsq
  push Not at hnsq
  obtain ⟨x, hxx, hnu⟩ := hnsq
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_mul, zero_dvd_iff] at hxx
    omega
  have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  let q := x.minFac
  have hq : q.Prime := Nat.minFac_prime hx1
  have hqx : q ∣ x := Nat.minFac_dvd x
  have hq2 : q ^ 2 ∣ m := by
    rw [pow_two]
    exact (mul_dvd_mul hqx hqx).trans hxx
  exact ⟨q, hq, hq2⟩

def bad (y X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun n => goodInt y (n : ℤ) ∧ ¬ Squarefree (n ^ 2 + 1)

theorem bad_bound {η : ℝ} (hη : 0 < η) : ∃ y : ℕ, ∀ᶠ X : ℕ in atTop,
    ((bad y X).card : ℝ) ≤ η * (X:ℝ) := by
  obtain ⟨C_sq, hC_sq, hSqTail⟩ := Conjectures.QuadraticPrimes.SieveSquareTail
  let y₀ : ℕ := max 10 ⌈2 * C_sq / η⌉₊
  have hy₀_ge10 : 10 ≤ y₀ := le_max_left _ _
  have hy₀_ge2 : 2 ≤ y₀ := by omega
  have hy₀_pos : (0 : ℝ) < y₀ := by exact_mod_cast (by omega : 0 < y₀)
  have hbound : 2 * C_sq / η ≤ (y₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 ⌈2 * C_sq / η⌉₊)
  have hlow : C_sq / (y₀ : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hy₀_pos]
    linarith only [(div_le_iff₀ hη).mp hbound]
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C_sq
  rw [mul_zero] at ht
  refine ⟨y₀,?_⟩
  filter_upwards [eventually_ge_atTop (10:ℕ), ht.eventually_lt_const (half_pos hη)] with X hx hTail
  change C_sq * (X:ℝ) ^ (-(1/3:ℝ)) < _ at hTail
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let BadN := bad y₀ X
  let Flagged : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun k : ℕ =>
    ((Finset.Ioc y₀ (2 * X)).filter (fun p : ℕ => Nat.Prime p ∧ p ^ 2 ∣ 4 * k ^ 2 + 1)).Nonempty)
  have hCard_le : BadN.card ≤ Flagged.card := by
    refine Finset.card_le_card_of_injOn (fun n : ℕ => n / 2) ?_ ?_
    · intro n hn
      obtain ⟨hnI, hg, hnsq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hnI
      have hn_even : n % 2 = 0 := Nat.even_iff.mp (goodInt_even hg)
      have hn2 : n = 2 * (n / 2) := by omega
      have hkI : n / 2 ∈ Finset.Ioc (X / 2) X := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      obtain ⟨q, hqP, hq2⟩ := exists_prime_sq_dvd_of_not_squarefree (by positivity) hnsq
      have hqy : y₀ < q := by
        by_contra hle
        exact goodInt_no_small_prime_sq_dvd hg hqP (Nat.le_of_not_gt hle) hq2
      have hqX : q ≤ 2 * X := by
        have hqsq : q ^ 2 ≤ (2 * X) ^ 2 + 1 :=
          (Nat.le_of_dvd (by positivity) hq2).trans
            (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 2) 1)
        by_contra hgt
        have hge : 2 * X + 1 ≤ q := by omega
        have hsq1 : (2 * X + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hge 2
        have hsq2 : (2 * X + 1) ^ 2 = (2 * X) ^ 2 + 4 * X + 1 := by ring
        omega
      have hq4 : q ^ 2 ∣ 4 * (n / 2) ^ 2 + 1 := by
        have heq : 4 * (n / 2) ^ 2 + 1 = n ^ 2 + 1 := by
          conv_rhs => rw [hn2]
          ring
        rw [heq]
        exact hq2
      exact Finset.mem_filter.mpr ⟨hkI, ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hqy, hqX⟩, hqP, hq4⟩⟩⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ % 2 = 0 := Nat.even_iff.mp (goodInt_even (Finset.mem_filter.mp hn₁).2.1)
      have h2 : n₂ % 2 = 0 := Nat.even_iff.mp (goodInt_even (Finset.mem_filter.mp hn₂).2.1)
      dsimp only at heq
      omega
  have hSq : (Flagged.card : ℝ) ≤ C_sq * ((X : ℝ) / (y₀ : ℝ) + (X : ℝ) ^ (2 / 3 : ℝ)) :=
    hSqTail X y₀ (by omega) hy₀_ge2
  have hx23 : (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (-(1 / 3 : ℝ)) * (X : ℝ) := by
    rw [show (2/3:ℝ) = -(1/3)+1 by norm_num, Real.rpow_add hX0, Real.rpow_one]
  refine (Nat.cast_le.mpr hCard_le).trans (hSq.trans ?_)
  rw [hx23]
  calc
    _ = (C_sq / (y₀:ℝ) + C_sq * (X:ℝ)^(-(1/3:ℝ))) * (X:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hTail,hlow]) hX0.le

lemma weight_le (y X n : ℕ) : sfWeight y X n ≤ 15 := by
  unfold sfWeight
  split_ifs
  · have hs := (sfAlpha_bounds y).1
    have hi : (sfAlpha y)⁻¹ ≤ 15 := by
      rw [← one_div, div_le_iff₀ (sfAlpha_pos y)]
      linarith
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (sfAlpha_pos y).le)
      (fixedWindow_re_mem_unit _).2).trans hi
  · norm_num

lemma Strip.count_markers (A : Strip) {X n : ℕ} (hx : 5 ≤ X) (hn : n ≤ 2*X) :
    (∑ q ∈ A.set X, divides q n) ≤ 15 := by
  have hx1 : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlog := Real.log_pos hx1
  let k := n^2+1
  let R := (A.set X).filter (fun q => q ∣ k)
  have hsub : R ⊆ k.primeFactors := by
    intro q hq
    obtain ⟨h,d⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(A.bounds (by omega) h).1,d,by unfold k; positivity⟩
  have hkX : k ≤ X^3 := by
    have he := Nat.mul_le_mul_right (X^2) hx
    have hg : 1 ≤ X^2 := one_le_pow₀ (by omega)
    unfold k
    nlinarith only [he,hg,Nat.pow_le_pow_left hn 2]
  have he : (R.card:ℝ) * (1/5 * Real.log X) ≤ Real.log ((X^3:ℕ):ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (Real.log_le_log (by unfold k; positivity : (0:ℝ) < k) (by exact_mod_cast hkX))
    apply le_trans _ (log_sum_le k)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.log_natCast_nonneg i))
    apply sum_le_sum
    intro q h
    rw [← Real.log_rpow (zero_lt_one.trans hx1)]
    exact Real.log_le_log (by positivity) (A.bounds (by omega) (mem_filter.mp h).1).2.1
  rw [Nat.cast_pow, Real.log_pow] at he
  simp only [divides, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (R.card:ℝ) ≤ 15
  apply le_of_mul_le_mul_right _ hlog
  norm_num at he
  linarith only [he]

def partSum (S : Finset ℕ) (c : ℕ → ℝ) (n q : ℕ) :=
  ∑ m ∈ S, c m * divides (m*q) n

lemma partSum_zero {n q : ℕ} (S : Finset ℕ) (c : ℕ → ℝ) (h : ¬q ∣ n^2+1) :
    partSum S c n q = 0 := by
  have hm (m : ℕ) : ¬ m*q ∣ n^2+1 := fun hd => h (dvd_of_mul_left_dvd hd)
  simp only [partSum, divides, ite_eq_right (hm _), mul_zero, sum_const_zero]

def SmallFactors (X n : ℕ) (K : ℝ) : Prop :=
  ∀ p : ℕ, p ∈ (n^2+1).primeFactors → (p:ℝ) ≤ (X:ℝ)^K

structure Certificate (A : Strip) (K δ : ℝ) (y X : ℕ) where
  S : Finset ℕ
  c : ℕ → ℝ
  valid : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ (999999/1000000 : ℝ) ∧
    m.Coprime (sfMod y) ∧ |c m| ≤ 1
  norm : normWeight S c ≤ 1
  main : δ ≤ massNorm S c
  bounded : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, q ∣ n^2+1 → partSum S c n q ≤ 1
  negative : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, q ∣ n^2+1 →
    Squarefree (n^2+1) → SmallFactors X n K → partSum S c n q ≤ 0

namespace Strip

variable (A : Strip)

def candidates (K : ℝ) (X : ℕ) :=
  (Ioc X (2*X)).filter fun n => Even n ∧ Squarefree (n^2+1) ∧ ¬SmallFactors X n K ∧
    ∃ q ∈ A.set X, q ∣ n^2+1

lemma obs_eq (y X : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    A.obs y X S c = rowSum y X (fun n => ∑ q ∈ A.set X, partSum S c n q) := by
  simp only [obs, rowSum, partSum, mul_sum]
  rw [sum_comm (s := Ioc X (2*X))]
  simp_rw [sum_comm (s := Ioc X (2*X)) (t := S)]
  rw [sum_comm (s := A.set X) (t := S)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem obs_limit {K δ : ℝ} {y X : ℕ} (hx : 5 ≤ X) (C : Certificate A K δ y X) :
    A.obs y X C.S C.c ≤ 225 * (((bad y X).card:ℝ) + ((A.candidates K X).card:ℝ)) := by
  let T := bad y X ∪ A.candidates K X
  have hs : T ⊆ Ioc X (2*X) := union_subset (filter_subset _ _) (filter_subset _ _)
  have hu (n : ℕ) (hn : n ∈ Ioc X (2*X)) :
      sfWeight y X n * (∑ q ∈ A.set X, partSum C.S C.c n q) ≤ if n ∈ T then 225 else 0 := by
    by_cases h : n ∈ T
    · rw [ite_eq_left h]
      have hr (q : ℕ) (hq : q ∈ A.set X) : partSum C.S C.c n q ≤ divides q n := by
        by_cases hd : q ∣ n^2+1
        · rw [divides,ite_eq_left hd]
          exact C.bounded n hn q hq hd
        rw [partSum_zero _ _ hd,divides,ite_eq_right hd]
      exact (mul_le_mul_of_nonneg_left ((sum_le_sum hr).trans (A.count_markers hx (mem_Ioc.mp hn).2))
        (sfWeight_nonneg y X n)).trans
        ((mul_le_mul_of_nonneg_right (weight_le y X n) (by norm_num : (0:ℝ)≤15)).trans_eq (by norm_num))
    rw [ite_eq_right h]
    by_cases hg : goodInt y (n:ℤ)
    · have hsq : Squarefree (n^2+1) := by
        by_contra h'
        exact h (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hg,h'⟩)))
      apply mul_nonpos_of_nonneg_of_nonpos (sfWeight_nonneg y X n)
      refine sum_nonpos fun q hq => ?_
      by_cases hd : q ∣ n^2+1
      · apply C.negative n hn q hq hd hsq
        by_contra h'
        exact h (mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨hn,goodInt_even hg,hsq,h',q,hq,hd⟩)))
      exact (partSum_zero _ _ hd).le
    simp [sfWeight,hg]
  rw [A.obs_eq, rowSum]
  refine (sum_le_sum hu).trans ?_
  rw [← sum_filter, show {n ∈ Ioc X (2*X) | n ∈ T} = T by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hs h,
    sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le (bad y X) (A.candidates K X)) (by norm_num)

end Strip

namespace Strip

variable (A : Strip)

lemma admissible {y X : ℕ} {K δ : ℝ} (hx : 1 < X)
    (hc : ∀ q ∈ A.set X, q.Coprime (sfMod y)) (C : Certificate A K δ y X) :
    Admissible y X C.S (A.set X) C.c (fun _ => 1) := by
  constructor
  · intro m hm
    obtain ⟨h0,h1,h2,h3⟩ := C.valid m hm
    have hcard : 0 < m.divisors.card := card_pos.mpr ⟨m, Nat.mem_divisors.mpr ⟨dvd_refl _,h0.ne'⟩⟩
    exact ⟨h0,h1,h2,h3.trans (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m.divisors.card)))⟩
  intro q hq
  obtain ⟨hp,hl,hu⟩ := A.bounds hx hq
  exact ⟨hp,hl,hu,hc _ hq,by norm_num⟩

theorem positive_density {K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : ℕ, ∀ᶠ X : ℕ in atTop, Nonempty (Certificate A K δ y X)) :
    ∀ᶠ X : ℕ in atTop, (δ * A.limit / 4000) * X ≤ ((A.candidates K X).card:ℝ) := by
  have hp := mul_pos hδ A.limit_pos
  obtain ⟨y,hy⟩ := bad_bound (by positivity : 0 < δ*A.limit / 4000)
  filter_upwards [eventually_ge_atTop (5:ℕ), hy, A.coprime y, h y, A.lower,
    A.observed_average y (by positivity : 0 < δ*A.limit/4)] with X hx hb hc hC hL hO
  obtain ⟨C⟩ := hC
  have ht := total_pos (by omega : 0 < X)
  have he := (abs_le.mp (hO _ _ (A.admissible (by omega) hc C) C.norm)).1
  have hl := mul_le_mul C.main hL (half_pos A.limit_pos).le (hδ.le.trans C.main)
  have htotal : 1/2 * (X:ℝ) ≤ total X :=
    mul_le_mul_of_nonneg_right fixedIntegral_bounds.1 (Nat.cast_nonneg _)
  linarith only [he,hb,A.obs_limit hx C,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_left htotal hp.le,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) X)]

theorem pair_from_candidate {K : ℝ} (hk : 1323/1000 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ A.candidates K X, ∃ p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := by
  have hk' : (↑(1323:ℕ):ℝ) < K * (↑(1000:ℕ):ℝ) := by push_cast; linarith only [hk]
  filter_upwards [eventually_gt_atTop (1:ℕ), A.sizes,
    eventual_transfer (by decide : 0 < 1000) hk'] with X hx hqX ht
  intro n hn
  obtain ⟨hi,hev,hsq,hw,q,hq,hd⟩ := mem_filter.mp hn
  unfold SmallFactors at hw
  push Not at hw
  obtain ⟨p,hp,hpx⟩ := hw
  obtain ⟨hpr,⟨m,hm⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hqr := (A.bounds hx hq).1
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  have hlt : q < p := by
    have hq1 : (q:ℝ) ≤ (X:ℝ)^((1:ℝ)) := by
      rw [Real.rpow_one]
      exact_mod_cast (hqX q hq).1
    exact_mod_cast (hq1.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hx.le : (1:ℝ) ≤ X) (by linarith only [hk] : (1:ℝ) ≤ K))).trans_lt hpx
  have hqp : ¬ q ∣ p := fun h => ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp h).not_lt hlt
  have hqm : q ∣ m := (hqr.dvd_mul.mp (hm ▸ hd : q ∣ p*m)).resolve_left hqp
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun heq => by
    rw [heq, mul_zero] at hm
    exact Nat.succ_ne_zero _ hm
  exact ⟨p,m,q,h1,h2,hev,hpr,hqr.one_lt.trans_le (Nat.le_of_dvd hm0 hqm),hm,hsq,
    ht n p h2 hpx,hqr,hqm,h2.trans_lt (hqX q hq).2⟩

theorem above_fifth_of_weights {K δ : ℝ} (hk : 1323/1000 < K) (hδ : 0 < δ)
    (h : ∀ y : ℕ, ∀ᶠ X : ℕ in atTop, Nonempty (Certificate A K δ y X)) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((A.positive_density hδ h).and (A.pair_from_candidate hk))
  refine ⟨max 3 x, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hcard,ht⟩ := hx X ((le_max_right _ _).trans hX)
  have hx0 : 0 < X := by omega
  have hL := A.limit_pos
  have hpos : 0 < (A.candidates K X).card := by
    exact_mod_cast (show (0:ℝ) < (δ*A.limit/4000) * X by positivity).trans_le hcard
  obtain ⟨n, hn⟩ := card_pos.mp hpos
  exact ⟨n,ht n hn⟩

end Strip

namespace Profile

abbrev Parts := Finset ℕ

def size (X : ℕ) (T : Parts) := ∑ p ∈ T, score X p
def mon (w : ℕ → ℝ) (T : Parts) := ∏ p ∈ T, w p
def level : ℝ := 999999/1000000
def short (X : ℕ) (d : ℝ) (U : Parts) := U.powerset.filter fun T => size X T ≤ d
def row (X : ℕ) (N : ℝ) (g : Parts → ℝ) (T : Parts) :=
  (N - size X T) * g T - ∑ p ∈ T, g (T.erase p)
def term (X : ℕ) (w : ℕ → ℝ) (d : ℝ) (U T : Parts) :=
  ∑ p ∈ (U \ T).filter (fun p => score X p ≤ d - size X T), w p

lemma size_nn (X : ℕ) (T : Parts) : 0 ≤ size X T :=
  sum_nonneg fun p _ => score_nn X p

lemma size_le {X : ℕ} {T U : Parts} (h : T ⊆ U) : size X T ≤ size X U :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => score_nn X p

lemma short_mem {X : ℕ} {d : ℝ} {U T : Parts} :
    T ∈ short X d U ↔ T ⊆ U ∧ size X T ≤ d := by
  simp only [short, mem_filter, mem_powerset]

lemma mon_nn {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (s : Parts) : 0 ≤ mon w s :=
  prod_nonneg fun p _ => hw p

lemma mon_total {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (s : Parts) :
    (∑ T ∈ s.powerset, mon w T) ≤ Real.exp (∑ p ∈ s, w p) := by
  simpa only [prod_one_add, mon] using Real.prod_one_add_le_exp_sum s hw

lemma inc_with (X : ℕ) (w : ℕ → ℝ) (d : ℝ) (U : Parts) (g : Parts → ℝ) (v : ℕ → ℝ) :
    (∑ S ∈ short X d U, mon w S * ∑ p ∈ S, g (S.erase p) * v p) =
      ∑ T ∈ short X d U, mon w T * g T * term X (fun p => w p * v p) d U T := by
  let L := short X d U
  let R (T : Parts) := (U \ T).filter fun p => score X p ≤ d - size X T
  let i (a : Σ _ : Parts, ℕ) : Σ _ : Parts, ℕ := ⟨a.1.erase a.2,a.2⟩
  let j (a : Σ _ : Parts, ℕ) : Σ _ : Parts, ℕ := ⟨insert a.2 a.1,a.2⟩
  change (∑ S ∈ L, mon w S * ∑ p ∈ S, g (S.erase p) * v p) =
    ∑ T ∈ L, mon w T * g T * ∑ p ∈ R T, w p * v p
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' i j
  · rintro ⟨S,p⟩ h
    obtain ⟨hS,hp⟩ := mem_sigma.mp h
    obtain ⟨hs,hd⟩ := short_mem.mp hS
    have hs' : S.erase p ⊆ S := erase_subset _ _
    have he : size X (S.erase p) + score X p = size X S := sum_erase_add _ _ hp
    exact mem_sigma.mpr ⟨short_mem.mpr ⟨hs'.trans hs, (size_le hs').trans hd⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hp, notMem_erase _ _⟩, le_sub_iff_add_le'.mpr (he.le.trans hd)⟩⟩
  · rintro ⟨T,p⟩ h
    obtain ⟨hT,hp⟩ := mem_sigma.mp h
    obtain ⟨hmem,hle⟩ := mem_filter.mp hp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hmem
    have he : size X (insert p T) = score X p + size X T := sum_insert hn
    exact mem_sigma.mpr ⟨short_mem.mpr ⟨insert_subset hu (short_mem.mp hT).1,
      he.trans_le (le_sub_iff_add_le.mp hle)⟩, mem_insert_self _ _⟩
  · rintro ⟨S,p⟩ h
    have hp : p ∈ S := (mem_sigma.mp h).2
    simp only [i, j, insert_erase hp]
  · rintro ⟨T,p⟩ h
    have hp : p ∉ T := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
    simp only [i, j, erase_insert hp]
  · rintro ⟨S,p⟩ h
    have hp : p ∈ S := (mem_sigma.mp h).2
    change mon w S * (g (S.erase p) * v p) = mon w (S.erase p) * g (S.erase p) * (w p * v p)
    have hm : mon w (S.erase p) * w p = mon w S := prod_erase_mul _ _ hp
    rw [← hm]
    ring

lemma inc (X : ℕ) (w : ℕ → ℝ) (d : ℝ) (U : Parts) (g : Parts → ℝ) :
    (∑ S ∈ short X d U, mon w S * ∑ p ∈ S, g (S.erase p)) =
      ∑ T ∈ short X d U, mon w T * g T * term X w d U T := by
  simpa only [mul_one] using inc_with X w d U g (fun _ => 1)

theorem identity (X : ℕ) (w : ℕ → ℝ) (d N : ℝ) (U : Parts) (g : Parts → ℝ) :
    (∑ T ∈ short X d U, mon w T * row X N g T) =
      ∑ T ∈ short X d U, mon w T * g T * (N - size X T - term X w d U T) := by
  simp only [row, mul_sub, sum_sub_distrib, inc]
  apply congrArg (· - ∑ T ∈ short X d U, mon w T * g T * term X w d U T)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma complete (X : ℕ) (N : ℝ) (U : Parts) (g : Parts → ℝ) :
    (∑ T ∈ U.powerset, mon (score X) T * row X N g T) =
      (∑ T ∈ U.powerset, mon (score X) T * g T) * (N - size X U) := by
  have hu : short X (size X U) U = U.powerset := by
    exact filter_true_of_mem (fun _ ht => size_le (mem_powerset.mp ht))
  have hh := identity X (score X) (size X U) N U g
  rw [hu] at hh
  rw [hh, sum_mul]
  apply sum_congr rfl
  intro T hT
  have hs := mem_powerset.mp hT
  have he : ((U \ T).filter fun p => score X p ≤ size X U - size X T) = U \ T := by
    apply filter_true_of_mem
    intro p hp
    have hm := mem_sdiff.mp hp
    have hi := size_le (X := X) (insert_subset hm.1 hs)
    rw [size, sum_insert hm.2] at hi
    exact le_sub_iff_add_le.mpr hi
  unfold term
  rw [he]
  have hz : (∑ p ∈ U \ T, score X p) + size X T = size X U := sum_sdiff hs
  congr 1
  linarith only [hz]

end Profile

namespace Profile

open GoldbachRoughFifth.AnalyticInput.WeightedTorusJets.Mertens in
theorem log_mertens : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(∑ p ∈ N.primesLE, Real.log (p:ℝ) * dens p) - Real.log N| ≤ C := by
  obtain ⟨C, _, hplain⟩ := prime_log_div_bounded_error
  let D := (2 + 16 * (Real.log 4 + 4)) / chiFourModelConstant
  refine ⟨C + (D + E₁), fun N hN => ?_⟩
  have hbase := hplain (N:ℝ) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hbase
  have he : (∑ p ∈ N.primesLE, Real.log (p:ℝ) * dens p) =
      (∑ p ∈ N.primesLE, Real.log (p : ℝ) / (p : ℝ)) +
      ∑ p ∈ N.primesLE, (chiFour p : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hc : (rho p : ℝ) = 1 + (chiFour p : ℝ) := by
      exact_mod_cast rho_prime_eq_character (Nat.mem_primesLE.mp hp).2
    rw [dens,hc]
    ring
  rw [he, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hbase (chiFour_mertens_prime_log_bound N hN))

def wt (X p : ℕ) := score X p * dens p
lemma wt_nn (X p : ℕ) : 0 ≤ wt X p := mul_nonneg (score_nn X p) (dens_nn p)

def pool (z X : ℕ) : Parts := (X^3).primesLE.filter fun p => z < p

lemma pool_mem {z X p : ℕ} :
    p ∈ pool z X ↔ p.Prime ∧ z < p ∧ p ≤ X^3 := by
  simp only [pool, mem_filter, Nat.mem_primesLE]
  tauto

lemma log_event (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C ≤ ε * Real.log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (C/ε)] with X h
  rw [mul_comm]
  exact (div_le_iff₀ hε).mp h

lemma score_le {p X : ℕ} (hp : 0 < p) (hx : 1 < X) (r : ℝ) :
    score X p ≤ r ↔ p ≤ ⌊(X:ℝ)^r⌋₊ := by
  have hx1 : (1:ℝ) < X := by exact_mod_cast hx
  have hxp := zero_lt_one.trans hx1
  rw [score, div_le_iff₀ (Real.log_pos hx1), Nat.le_floor_iff (by positivity),
    ← Real.log_rpow hxp]
  exact Real.log_le_log_iff (by exact_mod_cast hp) (by positivity)

lemma fixed_small (P : Parts) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, size X P ≤ ε := by
  filter_upwards [eventually_gt_atTop (1:ℕ), log_event (∑ p ∈ P, Real.log p) hε] with X hx h
  simpa only [size, score, ← sum_div, div_le_iff₀ (Real.log_pos
    (by exact_mod_cast hx : (1:ℝ)<X))] using h

lemma fixed_wt (P : Parts) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ P, wt X p) ≤ ε := by
  filter_upwards [eventually_gt_atTop (1:ℕ), log_event (∑ p ∈ P, Real.log p * dens p) hε]
    with X hx h
  simp only [wt, score, div_mul_eq_mul_div, ← sum_div]
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hx : (1:ℝ)<X))).mpr h

theorem raw_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
      |(∑ p ∈ (⌊(X:ℝ)^r⌋₊:ℕ).primesLE, wt X p) - r| ≤ ε := by
  obtain ⟨C,hc⟩ := log_mertens
  filter_upwards [eventually_gt_atTop (1:ℕ), log_event (C + Real.log 2) hε] with X hx h
  intro r hr
  have hx1 : (1:ℝ) < X := by exact_mod_cast hx
  have hxp := zero_lt_one.trans hx1
  let m := ⌊(X:ℝ)^r⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx1.le hr)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := zero_lt_one.trans_le hm'
  have hU : Real.log m ≤ r*Real.log X := by
    rw [← Real.log_rpow hxp]
    exact Real.log_le_log hp (Nat.floor_le (by positivity))
  have hL : r*Real.log X ≤ Real.log m + Real.log 2 := by
    rw [← Real.log_rpow hxp, ← Real.log_mul hp.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    have hh : (X:ℝ)^r < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hh,hm']
  have he := abs_le.mp (hc m hm)
  change |(∑ p ∈ m.primesLE, wt X p) - r| ≤ ε
  simp only [wt, score, div_mul_eq_mul_div, ← sum_div]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (Real.log_pos hx1), div_le_iff₀ (Real.log_pos hx1)]
  constructor <;> linarith only [he.1,he.2,h,hU,hL,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem vanishing (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T ⊆ pool z X, size X T ≤ 1 → (∑ p ∈ T, wt X p) ≤ ε := by
  obtain ⟨L,hL⟩ := exists_nat_ge (4/ε)
  have hε' := (div_le_iff₀ hε).mp hL
  filter_upwards [fixed_wt L.primesLE (half_pos hε)] with X h
  intro T ht hs
  have hg (p : ℕ) (hp : p ∈ T) :
      wt X p ≤ (if p ∈ L.primesLE then wt X p else 0) + score X p * (ε/2) := by
    have hpr := (pool_mem.mp (ht hp)).1
    split
    · exact le_add_of_nonneg_right (mul_nonneg (score_nn X p) (half_pos hε).le)
    next hh =>
      rw [zero_add]
      have hpl : (L : ℝ) ≤ p := by
        have hpL : L < p := lt_of_not_ge fun hle => hh (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
        exact_mod_cast hpL.le
      have hD : dens p ≤ ε/2 := by
        rw [dens, div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
        have hρ : (rho p:ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpr
        linarith only [hρ, hε',mul_le_mul_of_nonneg_right hpl hε.le]
      exact mul_le_mul_of_nonneg_left hD (score_nn _ _)
  refine (sum_le_sum hg).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_mul]
  have hl := sum_le_sum_of_subset_of_nonneg (f := wt X)
    (show T.filter (fun p => p ∈ L.primesLE) ⊆ L.primesLE from fun _ hp => (mem_filter.mp hp).2)
    (fun p _ _ => wt_nn X p)
  change _ + size X T * (ε / 2) ≤ ε
  linarith only [hl,h,mul_le_mul_of_nonneg_right hs hε.le]

end Profile

namespace Profile

lemma pool_total (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∑ T ∈ (pool z X).powerset, mon (wt X) T) ≤ Real.exp 4 := by
  filter_upwards [raw_mass (by norm_num : (0:ℝ) < 1)] with X h
  have he := (abs_le.mp (h 3 (by norm_num))).2
  rw [show (X:ℝ) ^ (3:ℝ) = (X:ℝ) ^ (3:ℕ) from by
    rw [← Real.rpow_natCast]; norm_num, ← Nat.cast_pow, Nat.floor_natCast] at he
  refine (mon_total (wt_nn X) _).trans (Real.exp_le_exp.mpr ?_)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => wt_nn X p)).trans
    (by linarith only [he] : (∑ p ∈ (X^3).primesLE, wt X p) ≤ 4)

lemma union_le (X : ℕ) (S T : Parts) :
    (∑ p ∈ S ∪ T, wt X p) ≤ (∑ p ∈ S, wt X p) + ∑ p ∈ T, wt X p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => wt_nn _ _)

theorem extend_mass (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T ∈ short X level (pool z X),
      |term X (wt X) level (pool z X) T - (level - size X T)| ≤ ε := by
  have he := (by positivity : 0 < ε/3)
  filter_upwards [eventually_gt_atTop (1:ℕ), raw_mass he, fixed_wt z.primesLE he,
    vanishing z he] with X hx hm hsmall hh
  intro T hT
  obtain ⟨hsub, ht⟩ := short_mem.mp hT
  let r := level - size X T
  have hr : 0 ≤ r := sub_nonneg.mpr ht
  have hr3 : r ≤ 3 := by unfold r level; linarith only [size_nn X T]
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  let M := (⌊(X:ℝ)^r⌋₊:ℕ).primesLE
  let S := (pool z X \ T).filter fun p => score X p ≤ r
  have hsm : S ⊆ M := by
    intro p hp
    obtain ⟨hg,hle⟩ := mem_filter.mp hp
    have hpr := (pool_mem.mp (mem_sdiff.mp hg).1).1
    exact Nat.mem_primesLE.mpr ⟨(score_le hpr.pos hx r).mp hle,hpr⟩
  have hms : M ⊆ S ∪ z.primesLE ∪ T := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p ∈ T
    · exact mem_union_right _ h
    apply mem_union_left
    rcases le_or_gt p z with hu|hu
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hu,hpr⟩)
    have hpr3 : p ≤ X^3 := by
      have hv := (Nat.cast_le.mpr hle).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 hr3))
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hv
      exact_mod_cast hv
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨pool_mem.mpr
      ⟨hpr,hu,hpr3⟩,h⟩,(score_le hpr.pos hx r).mpr hle⟩)
  have hmain : |(∑ p ∈ M, wt X p) - r| ≤ ε/3 := hm r hr
  have hbig := hh T hsub (ht.trans (by norm_num [level]))
  have hlow := sum_le_sum_of_subset_of_nonneg hms (fun p _ _ => wt_nn X p)
  have hhigh := sum_le_sum_of_subset_of_nonneg hsm (fun p _ _ => wt_nn X p)
  change |(∑ p ∈ S, wt X p) - r| ≤ ε
  rw [abs_le] at hmain ⊢
  constructor <;> linarith only [hmain.1,hmain.2,hsmall,hbig,hlow,hhigh,
    union_le X S z.primesLE, union_le X (S ∪ z.primesLE) T,hε]

def model (z X : ℕ) (g : Parts → ℝ) :=
  ∑ T ∈ short X level (pool z X), mon (wt X) T * g T

lemma model_bound {z X : ℕ} {g : Parts → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (ht : (∑ T ∈ (pool z X).powerset, mon (wt X) T) ≤ Real.exp 4)
    (hg : ∀ T ∈ short X level (pool z X), |g T| ≤ B) :
    (∑ T ∈ short X level (pool z X), |mon (wt X) T * g T|) ≤ Real.exp 4 * B := by
  have hu := sum_le_sum_of_subset_of_nonneg (f := mon (wt X))
    (show short X level (pool z X) ⊆ (pool z X).powerset from filter_subset _ _)
    (fun T _ _ => mon_nn (wt_nn X) T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu.trans ht) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro T hT
  rw [abs_mul, abs_of_nonneg (mon_nn (wt_nn X) T)]
  exact mul_le_mul_of_nonneg_left (hg T hT) (mon_nn (wt_nn X) T)

theorem mean_identity (z : ℕ) {B ε : ℝ} (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℝ, ∀ g : Parts → ℝ,
      (∀ T ∈ short X level (pool z X), |g T| ≤ B) →
      |model z X (row X N g) - model z X g * (N - level)| ≤ ε := by
  let e := ε / (Real.exp 4 * B)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [extend_mass z he, pool_total z] with X h ht
  intro N g hg
  have hl := mul_le_mul_of_nonneg_right (model_bound hb.le ht hg) he.le
  have heq : Real.exp 4 * B * e = ε := by unfold e; field_simp
  rw [heq,sum_mul] at hl
  rw [model,model,identity,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hl)
  intro T hT
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show N - size X T - term X (wt X) level (pool z X) T - (N - level) =
    -(term X (wt X) level (pool z X) T - (level - size X T)) by ring, abs_neg]
  exact h T hT

end Profile

namespace Profile

def num (T : Parts) := ∏ p ∈ T, p

lemma num_pos {T : Parts} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < num T :=
  prod_pos fun p h => (hp p h).pos

lemma num_factors {T : Parts} (hp : ∀ p ∈ T, Nat.Prime p) :
    (num T).primeFactors = T := Nat.primeFactors_prod hp

lemma num_score {T : Parts} (X : ℕ) (hp : ∀ p ∈ T, Nat.Prime p) :
    score X (num T) = size X T := by
  have h (p : ℕ) (h : p ∈ T) : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p h).ne_zero
  rw [score, num, Nat.cast_prod, Real.log_prod h, sum_div]
  rfl

lemma num_density {T : Parts} (hp : ∀ p ∈ T, Nat.Prime p) :
    dens (num T) = ∏ p ∈ T, dens p := by
  induction T using Finset.induction_on with
  | empty => simp only [num, prod_empty, dens, rho_one, Nat.cast_one, one_div, inv_one]
  | @insert p T hn ih =>
    have hr : ∀ q ∈ T, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hpr := hp p (mem_insert_self p T)
    have hc : p.Coprime (num T) := by
      rw [hpr.coprime_iff_not_dvd]
      intro hd
      have hg := Nat.mem_primeFactors.mpr ⟨hpr,hd,(num_pos hr).ne'⟩
      rw [num_factors hr] at hg
      exact hn hg
    have hnum : num (insert p T) = p * num T := prod_insert hn
    rw [hnum,prod_insert hn,← ih hr,dens,dens,dens,rho_mul hpr.pos (num_pos hr) hc,
      Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

lemma num_dvd {T : Parts} {m : ℕ} (hp : ∀ p ∈ T, Nat.Prime p) (hm : 0 < m) :
    num T ∣ m ↔ T ⊆ m.primeFactors := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · simpa only [num_factors hp] using Nat.primeFactors_mono h hm.ne'
  exact (prod_dvd_prod_of_subset T _ (fun x => x) h).trans (Nat.prod_primeFactors_dvd m)

lemma num_inj {z X : ℕ} :
    Set.InjOn num ↑(short X level (pool z X)) := by
  intro T hT S hS he
  have ht := num_factors fun p hp => (pool_mem.mp ((short_mem.mp hT).1 hp)).1
  have hs := num_factors fun p hp => (pool_mem.mp ((short_mem.mp hS).1 hp)).1
  rw [← ht,←hs,he]

def support (z X : ℕ) := (short X level (pool z X)).image num
def coefficient (X : ℕ) (g : Parts → ℝ) (m : ℕ) :=
  mon (score X) m.primeFactors * g m.primeFactors

lemma coefficient_eq {T : Parts} (X : ℕ) (g : Parts → ℝ) (hp : ∀ p ∈ T, Nat.Prime p) :
    coefficient X g (num T) * dens (num T) = mon (wt X) T * g T := by
  unfold coefficient
  rw [num_factors hp,num_density hp]
  unfold mon wt
  rw [prod_mul_distrib]
  ring

theorem mass_exact (z X : ℕ) (g : Parts → ℝ) :
    massNorm (support z X) (coefficient X g) = model z X g := by
  rw [massNorm,support,sum_image num_inj,model]
  exact sum_congr rfl fun T h => coefficient_eq X g
    (fun p hp => (pool_mem.mp ((short_mem.mp h).1 hp)).1)

theorem norm_exact (z X : ℕ) (g : Parts → ℝ) :
    normWeight (support z X) (coefficient X g) =
    ∑ T ∈ short X level (pool z X), |mon (wt X) T * g T| := by
  rw [normWeight,support,sum_image num_inj]
  apply sum_congr rfl
  intro T h
  rw [← coefficient_eq X g (fun p hp => (pool_mem.mp ((short_mem.mp h).1 hp)).1),
    abs_mul,abs_of_nonneg (dens_nn _)]

lemma support_ok {z y X m : ℕ} (hz : sfMod y ≤ z) (hx : 1 < X)
    (hm : m ∈ support z X) : 0 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ level ∧ m.Coprime (sfMod y) := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hm
  obtain ⟨hU,hs⟩ := short_mem.mp hT
  have hp : ∀ p ∈ T, Nat.Prime p := fun _ h => (pool_mem.mp (hU h)).1
  rw [← num_score X hp,score_le (num_pos hp) hx] at hs
  refine ⟨num_pos hp, (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity)), ?_⟩
  apply Nat.Coprime.prod_left
  intro p h
  exact (hp p h).coprime_iff_not_dvd.mpr fun hd =>
    (hz.trans_lt (pool_mem.mp (hU h)).2.1).not_ge (Nat.le_of_dvd (sfMod_pos _) hd)

lemma coefficient_le {z X m : ℕ} {g : Parts → ℝ} {B : ℝ}
    (hg : ∀ T ∈ short X level (pool z X), |g T| ≤ B)
    (hm : m ∈ support z X) : |coefficient X g m| ≤ B := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hm
  have hp : ∀ p ∈ T, Nat.Prime p := fun _ h => (pool_mem.mp ((short_mem.mp hT).1 h)).1
  have he : mon (score X) T ≤ 1 := by
    refine le_trans (b := ∏ _i ∈ T, (1:ℝ)) (Finset.prod_le_prod₀ (fun i _ => score_nn X i) ?_) (by simp)
    intro i hi
    have hh : score X i ≤ size X T := single_le_sum (f := score X) (fun p _ => score_nn X p) hi
    exact hh.trans ((short_mem.mp hT).2.trans (by norm_num [level]))
  rw [coefficient,num_factors hp,abs_mul,abs_of_nonneg (mon_nn (score_nn X) T)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hg T hT)

end Profile

namespace Profile

def actual (z X m : ℕ) := m.primeFactors ∩ pool z X

lemma actual_sub (z X m : ℕ) : actual z X m ⊆ pool z X := inter_subset_right

lemma actual_sum {q m n : ℕ} (hq : 0 < q) (hm : 0 < m) (he : n^2+1 = q*m)
    (z X : ℕ) (g : Parts → ℝ) :
    partSum (support z X) (coefficient X g) n q =
      ∑ T ∈ short X level (actual z X m), mon (score X) T * g T := by
  rw [partSum,support,sum_image num_inj]
  let U := short X level (pool z X)
  have h1 : short X level (actual z X m) = U.filter (fun T => T ⊆ m.primeFactors) := by
    ext T
    simp only [U,mem_filter,short_mem,actual,subset_inter_iff]
    tauto
  rw [h1,sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have hp : ∀ p ∈ T, Nat.Prime p := fun _ h => (pool_mem.mp ((short_mem.mp hT).1 h)).1
  rw [coefficient,num_factors hp,divides,he,mul_comm (num T) q]
  simp only [Nat.mul_dvd_mul_iff_left hq,num_dvd hp hm,mul_ite,mul_one,mul_zero]

lemma value_bound {X n : ℕ} (hx : 5 ≤ X) (hn : n ≤ 2*X) :
    n^2+1 ≤ 5*X^2 ∧ 5*X^2 ≤ X^3 := by
  have ht : 1 ≤ X^2 := one_le_pow₀ (by omega)
  constructor
  · nlinarith only [Nat.pow_le_pow_left hn 2,ht]
  exact (Nat.mul_le_mul_right (X^2) hx).trans_eq (by ring)

lemma actual_le {m X : ℕ} (z : ℕ) (hx : 1 < X) (hm : 0 < m) (hu : m ≤ X^3) :
    size X (actual z X m) ≤ 3 := by
  have hs : actual z X m ⊆ m.primeFactors := inter_subset_left
  refine (size_le hs).trans ?_
  simp only [size,score,← sum_div]
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < X))]
  refine (log_sum_le m).trans ((Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hu : (m:ℝ) ≤ (X:ℝ)^3)).trans_eq ?_)
  rw [Real.log_pow]
  norm_num

lemma actual_small {X z m n q : ℕ} {K : ℝ} (hx : 1 < X) (he : n^2+1 = q*m)
    (h : SmallFactors X n K) :
    ∀ p ∈ actual z X m, score X p ≤ K := by
  intro p hp
  have hdiv : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
  have hm := Nat.primeFactors_mono hdiv (by positivity) (mem_inter.mp hp).1
  rw [score_le (Nat.mem_primeFactors.mp hm).1.pos hx]
  exact Nat.le_floor (h p hm)

theorem actual_size (A : Strip) (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ,
      n^2+1 = q*m → Squarefree (n^2+1) →
        2 - A.b - ε ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ 2 - A.a + ε := by
  filter_upwards [eventually_ge_atTop (5:ℕ), fixed_small z.primesLE hε,
    log_event (Real.log 5) hε] with X hx hz hl
  intro n hn q hq m he hsf
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  obtain ⟨hp,ha,hb⟩ := mem_primes hq
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at he; omega
  have hdiv : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
  have hu := value_bound hx h2
  have hmX := (Nat.le_of_dvd (by positivity) hdiv).trans (hu.1.trans hu.2)
  have hs : Squarefree m := hsf.squarefree_of_dvd hdiv
  have hx1 : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hxp := zero_lt_one.trans hx1
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hlX := Real.log_pos hx1
  have hlog : Real.log q + Real.log m = Real.log ((n^2+1:ℕ):ℝ) := by
    rw [he,Nat.cast_mul,Real.log_mul hq0.ne' (by positivity)]
  have hlo : 2 * Real.log X ≤ Real.log ((n^2+1:ℕ):ℝ) := by
    have h0 := Real.log_le_log (by positivity : (0:ℝ) < (X:ℝ)^2)
      (by exact_mod_cast (Nat.pow_le_pow_left h1.le 2).trans (Nat.le_succ _) :
        (X:ℝ)^2 ≤ ((n^2+1:ℕ):ℝ))
    rw [Real.log_pow] at h0
    norm_num at h0 ⊢
    exact h0
  have hhi : Real.log ((n^2+1:ℕ):ℝ) ≤ Real.log 5 + 2 * Real.log X := by
    have h0 := Real.log_le_log (by positivity : (0:ℝ) < ((n^2+1:ℕ):ℝ))
      (by exact_mod_cast hu.1 : ((n^2+1:ℕ):ℝ) ≤ 5*(X:ℝ)^2)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h0
    norm_num at h0 ⊢
    exact h0
  have ha' := Real.log_le_log (by positivity) ha.le
  have hb' := Real.log_le_log hq0 hb
  rw [Real.log_rpow hxp] at ha' hb'
  have hprod : size X m.primeFactors = score X m := by
    have hf := num_score X (T := m.primeFactors) (fun _ h => (Nat.mem_primeFactors.mp h).1)
    rw [num, Nat.prod_primeFactors_of_squarefree hs] at hf
    exact hf.symm
  have hlo' : 2 - A.b ≤ size X m.primeFactors := by
    rw [hprod, score,le_div_iff₀ hlX]
    linarith only [hlo,hlog,hb']
  have hhi' : size X m.primeFactors ≤ 2 - A.a + ε := by
    rw [hprod,score,div_le_iff₀ hlX]
    linarith only [hhi,hlog,ha',hl]
  have hsub : m.primeFactors ⊆ actual z X m ∪ z.primesLE := by
    intro p hp'
    obtain ⟨hP,hD,_⟩ := Nat.mem_primeFactors.mp hp'
    rcases lt_or_ge z p with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hp',pool_mem.mpr
        ⟨hP,h,(Nat.le_of_dvd hm hD).trans hmX⟩⟩)
    exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h,hP⟩)
  have hs' := size_le (X := X) hsub
  have hpair : size X (actual z X m ∪ z.primesLE) ≤
      size X (actual z X m) + size X z.primesLE := by
    unfold size
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => score_nn _ _)
  exact ⟨by linarith only [hlo',hs',hpair,hz],
    (size_le (show actual z X m ⊆ m.primeFactors from inter_subset_left)).trans hhi'⟩

end Profile

namespace Profile

def adjustedRow (X : ℕ) (N κ : ℝ) (g : Parts → ℝ) (T : Parts) :=
  row X N g T - κ * |g T|

lemma row_lower {X : ℕ} {N κ M : ℝ} (g : Parts → ℝ) (T : Parts)
    (h : |N-M| ≤ κ) :
    adjustedRow X N κ g T ≤ row X M g T := by
  have hh := (le_abs_self ((N-M)*g T)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h (abs_nonneg (g T))))
  unfold adjustedRow row
  linarith only [hh]

theorem complete_ineq {P : Parts} {X : ℕ} {N κ : ℝ}
    (g : Parts → ℝ) (h : |N-size X P| ≤ κ)
    (hl : ∀ T ⊆ P, level < size X T → 0 ≤ row X (size X P) g T) :
    (∑ T ∈ short X level P, mon (score X) T * adjustedRow X N κ g T) ≤ 0 := by
  have h0 := complete X (size X P) P g
  rw [sub_self,mul_zero] at h0
  refine le_trans ?_ h0.le
  refine le_trans (sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_left (row_lower g T h) (mon_nn (score_nn X) T)) ?_
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro T ht hT
  have hs := mem_powerset.mp ht
  have hd : level < size X T := lt_of_not_ge fun hle => hT (short_mem.mpr ⟨hs,hle⟩)
  exact mul_nonneg (mon_nn (score_nn X) T) (hl T hs hd)

lemma score_bound {P : Parts} {X : ℕ} {B : ℝ} {f : Parts → ℝ}
    (hb : 0 ≤ B) (hs : size X P ≤ 3) (hf : ∀ T ∈ short X level P, |f T| ≤ B) :
    (∑ T ∈ short X level P, mon (score X) T * f T) ≤ Real.exp 4 * B := by
  have hl := sum_le_sum_of_subset_of_nonneg (f := mon (score X))
    (show short X level P ⊆ P.powerset from filter_subset _ _)
    (fun T _ _ => mon_nn (score_nn X) T)
  have he := (mon_total (score_nn X) P).trans
    (Real.exp_le_exp.mpr (show size X P ≤ 4 by linarith only [hs]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl.trans he) hb)
  rw [sum_mul]
  exact sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf T hT)) (mon_nn (score_nn X) T)

theorem adjusted_mean {B κ δ N : ℝ} (z : ℕ) (hb : 0 < B) (hk : 0 ≤ κ)
    (hδ : 0 < δ) (hN : level < N) (hκ : κ * (Real.exp 4 * B) ≤ δ * (N - level) / 4) :
    ∀ᶠ X : ℕ in atTop, ∀ g : Parts → ℝ,
      (∀ T ∈ short X level (pool z X), |g T| ≤ B) → δ ≤ model z X g →
      δ * (N - level) / 2 ≤ model z X (adjustedRow X N κ g) := by
  have hgap := sub_pos.mpr hN
  filter_upwards [mean_identity z hb (by positivity : 0 < δ * (N - level) / 4), pool_total z]
    with X h ht
  intro g hg hm
  have he := (abs_le.mp (h N g hg)).1
  have hr := model_bound hb.le ht hg
  simp_rw [abs_mul,abs_of_nonneg (mon_nn (wt_nn X) _)] at hr
  have hid : model z X (adjustedRow X N κ g) = model z X (row X N g) -
      κ * ∑ T ∈ short X level (pool z X), mon (wt X) T * |g T| := by
    simp only [model, adjustedRow, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [hid]
  linarith only [he,hκ,mul_le_mul_of_nonneg_left hr hk,mul_le_mul_of_nonneg_right hm hgap.le]

structure Good (z X : ℕ) (N κ B δ K : ℝ) (g : Parts → ℝ) : Prop where
  bounded : ∀ T ∈ short X level (pool z X), |g T| ≤ B
  cost : ∀ T ∈ short X level (pool z X), |adjustedRow X N κ g T| ≤ B
  profit : δ ≤ model z X g
  exterior : ∀ M : ℝ, |N-M| ≤ κ → ∀ T ⊆ pool z X,
    level < size X T → size X T ≤ M → (∀ p ∈ T, score X p ≤ K) → 0 ≤ row X M g T

def bound (B : ℝ) := Real.exp 4 * B

def normalize (B : ℝ) (f : Parts → ℝ) (T : Parts) := f T / bound B

theorem normalized {z X : ℕ} {B : ℝ} {f : Parts → ℝ} (hb : 0 < B)
    (hf : ∀ T ∈ short X level (pool z X), |f T| ≤ B) :
    ∀ T ∈ short X level (pool z X), |normalize B f T| ≤ 1 := by
  intro T h
  have he : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  rw [normalize,abs_div,abs_of_pos (show 0 < bound B from mul_pos (Real.exp_pos _) hb),
    div_le_one (show 0 < bound B from mul_pos (Real.exp_pos _) hb)]
  exact (hf T h).trans (le_mul_of_one_le_left hb.le he)

theorem normalized_norm {z X : ℕ} {B : ℝ} {f : Parts → ℝ} (hb : 0 < B)
    (ht : (∑ T ∈ (pool z X).powerset, mon (wt X) T) ≤ Real.exp 4)
    (hf : ∀ T ∈ short X level (pool z X), |f T| ≤ B) :
    normWeight (support z X) (coefficient X (normalize B f)) ≤ 1 := by
  have hp : 0 < bound B := mul_pos (Real.exp_pos 4) hb
  rw [norm_exact]
  simp only [normalize, ← mul_div_assoc, abs_div, abs_of_pos hp, ← sum_div]
  rw [div_le_one hp]
  exact model_bound hb.le ht hf

lemma normalized_mean (z X : ℕ) (B : ℝ) (f : Parts → ℝ) :
    massNorm (support z X) (coefficient X (normalize B f)) =
    model z X f / bound B := by
  simp only [mass_exact, model, normalize, ← mul_div_assoc, ← sum_div]

end Profile

namespace Profile

lemma normalized_sum {q m n : ℕ} (hq : 0 < q) (hm : 0 < m) (he : n^2+1 = q*m)
    (z X : ℕ) (B : ℝ) (f : Parts → ℝ) :
    partSum (support z X) (coefficient X (normalize B f)) n q =
      (∑ T ∈ short X level (actual z X m), mon (score X) T * f T) / bound B := by
  rw [actual_sum hq hm he]
  simp only [normalize, ← mul_div_assoc, ← sum_div]

theorem certificate (A : Strip) {N κ B δ K : ℝ} (hb : 0 < B) (hδ : 0 < δ)
    (hN : level < N) (hk : 0 < κ)
    (hκ : κ * (Real.exp 4 * B) ≤ δ * (N - level) / 4)
    (h1 : N - κ/2 ≤ 2 - A.b) (h2 : 2 - A.a ≤ N + κ/2)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ g, Good z X N κ B δ K g) (y : ℕ) :
    ∀ᶠ X : ℕ in atTop, Nonempty
      (Certificate A K (δ * (N - level) / 2 / bound B) y X) := by
  let z := sfMod y
  have hp : 0 < bound B := mul_pos (Real.exp_pos 4) hb
  filter_upwards [eventually_ge_atTop (5:ℕ), h z, actual_size A z (half_pos hk),
    adjusted_mean z hb hk.le hδ hN hκ, pool_total z] with X hx hg hat hm ht
  obtain ⟨g,hg⟩ := hg
  let f := adjustedRow X N κ g
  have hx1 : 1 < X := by omega
  refine ⟨⟨support z X, coefficient X (normalize B f), ?_, normalized_norm hb ht hg.cost,
    ?_, ?_, ?_⟩⟩
  · intro m hm'
    obtain ⟨h0,hu,hc⟩ := support_ok (le_refl (sfMod y)) hx1 hm'
    exact ⟨h0,hu,hc,coefficient_le (normalized hb hg.cost) hm'⟩
  · rw [normalized_mean]
    exact div_le_div_of_nonneg_right (hm g hg.bounded hg.profit) hp.le
  · intro n hn q hq hd
    obtain ⟨m,he⟩ := hd
    have hq0 := (A.bounds hx1 hq).1.pos
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
    have hd' : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
    have hu := value_bound hx (mem_Ioc.mp hn).2
    have hl := (Nat.le_of_dvd (by positivity) hd').trans (hu.1.trans hu.2)
    rw [normalized_sum hq0 hm0 he,div_le_one hp]
    exact score_bound hb.le (actual_le z hx1 hm0 hl) (fun T hT =>
      hg.cost T (short_mem.mpr ⟨(short_mem.mp hT).1.trans (actual_sub z X m),(short_mem.mp hT).2⟩))
  · intro n hn q hq hd hs hsmall
    obtain ⟨m,he⟩ := hd
    have hq0 := (A.bounds hx1 hq).1.pos
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
    rw [normalized_sum hq0 hm0 he]
    have ha := hat n hn q hq m he hs
    have hclose : |N - size X (actual z X m)| ≤ κ := by
      rw [abs_le]
      constructor <;> linarith only [h1,h2,ha.1,ha.2]
    apply div_nonpos_of_nonpos_of_nonneg _ hp.le
    refine complete_ineq g hclose ?_
    intro T hT hlev
    exact hg.exterior _ hclose T (hT.trans (actual_sub _ _ _)) hlev (size_le hT)
      (fun p hp' => actual_small hx1 he hsmall p (hT hp'))

theorem density {N κ B δ K : ℝ} (hb : 0 < B) (hδ : 0 < δ)
    (hN : 7/4 ≤ N) (hN' : N < 9/5) (hk : 0 < κ)
    (hκ : κ * (Real.exp 4 * B) ≤ δ * (N - level) / 4)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ g, Good z X N κ B δ K g) :
    ∃ A : Strip, ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let a := max (2 - N - κ/2) ((2-N+1/5)/2)
  have ha : 1/5 < a := lt_max_of_lt_right (by linarith only [hN'])
  let A : Strip := ⟨a, 2-N,ha,max_lt (by linarith only [hk]) (by linarith only [hN']),
    by linarith only [hN]⟩
  have hN0 : level < N := by unfold level; linarith only [hN]
  have h1 : N - κ/2 ≤ 2 - A.b := by change _ ≤ 2 - (2-N); linarith only [hk]
  have h2 : 2 - A.a ≤ N + κ/2 := by
    change 2 - a ≤ _
    linarith only [show 2-N-κ/2 ≤ a from le_max_left _ _]
  have hl := sub_pos.mpr hN0
  have hp : 0 < bound B := mul_pos (Real.exp_pos 4) hb
  have he := (by positivity : 0 < δ * (N - level) / 2 / bound B)
  have hi := A.positive_density he (certificate A hb hδ hN0 hk hκ h1 h2 h)
  exact ⟨A,_,div_pos (mul_pos he A.limit_pos) (by norm_num),hi⟩

theorem above_fifth {N κ B δ K : ℝ} (hb : 0 < B) (hδ : 0 < δ)
    (hN : 7/4 ≤ N) (hN' : N < 9/5) (hk : 0 < κ)
    (hκ : κ * (Real.exp 4 * B) ≤ δ * (N - level) / 4)
    (hK : 1323/1000 < K)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ g, Good z X N κ B δ K g) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := by
  obtain ⟨A,e,he,hd⟩ := density hb hδ hN hN' hk hκ h
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hd.and (A.pair_from_candidate hK))
  refine ⟨max 3 x, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hc,ht⟩ := hx X ((le_max_right _ _).trans hX)
  have hx0 : 0 < X := by omega
  have hpos : 0 < (A.candidates K X).card := by
    exact_mod_cast (show (0:ℝ) < e * X by positivity).trans_le hc
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  exact ⟨n,ht n hn⟩

end Profile

namespace Profile

def band (z X : ℕ) (r : ℝ) := (pool z X).filter fun p => score X p ≤ r
def mass (z X : ℕ) (r : ℝ) := ∑ p ∈ band z X r, wt X p

lemma mass_bound (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |mass z X r - r| ≤ ε := by
  filter_upwards [eventually_gt_atTop (1:ℕ), raw_mass (half_pos hε), fixed_wt z.primesLE
    (half_pos hε)] with X hx hm hs
  intro r hr hr1
  let M := (⌊(X:ℝ)^r⌋₊:ℕ).primesLE
  have hsm : band z X r ⊆ M := by
    intro p hp
    obtain ⟨hg,hle⟩ := mem_filter.mp hp
    have hp' := (pool_mem.mp hg).1
    exact Nat.mem_primesLE.mpr ⟨(score_le hp'.pos hx r).mp hle,hp'⟩
  have hms : M ⊆ band z X r ∪ z.primesLE := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p z with hu|hu
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hu,hpr⟩)
    have hpr3 : p ≤ X^3 := by
      have hv := (Nat.cast_le.mpr hle).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
          (by linarith only [hr1] : r ≤ 3)))
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hv
      exact_mod_cast hv
    exact mem_union_left _ (mem_filter.mpr ⟨pool_mem.mpr
      ⟨hpr,hu,hpr3⟩,(score_le hpr.pos hx r).mpr hle⟩)
  have hraw : |(∑ p ∈ M, wt X p) - r| ≤ ε/2 := hm r hr
  have hlow := sum_le_sum_of_subset_of_nonneg hms (fun p _ _ => wt_nn X p)
  have hhigh := sum_le_sum_of_subset_of_nonneg hsm (fun p _ _ => wt_nn X p)
  unfold mass
  rw [abs_le] at hraw ⊢
  constructor <;> linarith only [hraw.1,hraw.2,hs,hlow,hhigh,union_le X (band z X r) z.primesLE,hε]

lemma single_size (X p : ℕ) : size X {p} = score X p := by simp [size]

namespace Columns

open MeasureTheory

def cap (a : ℝ) (n : ℕ) (x : ℝ) :=
  if a ≤ x then (x-a)^n / (n.factorial : ℝ) else 0

lemma cap_nn (a : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ cap a n x := by
  unfold cap
  split
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr ‹_›) n) (Nat.cast_nonneg _)
  exact le_rfl

lemma cap_mono (a : ℝ) (n : ℕ) : Monotone (cap a n) := by
  intro x y h
  by_cases hx : a ≤ x
  · simp only [cap,ite_eq_left hx,ite_eq_left (hx.trans h)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hx)
      (sub_le_sub_right h a) n) (Nat.cast_nonneg _)
  rw [cap,ite_eq_right hx]
  exact cap_nn _ _ _

lemma cap_le {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ 1) (n : ℕ) : cap a n x ≤ 1 := by
  unfold cap
  split
  · rename_i h
    have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ (zero_lt_one.trans_le hf),one_mul]
    exact (pow_le_one₀ (sub_nonneg.mpr h) (by linarith only [ha,hx])).trans hf
  exact zero_le_one

lemma cap_zero {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) (n : ℕ) :
    (∫ u in (0:ℝ)..x, cap a n u) = 0 := by
  refine Eq.trans (b := (∫ _u in (0:ℝ)..x, (0:ℝ))) ?_ intervalIntegral.integral_zero
  apply intervalIntegral.integral_congr_ae
  have hv : ∀ᵐ u : ℝ ∂volume, u ≠ a := by rw [ae_iff]; simp
  filter_upwards [hv] with u hu
  intro h
  have h' : u ≤ max 0 x := h.2
  have he : u < a := lt_of_le_of_ne (h'.trans (max_le ha hx)) hu
  exact ite_eq_right he.not_ge

lemma cap_int {a x : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∫ u in (0:ℝ)..x, cap a n u) = cap a (n+1) x := by
  by_cases hx : a ≤ x
  · have hi (u v : ℝ) : IntervalIntegrable (cap a n) volume u v :=
      (cap_mono a n).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a x),
      cap_zero ha le_rfl, zero_add]
    have he : (∫ u in a..x, cap a n u) = ∫ u in a..x, (u-a)^n / (n.factorial:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx]
      exact fun u h => ite_eq_left h.1
    rw [he,intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => v^n) a,sub_self,integral_pow]
    simp only [cap,ite_eq_left hx,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,← div_mul_eq_div_div]
  rw [cap_zero ha (le_of_not_ge hx),cap,ite_eq_right hx]

lemma cap_shift {a t x : ℝ} (ha : 0 ≤ a) (n : ℕ) (r : ℕ) (hr : 0 < r) :
    cap a (n+r) (max 0 (x-t)) = cap (t+a) (n+r) x := by
  rcases le_total 0 (x-t) with h|h
  · simp only [max_eq_right h,cap,le_sub_iff_add_le',
      show x-t-a = x-(t+a) by ring]
  rw [max_eq_left h,cap,cap]
  split_ifs with h1 h2 h2
  · rw [show x-(t+a)=0 by linarith, show (0:ℝ)-a=0 by linarith]
  · rw [show (0:ℝ)-a=0 by linarith,zero_pow (by omega : n+r ≠ 0),zero_div]
  · linarith
  rfl

variable {ι : Type}

def totalAt (S : Finset ι) (w b : ι → ℝ) (j : ℕ) (r : ℝ) :=
  ∑ i ∈ S, w i * cap (b i) j r

lemma integral_total (S : Finset ι) (w b : ι → ℝ) (h : ∀ i ∈ S, 0 ≤ b i)
    (n : ℕ) (r : ℝ) :
    (∫ u in (0:ℝ)..r, totalAt S w b n u) = totalAt S w b (n+1) r := by
  have hi (i : ι) (_ : i ∈ S) :
      IntervalIntegrable (fun u => w i * cap (b i) n u) volume 0 r :=
    (cap_mono (b i) n).intervalIntegrable.const_mul _
  unfold totalAt
  rw [intervalIntegral.integral_finsetSum hi]
  apply sum_congr rfl
  intro i hmem
  rw [intervalIntegral.integral_const_mul,cap_int (h i hmem)]

lemma mono_total (S : Finset ι) (w b : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (n : ℕ) :
    Monotone (totalAt S w b n) := by
  intro x y hxy
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cap_mono (b i) n hxy) (hw i hi)

lemma integrate_bound (S : Finset ι) (w b : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hb : ∀ i ∈ S, 0 ≤ b i) {a ε c : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hc : c ≤ 1)
    (n : ℕ) (he : ∀ r : ℝ, 0 ≤ r → r ≤ c → |totalAt S w b 0 r - cap a n r| ≤ ε)
    (j : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r ≤ c → |totalAt S w b j r - cap a (n+j) r| ≤ ε := by
  induction j with
  | zero => exact he
  | succ j ih =>
    intro r hr hr'
    rw [← integral_total S w b hb j, ← Nat.add_assoc, ← cap_int ha,
      ← intervalIntegral.integral_sub (mono_total S w b hw j).intervalIntegrable
        (cap_mono _ _).intervalIntegrable,← Real.norm_eq_abs]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_)
    · rw [sub_zero,abs_of_nonneg hr]
      exact mul_le_of_le_one_right hε (hr'.trans hc)
    intro u hu
    rw [Set.uIoc_of_le hr] at hu
    rw [Real.norm_eq_abs]
    exact ih u hu.1.le (hu.2.trans hr')

def sums (z X : ℕ) (g : Parts → ℝ) (t : ℝ) :=
  ∑ T ∈ short X t (pool z X), mon (wt X) T * g T

def slice (z X : ℕ) (g : Parts → ℝ) (j : ℕ) :=
  totalAt (pool z X).powerset (fun T => mon (wt X) T * g T) (size X) j

lemma sums_eq (z X : ℕ) (g : Parts → ℝ) (r : ℝ) :
    sums z X g r = slice z X g 0 r := by
  simp only [sums,short,sum_filter,slice,totalAt,cap,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,mul_ite,mul_one,mul_zero]

lemma slice_bound {z X n : ℕ} {a ε : ℝ} {g : Parts → ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hg : ∀ T, 0 ≤ g T)
    (he : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |sums z X g r - cap a n r| ≤ ε)
    (j : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |slice z X g j r - cap a (n+j) r| ≤ ε := by
  simp only [sums_eq] at he
  exact integrate_bound _ _ _ (fun T _ => mul_nonneg (mon_nn (wt_nn X) T) (hg T))
    (fun T _ => size_nn X T) ha hε le_rfl _ he j

def rev (z X : ℕ) (r : ℝ) (j : ℕ) :=
  totalAt (band z X r) (wt X) (fun p => r - score X p) j

lemma rev_zero {z X : ℕ} {ε r : ℝ} (he : 0 < ε) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |mass z X t - t| ≤ ε)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ r) :
    |rev z X r 0 u - cap 0 1 u| ≤ 3*ε := by
  let B := (band z X r).filter fun p => ¬ r - score X p ≤ u
  let Z := ∑ p ∈ B, wt X p
  have h1 := abs_le.mp (hm r hr hr1)
  have h2 : Z ≤ r - u + ε := by
    have hi : B ⊆ band z X (r-u) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,by linarith only [not_le.mp h]⟩
    have hle := (abs_le.mp (hm (r-u) (sub_nonneg.mpr hu') (by linarith))).2
    exact le_trans (sum_le_sum_of_subset_of_nonneg hi (fun p _ _ => wt_nn X p))
      (show mass z X (r-u) ≤ r-u+ε by linarith)
  have h3 : r-u-2*ε ≤ Z := by
    by_cases ht : 0 ≤ r-u-ε
    · have hi : band z X (r-u-ε) ⊆ B := by
        intro p hp
        obtain ⟨hp,h⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by linarith⟩,by linarith⟩
      have hle := (abs_le.mp (hm (r-u-ε) ht (by linarith))).1
      exact le_trans (show r-u-2*ε ≤ mass z X (r-u-ε) by linarith)
        (sum_le_sum_of_subset_of_nonneg hi (fun p _ _ => wt_nn X p))
    exact le_trans (by linarith : r-u-2*ε ≤ 0) (sum_nonneg fun p _ => wt_nn X p)
  have h4 : rev z X r 0 u + Z = mass z X r := by
    simp only [rev,totalAt,cap,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_ite,
      mul_one,mul_zero,← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  have hc : cap 0 1 u = u := by simp only [cap,ite_eq_left hu,Nat.factorial_one,pow_one,
    sub_zero,Nat.cast_one,div_one]
  rw [hc,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2,h3,h4,he]

lemma raw_cap {z X : ℕ} {ε r t : ℝ} (he : 0 < ε) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hm : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |mass z X v - v| ≤ ε)
    (ht : 0 ≤ t) (n : ℕ) :
    |(∑ p ∈ band z X r, wt X p * cap t n (score X p)) - cap t (n+1) r| ≤ 3*ε := by
  by_cases h : t ≤ r
  · have hi : |rev z X r n (r-t) - cap 0 (1+n) (r-t)| ≤ 3*ε :=
      integrate_bound _ _ _ (fun p _ => wt_nn X p)
        (fun p hp => sub_nonneg.mpr (mem_filter.mp hp).2) le_rfl (by positivity)
        hr1 1 (rev_zero he hr hr1 hm) n _ (sub_nonneg.mpr h) (sub_le_self _ ht)
    have hc : cap 0 (1+n) (r-t) = cap t (n+1) r := by
      rw [add_comm 1,cap,cap,ite_eq_left (sub_nonneg.mpr h),ite_eq_left h,sub_zero]
    have hd : rev z X r n (r-t) = ∑ p ∈ band z X r, wt X p * cap t n (score X p) := by
      unfold rev totalAt
      apply sum_congr rfl
      intro p _
      simp only [cap,sub_le_sub_iff_left,show r-t-(r-score X p) = score X p-t by ring]
    rw [← hc,← hd]
    exact hi
  have hd : (∑ p ∈ band z X r, wt X p * cap t n (score X p)) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [cap,ite_eq_right (fun h' => h (h'.trans (mem_filter.mp hp).2)),mul_zero]
  rw [hd,cap,ite_eq_right h,sub_zero,abs_zero]
  positivity

def primeWt (X : ℕ) (t : ℝ) (n : ℕ) (p : ℕ) :=
  wt X p * cap t n (score X p)

lemma primeWt_nn (X : ℕ) (t : ℝ) (n p : ℕ) : 0 ≤ primeWt X t n p :=
  mul_nonneg (wt_nn _ _) (cap_nn _ _ _)

lemma cap_translate {x s t : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    cap t (n+1) (x-s) = cap s (n+1) (max 0 (x-t)) := by
  rw [cap_shift hs n 1 Nat.one_pos]
  simp only [cap,le_sub_iff_add_le,sub_sub,add_comm s t]

lemma term_estimate (z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, ∀ r : ℝ, r ≤ 1 →
      ∀ T ∈ short X r (pool z X),
        |term X (primeWt X t n) r (pool z X) T -
          cap (size X T) (n+1) (max 0 (r-t))| ≤ 4*ε := by
  filter_upwards [mass_bound z he,vanishing z he] with X hm hv
  intro t ht n r hr T hT
  obtain ⟨hs,hle⟩ := short_mem.mp hT
  let b := r - size X T
  let B := band z X b
  let A := B \ T
  let w := primeWt X t n
  have hb : 0 ≤ b := sub_nonneg.mpr hle
  have hb' : b ≤ 1 := (sub_le_self _ (size_nn _ _)).trans hr
  have hraw : |(∑ p ∈ B, w p) - cap (size X T) (n+1) (max 0 (r-t))| ≤ 3*ε := by
    rw [← cap_translate (size_nn _ _)]
    exact raw_cap he hb hb' hm ht n
  have hv' := hv T hs (hle.trans hr)
  have hww : (∑ p ∈ B \ A, w p) ≤ ε := by
    refine le_trans ?_ hv'
    have hU : B \ A ⊆ T := by
      intro p hp
      obtain ⟨x,y⟩ := Finset.mem_sdiff.mp hp
      exact by_contra fun hn => y (Finset.mem_sdiff.mpr ⟨x,hn⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hU (fun p _ _ => wt_nn X p))
    apply sum_le_sum
    intro p hp
    exact mul_le_of_le_one_right (wt_nn X p)
      (cap_le ht (((mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).trans hb') _)
  have h0 : 0 ≤ ∑ p ∈ B \ A, w p := sum_nonneg fun _ _ => primeWt_nn _ _ _ _
  have ht' : term X w r (pool z X) T = ∑ p ∈ A, w p := by
    unfold term
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [A,B,band,mem_filter,Finset.mem_sdiff,b]
    tauto
  rw [ht']
  have hi := sum_sdiff (f := w) (show A ⊆ B from sdiff_subset)
  rw [abs_le] at hraw ⊢
  constructor <;> linarith only [hww,h0,hi,hraw.1,hraw.2,he]

def extend (X : ℕ) (g : Parts → ℝ) (t : ℝ) (n : ℕ) (T : Parts) :=
  ∑ p ∈ T, g (T.erase p) * cap t n (score X p)

lemma slice_restrict (z X : ℕ) (g : Parts → ℝ) {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (n : ℕ) :
    slice z X g n (max 0 (r-t)) =
      ∑ T ∈ short X r (pool z X), mon (wt X) T * g T *
        cap (size X T) n (max 0 (r-t)) := by
  unfold slice totalAt
  symm
  apply sum_subset (filter_subset _ _)
  intro T h h'
  have hgt : ¬size X T ≤ r := fun hle => h' (mem_filter.mpr ⟨h,hle⟩)
  rw [cap,ite_eq_right (fun he => hgt (he.trans (max_le hr (sub_le_self _ ht)))),mul_zero]

lemma extend_estimate (z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ g : Parts → ℝ, (∀ T, 0 ≤ g T) →
      ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        |sums z X (extend X g t n) r - slice z X g (n+1) (max 0 (r-t))| ≤
          sums z X g r * (4*ε) := by
  filter_upwards [term_estimate z he] with X h
  intro g hg t ht n r hr hr1
  rw [slice_restrict z X g hr ht]
  unfold sums extend
  rw [inc_with X (wt X) r (pool z X) g (fun p => cap t n (score X p)),
    ← sum_sub_distrib,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro T hT
  have hT0 := mul_nonneg (mon_nn (wt_nn X) T) (hg T)
  rw [← mul_sub,abs_mul,abs_of_nonneg hT0]
  exact mul_le_mul_of_nonneg_left (h t ht n r hr1 T hT) hT0

def Asymptotic (z : ℕ) (F : ℕ → Parts → ℝ) (a : ℝ) (m : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    |sums z X (F X) r - cap a m r| ≤ ε

lemma extend_asymptotic {z m : ℕ} {F : ℕ → Parts → ℝ} {a t : ℝ}
    (hF : Asymptotic z F a m) (hn : ∀ X T, 0 ≤ F X T)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    Asymptotic z (fun X => extend X (F X) t n) (t+a) (m+(n+1)) := by
  intro ε he
  let e := min 1 (ε/9)
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [extend_estimate z he', hF e he'] with X h hX
  intro r hr hr1
  have hb := h (F X) (hn X) t ht n r hr hr1
  have hu := slice_bound ha he'.le (hn X) hX (n+1) (max 0 (r-t)) (le_max_left _ _)
    ((max_le hr (sub_le_self _ ht)).trans hr1)
  rw [cap_shift ha m (n+1) (by omega)] at hu
  have h2 : sums z X (F X) r ≤ 2 := by
    linarith only [(abs_le.mp (hX r hr hr1)).2,cap_le ha hr1 m,
      show e ≤ 1 from min_le_left _ _]
  refine (abs_sub_le _ _ _).trans ((add_le_add hb hu).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h2 he'.le, show e ≤ ε/9 from min_le_right _ _]

structure Knot where
  t : ℝ
  n : ℕ
  pos : 0 ≤ t

abbrev Shape := List Knot

def cut : Shape → ℝ
  | [] => 0
  | a :: L => a.t + cut L

def degree : Shape → ℕ
  | [] => 0
  | a :: L => degree L + (a.n+1)

def basis (x : ℕ → ℝ) : Shape → Parts → ℝ
  | [] => fun T => if T = ∅ then 1 else 0
  | a :: L => fun T => ∑ p ∈ T, basis x L (T.erase p) * cap a.t a.n (x p)

lemma cut_nn (L : Shape) : 0 ≤ cut L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg a.pos ih

lemma basis_nn (x : ℕ → ℝ) (L : Shape) (T : Parts) : 0 ≤ basis x L T := by
  induction L generalizing T with
  | nil => simp only [basis]; split <;> norm_num
  | cons a L ih =>
    rw [basis]
    exact sum_nonneg fun _ _ => mul_nonneg (ih _) (cap_nn _ _ _)

lemma basis_len (x : ℕ → ℝ) (L : Shape) (T : Parts) (h : T.card ≠ L.length) :
    basis x L T = 0 := by
  induction L generalizing T with
  | nil =>
    have hT : T ≠ ∅ := fun he => by simp [he] at h
    exact ite_eq_right hT
  | cons a L ih =>
    rw [basis]
    apply sum_eq_zero
    intro p hp
    have hcard := card_pos.mpr (show T.Nonempty from ⟨p,hp⟩)
    rw [ih (T.erase p) (by rw [card_erase_of_mem hp]; rw [List.length_cons] at h; omega),zero_mul]

theorem basis_asymptotic (z : ℕ) (L : Shape) :
    Asymptotic z (fun X => basis (score X) L) (cut L) (degree L) := by
  induction L with
  | nil =>
    intro ε he
    exact Eventually.of_forall fun X r hr _ => by
      have ht : ∅ ∈ short X r (pool z X) :=
        short_mem.mpr ⟨empty_subset _,by simpa only [size,sum_empty] using hr⟩
      simp only [sums,basis,mul_ite,mul_zero,mul_one,sum_ite_eq',ite_eq_left ht,
        degree,cut,cap,ite_eq_left hr,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
        mon,prod_empty,sub_self,abs_zero]
      exact he.le
  | cons a L ih =>
    exact extend_asymptotic ih (fun _ _ => basis_nn _ _ _) (cut_nn L) a.pos a.n

theorem basis_average (z : ℕ) (L : Shape) :
    Tendsto (fun X => model z X (basis (score X) L)) atTop
      (nhds (cap (cut L) (degree L) level)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [basis_asymptotic z L _ (half_pos he)] with X hX
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hX level (by norm_num [level]) (by norm_num [level])) (half_lt_self he)

abbrev Program := List (ℝ × Shape)

def eval (x : ℕ → ℝ) : Program → Parts → ℝ
  | [] => fun _ => 0
  | (c,L) :: R => fun T => c * basis x L T + eval x R T

def gain : Program → ℝ
  | [] => 0
  | (c,L) :: R => c * cap (cut L) (degree L) level + gain R

def width : Program → ℕ
  | [] => 0
  | (_,L) :: R => max L.length (width R)

def weight : Program → ℝ
  | [] => 1
  | (c,L) :: R => |c| * (L.length.factorial * (2:ℝ)^degree L) + weight R

lemma weight_pos (R : Program) : 0 < weight R := by
  induction R with
  | nil => exact zero_lt_one
  | cons h R ih =>
    obtain ⟨c,L⟩ := h
    rw [weight]
    positivity

lemma finite (x : ℕ → ℝ) (R : Program) (T : Parts) (ht : width R < T.card) :
    eval x R T = 0 := by
  induction R with
  | nil => rfl
  | cons h R ih =>
    obtain ⟨c,L⟩ := h
    rw [width,max_lt_iff] at ht
    simp only [eval,basis_len x L T ht.1.ne',mul_zero,ih ht.2,add_zero]

lemma wide_cap (a : Knot) (x : ℝ) (hx : x ≤ 2) : cap a.t a.n x ≤ 2^a.n := by
  unfold cap
  split
  · rename_i h
    have hpos := sub_nonneg.mpr h
    have h0 : (1:ℝ) ≤ a.n.factorial := by exact_mod_cast Nat.factorial_pos a.n
    exact (div_le_self (pow_nonneg hpos _) h0).trans (pow_le_pow_left₀ hpos
      ((sub_le_self x a.pos).trans hx) _)
  positivity

lemma wide_basis (x : ℕ → ℝ) (L : Shape) (T : Parts) (h : ∀ p ∈ T, x p ≤ 2) :
    basis x L T ≤ (L.length.factorial:ℝ) * 2^degree L := by
  by_cases hc : T.card = L.length
  · induction L generalizing T with
    | nil => simp [basis,degree]; split <;> norm_num
    | cons a L ih =>
      rw [basis]
      refine le_trans (sum_le_sum (s := T)
        (g := fun _ => (L.length.factorial:ℝ)*2^degree L*2^a.n) ?_) ?_
      · intro p hp
        have hu := ih (T.erase p) (fun q hq => h q (erase_subset _ _ hq))
          (by rw [card_erase_of_mem hp,hc,List.length_cons,Nat.add_sub_cancel])
        exact mul_le_mul hu (wide_cap a _ (h p hp)) (cap_nn _ _ _) (by positivity)
      rw [sum_const,nsmul_eq_mul,hc,List.length_cons,Nat.factorial_succ,Nat.cast_mul,
        degree,pow_add,pow_succ]
      calc
        _ = (((L.length+1:ℕ):ℝ) * L.length.factorial * (2^degree L * 2^a.n)) := by ring
        _ ≤ _ := by gcongr; exact le_mul_of_one_le_right (by positivity) (by norm_num)
  rw [basis_len _ _ _ hc]
  positivity

lemma eval_bound (x : ℕ → ℝ) (R : Program) (T : Parts) (ht : ∀ p ∈ T, x p ≤ 2) :
    |eval x R T| ≤ weight R := by
  induction R with
  | nil => simp [eval,weight]
  | cons h R ih =>
    obtain ⟨c,L⟩ := h
    simp only [eval,weight]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_of_nonneg (basis_nn _ _ _)]
    exact mul_le_mul_of_nonneg_left (wide_basis _ _ _ ht) (abs_nonneg c)

theorem eval_average (z : ℕ) (R : Program) :
    Tendsto (fun X => model z X (eval (score X) R)) atTop (nhds (gain R)) := by
  induction R with
  | nil =>
    simpa only [model,eval,gain,mul_zero,sum_const_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  | cons h R ih =>
    obtain ⟨c,L⟩ := h
    have he (X : ℕ) : model z X (eval (score X) ((c,L)::R)) =
        c * model z X (basis (score X) L) + model z X (eval (score X) R) := by
      simp only [model,eval,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    simp only [he,gain]
    exact ((basis_average z L).const_mul c).add ih

def coeff (x : ℕ → ℝ) (M : ℝ) (R : Program) (T : Parts) :=
  (M - ∑ p ∈ T, x p) * eval x R T - ∑ p ∈ T, eval x R (T.erase p)

lemma coeff_zero (x : ℕ → ℝ) (M : ℝ) (R : Program) (T : Parts)
    (ht : width R + 1 < T.card) : coeff x M R T = 0 := by
  have h : (∑ p ∈ T, eval x R (T.erase p)) = 0 := by
    apply sum_eq_zero
    intro p hp
    exact finite _ _ _ (by rw [card_erase_of_mem hp]; omega)
  rw [coeff,finite x R T (by omega),mul_zero,h,sub_zero]

lemma coeff_bound (R : Program) (X : ℕ) (T : Parts) (ht : size X T ≤ level)
    {N : ℝ} (hn : 7/4 ≤ N) (hn' : N < 9/5) :
    |row X N (eval (score X) R) T| ≤ (width R + (3:ℝ)) * weight R := by
  have hw := weight_pos R
  change |coeff (score X) N R T| ≤ _
  by_cases hc : width R + 1 < T.card
  · rw [coeff_zero _ _ _ _ hc,abs_zero]
    positivity
  have hT (p : ℕ) (hp : p ∈ T) : score X p ≤ 2 := by
    have he := size_le (X := X) (singleton_subset_iff.mpr hp)
    rw [single_size] at he
    exact he.trans (ht.trans (by norm_num [level]))
  have hb : |N-size X T| ≤ 2 := by
    rw [abs_le]
    unfold level at ht
    constructor <;> linarith only [ht,hn,hn',size_nn X T]
  have h1 : |(N-size X T) * eval (score X) R T| ≤ 2 * weight R := by
    rw [abs_mul]
    exact mul_le_mul hb (eval_bound _ _ _ hT) (abs_nonneg _) (by norm_num)
  have h2 : |∑ p ∈ T, eval (score X) R (T.erase p)| ≤ ((width R:ℝ)+1)*weight R := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    have hle : (T.card:ℝ) ≤ (width R:ℝ)+1 := by exact_mod_cast le_of_not_gt hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hw.le)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p _ => eval_bound _ _ _ (fun q hq => hT q (erase_subset p T hq))
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  exact le_of_eq (by ring)

def smooth (T : Parts) : ℝ := 1 / ((T.card:ℝ)+1)
def fit (X : ℕ) (R : Program) (u : ℝ) (T : Parts) :=
  eval (score X) R T - u * smooth T

lemma smooth_nn (T : Parts) : 0 ≤ smooth T := by unfold smooth; positivity
lemma smooth_le (T : Parts) : smooth T ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma smooth_sum {T : Parts} (h : T ≠ ∅) : (∑ p ∈ T, smooth (T.erase p)) = 1 := by
  have ht := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have ht' : (T.card:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : ∀ p ∈ T, smooth (T.erase p) = 1 / T.card := by
    intro p hp
    rw [smooth,card_erase_of_mem hp,Nat.cast_sub (show 1 ≤ T.card by omega),
      Nat.cast_one,sub_add_cancel]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  field_simp

lemma smooth_row {X : ℕ} {M : ℝ} {T : Parts} (hM : M < 9/5)
    (hs : level < size X T) : row X M smooth T ≤ -(1/8 : ℝ) := by
  have hn : T ≠ ∅ := fun he => by norm_num [he,level,size] at hs
  rw [row,smooth_sum hn]
  have h : M - size X T ≤ 7/8 := by unfold level at hs; linarith only [hs,hM]
  have ht := mul_le_mul_of_nonneg_right h (smooth_nn T)
  linarith only [ht,smooth_le T]

lemma smooth_row_bound {X : ℕ} {M : ℝ} {T : Parts} (hm : 7/4 ≤ M) (hM : M < 9/5)
    (hs : size X T ≤ level) : |row X M smooth T| ≤ 3 := by
  have hl : |M-size X T| ≤ 2 := by
    unfold level at hs
    rw [abs_le]
    constructor <;> linarith only [hm,hM,hs,size_nn X T]
  have hb : |∑ p ∈ T, smooth (T.erase p)| ≤ 1 := by
    by_cases h : T = ∅
    · simp [h]
    rw [smooth_sum h,abs_one]
  rw [row]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (smooth_nn T)]
  linarith only [hb,mul_le_of_le_one_right (abs_nonneg (M-size X T)) (smooth_le T),hl]

lemma fit_row (X : ℕ) (R : Program) (M u : ℝ) (T : Parts) :
    row X M (fit X R u) T =
      row X M (eval (score X) R) T - u * row X M smooth T := by
  simp only [row,fit,sum_sub_distrib,← mul_sum]
  ring

def envelope (R : Program) := ((width R:ℝ)+5)*weight R + 5

lemma envelope_pos (R : Program) : 0 < envelope R := by
  have hw := weight_pos R
  unfold envelope
  positivity

lemma fit_bound {X : ℕ} {u : ℝ} {T : Parts} (R : Program) (hu : 0 ≤ u)
    (ht : size X T ≤ level) :
    |fit X R u T| ≤ weight R + u := by
  rw [fit]
  refine (abs_sub _ _).trans (add_le_add (eval_bound _ R T ?_) ?_)
  · intro p hp
    have h := size_le (X := X) (singleton_subset_iff.mpr hp)
    rw [single_size] at h
    exact h.trans (ht.trans (by norm_num [level]))
  rw [abs_mul,abs_of_nonneg hu,abs_of_nonneg (smooth_nn T)]
  exact mul_le_of_le_one_right hu (smooth_le T)

lemma fit_cost {X : ℕ} {N κ u : ℝ} {T : Parts} (R : Program)
    (hN : 7/4 ≤ N) (hN' : N < 9/5) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : size X T ≤ level) :
    |adjustedRow X N κ (fit X R u) T| ≤ envelope R := by
  have h := fit_bound R hu ht
  have h1 := mul_le_of_le_one_left (abs_nonneg (fit X R u T)) hk'
  have h2 := mul_le_of_le_one_left (abs_nonneg (row X N smooth T)) hu'
  rw [adjustedRow,fit_row]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul,abs_of_nonneg hu,abs_of_nonneg hk,abs_abs]
  unfold envelope
  linarith only [h,h1,h2,coeff_bound R X T ht hN hN',smooth_row_bound hN hN' ht,
    weight_pos R,hu']

structure Test (N K : ℝ) (R : Program) : Prop where
  lower : 7/4 < N
  upper : N < 9/5
  profit : 0 < gain R
  cases : ∀ (x : ℕ → ℝ) (T : Parts), T.card ≤ width R + 1 →
    (∀ p ∈ T, 0 ≤ x p ∧ x p ≤ K) → level < ∑ p ∈ T, x p →
    (∑ p ∈ T, x p) ≤ N → 0 ≤ coeff x N R T

variable {R : Program} {N K : ℝ}

lemma Test.robust (h : Test N K R) {u κ M : ℝ} (hu : 0 ≤ u)
    (hm : |N-κ-M| ≤ κ) (hu' : 16*κ*weight R ≤ u) (X : ℕ) (T : Parts)
    (ht : level < size X T) (hsize : size X T ≤ M)
    (hs : ∀ p ∈ T, score X p ≤ K) : 0 ≤ row X M (fit X R u) T := by
  have hhi : M ≤ N := by linarith only [(abs_le.mp hm).1]
  have hlo : N-M ≤ 2*κ := by linarith only [(abs_le.mp hm).2]
  have h0 : 0 ≤ row X N (eval (score X) R) T := by
    by_cases hc : T.card ≤ width R + 1
    · exact h.cases _ T hc (fun p hp => ⟨score_nn _ _,hs p hp⟩) ht (hsize.trans hhi)
    exact (coeff_zero (score X) N R T (not_le.mp hc)).ge
  have hT : ∀ p ∈ T, score X p ≤ 2 := by
    intro p hp
    have he := size_le (X := X) (singleton_subset_iff.mpr hp)
    rw [single_size] at he
    linarith only [he,hsize,hhi,h.upper]
  have h1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (eval_bound (score X) R T hT))
    (sub_nonneg.mpr hhi)
  have h2 := mul_le_mul_of_nonneg_right hlo (weight_pos R).le
  have h3 := mul_le_mul_of_nonneg_left (smooth_row (hhi.trans_lt h.upper) ht) hu
  rw [fit_row]
  unfold row at h0 h3 ⊢
  linarith only [h0,h1,h2,h3,hu']

lemma Test.positive (h : Test N K R) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u * Real.exp 4 ≤ gain R / 4) (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, gain R / 4 ≤ model z X (fit X R u) := by
  have ha := (eval_average z R).eventually
    (lt_mem_nhds (show gain R / 2 < gain R by linarith only [h.profit]))
  filter_upwards [ha,pool_total z] with X hm ht
  have hb : model z X smooth ≤ Real.exp 4 := by
    have hl := model_bound (g := smooth) zero_le_one ht
      (fun T _ => by rw [abs_of_nonneg (smooth_nn T)]; exact smooth_le T)
    rw [mul_one] at hl
    exact (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans hl)
  have he : model z X (fit X R u) =
      model z X (eval (score X) R) - u * model z X smooth := by
    simp only [model,fit,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  change gain R / 2 < model z X (eval (score X) R) at hm
  linarith only [he,hm,mul_le_mul_of_nonneg_left hb hu,hu']

lemma Test.good (h : Test N K R) {u κ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hfit : u * Real.exp 4 ≤ gain R / 4) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hl : 7/4 ≤ N-κ) (hw : 16*κ*weight R ≤ u) (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ g, Good z X (N-κ) κ (envelope R) (gain R/4) K g := by
  filter_upwards [h.positive hu hfit z] with X hprofit
  refine ⟨fit X R u,?_,?_,hprofit,?_⟩
  · intro T ht
    refine (fit_bound R hu (short_mem.mp ht).2).trans ?_
    unfold envelope
    have hw' := weight_pos R
    linarith only [hw',hu',show 0 ≤ (width R:ℝ)*weight R by positivity]
  · exact fun T ht => fit_cost R hl ((sub_le_self _ hk).trans_lt h.upper)
      hk hk' hu hu' (short_mem.mp ht).2
  exact fun M hm T _ => h.robust hu hm hw X T

variable {R : Program} {N K : ℝ}

theorem Test.density (h : Test N K R) :
    ∃ A : Strip, ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      e * X ≤ ((A.candidates K X).card : ℝ) := by
  let u := min 1 (gain R/4 / Real.exp 4)
  have hw := weight_pos R
  have hp := h.profit
  have hb := envelope_pos R
  have hu : 0 < u := by unfold u; positivity
  have hfit : u * Real.exp 4 ≤ gain R / 4 :=
    (le_div_iff₀ (Real.exp_pos 4)).mp (min_le_right _ _)
  let κ := min (min 1 (N-7/4)) (min (u/(16*weight R)) ((gain R / 4 / 8) /
    (Real.exp 4 * envelope R)))
  have hN : 0 < N-7/4 := sub_pos.mpr h.lower
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hkN : κ ≤ N-7/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hl : 7/4 ≤ N-κ := by linarith only [hkN]
  have hk2 : κ ≤ u/(16*weight R) := (min_le_right _ _).trans (min_le_left _ _)
  have hku : 16*κ*weight R ≤ u := by
    rw [mul_comm 16, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 16*weight R)).mp hk2
  have hk3 : κ ≤ (gain R / 4 / 8) / (Real.exp 4 * envelope R) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcost : κ * (Real.exp 4 * envelope R) ≤ gain R / 4 * (N-κ-level) / 4 := by
    refine ((le_div_iff₀ (by positivity : 0 < Real.exp 4 * envelope R)).mp hk3).trans ?_
    have hv : 1/2 ≤ N-κ-level := by unfold level; linarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le]
  exact Profile.density hb (by positivity : 0 < gain R / 4) hl
    ((sub_le_self N hk.le).trans_lt h.upper) hk hcost
    (h.good hu.le (min_le_left _ _) hfit hk.le hk1 hl hku)

theorem Test.above_fifth (h : Test N K R) (hK : 1323/1000 < K) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := by
  obtain ⟨A,e,he,hd⟩ := h.density
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hd.and (A.pair_from_candidate hK))
  refine ⟨max 3 x, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hc,ht⟩ := hx X ((le_max_right _ _).trans hX)
  have hx0 : 0 < X := by omega
  have hpos : 0 < (A.candidates K X).card := by
    exact_mod_cast (show (0:ℝ) < e * X by positivity).trans_le hc
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  exact ⟨n,ht n hn⟩

end Columns

end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
