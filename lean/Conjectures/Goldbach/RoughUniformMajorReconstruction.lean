import Mathlib

import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail
import Conjectures.Goldbach.RoughRoughMinorExceptionCount

namespace MajorRecovery
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

open RoughExceptions hiding W c v
open BinaryRamanujanEuler
open OAI.Problem337.VaughanBilinear


/- The Euler factors, the normalized product and the Ramanujan identity come
   from MontgomeryVaughan1975TruncatedSingularSeriesTail. For the short kernel
   use the monotone Abel bound and orthogonality of RoughRoughMinorExceptionCount,
   together with the geometric envelope from OAI.Problem337. -/

def D := fun (X : ℕ) (β : ℝ) =>
      ∑ n ∈ Finset.Icc (2:ℕ) (2*X), e (n*β)/((Real.log (n:ℝ)):ℂ)
def approx := fun (X : ℕ) (G : ℝ → ℂ) (c : ℝ) =>
      ∀ q a : ℕ, 1 ≤ q → q ≤ Q X → a ≤ q → a.Coprime q →
      ∀ β : ℝ, |β| ≤ (Q X:ℝ)/X →
        ‖G ((a:ℝ)/q + β) - (c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ) /
          ((q.totient:ℝ):ℂ) * D X β‖ ≤ (X:ℝ)/(Real.log (X:ℝ))^3000

variable {m n q p X N R B Q₀ : ℕ} {u v t θ x y δ : ℝ}

/- Logarithmic prime sums are bounded using the exponents of primes in B!.
   A fixed upper bound suffices since the cutoff in the application is large. -/
set_option maxHeartbeats 2050000 in
lemma prime_budget (T : Finset ℕ) (hb : 1 ≤ B) (ht : ∀ p ∈ T, p.Prime ∧ p ≤ B) :
    (∑ p ∈ T, log p / p) ≤ 2 * log B := by
  have hb' : (0:ℝ) < B := by positivity
  have hd (p : ℕ) (hp : p ∈ T) : B ≤ 2 * (B.factorial.factorization p) * p := by
    obtain ⟨hpr,hpB⟩ := ht p hp
    have h1 : B/p ≤ B.factorial.factorization p := by
      rw [Nat.factorization_factorial hpr (show Nat.log p B < Nat.log p B + 2 by omega)]
      simpa using (single_le_sum (s := Ico 1 (Nat.log p B+2))
        (f := fun i => B/p^i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p B+2) by simp))
    have hp' := hpr.pos
    have hg := Nat.div_pos hpB hp'
    have hh : B < (B/p + 1)*p := Nat.lt_mul_of_div_lt (lt_add_one _) hp'
    exact hh.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hs : T ⊆ B.factorial.primeFactors := by
    intro p hp
    obtain ⟨h,h'⟩ := ht p hp
    exact Nat.mem_primeFactors.mpr ⟨h,Nat.dvd_factorial h.pos h',(Nat.factorial_pos _).ne'⟩
  have hsum : (∑ p ∈ T, (B.factorial.factorization p:ℝ)*log p) ≤ log B.factorial := by
    rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
    exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
      mul_nonneg (by positivity) (log_natCast_nonneg _)
  have hfac : log B.factorial ≤ B * log B := by
    have h' := Nat.factorial_pos B
    have hu : (B.factorial:ℝ) ≤ (B:ℝ)^B := by exact_mod_cast Nat.factorial_le_pow B
    simpa [log_pow] using (log_le_log (by positivity) hu)
  apply le_of_mul_le_mul_left _ hb'
  calc
    _ ≤ 2 * ∑ p ∈ T, (B.factorial.factorization p:ℝ)*log p := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp' := (ht p hp).1.pos
      have h : (B:ℝ) ≤ 2*(B.factorial.factorization p:ℝ)*p := by exact_mod_cast hd p hp
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h (log_natCast_nonneg p)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hsum.trans hfac) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma card_factors (hn : 0 < N) : (N.primeFactors.card:ℝ) ≤ 2 * log N := by
  have hu : 2^N.primeFactors.card ≤ N := calc
    _ = ∏ _ ∈ N.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ N := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h := log_le_log (by positivity : (0:ℝ) < 2^N.primeFactors.card)
    (by exact_mod_cast hu : (2:ℝ)^N.primeFactors.card ≤ N)
  rw [log_pow] at h
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) N.primeFactors.card]


def rootInv (p : ℕ) := 1 / √(max ((p:ℝ)-1) 1)
def baseFee (p : ℕ) := 16 * (rootInv p - rootInv (p+1))
def smallFee (N : ℕ) (L : ℝ) (p : ℕ) := if p ∈ N.primeFactors ∧ (p:ℝ) ≤ L^2 then
  18 / log L * (log p / p) else 0
def bigFee (N : ℕ) (L : ℝ) (p : ℕ) := if p ∈ N.primeFactors then 2/L else 0
def fee (N : ℕ) (L : ℝ) (p : ℕ) := baseFee p + smallFee N L p + bigFee N L p

lemma base_nonneg (p) : 0 ≤ baseFee p := by
  apply mul_nonneg (by norm_num)
  refine sub_nonneg.mpr ?_
  unfold rootInv
  have : 0 < max ((p:ℝ)-1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (by push_cast; gcongr; linarith))

lemma small_nonneg {L : ℝ} (hl : 1 < L) (N p) : 0 ≤ smallFee N L p := by
  have := log_pos hl
  have := log_natCast_nonneg p
  unfold smallFee
  split <;> positivity

lemma big_nonneg {L : ℝ} (hl : 1 < L) (N p) : 0 ≤ bigFee N L p := by
  unfold bigFee
  split <;> positivity

set_option maxHeartbeats 2050000 in
lemma fee_sum {L : ℝ} (hl : 1 < L) (hn : 0 < N) (hn' : log N ≤ 2*L) (T : Finset ℕ) :
    (∑ p ∈ T, fee N L p) ≤ 96 := by
  have h1 : (∑ p ∈ T, baseFee p) ≤ 16 := by
    let B := T.sup id + 1
    have hsub : T ⊆ range B := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hp))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => base_nonneg p)).trans ?_
    unfold baseFee
    rw [← mul_sum,sum_range_sub',show rootInv 0 = 1 by norm_num [rootInv]]
    have h : 0 ≤ rootInv B := by unfold rootInv; positivity
    linarith
  have hp := log_pos hl
  have h2 : (∑ p ∈ T, smallFee N L p) ≤ 72 := by
    let A := T.filter (fun p => p ∈ N.primeFactors ∧ (p:ℝ) ≤ L^2)
    have hB : 1 ≤ ⌊L^2⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ hl.le (n := 2)))
    have h : (∑ p ∈ A, log p / p) ≤ 4 * log L := by
      have hs : ∀ p ∈ A, p.Prime ∧ p ≤ ⌊L^2⌋₊ := fun p h =>
        ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).2.1).1,Nat.le_floor (mem_filter.mp h).2.2⟩
      have h' := log_le_log (by positivity : (0:ℝ) < ⌊L^2⌋₊) (Nat.floor_le (sq_nonneg L))
      rw [log_pow] at h'
      exact (prime_budget _ hB hs).trans (by norm_num at h'; linarith)
    unfold smallFee
    rw [← sum_filter,← mul_sum,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  have h3 : (∑ p ∈ T, bigFee N L p) ≤ 8 := by
    unfold bigFee
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h : ((T.filter (fun p => p ∈ N.primeFactors)).card:ℝ) ≤ N.primeFactors.card := by
      exact_mod_cast card_le_card (show T.filter (fun p => p ∈ N.primeFactors) ⊆ N.primeFactors
        from fun _ h => (mem_filter.mp h).2)
    linarith [card_factors hn]
  unfold fee
  rw [sum_add_distrib,sum_add_distrib]
  linarith

set_option maxHeartbeats 2050000 in
lemma base_lower (hp : 3 ≤ p) : 8/((p:ℝ)*√(p:ℝ)) ≤ baseFee p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hu : (0:ℝ) < p-1 := by linarith
  have hx : (0:ℝ) < p := by positivity
  let r := √(p:ℝ)
  let s := √((p:ℝ)-1)
  have hr : 0 < r := sqrt_pos.mpr hx
  have hs : 0 < s := sqrt_pos.mpr hu
  have hsr : s ≤ r := sqrt_le_sqrt (by linarith)
  have hh : (r-s)*(r+s) = 1 := by
    unfold r s
    nlinarith [sq_sqrt hu.le,sq_sqrt hx.le]
  have hdiff : 1/s - 1/r = 1/(s*r*(r+s)) := by
    field_simp
    linarith only [hh]
  unfold baseFee rootInv
  rw [max_eq_left (by linarith : (1:ℝ) ≤ p-1),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    max_eq_left (by linarith : (1:ℝ) ≤ p),hdiff]
  change 8/((p:ℝ)*r) ≤ _
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : s*r*(r+s) ≤ r*r*(r+r) := by gcongr
  have e : r*r = p := mul_self_sqrt hx.le
  rw [e] at he
  linarith only [he]

set_option maxHeartbeats 2050000 in
lemma away_bound {z : ℝ} (hp : 3 ≤ p) (hz : z ≤ √(p:ℝ)) :
    1 + |(-1:ℝ)/((p:ℝ)-1)^2| * z ≤ (1 + (-1:ℝ)/((p:ℝ)-1)^2)*(1+baseFee p) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hu : (0:ℝ) < p-1 := by linarith
  have hr : (1:ℝ) ≤ √(p:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hd : 0 < (p:ℝ)*√(p:ℝ) := by positivity
  have h1 : z + 1 ≤ 8/((p:ℝ)*√(p:ℝ))*(((p:ℝ)-1)^2-1) := by
    refine le_trans (by linarith : z + 1 ≤ 2*√(p:ℝ)) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    rw [show 2*√(p:ℝ)*((p:ℝ)*√(p:ℝ)) = 2*(p:ℝ)*p by
      rw [mul_mul_mul_comm,mul_self_sqrt (by positivity)]]
    nlinarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (base_lower hp) (by nlinarith))
  rw [abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
  field_simp
  linarith only [h2]

set_option maxHeartbeats 2050000 in
lemma small_power {L y : ℝ} (hl : 1 < L) (hy : 2 ≤ y) (hu : y ≤ L^2) :
    (y ^ (1 / log L) - 1) / (y-1) ≤ 18 / log L * (log y / y) := by
  have hp := log_pos hl
  have hy' : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  let z := log y * (1 / log L)
  have hz : 0 ≤ z := mul_nonneg (log_nonneg (by linarith)) (by positivity)
  have hz' : z ≤ 2 := by
    have hh := log_le_log hy' hu
    rw [log_pow] at hh
    unfold z
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
    simpa using hh
  have he : exp z ≤ 9 := calc
    _ ≤ exp (1 + 1) := exp_le_exp.mpr (by linarith)
    _ = exp 1 * exp 1 := exp_add _ _
    _ ≤ _ := by nlinarith [exp_one_lt_d9,exp_pos 1]
  have he' := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he'
  rw [rpow_def_of_pos hy']
  calc
    _ ≤ 9*z/(y-1) := div_le_div_of_nonneg_right
      (by change exp z - 1 ≤ 9*z; nlinarith) hy1.le
    _ ≤ 18*z/y := by
      rw [div_le_div_iff₀ hy1 hy']
      nlinarith
    _ = _ := by unfold z; ring

lemma big_power {L y : ℝ} (hl : 1 < L) (hy : 2 ≤ y) (hu : L^2 ≤ y) :
    (√y - 1) / (y-1) ≤ 2/L := by
  have hp := sqrt_pos.mpr (by linarith : 0 < y)
  have ht : L ≤ √y := (le_sqrt (by linarith) (by linarith)).mpr hu
  rw [div_le_div_iff₀ (by linarith : 0 < y-1) (by linarith)]
  nlinarith [sq_sqrt (by linarith : 0 ≤ y)]

lemma fee_nonneg {L : ℝ} (hl : 1 < L) (N p) : 0 ≤ fee N L p := by
  exact add_nonneg (add_nonneg (base_nonneg _) (small_nonneg hl _ _)) (big_nonneg hl _ _)

set_option maxHeartbeats 2050000 in
lemma local_exp {L : ℝ} (hl : 1 < L) (ht : 2 ≤ log L) (hn : 0 < N) (he : Even N) (p : ℕ) :
    0 ≤ 1 + W N p ∧
    1 + |W N p| * (p:ℝ)^(1/log L) ≤ (1 + W N p)*exp (fee N L p) := by
  have hfree := base_nonneg p
  have hsmall := small_nonneg hl N p
  have hbig := big_nonneg hl N p
  have hn' := fee_nonneg hl N p
  have hh : 1 ≤ exp (fee N L p) := one_le_exp hn'
  have hfee : 1 + fee N L p ≤ exp (fee N L p) := by
    rw [add_comm]; exact add_one_le_exp _
  unfold W
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    have hx : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpd : (0:ℝ) < p-1 := by linarith
    have hpow : (p:ℝ)^(1/log L) ≤ √(p:ℝ) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by norm_num) ht)
    by_cases hd : p ∣ N
    · rw [ite_eq_left hd,show ((p:ℝ)-1)/((p:ℝ)-1)^2 = 1/((p:ℝ)-1) by field_simp]
      have hi := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
      have h : ((p:ℝ)^(1/log L)-1)/((p:ℝ)-1) ≤ fee N L p := by
        by_cases hu : (p:ℝ) ≤ L^2
        · have e : smallFee N L p = 18/log L*(log p/p) := ite_eq_left ⟨hi,hu⟩
          unfold fee
          linarith only [hfree,hbig,e,small_power hl hx hu]
        · have e : bigFee N L p = 2/L := ite_eq_left hi
          have h1 := (div_le_div_of_nonneg_right (show (p:ℝ)^(1/log L)-1 ≤ √(p:ℝ)-1 by linarith) hpd.le).trans
            (big_power hl hx (not_le.mp hu).le)
          unfold fee
          linarith only [hfree,hsmall,e,h1]
      refine ⟨by positivity,?_⟩
      rw [abs_of_pos (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hfee (by positivity))
      have hb : 0 ≤ 1/((p:ℝ)-1) * fee N L p := by positivity
      rw [sub_div] at h
      rw [div_mul_eq_mul_div,one_mul]
      linarith only [h,hb]
    · have hp3 : 3 ≤ p := by
        have hh : p ≠ 2 := by rintro rfl; exact hd (even_iff_two_dvd.mp he)
        have := hp.two_le; omega
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp3
      rw [ite_eq_right hd,zero_sub]
      have h0 : 0 ≤ 1 + (-1:ℝ)/((p:ℝ)-1)^2 := by
        rw [neg_div,← sub_eq_add_neg]
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
      exact ⟨h0,(away_bound hp3 hpow).trans (mul_le_mul_of_nonneg_left
        ((by unfold fee; linarith : 1 + baseFee p ≤ 1 + fee N L p).trans hfee) h0)⟩
  · simp [hp,hh]

lemma power_prod (t : Finset ℕ) (x : ℝ) :
    ((∏ p ∈ t, p : ℕ):ℝ)^x = ∏ p ∈ t, (p:ℝ)^x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,mul_rpow (by positivity) (by positivity),ih]

set_option maxHeartbeats 2050000 in
lemma finite_euler (N : ℕ) (z : ℝ) (U T : Finset ℕ)
    (ht : U.biUnion Nat.primeFactors ⊆ T) :
    (∑ q ∈ U, |a N q| * (q:ℝ)^z) ≤ ∏ p ∈ T, (1+|W N p| * (p:ℝ)^z) := by
  have eq : (∑ q ∈ U, |a N q| * (q:ℝ)^z) =
      ∑ q ∈ U.filter Squarefree, |a N q| * (q:ℝ)^z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hh
    have h : ¬Squarefree q := fun h => hh (mem_filter.mpr ⟨hq,h⟩)
    simp [a,h]
  rw [eq,prod_one_add]
  refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ (fun _ _ _ => prod_nonneg fun p _ => by positivity)
  · intro i hi j hj he
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hi).2,he,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hj).2]
  · intro s hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr fun p hp => ht (mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,hp⟩)
  · intro q hq
    have hs := (mem_filter.mp hq).2
    rw [factor N hs,abs_prod,prod_mul_distrib,← power_prod,Nat.prod_primeFactors_of_squarefree hs]

set_option maxHeartbeats 2050000 in
/-- A relative moment bound for squarefree Ramanujan coefficients.
The exponent depends on the logarithmic scale L. -/
theorem ramanujan_moment {L : ℝ} (hl : 1 < L) (ht : 2 ≤ log L)
    (hn : 2 ≤ N) (he : Even N) (hn' : log N ≤ 2*L) (U : Finset ℕ) :
    (∑ q ∈ U, |a N q| * (q:ℝ)^(1/log L)) ≤ S N * exp 96 := by
  have hnp : 0 < N := by omega
  have hlim : Tendsto (fun T : Finset ℕ => ∏ p ∈ T, (1+W N p)) atTop (𝓝 (S N)) := by
    have hu := (multipliable_one_add_of_summable (normW hnp)).hasProd
    rw [normalized hn he] at hu
    exact hu
  refine ge_of_tendsto (hlim.mul_const (exp 96)) ?_
  filter_upwards [eventually_ge_atTop (U.biUnion Nat.primeFactors)] with T hT
  refine (finite_euler _ _ U T hT).trans ?_
  have h := local_exp hl ht hnp he
  calc
    _ ≤ ∏ p ∈ T, (1 + W N p)*exp (fee N L p) :=
      prod_le_prod₀ (fun p _ => by positivity) (fun p _ => (h p).2)
    _ ≤ (∏ p ∈ T, (1+W N p)) * exp 96 := by
      rw [prod_mul_distrib,← Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (fee_sum hl hnp hn' T))
        (prod_nonneg fun p _ => (h p).1)

def singular (X N : ℕ) := ∑ q ∈ Icc 1 (Q X), a N q

lemma Q_lower (hl : 2 ≤ log X) : (log X)^150 ≤ (Q X:ℝ) := by
  have h : 1 ≤ log X := by linarith
  have h1 : (log X)^150 + 1 ≤ (log X)^500 := calc
    _ ≤ (log X)^151 := by rw [pow_succ]; nlinarith [one_le_pow₀ (n := 150) h]
    _ ≤ _ := pow_le_pow_right₀ h (by decide)
  exact le_of_sub_nonneg (by unfold Q; linarith [Nat.lt_floor_add_one ((log X)^500)])

lemma weight_lower (hl : 2 ≤ log X) (hq : Q X < q) :
    exp 150 ≤ (q:ℝ)^(1/log (log X)) := by
  have hl' : 1 < log X := by linarith
  have hp := log_pos hl'
  have he := (Q_lower hl).trans (by exact_mod_cast hq.le : (Q X:ℝ) ≤ q)
  have hd : 0 < log X := by linarith
  refine le_trans (le_of_eq ?_) (rpow_le_rpow (by positivity : 0 ≤ (log X)^150) he (by positivity))
  rw [rpow_def_of_pos (by positivity),log_pow]
  congr 1
  push_cast
  field_simp

lemma exp_saving : exp 96 ≤ (0.000001:ℝ)*exp 150 := by
  have h : (1000000:ℝ) ≤ exp 54 := calc
    _ ≤ (2:ℝ)^20 := by norm_num
    _ ≤ (exp 1)^20 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    _ = exp 20 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  rw [show (150:ℝ) = 96+54 by norm_num,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos 96).le]

set_option maxHeartbeats 2050000 in
/-- Uniform lower approximation of the singular series in a doubling interval.
This controls the truncation relative to S, also for highly divisible N. -/
theorem singular_lower (hx : 2 ≤ X) (hl : 2 ≤ log X) (ht : 2 ≤ log (log X))
    (hn : X ≤ N) (hn' : N ≤ 2*X) (he : Even N) :
    (1 - 0.000001)*S N ≤ singular X N := by
  have hnp : 0 < N := by omega
  have hL : log N ≤ 2*log X := le_trans (log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast hn')) (log_two_le hx)
  have hLim : Tendsto (fun U : Finset ℕ => ∑ q ∈ U, a N q) atTop (𝓝 (S N)) := by
    have h := product_sum hnp
    rw [normalized (hx.trans hn) he] at h
    exact h
  have hUpper : S N - singular X N ≤ 0.000001*S N := by
    refine le_of_tendsto (hLim.sub_const (singular X N)) ?_
    filter_upwards [eventually_ge_atTop (Icc 1 (Q X))] with U hu
    change (∑ q ∈ U, a N q) - ∑ q ∈ Icc 1 (Q X), a N q ≤ _
    rw [← sum_sdiff_eq_sub hu]
    apply le_of_mul_le_mul_right _ (exp_pos 150)
    rw [sum_mul]
    refine le_trans ?_ ((ramanujan_moment (by linarith) ht (hx.trans hn) he hL
      (U \ Icc 1 (Q X))).trans ?_)
    · refine sum_le_sum fun q hq => ?_
      by_cases h0 : q = 0
      · simp [h0,a]
      have h : Q X < q := by
        have := (mem_sdiff.mp hq).2
        simp only [mem_Icc] at this
        omega
      exact mul_le_mul (le_abs_self _) (weight_lower hl h) (exp_pos _).le (abs_nonneg _)
    · linarith only [mul_le_mul_of_nonneg_left exp_saving (Spos N).le]
  linarith

def wlog (n : ℕ) := 1 / log (max 2 n : ℕ)
def band (X : ℕ) := Icc 2 (2*X)
def kernel (X N : ℕ) (t : ℝ) := ((D X t)^2 * e (-(N:ℝ)*t)).re

lemma wlog_spec : Antitone wlog ∧ (∀ n, 0 ≤ wlog n) ∧ wlog 0 ≤ 2 := by
  have hp (n) : (2:ℝ) ≤ (max 2 n:ℕ) := by exact_mod_cast le_max_left 2 n
  have hl (n : ℕ) : 0 < log (max 2 n:ℕ) := log_pos (by linarith [hp n])
  refine ⟨fun i j h => one_div_le_one_div_of_le (hl i) (log_le_log
    (by linarith [hp i]) (by exact_mod_cast max_le_max le_rfl h)),fun n => (one_div_pos.mpr (hl n)).le,?_⟩
  norm_num [wlog]
  rw [← one_div,div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  linarith [log_two_gt_d9]

lemma D_eq (X : ℕ) (t : ℝ) :
    D X t = ∑ n ∈ band X, (wlog n:ℂ)*e (n*t) := by
  refine sum_congr rfl fun n hn => ?_
  rw [wlog,max_eq_right (mem_Icc.mp hn).1,Complex.ofReal_div,Complex.ofReal_one]
  ring

lemma D_cont (X : ℕ) : Continuous (D X) := by
  rw [show D X = poly (band X) wlog from funext (D_eq X)]
  exact cont_poly _ _

lemma ker_cont (X N : ℕ) : Continuous (kernel X N) := by
  have := D_cont X
  unfold kernel e
  fun_prop

lemma D_trivial (X : ℕ) (t : ℝ) : ‖D X t‖ ≤ 4*X := by
  rw [D_eq]
  have hm (n) (_ : n ∈ band X) : ‖(wlog n:ℂ)*e (n*t)‖ ≤ 2 := by
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_of_nonneg (wlog_spec.2.1 n)]
    exact (wlog_spec.1 (Nat.zero_le n)).trans wlog_spec.2.2
  refine (norm_sum_le _ _).trans ((sum_le_sum hm).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h : ((band X).card:ℝ) ≤ 2 * X := by
    have hb : (band X).card ≤ 2 * X := by rw [band,Nat.card_Icc]; omega
    exact_mod_cast hb
  linarith

open OAI.Problem337.RationalPhaseSpacing
set_option maxHeartbeats 2050000 in
lemma D_tail (X : ℕ) (ht : 0 < t) (ht' : t < 1) :
    ‖D X t‖ ≤ 4 * (1/min t (1-t)) := by
  have he : D X t = ∑ j ∈ range (2*X+1), if 1 < j then (wlog j:ℂ)*phase (t*j) else 0 := by
    rw [← sum_filter,D_eq]
    have eq : (range (2*X+1)).filter (fun j => 1 < j) = band X := by
      ext j; simp [band]; omega
    rw [eq]
    exact sum_congr rfl fun j _ => by rw [ee,mul_comm (j:ℝ)]
  rw [he]
  have hm := norm_sum_tail wlog wlog_spec.1 wlog_spec.2.1 wlog_spec.2.2 (2*X+1) 1 t
  norm_num only [show (2:ℝ)*2 = 4 by norm_num] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ((geometricBound_le_truncatedInv ..).trans ?_)
    (by norm_num))
  have hp : 0 < min t (1-t) := lt_min ht (by linarith)
  rw [truncatedInv,intDistance,Int.fract_eq_self.mpr ⟨ht.le,ht'⟩,ite_eq_right hp.ne']
  exact min_le_right _ _

lemma ker_far (X N : ℕ) (ht : 0 < t) (ht' : t < 1) :
    kernel X N t ≤ 16*(t^(-2:ℤ)+(1-t)^(-2:ℤ)) := by
  unfold kernel
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_e,mul_one,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (D_tail X ht ht') _).trans ?_
  rw [mul_pow,one_div,inv_pow,show (4:ℝ)^2 = 16 by norm_num]
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by decide,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 2050000 in
lemma far_integral (X N : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1-δ) :
    (∫ t in δ..1-δ, kernel X N t) ≤ 32/δ := by
  have h0 : 0 ∉ Set.uIcc δ (1-δ) := by rw [Set.uIcc_of_le hd']; exact fun h => (not_le.mpr hd) h.1
  have h1 : IntervalIntegrable (fun t => t^(-2:ℤ)) volume δ (1-δ) := by
    apply ContinuousOn.intervalIntegrable
    simp only [show (-2:ℤ) = -((2:ℕ):ℤ) by decide,zpow_neg,zpow_natCast]
    exact (continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero _ (by exact fun h => h0 (h ▸ hy))
  have h2 : IntervalIntegrable (fun t => (1-t)^(-2:ℤ)) volume δ (1-δ) := by
    simpa using (h1.symm.comp_sub_left 1)
  have h3 : (∫ t in δ..1-δ, t^(-2:ℤ)) ≤ 1/δ := by
    rw [integral_zpow (Or.inr ⟨by decide,h0⟩)]
    have := inv_nonneg.mpr (show 0 ≤ 1-δ by linarith)
    norm_num
    linarith
  have h4 : (∫ t in δ..1-δ, (1-t)^(-2:ℤ)) ≤ 1/δ := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => y^(-2:ℤ)) 1]
    simpa using h3
  refine (intervalIntegral.integral_mono_on hd' ((ker_cont X N).intervalIntegrable _ _)
    ((h1.add h2).const_mul 16) (fun t ht => ker_far X N (hd.trans_le ht.1) (by linarith [ht.2]))).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h1 h2]
  exact (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

lemma periodic_phase (n : ℕ) (t : ℝ) : e (n*(t+1)) = e (n*t) := by
  rw [mul_add,mul_one]
  change RamanujanDivisorExpansion.E _ = RamanujanDivisorExpansion.E _
  rw [RamanujanDivisorExpansion.E_add,RamanujanDivisorExpansion.E_nat,mul_one]

lemma e_neg (t : ℝ) : e (-t) = conj (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

lemma periodic_neg (n : ℕ) (t : ℝ) : e (-(n:ℝ)*(t+1)) = e (-(n:ℝ)*t) := by
  rw [neg_mul,e_neg,neg_mul,e_neg,periodic_phase]

lemma periodic_K (X N : ℕ) : Function.Periodic (kernel X N) 1 := by
  intro t
  have h : D X (t+1) = D X t := by unfold D; simp_rw [periodic_phase]
  rw [kernel,kernel,h,periodic_neg]

lemma join_arcs {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) (δ : ℝ) :
    (∫ t in (1-δ)..1, f t) + (∫ t in (0:ℝ)..δ, f t) = ∫ t in -δ..δ, f t := by
  have h := intervalIntegral.integral_comp_add_right (a := -δ) (b := 0) f 1
  simp only [hp _,zero_add,neg_add_eq_sub] at h
  rw [← h]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
    (hf.intervalIntegrable ..)

lemma ker_near (X N : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1-δ) :
    (∫ t in (0:ℝ)..1, kernel X N t) - 32/δ ≤ ∫ t in -δ..δ, kernel X N t := by
  have hi := (ker_cont X N).intervalIntegrable (μ := volume)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ (1-δ))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1-δ)) (hi (1-δ) 1)
  linarith only [h1,h2,far_integral X N hd hd',join_arcs (ker_cont X N) (periodic_K X N) δ]

lemma e_add (x y : ℝ) : e (x+y) = e x * e y :=
  RamanujanDivisorExpansion.E_add _ _

lemma rorth (m n : ℕ) :
    (∫ t in (0:ℝ)..1, (e (((m:ℝ)-n)*t)).re) = if m=n then 1 else 0 := by
  have h : IntegrableOn (fun t : ℝ => e (((m:ℝ)-n)*t)) RoughExceptions.unit := by
    apply Continuous.integrableOn_Icc
    unfold e; fun_prop
  have e1 := integral_re h
  rw [orthog] at e1
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine e1.trans ?_
  split <;> simp

set_option maxHeartbeats 2050000 in
lemma kernel_integral (X N : ℕ) :
    (∫ t in (0:ℝ)..1, kernel X N t) =
      ∑ m ∈ band X, ∑ n ∈ band X, wlog m * wlog n * (if m+n=N then 1 else 0) := by
  let V (m n : ℕ) (t : ℝ) := wlog m*wlog n*(e ((((m+n:ℕ):ℝ)-N)*t)).re
  have h (t : ℝ) : kernel X N t = ∑ m ∈ band X, ∑ n ∈ band X, V m n t := by
    rw [kernel,D_eq,sq,sum_mul,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold V
    rw [mul_mul_mul_comm,← e_add]
    rw [mul_assoc,← e_add,← Complex.ofReal_mul,Complex.re_ofReal_mul]
    rw [show (m:ℝ)*t+n*t+ -(N:ℝ)*t = (((m+n:ℕ):ℝ)-N)*t by push_cast; ring]
  have hv (m n : ℕ) : Continuous (V m n) := by unfold V e; fun_prop
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum (band X) (fun n _ => hv m n)).intervalIntegrable ..)]
  refine sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hv m n).intervalIntegrable ..)]
  refine sum_congr rfl fun n _ => ?_
  unfold V
  rw [intervalIntegral.integral_const_mul,rorth]

set_option maxHeartbeats 2050000 in
lemma full_lower (hx : 5 ≤ X) (hn : X ≤ N) (hn' : N ≤ 2*X) :
    ((N:ℝ)-3)/(log N)^2 ≤ ∫ t in (0:ℝ)..1, kernel X N t := by
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hl := wlog_spec.2.1
  have hm (m : ℕ) (h : m ∈ Icc 2 (N-2)) :
      1/(log N)^2 ≤ ∑ n ∈ band X, wlog m*wlog n*(if m+n=N then 1 else 0) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have he : N-m ∈ band X := mem_Icc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (single_le_sum (f := fun n => wlog m*wlog n*(if m+n=N then (1:ℝ) else 0))
      (fun n _ => mul_nonneg (mul_nonneg (hl _) (hl _)) (by split <;> norm_num)) he)
    rw [ite_eq_left (show m+(N-m) = N by omega),mul_one]
    have eq : wlog N = 1/log N := by rw [wlog,max_eq_right (by omega : 2 ≤ N)]
    rw [one_div,← inv_pow,sq,← one_div,← eq]
    exact mul_le_mul (wlog_spec.1 (by omega)) (wlog_spec.1 (by omega)) (hl _) (hl _)
  rw [kernel_integral]
  have sub : Icc 2 (N-2) ⊆ band X := fun m h =>
    mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (by omega)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hl _) (hl _)) (by split <;> norm_num)))
  refine le_trans ?_ (sum_le_sum hm)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show N-2+1-2=N-3 by omega,Nat.cast_sub (by omega : 3 ≤ N)]
  push_cast
  exact le_of_eq (by ring)

def boxes (R : ℕ) := (Icc 1 R ×ˢ range (R+1)).filter
  (fun z : ℕ × ℕ => z.2 ≤ z.1 ∧ z.2.Coprime z.1)
def core (R : ℕ) := (boxes R).erase (1,1)
def center (z : ℕ × ℕ) := (z.2:ℝ)/z.1
def arc (δ : ℝ) (z : ℕ × ℕ) := Set.Icc (0:ℝ) 1 ∩ Set.Icc (center z - δ) (center z + δ)
def radius (X : ℕ) := (Q X:ℝ)/X
def zone (X : ℕ) := {t : ℝ | t ∈ Set.Icc 0 1 ∧ major X t}

lemma boxes_iff (z : ℕ × ℕ) : z ∈ boxes R ↔
    1 ≤ z.1 ∧ z.1 ≤ R ∧ z.2 ≤ z.1 ∧ z.2.Coprime z.1 := by
  simp only [boxes,mem_filter,mem_product,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨⟨h,h'⟩,_⟩,hl,hd⟩; exact ⟨h,h',hl,hd⟩
  · rintro ⟨h,h',hl,hd⟩; exact ⟨⟨⟨h,h'⟩,by omega⟩,hl,hd⟩

lemma core_iff (z : ℕ × ℕ) : z ∈ core R ↔
    1 ≤ z.1 ∧ z.1 ≤ R ∧ z.2 < z.1 ∧ z.2.Coprime z.1 := by
  rw [core,mem_erase,boxes_iff]
  constructor
  · rintro ⟨hne,h,h',hl,hd⟩
    refine ⟨h,h',lt_of_le_of_ne hl (fun he => ?_),hd⟩
    rw [he,Nat.coprime_self] at hd
    exact hne (Prod.ext hd (he.trans hd))
  · rintro ⟨h,h',hl,hd⟩
    exact ⟨by rintro rfl; exact (lt_irrefl _ hl),h,h',hl.le,hd⟩

set_option maxHeartbeats 2050000 in
lemma zone_eq (X : ℕ) : zone X = ⋃ z ∈ boxes (Q X), arc (radius X) z := by
  ext t
  simp only [zone,Set.mem_ofPred_eq,Set.mem_iUnion,arc,Set.mem_inter_iff,Set.mem_Icc]
  constructor
  · rintro ⟨ht,q,b,hq,hq',hb,hc,he⟩
    rw [abs_le] at he
    refine ⟨(q,b),(boxes_iff _).mpr ⟨hq,hq',hb,hc⟩,ht,?_⟩
    change (b:ℝ)/q-(Q X:ℝ)/X ≤ t ∧ t ≤ (b:ℝ)/q+(Q X:ℝ)/X
    constructor <;> linarith
  · rintro ⟨⟨q,b⟩,hz,ht,hl,hr⟩
    obtain ⟨hq,hq',hb,hc⟩ := (boxes_iff _).mp hz
    refine ⟨ht,q,b,hq,hq',hb,hc,?_⟩
    simp only [center,radius] at hl hr
    rw [abs_le]
    constructor <;> linarith

set_option maxHeartbeats 2050000 in
lemma separated (hs : 2*δ*(R:ℝ)^2 < 1) {z y : ℕ × ℕ}
    (hz : z ∈ boxes R) (hy : y ∈ boxes R) (hne : z ≠ y) :
    2*δ < |center z - center y| := by
  obtain ⟨hz,hz',-,hc⟩ := (boxes_iff _).mp hz
  obtain ⟨hy,hy',-,hc'⟩ := (boxes_iff _).mp hy
  have hneq : z.2*y.1 ≠ y.2*z.1 := by
    intro h
    have hd := hc.symm.dvd_of_dvd_mul_left (show z.1 ∣ z.2*y.1 by rw [h]; exact dvd_mul_left _ _)
    have hd' := hc'.symm.dvd_of_dvd_mul_left (show y.1 ∣ y.2*z.1 by rw [← h]; exact dvd_mul_left _ _)
    have he := Nat.dvd_antisymm hd hd'
    rw [he] at h
    exact hne (Prod.ext he (Nat.mul_right_cancel hy h))
  have hmul : (1:ℝ) ≤ |(z.2:ℝ)*y.1 - y.2*z.1| := by
    rcases lt_or_gt_of_ne hneq with h|h
    · have h' : (z.2:ℝ)*y.1 + 1 ≤ y.2*z.1 := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [neg_le_abs ((z.2:ℝ)*y.1 - y.2*z.1)]
    · have h' : (y.2:ℝ)*z.1 + 1 ≤ z.2*y.1 := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [le_abs_self ((z.2:ℝ)*y.1 - y.2*z.1)]
  by_cases hδ : 0 ≤ δ
  · rw [center,center,div_sub_div _ _ (by positivity) (by positivity),mul_comm (z.1:ℝ) (y.2:ℝ),abs_div,
      abs_of_pos (by positivity : (0:ℝ) < z.1*y.1),lt_div_iff₀ (by positivity)]
    have hx : (z.1:ℝ)*y.1 ≤ (R:ℝ)^2 := by rw [sq]; gcongr
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_lt (hs.trans_le hmul)
  · exact lt_of_lt_of_le (by linarith) (abs_nonneg _)

lemma arcs_disjoint (hs : 2*δ*(R:ℝ)^2 < 1) :
    (boxes R : Set (ℕ × ℕ)).Pairwise (Function.onFun Disjoint (arc δ)) := by
  intro z hz y hy hne
  refine Set.disjoint_left.mpr fun t ht ht' => ?_
  have h := separated hs hz hy hne
  exact (not_le.mpr h) (abs_le.mpr (by
    constructor <;> linarith [ht.2.1,ht.2.2,ht'.2.1,ht'.2.2]))

lemma arc_inner (hd : 0 ≤ δ) (hs : 2*δ*(R:ℝ)^2 < 1) (hr : 1 ≤ R)
    {z : ℕ × ℕ} (hz : z ∈ core R) (h0 : z ≠ (1,0)) :
    arc δ z = Set.Icc (center z-δ) (center z+δ) := by
  have h1 : (1,1) ∈ boxes R := (boxes_iff _).mpr ⟨by decide,hr,le_rfl,by decide⟩
  have h2 : (1,0) ∈ boxes R := (boxes_iff _).mpr ⟨by decide,hr,by decide,by decide⟩
  obtain ⟨hne,hi⟩ := mem_erase.mp hz
  obtain ⟨hp,_,hl,_⟩ := (boxes_iff _).mp hi
  have hc : center z ≤ 1 := (div_le_one (by positivity : (0:ℝ) < z.1)).mpr (by exact_mod_cast hl)
  have hn : 0 ≤ center z := by unfold center; positivity
  have ha := separated hs hi h1 hne
  have hb := separated hs hi h2 h0
  rw [show center (1,1) = 1 by simp [center], abs_of_nonpos (by linarith)] at ha
  rw [show center (1,0) = 0 by simp [center],sub_zero,abs_of_nonneg hn] at hb
  exact Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) (by linarith))

set_option maxHeartbeats 2050000 in
lemma integral_arcs (hr : 1 ≤ R) (hd : 0 ≤ δ) (hd' : δ ≤ 1-δ) (hs : 2*δ*(R:ℝ)^2 < 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in ⋃ z ∈ boxes R, arc δ z, f t) =
      ∑ z ∈ core R, ∫ β in -δ..δ, f (center z + β) := by
  have h1 : (1,1) ∈ boxes R := (boxes_iff _).mpr ⟨by decide,hr,le_rfl,by decide⟩
  have h0 : (1,0) ∈ core R := (core_iff _).mpr ⟨by decide,hr,by decide,by decide⟩
  let g (z : ℕ × ℕ) := ∫ t in arc δ z, f t
  let F (z : ℕ × ℕ) := ∫ β in -δ..δ, f (center z+β)
  have e1 : g (1,1) = ∫ t in (1-δ)..1, f t := by
    have eq : arc δ (1,1) = Set.Icc (1-δ) 1 := by
      rw [arc,show center (1,1) = 1 by simp [center]]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]; constructor
      · intro h; exact ⟨h.2.1,h.1.2⟩
      · intro h; exact ⟨⟨by linarith [h.1],h.2⟩,h.1,by linarith [h.2]⟩
    unfold g
    rw [eq,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]
  have e0 : g (1,0) = ∫ t in (0:ℝ)..δ, f t := by
    have eq : arc δ (1,0) = Set.Icc 0 δ := by
      rw [arc,show center (1,0) = 0 by simp [center],zero_add]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]; constructor
      · intro h; exact ⟨h.1.1,h.2.2⟩
      · intro h; exact ⟨⟨h.1,by linarith [h.2]⟩,by linarith [h.1],h.2⟩
    unfold g
    rw [eq,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hd]
  have he : g (1,1) + g (1,0) = F (1,0) := by
    unfold F
    simp only [e1,e0,show center (1,0) = 0 by simp [center],zero_add,join_arcs hf hp]
  have hi : (∑ z ∈ (core R).erase (1,0), g z) = ∑ z ∈ (core R).erase (1,0), F z := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    unfold g F
    rw [arc_inner hd hs hr hz hne,intervalIntegral.integral_comp_add_left,← sub_eq_add_neg,
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]
  rw [integral_biUnion_finset (s := arc δ) (boxes R) (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
    (arcs_disjoint hs) (fun z _ => hf.integrableOn_Icc.mono_set Set.inter_subset_left)]
  change (∑ z ∈ boxes R, g z) = ∑ z ∈ core R, F z
  rw [← add_sum_erase _ g h1]
  change g (1,1) + ∑ z ∈ core R, g z = _
  rw [← add_sum_erase _ g h0,← add_sum_erase _ F h0,← add_assoc,he,hi]

def cm (q : ℕ) : ℝ := (ArithmeticFunction.moebius q:ℝ) / (q.totient:ℝ)
def res (N : ℕ) (z : ℕ × ℕ) : ℂ := (cm z.1:ℂ)^2 * e (-(N:ℝ)*center z)

lemma cm_bound (q : ℕ) (hq : 1 ≤ q) : |cm q| ≤ 1 := by
  rw [cm,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient),div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)]
  exact (μabs q).trans (by exact_mod_cast Nat.totient_pos.mpr hq)

set_option maxHeartbeats 2050000 in
lemma ramanujan_sum (N q : ℕ) (hq : 1 ≤ q) :
    (∑ b ∈ (range q).filter (fun b => b.Coprime q), e (-(N:ℝ)*((b:ℝ)/q))) = (c q N:ℂ) := by
  have hh := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (-(N:ℤ)) hq
  have hd : (q.gcd N).divisors = q.divisors.filter (fun d => d ∣ N) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,Ne.symm (by omega : 0 ≠ q),
      (Nat.gcd_pos_of_pos_left _ hq).ne']
  simp only [Int.natAbs_neg,Int.natAbs_natCast,hd] at hh
  unfold c
  push_cast
  rw [hh]
  refine sum_congr rfl fun b _ => ?_
  change e _ = e _
  congr 1
  push_cast
  ring

lemma res_sum (N q : ℕ) (hq : 1 ≤ q) :
    (∑ b ∈ (range q).filter (fun b => b.Coprime q), res N (q,b)) = (a N q:ℂ) := by
  have hc : cm q ^ 2 * c q N = a N q := by
    rw [cm,div_pow,← Int.cast_pow,ArithmeticFunction.moebius_sq,a]
    split <;> simp <;> ring
  unfold res center
  simp only
  rw [← mul_sum,ramanujan_sum N q hq,← hc,Complex.ofReal_mul,Complex.ofReal_pow]

set_option maxHeartbeats 2050000 in
lemma all_res (X N : ℕ) : (∑ z ∈ core (Q X), res N z) = (singular X N:ℂ) := by
  have h : core (Q X) = (Icc 1 (Q X) ×ˢ range (Q X)).filter
      (fun z => z.2 < z.1 ∧ z.2.Coprime z.1) := by
    ext z
    rw [core_iff,mem_filter,mem_product,mem_Icc,mem_range]
    constructor
    · rintro ⟨a,b,c,d⟩; exact ⟨⟨⟨a,b⟩,by omega⟩,c,d⟩
    · rintro ⟨⟨⟨a,b⟩,_⟩,c,d⟩; exact ⟨a,b,c,d⟩
  rw [h,sum_filter,sum_product,singular,Complex.ofReal_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp,hq⟩ := mem_Icc.mp hq
  have he : (range (Q X)).filter (fun b => b < q ∧ b.Coprime q) =
      (range q).filter (fun b => b.Coprime q) := by
    ext b
    simp only [mem_filter,mem_range]
    exact ⟨fun h => h.2,fun h => ⟨h.1.trans_le hq,h⟩⟩
  rw [← sum_filter,he,res_sum N q hp]

lemma core_card (R : ℕ) : ((core R).card:ℝ) ≤ (R:ℝ)^2 := by
  have hs : core R ⊆ Icc 1 R ×ˢ range R := by
    intro z hz
    obtain ⟨hp,h,hl,_⟩ := (core_iff _).mp hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,h⟩,mem_range.mpr (hl.trans_le h)⟩
  have h := card_le_card hs
  rw [card_product,Nat.card_Icc, Nat.add_sub_cancel,card_range,← sq] at h
  exact_mod_cast h

def err (X : ℕ) := (X:ℝ)/(log X)^3000
def model (X : ℕ) (b : ℝ) (z : ℕ × ℕ) (β : ℝ) := (b:ℂ)*(cm z.1:ℂ) * D X β
def integrand (G H : ℝ → ℂ) (N : ℕ) (t : ℝ) := (G t * H t * e (-(N:ℝ)*t)).re
def mainTerm (X N : ℕ) (b d : ℝ) (z : ℕ × ℕ) (β : ℝ) :=
  (model X b z β * model X d z β * e (-(N:ℝ)*(center z + β))).re

lemma model_bound {G : ℝ → ℂ} {b β : ℝ} (h : approx X G b)
    (hb : 0 ≤ b) (hb' : b ≤ 3) {z : ℕ × ℕ} (hz : z ∈ core (Q X))
    (ht : |β| ≤ radius X) :
    ‖G (center z+β) - model X b z β‖ ≤ err X ∧ ‖model X b z β‖ ≤ 12 * X := by
  obtain ⟨hp,hq,hl,hc⟩ := (core_iff _).mp hz
  constructor
  · unfold model cm
    rw [Complex.ofReal_div,← mul_div_assoc]
    exact h z.1 z.2 hp hq hl.le hc β ht
  · rw [model,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hb,
      Real.norm_eq_abs]
    have hu := cm_bound _ hp
    exact (mul_le_mul (mul_le_mul hb' hu (abs_nonneg _) (by norm_num))
      (D_trivial X β) (norm_nonneg _) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 2050000 in
lemma model_error {G H : ℝ → ℂ} {b d β : ℝ} (h1 : approx X G b) (h2 : approx X H d)
    (hb : 0 ≤ b) (hb' : b ≤ 3) (hd : 0 ≤ d) (hd' : d ≤ 3)
    (hl : 1 ≤ log X) {z : ℕ × ℕ} (hz : z ∈ core (Q X)) (ht : |β| ≤ radius X) (N : ℕ) :
    mainTerm X N b d z β - integrand G H N (center z + β) ≤ 25 * X * err X := by
  obtain ⟨hg,hg'⟩ := model_bound h1 hb hb' hz ht
  obtain ⟨hh,hh'⟩ := model_bound h2 hd hd' hz ht
  have e0 : err X ≤ X := div_le_self (by positivity) (one_le_pow₀ hl)
  have he : 0 ≤ err X := by unfold err; positivity
  have hH : ‖H (center z + β)‖ ≤ 13 * X := by
    have h := norm_sub_le (H (center z + β) - model X d z β) (-model X d z β)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    linarith
  rw [mainTerm,integrand,← Complex.sub_re,← sub_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_e,mul_one,norm_sub_rev,
    show G (center z+β)*H (center z+β) - model X b z β * model X d z β =
      (G (center z+β)-model X b z β)*H (center z+β) +
        model X b z β*(H (center z+β)-model X d z β) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hg hH (norm_nonneg _) he)
    (mul_le_mul hg' hh (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma total_model (X N : ℕ) (b d β : ℝ) :
    (∑ z ∈ core (Q X), mainTerm X N b d z β) =
      b*d*singular X N * kernel X N β := by
  have he (z : ℕ × ℕ) : mainTerm X N b d z β =
      ((((b*d:ℝ):ℂ)*res N z)*((D X β)^2*e (-(N:ℝ)*β))).re := by
    unfold mainTerm model res
    rw [mul_add,e_add,Complex.ofReal_mul]
    congr 1
    ring
  simp_rw [he]
  rw [← Complex.re_sum,← sum_mul,← mul_sum,all_res,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,kernel]

def loss (X : ℕ) := (Q X:ℝ)^2 * (25*X*err X)

lemma pointwise {G H : ℝ → ℂ} {b d β : ℝ} (h1 : approx X G b) (h2 : approx X H d)
    (hb : 0 ≤ b) (hb' : b ≤ 3) (hd : 0 ≤ d) (hd' : d ≤ 3)
    (hl : 1 ≤ log X) (ht : |β| ≤ radius X) (N : ℕ) :
    b*d*singular X N * kernel X N β - loss X ≤
    ∑ z ∈ core (Q X), integrand G H N (center z+β) := by
  have he : 0 ≤ err X := by unfold err; positivity
  have h := sum_le_sum fun z hz => model_error h1 h2 hb hb' hd hd' hl hz ht N
  rw [sum_sub_distrib,total_model,sum_const,nsmul_eq_mul] at h
  rw [sub_le_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (core_card _) (by positivity))

set_option maxHeartbeats 2050000 in
lemma reconstruction {G H : ℝ → ℂ} {b d : ℝ} (h1 : approx X G b) (h2 : approx X H d)
    (hb : 0 ≤ b) (hb' : b ≤ 3) (hd : 0 ≤ d) (hd' : d ≤ 3)
    (hg : Continuous G) (hh : Continuous H)
    (hg1 : Function.Periodic G 1) (hh1 : Function.Periodic H 1)
    (hl : 1 ≤ log X) (N : ℕ) (hq : 1 ≤ Q X)
    (hs : 2 * radius X * (Q X:ℝ)^2 < 1) (hs' : radius X ≤ 1-radius X) :
    b*d*singular X N * (∫ t in -radius X..radius X, kernel X N t) -
      2*radius X*loss X ≤ ∫ t in zone X, integrand G H N t := by
  have hδ : 0 ≤ radius X := by unfold radius; positivity
  have hf : Continuous (integrand G H N) := by unfold integrand e; fun_prop
  have hp : Function.Periodic (integrand G H N) 1 := by
    intro t
    rw [integrand,integrand,hg1 t,hh1 t,periodic_neg]
  have hc (z : ℕ × ℕ) (_ : z ∈ core (Q X)) :
      Continuous (fun t => integrand G H N (center z + t)) :=
    hf.comp (continuous_const.add continuous_id)
  let U := core (Q X)
  have hsum := continuous_finsetSum U hc
  have hk := ((ker_cont X N).intervalIntegrable (μ := volume)
    (-radius X) (radius X)).const_mul (b*d*singular X N)
  have hcst : IntervalIntegrable (fun _ => loss X) volume (-radius X) (radius X) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on (by linarith : -radius X ≤ radius X)
    (hk.sub hcst) (hsum.intervalIntegrable _ _)
    (fun t ht => pointwise h1 h2 hb hb' hd hd' hl (abs_le.mpr ht) N)
  rw [intervalIntegral.integral_sub hk hcst,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,show radius X- -radius X = 2*radius X by ring,
    intervalIntegral.integral_finsetSum (fun z hz => (hc z hz).intervalIntegrable ..)] at h
  rw [zone_eq,integral_arcs hq hδ hs' hs hf hp]
  exact h

lemma radius_bounds (hx : 5 ≤ X) (hq : 1 ≤ Q X) (hl : 3 * (log X)^1500 ≤ X) :
    0 < radius X ∧ 2*radius X*(Q X:ℝ)^2 < 1 ∧ radius X ≤ 1-radius X := by
  have h1 : (1:ℝ) ≤ Q X := by exact_mod_cast hq
  have hq' : (Q X:ℝ) ≤ (log X)^500 := Nat.floor_le (by positivity)
  have hk : (Q X:ℝ)^3 ≤ (log X)^1500 := by
    rw [show (1500:ℕ) = 500*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq' _
  have hr : 0 < radius X := by unfold radius; positivity
  have hs : 2*radius X*(Q X:ℝ)^2 < 1 := by
    unfold radius
    field_simp
    linarith [pow_pos (by positivity : (0:ℝ) < Q X) 3]
  exact ⟨hr,hs,by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2*radius X) (one_le_pow₀ (n := 2) h1)]⟩

set_option maxHeartbeats 2050000 in
lemma ker_lower (hx : 1000000 ≤ X) (hl : 100 ≤ log X)
    (hn : X ≤ N) (hn' : N ≤ 2*X)
    (hr : 0 < radius X) (hs : radius X ≤ 1-radius X) :
    (1-0.00001)*((N:ℝ)/(log N)^2) ≤ ∫ t in -radius X..radius X, kernel X N t := by
  have hxn : (X:ℝ) ≤ N := by exact_mod_cast hn
  have hNp : (1000000:ℝ) ≤ N := by exact_mod_cast hx.trans hn
  have hL : 0 < log N := log_pos (by linarith)
  have hN := (log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2*X by exact_mod_cast hn')).trans (log_two_le (by omega))
  have hQ : 32000000 * (log N)^2 ≤ (Q X:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hN 2) (by norm_num)).trans ?_
    refine le_trans ?_ (Q_lower (by linarith : 2 ≤ log X))
    have hh : (128000000:ℝ) ≤ (log X)^148 := le_trans (by norm_num : (128000000:ℝ) ≤ 100^5)
      ((pow_le_pow_left₀ (by norm_num) hl 5).trans (pow_le_pow_right₀ (by linarith) (by decide)))
    rw [show (150:ℕ) = 148+2 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (log X))]
  have hq : (0:ℝ) < Q X := lt_of_lt_of_le (by positivity) hQ
  have htail : 32/radius X ≤ 0.000001*((N:ℝ)/(log N)^2) := by
    rw [radius,div_div_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hq (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hxn (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_left hQ (by positivity : (0:ℝ) ≤ N)]
  refine le_trans ?_ (ker_near X N hr hs)
  have hfull := full_lower (by omega) hn hn'
  have hmain : (1-0.000009)*((N:ℝ)/(log N)^2) ≤ ((N:ℝ)-3)/(log N)^2 := by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    linarith
  linarith only [hmain,hfull,htail]

lemma S_lower (N : ℕ) : 2*RoughExceptions.c ≤ S N := by
  have hc := Cfac_prod.2
  unfold S
  apply le_mul_of_one_le_right (by positivity)
  refine one_le_prod₀ fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : (0:ℝ) < p-2)]
  linarith

set_option maxHeartbeats 2050000 in
lemma loss_bound (hx : 2 ≤ X) (hl : 1 ≤ log X)
    (hL : 200/(0.0001*2*RoughExceptions.c) ≤ log X)
    (hn : X ≤ N) (hn' : N ≤ 2*X) :
    2*radius X*loss X ≤ 0.0001*Y N := by
  have hxn : (X:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : 0 < N := by omega
  have hln := log_pos (by exact_mod_cast hx.trans hn : (1:ℝ) < N)
  have hN := (log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2*X by exact_mod_cast hn')).trans (log_two_le hx)
  have hq' : (Q X:ℝ) ≤ (log X)^500 := Nat.floor_le (by positivity)
  have hk : (Q X:ℝ)^3 ≤ (log X)^1500 := by
    rw [show (1500:ℕ) = 500*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq' _
  have hp : 0 < log X := by linarith
  have hS := Spos N
  have hc := Cfac_prod.2
  have hu : 200 ≤ 0.0001 * S N * (log X)^1498 := by
    refine ((div_le_iff₀ (by positivity : 0 < 0.0001*2*RoughExceptions.c)).mp hL).trans ?_
    rw [mul_comm,mul_assoc (0.0001:ℝ) 2 RoughExceptions.c]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (S_lower _) (by norm_num))
      (le_self_pow₀ hl (by decide)) hp.le (by positivity)
  calc
    _ = 50*(Q X:ℝ)^3*X/(log X)^3000 := by unfold radius loss err; field_simp; ring
    _ ≤ 50*(log X)^1500*X/(log X)^3000 := by gcongr
    _ = 50*X/(log X)^1500 := by field_simp
    _ ≤ _ := by
      unfold Y
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ 50*N*(2*log X)^2 := mul_le_mul (by gcongr) (pow_le_pow_left₀ hln.le hN 2)
          (sq_nonneg _) (by positivity)
        _ = 200*(N*(log X)^2) := by ring
        _ ≤ 0.0001*S N*(log X)^1498 * (N*(log X)^2) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 2050000 in
/-- Recover the uniform lower major contribution on the full dyadic interval
from the two assumed profile approximations. -/
theorem finish :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∀ (G H : ℝ → ℂ) (b d : ℝ), Continuous G → Continuous H →
      Function.Periodic G 1 → Function.Periodic H 1 →
      0 ≤ b → b ≤ 3 → 0 ≤ d → d ≤ 3 → approx X G b → approx X H d →
      ∀ N : ℕ, X ≤ N → N ≤ 2*X → Even N →
        (b*d-0.0005)*Y N ≤ ∫ t in zone X, integrand G H N t := by
  have hlim : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1000000,hlim.eventually (eventually_ge_atTop 100),
    hlim.eventually (eventually_ge_atTop (200/(0.0001*2*RoughExceptions.c))),
    (tendsto_log_atTop.comp hlim).eventually (eventually_ge_atTop 2),
    logSaving 1500 3 zero_lt_one,Q_bounds]
      with X hx hl hu ht hg hq
  rw [rpow_one] at hg
  obtain ⟨hr,hs,hs'⟩ := radius_bounds (by omega) hq.1 hg
  intro G H b d hG hH hpG hpH hb hb' hd hd' h1 h2 N hn hn' he
  have hl1 : 1 ≤ log X := by linarith
  refine le_trans ?_ (reconstruction h1 h2 hb hb' hd hd' hG hH hpG hpH hl1 N hq.1 hs hs')
  have hE := loss_bound (by omega) hl1 hu hn hn'
  have hT := singular_lower (by omega) (by linarith) ht hn hn' he
  have hK := ker_lower hx hl hn hn' hr hs'
  have hS := Spos N
  have hnn : 0 ≤ singular X N := le_trans (by positivity) hT
  have hnn' : 0 ≤ (1-(0.00001:ℝ))*((N:ℝ)/(log N)^2) := by positivity
  have hM := mul_le_mul (mul_le_mul_of_nonneg_left hT (mul_nonneg hb hd)) hK hnn'
    (by positivity)
  have hbd : b*d ≤ 9 := (mul_le_mul hb' hd' hd (by norm_num)).trans_eq (by norm_num)
  have hU := mul_le_mul_of_nonneg_right hbd (Ynn N)
  unfold Y at hU hE ⊢
  simp only [div_eq_mul_inv] at hM hU hE ⊢
  linarith only [hM,hU,hE,show 0 ≤ S N*(N:ℝ)*((log N)^2)⁻¹ by positivity]

end
end MajorRecovery

set_option maxHeartbeats 1500000 in

theorem Conjectures.Goldbach.RoughUniformMajorReconstruction : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let Q := fun X : ℕ => ⌊(Real.log (X:ℝ))^500⌋₊
    let D := fun (X : ℕ) (β : ℝ) =>
      ∑ n ∈ Finset.Icc (2:ℕ) (2*X), e (n*β)/((Real.log (n:ℝ)):ℂ)
    let approx := fun (X : ℕ) (G : ℝ → ℂ) (c : ℝ) =>
      ∀ q a : ℕ, 1 ≤ q → q ≤ Q X → a ≤ q → a.Coprime q →
      ∀ β : ℝ, |β| ≤ (Q X:ℝ)/X →
        ‖G ((a:ℝ)/q + β) - (c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ) /
          ((q.totient:ℝ):ℂ) * D X β‖ ≤ (X:ℝ)/(Real.log (X:ℝ))^3000
    let major := fun (X : ℕ) (t : ℝ) =>
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (Q X:ℝ)/X
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∀ (G H : ℝ → ℂ) (a b : ℝ), Continuous G → Continuous H →
      Function.Periodic G 1 → Function.Periodic H 1 →
      0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → approx X G a → approx X H b →
      ∀ N : ℕ, X ≤ N → N ≤ 2*X → Even N →
        (a*b-0.0005)*Y N ≤ (∫ t in {t : ℝ | t ∈ Set.Icc 0 1 ∧ major X t},
          (G t*H t*e (-(N:ℝ)*t)).re)) := by
  intro C S Y e Q D approx major
  exact MajorRecovery.finish
