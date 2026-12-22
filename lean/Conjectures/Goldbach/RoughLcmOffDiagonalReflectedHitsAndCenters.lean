import Mathlib
import Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum
import Conjectures.Goldbach.RoughAdaptiveSelbergDoubleRadiusDistribution

open Finset Real
open scoped BigOperators
noncomputable section
namespace OffAxis

def mass (δ : ℝ) (p : ℕ) := (p:ℝ) ^ (δ-1)
def price (δ : ℝ) (S : Finset ℕ) :=
  ∏ p ∈ S, (1 - mass δ p)⁻¹

lemma mass_le {δ : ℝ} (hδ : δ ≤ 1/2) {p : ℕ} (hp : 2 ≤ p) :
    mass δ p ≤ 3/4 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold mass
  calc
    _ ≤ (2:ℝ) ^ (δ-1) := rpow_le_rpow_of_nonpos (by norm_num) h (by linarith)
    _ ≤ (2:ℝ) ^ (-(1/2:ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 3/4 := by
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

lemma card_limit {M N : ℕ} (hm : 0 < M) (h : M ≤ N^16) :
    (M.primeFactors.card:ℝ) ≤ 32 * (1 + log N) := by
  have a : 2 ^ M.primeFactors.card ≤ M := by
    calc
      _ = ∏ _p ∈ M.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ M.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)
  have e := log_le_log (by positivity : 0 < (2:ℝ) ^ M.primeFactors.card)
    (show (2:ℝ)^M.primeFactors.card ≤ (N:ℝ)^16 by exact_mod_cast a.trans h)
  rw [log_pow, log_pow] at e
  norm_num at e
  nlinarith [Real.log_two_gt_d9, (show (0:ℝ) ≤ ↑M.primeFactors.card by positivity)]

lemma split_mass {δ L : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hl : 1 ≤ L)
    (hc : 2 * log L * δ ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    mass δ p ≤ (if (p:ℝ) ≤ L ^ 2 then 3 * (p:ℝ)⁻¹ else 0) + 1/L := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hL : 0 < L := by linarith
  have pp : 0 < (p:ℝ) := by linarith
  split
  next e =>
    have hx : (p:ℝ)^δ ≤ 3 := by
      rw [rpow_def_of_pos pp]
      refine le_trans (Real.exp_le_exp.mpr ?_) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      apply le_trans _ hc
      apply mul_le_mul_of_nonneg_right _ hd
      simpa using log_le_log pp e
    rw [mass, rpow_sub_one pp.ne', div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  next e =>
    rw [zero_add, one_div]
    calc
      _ ≤ (L^2)^(δ-1) := rpow_le_rpow_of_nonpos (by positivity) (le_of_not_ge e) (by linarith)
      _ ≤ (L^2)^(-(1/2 : ℝ)) := rpow_le_rpow_of_exponent_le (one_le_pow₀ hl) (by linarith)
      _ = L⁻¹ := by rw [rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_sq hL.le]



lemma sum_masses {M N : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hm : 0 < M) (h : M ≤ N^16)
    (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hc : 2 * log (1 + log N) * δ ≤ 1) :
    ∑ p ∈ M.primeFactors, mass δ p ≤ 35 + 6 * log (1 + log N) := by
  let L := 1 + log N
  have hl : 1 ≤ L := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hN))
  have hp : 0 < L := by linarith
  have b : ∑ p ∈ M.primeFactors, (if (p:ℝ) ≤ L ^ 2 then 3 * (p:ℝ)⁻¹ else 0)
      ≤ 3 * (1 + 2 * log L) := by
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)
    have hs : M.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L^2) ⊆ Icc 1 ⌊L^2⌋₊ := by
      intro p h
      obtain ⟨hm',hl'⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hm').pos, Nat.le_floor hl'⟩
    have hk : 1 ≤ ⌊L^2⌋₊ := Nat.le_floor (by push_cast; exact one_le_pow₀ hl)
    have hu : 0 < (⌊L^2⌋₊:ℝ) := by exact_mod_cast hk
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    have ht := harmonic_le_one_add_log ⌊L^2⌋₊
    rw [harmonic_eq_sum_Icc] at ht
    push_cast at ht
    refine ht.trans (add_le_add le_rfl ?_)
    simpa using log_le_log hu (Nat.floor_le (by positivity : 0 ≤ L ^ 2))
  have c : ∑ _p ∈ M.primeFactors, 1/L ≤ 32 := by
    rw [sum_const, nsmul_eq_mul,mul_one_div,div_le_iff₀ hp]
    exact card_limit hm h
  refine le_trans (sum_le_sum (fun p h => split_mass hd he hl hc
    (Nat.prime_of_mem_primeFactors h).two_le)) ?_
  rw [sum_add_distrib]
  change _ ≤ 35 + 6 * log L
  linarith

lemma price_le {M N : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hm : 0 < M) (h : M ≤ N^16)
    (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hc : 2 * log (1 + log N) * δ ≤ 1) :
    price δ M.primeFactors ≤ exp 140 * (1 + log N) ^ 24 := by
  have hl : 0 < 1 + log N := by linarith [log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))]
  have bound (p : ℕ) (hp : p ∈ M.primeFactors) : mass δ p ≤ 3/4 :=
    mass_le he (Nat.prime_of_mem_primeFactors hp).two_le
  calc
    _ ≤ ∏ p ∈ M.primeFactors, exp (4 * mass δ p) := by
      unfold price
      refine prod_le_prod₀ (fun p hp => inv_nonneg.mpr (by linarith [bound p hp])) ?_
      intro p hp
      apply le_trans _ (add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ (by linarith [bound p hp] : 0 < 1 - mass δ p)]
      have nn : 0 ≤ mass δ p := by unfold mass; positivity
      nlinarith [bound p hp]
    _ = exp (4 * ∑ p ∈ M.primeFactors, mass δ p) := by rw [← exp_sum, mul_sum]
    _ ≤ exp (140 + 24 * log (1 + log N)) := by
      exact exp_le_exp.mpr (by linarith [sum_masses hN hm h hd he hc])
    _ = _ := by rw [exp_add, show (24:ℝ) = (↑(24:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hl]


def mu (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℝ) : ℂ)
def win (f : ℕ → ℂ) (M X : ℕ) :=
  ∑ n ∈ Icc 1 X, if M.Coprime n then mu n * f n else 0

lemma fold_mult {A : Type} [AddCommMonoid A] {p : ℕ} (hp : 0 < p) (X : ℕ) (f : ℕ → A) :
    (∑ n ∈ Icc 1 X, if p ∣ n then f n else 0) =
      ∑ n ∈ Icc 1 (X/p), f (p*n) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun n _ => p*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp ha,
      by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp).mp hb⟩,dvd_mul_right ..⟩
  · intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left hp eq
  · intro b hb
    obtain ⟨h,hb'⟩ := mem_filter.mp hb
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    refine ⟨b/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hb') hp, Nat.div_le_div_right h2⟩,
      Nat.mul_div_cancel' hb'⟩

lemma mu_prod {p n : ℕ} (hp : p.Prime) :
    -mu (p*n) = if p.Coprime n then mu n else 0 := by
  unfold mu
  split
  next h =>
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring
  next h =>
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun e => h (Nat.squarefree_mul_iff.mp e).1)]
    simp

lemma insert_win {p M : ℕ} (hp : p.Prime) (hc : M.Coprime p) (f : ℕ → ℂ) (X : ℕ) :
    win f (p*M) X = win f M X + win (fun n => f (p*n)) (p*M) (X/p) := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  unfold win
  rw [← sum_sub_distrib]
  let v := fun n => (if (p*M).Coprime n then mu n * f n else 0) -
                    (if M.Coprime n then mu n * f n else 0)
  refine Eq.trans (b := ∑ n ∈ Icc 1 X, if p ∣ n then v n else 0) ?_ ?_
  · refine sum_congr rfl fun n _ => ?_
    by_cases h : p ∣ n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have e : (p*M).Coprime n ↔ M.Coprime n := by
        rw [Nat.coprime_mul_iff_left, and_iff_right (hp.coprime_iff_not_dvd.mpr h)]
      rw [if_congr e rfl rfl, sub_self]
  rw [fold_mult hp.pos]
  refine sum_congr rfl fun n _ => ?_
  have hn := mt hp.coprime_iff_not_dvd.mp (not_not.mpr (dvd_mul_right p n))
  have bad : ¬ (p*M).Coprime (p*n) := fun h => hn (Nat.coprime_mul_iff_left.mp h).1
  unfold v
  rw [ite_eq_right bad, zero_sub]
  by_cases d : M.Coprime n
  · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hc,d⟩), ← neg_mul, mu_prod hp,
        ite_mul, zero_mul]
    exact if_congr (by rw [Nat.coprime_mul_iff_left, and_iff_left d]) rfl rfl
  · rw [ite_eq_right (show ¬M.Coprime (p*n) from fun h => d (Nat.coprime_mul_iff_right.mp h).2),
      ite_eq_right (show ¬ (p*M).Coprime n from fun h => d (Nat.coprime_mul_iff_left.mp h).2), neg_zero]


lemma power_div (X p : ℕ) {δ : ℝ} (hd : δ ≤ 1) (hp : 0 < p) :
    ((X/p:ℕ):ℝ) ^ (1-δ) ≤ (X:ℝ) ^ (1-δ) * mass δ p := by
  have a : ((X/p:ℕ):ℝ) ≤ (X:ℝ) / p := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X p
  have e := Real.rpow_le_rpow (by positivity) a (sub_nonneg.mpr hd)
  rw [div_rpow (by positivity) (by positivity),div_eq_mul_inv] at e
  simpa only [mass, show δ - 1 = -(1-δ) by ring, rpow_neg (by positivity : 0 ≤ (p:ℝ))] using e

lemma price_nn {δ : ℝ} (he : δ ≤ 1/2) {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    0 ≤ price δ S := by
  refine prod_nonneg fun p hp => inv_nonneg.mpr ?_
  linarith [mass_le he (hs p hp).two_le]

lemma add_restrictions {C δ : ℝ} (he : δ ≤ 1/2) (hC : 0 ≤ C) (f : ℕ → ℂ)
    (base : ∀ d X : ℕ, ‖win (fun n => f (d*n)) 1 X‖ ≤ C * (X:ℝ) ^ (1-δ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (X d : ℕ) :
    ‖win (fun n => f (d*n)) (∏ p ∈ S, p) X‖ ≤ C * (X:ℝ) ^ (1-δ) * price δ S := by
  induction S using Finset.induction_on generalizing X d with
  | empty => simpa [price] using base d X
  | @insert p S ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : (∏ q ∈ S, q).Coprime p := by
      refine Nat.coprime_prod_left_iff.mpr fun q hq => (ht q hq).coprime_iff_not_dvd.mpr ?_
      intro e
      exact ha ((Nat.prime_dvd_prime_iff_eq (ht q hq) hp).mp e ▸ hq)
    have hs0 := price_nn he hs
    have hmp : 0 < 1-mass δ p := by linarith [mass_le he hp.two_le]
    rw [prod_insert ha]
    induction X using Nat.strong_induction_on generalizing d with
    | ind X rec =>
      by_cases hx : X = 0
      · subst X
        simpa only [win, show Icc 1 (0:ℕ) = ∅ by decide, sum_empty, norm_zero] using
          (show (0:ℝ) ≤ C * (0:ℕ) ^ (1-δ) * price δ (insert p S) by positivity)
      rw [insert_win hp hc]
      refine (norm_add_le ..).trans ((add_le_add (ih ht X d) (d := C * (X:ℝ) ^ (1-δ) * mass δ p * price δ (insert p S)) ?_).trans ?_)
      · have z := rec (X/p) (Nat.div_lt_self (by omega) hp.one_lt) (d*p)
        simp only [mul_assoc] at z
        refine z.trans ?_
        rw [← mul_assoc C, mul_assoc C _ (mass δ p)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (power_div X p (by linarith) hp.pos) hC) hs0
      · rw [show price δ (insert p S) = (1-mass δ p)⁻¹ * price δ S from prod_insert ha]
        apply le_of_eq
        field_simp
        ring


lemma restricted {C δ : ℝ} (he : δ ≤ 1/2) (hC : 0 ≤ C) (f : ℕ → ℂ)
    (base : ∀ d X : ℕ, ‖win (fun n => f (d*n)) 1 X‖ ≤ C * (X:ℝ) ^ (1-δ))
    (M X d : ℕ) (hm : 0 < M) :
    ‖win (fun n => f (d*n)) M X‖ ≤ C * (X:ℝ) ^ (1-δ) * price δ M.primeFactors := by
  have eq : win (fun n => f (d*n)) M X =
      win (fun n => f (d*n)) (∏ p ∈ M.primeFactors, p) X := by
    refine sum_congr rfl fun n _ => if_congr ?_ rfl rfl
    refine ⟨fun h => h.coprime_dvd_left (Nat.prod_primeFactors_dvd M), fun h => ?_⟩
    exact Nat.coprime_of_dvd fun p hp hd => hp.coprime_iff_not_dvd.mp
      (Nat.coprime_prod_left_iff.mp h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩))
  rw [eq]
  exact add_restrictions he hC f base M.primeFactors
    (fun p h => Nat.prime_of_mem_primeFactors h) X d

def extra (b : Bool) (p : ℕ) : ℝ := (if b then 2 else 1) * ((p:ℝ) - 2)⁻¹
def kernel (b : Bool) (S : Finset ℕ) (n : ℕ) : ℂ :=
  ∏ p ∈ S, (1 + if p ∣ n then (extra b p:ℂ) else 0)

lemma kernel_shift (b : Bool) {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)
    (ha : p ∉ S) (n : ℕ) : kernel b S (p*n) = kernel b S n := by
  refine prod_congr rfl fun q hq => ?_
  have e : ¬ q ∣ p := fun h => ha ((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h ▸ hq)
  simp only [(hs q hq).dvd_mul, e, false_or]

def twist (b : Bool) (f : ℕ → ℂ) (S : Finset ℕ) (d n : ℕ) := kernel b S n * f (d*n)

lemma insert_eq (b : Bool) {M p : ℕ} (hp : p.Prime) (hc : M.Coprime p)
    {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) (ha : p ∉ S)
    (f : ℕ → ℂ) (X d : ℕ) :
    win (twist b f (insert p S) d) M X = win (twist b f S d) M X -
      (extra b p:ℂ) * win (twist b f S (d*p)) (p*M) (X/p) := by
  have h := insert_win hp hc (twist b f S d) X
  have z : (fun n => twist b f S d (p*n)) = twist b f S (d*p) := by
    funext n
    simp only [twist, kernel_shift b hs hp ha, mul_assoc]
  rw [z] at h
  rw [← show win (twist b f S d) (p*M) X - win (twist b f S d) M X =
    win (twist b f S (d*p)) (p*M) (X/p) by rw [h,add_sub_cancel_left]]
  unfold win
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp only [twist, kernel, prod_insert ha]
  by_cases h : M.Coprime n
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases u : p ∣ n
    · have a : ¬ (p*M).Coprime n := fun v =>
        hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp v).1 u
      rw [ite_eq_right a, ite_eq_left u]
      ring
    · rw [ite_eq_right u, ite_eq_left (Nat.coprime_mul_iff_left.mpr
        ⟨hp.coprime_iff_not_dvd.mpr u,h⟩)]
      ring
  · have a : ¬ (p*M).Coprime n := fun v => h (Nat.coprime_mul_iff_left.mp v).2
    simp only [h,a,ite_false,sub_self,mul_zero]

lemma insert_same (b : Bool) {M p : ℕ} (hc : ¬ M.Coprime p)
    {S : Finset ℕ} (ha : p ∉ S) (f : ℕ → ℂ) (X d : ℕ) :
    win (twist b f (insert p S) d) M X = win (twist b f S d) M X := by
  refine sum_congr rfl fun n _ => ?_
  by_cases h : M.Coprime n
  · have a : ¬ p ∣ n := fun u => hc (h.coprime_dvd_right u)
    simp only [twist,kernel,prod_insert ha,ite_eq_right a,add_zero,one_mul]
  · rw [ite_eq_right h, ite_eq_right h]


def infl (b : Bool) (S : Finset ℕ) :=
  ∏ p ∈ S, (1 + 4 * extra b p * mass (1/2) p)

lemma extra_nn (b : Bool) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ extra b p :=
  mul_nonneg (by split <;> norm_num) (inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp)))

lemma mass_nn {δ : ℝ} {p : ℕ} : 0 ≤ mass δ p := by unfold mass; positivity

lemma infl_pos (b : Bool) {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < infl b S := by
  refine prod_pos fun p hp => add_pos_of_pos_of_nonneg zero_lt_one ?_
  exact mul_nonneg (mul_nonneg (by norm_num) (extra_nn b (hs p hp).two_le)) mass_nn

lemma step_price {M p : ℕ} {δ : ℝ} (hp : p.Prime) (hc : M.Coprime p) (he : δ ≤ 1/2) :
    price δ (p*M).primeFactors ≤ 4 * price δ M.primeFactors := by
  have e : p ∉ M.primeFactors :=
    fun u => hp.coprime_iff_not_dvd.mp hc.symm (Nat.dvd_of_mem_primeFactors u)
  rw [hc.symm.primeFactors_mul, hp.primeFactors, singleton_union, price, prod_insert e]
  refine mul_le_mul_of_nonneg_right ?_ (price_nn he fun p h => Nat.prime_of_mem_primeFactors h)
  have h := mass_le he hp.two_le
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - mass δ p)]
  linarith

lemma twist_bound (b : Bool) {C δ : ℝ} (he : δ ≤ 1/2) (hC : 0 ≤ C) (f : ℕ → ℂ)
    (base : ∀ d X : ℕ, ‖win (fun n => f (d*n)) 1 X‖ ≤ C * (X:ℝ) ^ (1-δ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (M X d : ℕ) (hm : 0 < M) :
    ‖win (twist b f S d) M X‖ ≤ C * (X:ℝ) ^ (1-δ) * price δ M.primeFactors * infl b S := by
  induction S using Finset.induction_on generalizing X d M with
  | empty => simpa [show twist b f ∅ d = fun n => f (d*n) by funext n; simp [twist,kernel],infl] using restricted he hC f base M X d hm
  | @insert p S ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hn : 0 ≤ price δ M.primeFactors :=
      price_nn he fun _ h => Nat.prime_of_mem_primeFactors h
    have hi := infl_pos b ht
    have hx := extra_nn b hp.two_le
    have hi' : infl b (insert p S) = (1 + 4 * extra b p * mass (1/2) p) * infl b S := prod_insert ha
    rw [hi']
    by_cases hc : M.Coprime p
    · rw [insert_eq b hp hc ht ha]
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
      have h1 := power_div X p (by linarith : δ ≤ 1) hp.pos
      have h2 : mass δ p ≤ mass (1/2) p :=
        rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos) (by linarith)
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 := (ih ht (p*M) (X/p) (d*p) (Nat.mul_pos hp.pos hm)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left h3 hC) (step_price hp hc he)
          (price_nn he fun _ h => Nat.prime_of_mem_primeFactors h)
          (mul_nonneg hC (mul_nonneg (by positivity) mass_nn))) hi.le)
      refine (add_le_add (ih ht M X d hm) (mul_le_mul_of_nonneg_left h4 hx)).trans ?_
      exact le_of_eq (by ring)
    · rw [insert_same b hc ha]
      refine (ih ht M X d hm).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_mul_of_one_le_left hi.le (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) hx) mass_nn))


def universal : ℝ := exp (24 * ∑' p : ℕ, (p:ℝ)^(-(3/2):ℝ))

lemma infl_le (b : Bool) {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : infl b S ≤ universal := by
  have hu : Summable (fun n : ℕ => (n:ℝ)^(-(3/2):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hb (p : ℕ) (hp : p ∈ S) :
      4 * extra b p * mass (1/2) p ≤ 24 * (p:ℝ)^(-(3/2):ℝ) := by
    have h := (hs p hp).two_le
    have h1 : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).pos
    have h2 : extra b p ≤ 6 / p := by
      rcases h.eq_or_lt with h|h
      · subst p
        norm_num [extra]
      · have h3 : (3:ℝ) ≤ p := by exact_mod_cast h
        unfold extra
        rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith) h1]
        split <;> linarith
    calc
      _ ≤ 4 * (6 / (p:ℝ)) * mass (1/2) p :=
        mul_le_mul_of_nonneg_right (by linarith) mass_nn
      _ = _ := by
        rw [show -(3/2:ℝ) = (1/2-1)-1 by norm_num, rpow_sub_one h1.ne']
        unfold mass
        ring
  calc
    _ ≤ ∏ p ∈ S, exp (24 * (p:ℝ)^(-(3/2):ℝ)) := by
      refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (mul_nonneg
        (mul_nonneg (by norm_num) (extra_nn b (hs p hp).two_le)) mass_nn)) ?_
      intro p hp
      linarith [hb p hp,add_one_le_exp (24 * (p:ℝ)^(-(3/2):ℝ))]
    _ ≤ universal := by
      rw [← exp_sum,← mul_sum,universal]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hu.sum_le_tsum S (fun _ _ => by positivity)) (by norm_num))

def psi (n : ℕ) := ∏ p ∈ n.primeFactors, ((p:ℝ)-2)
def num (b : Bool) (n : ℕ) := if b then n else n.totient
def component (b : Bool) (p : ℕ) := if b then p else p-1
def rho (b : Bool) (n : ℕ) : ℝ := (ArithmeticFunction.moebius n:ℝ) * (num b n:ℝ) / psi n
def odds (X : ℕ) := (Icc 3 X).filter Nat.Prime

lemma extra_ratio (b : Bool) {p : ℕ} (hp : 3 ≤ p) :
    (1:ℝ) + extra b p = (component b p:ℝ) / ((p:ℝ)-2) := by
  have a : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold extra component
  have h0 : (p:ℝ) - 2 ≠ 0 := by linarith
  cases b <;> simp [Nat.cast_sub (by omega : 1 ≤ p)] <;> field_simp <;> ring

lemma ker_ratio (b : Bool) {n X : ℕ} (hx : n ≤ X) (hs : Squarefree n) (ho : Nat.Coprime 2 n) :
    kernel b (odds X) n = ((num b n:ℝ) / psi n : ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero hs.ne_zero
  have eq : (odds X).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [odds,mem_filter,mem_Icc,Nat.mem_primeFactors]
    refine ⟨fun h => ⟨h.1.2,h.2,hn.ne'⟩,fun h => ⟨⟨⟨?_,(Nat.le_of_dvd hn h.2.1).trans hx⟩,h.1⟩,h.2.1⟩⟩
    have h2 := h.1.two_le
    by_contra! H
    have e : p = 2 := by omega
    exact Nat.prime_two.coprime_iff_not_dvd.mp ho (e ▸ h.2.1)
  have ht : num b n = ∏ p ∈ n.primeFactors, component b p := by
    cases b
    · simp only [num,component,Bool.false_eq_true,ite_false]
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self hn, one_mul]
    · simpa [num,component] using (Nat.prod_primeFactors_of_squarefree hs).symm
  rw [ht, psi]
  unfold kernel
  rw [← eq]
  rw [Nat.cast_prod, ← prod_div_distrib, Complex.ofReal_prod, prod_filter]
  refine prod_congr rfl fun p hp => ?_
  by_cases h : p ∣ n
  · rw [ite_eq_left h, ite_eq_left h, ← extra_ratio b (mem_Icc.mp (mem_filter.mp hp).1).1]
    push_cast
    rfl
  · rw [ite_eq_right h, ite_eq_right h, add_zero]


lemma weight_eq (b : Bool) {n M X : ℕ} (h : n ≤ X) (hm : M.Coprime n) (he : 2 ∣ M) :
    mu n * kernel b (odds X) n = (rho b n:ℂ) := by
  by_cases hs : Squarefree n
  · rw [ker_ratio b h hs (hm.coprime_dvd_left he)]
    unfold rho mu
    push_cast
    ring
  · simp [mu,rho,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

lemma rho_sum (b : Bool) {C δ : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hC : 0 ≤ C)
    {N M : ℕ} (hN : 1 ≤ N) (hm : 0 < M) (h : M ≤ N^16) (hev : 2 ∣ M)
    (hc : 2 * log (1 + log N) * δ ≤ 1) (f : ℕ → ℂ)
    (base : ∀ d X : ℕ, ‖win (fun n => f (d*n)) 1 X‖ ≤ C * (X:ℝ) ^ (1-δ)) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, if M.Coprime n then (rho b n:ℂ) * f n else 0‖ ≤
      C * (X:ℝ)^(1-δ) * (exp 140 * (1 + log N)^24) * universal := by
  have hs : ∀ p ∈ odds X, p.Prime := fun p h => (mem_filter.mp h).2
  have eq : (∑ n ∈ Icc 1 X, if M.Coprime n then (rho b n:ℂ) * f n else 0) =
      win (twist b f (odds X) 1) M X := by
    refine sum_congr rfl fun n hn => ?_
    by_cases u : M.Coprime n
    · rw [ite_eq_left u,ite_eq_left u,twist,one_mul, ← mul_assoc,
        weight_eq b (mem_Icc.mp hn).2 u hev]
    · rw [ite_eq_right u,ite_eq_right u]
  rw [eq]
  refine (twist_bound b he hC f base (odds X) hs M X 1 hm).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (price_le hN hm h hd he hc) (by positivity))
    (infl_le b hs) (infl_pos b hs).le (by positivity)


def wave (α : ℝ) (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ)*α:ℝ):ℂ))
def ExponentialInput : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ exp 2 ≤ x₀ ∧ ∀ x α : ℝ, x₀ ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, mu n * wave α n‖ ≤ C * x ^ (3/4:ℝ) * (log x) ^ (3/4:ℝ)

lemma norm_mu (n : ℕ) : ‖mu n‖ ≤ 1 := by
  rw [mu,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma wave_norm (α : ℝ) (n : ℕ) : ‖wave α n‖ = 1 := by
  rw [wave,Complex.norm_exp]
  simp

lemma log_pwr {x : ℝ} (hx : 1 ≤ x) :
    x ^ (3/4:ℝ) * (log x) ^ (3/4:ℝ) ≤ 8 * x ^ (7/8:ℝ) := by
  have ht : 1 ≤ x^(1/8:ℝ) := one_le_rpow hx (by norm_num)
  have h : log x ≤ 8 * x^(1/8:ℝ) := by
    linarith [Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0:ℝ) < 1/8)]
  have z : (log x) ^ (3/4:ℝ) ≤ 8 * x ^ (1/8:ℝ) := by
    rcases le_total (log x) 1 with t|t
    · exact (rpow_le_one (log_nonneg hx) t (by norm_num : (0:ℝ) ≤ 3/4)).trans (by linarith)
    · exact (rpow_le_self_of_one_le t (by norm_num : (3/4:ℝ) ≤ 1)).trans h
  have hp : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ x ^ (3/4:ℝ))).trans ?_
  rw [show (7/8:ℝ) = 3/4 + 1/8 by norm_num,rpow_add hp]
  exact le_of_eq (by ring)

lemma decay (h : ExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), δ ≤ 1/8 → ∀ (α : ℝ) (d X : ℕ),
    ‖win (fun n => wave α (d*n)) 1 X‖ ≤ C * (X:ℝ)^(1-δ) := by
  obtain ⟨C,x₀,hC,hx,H⟩ := h
  have hx0 := (exp_pos 2).trans_le hx
  refine ⟨max (C*8) x₀, by positivity, fun δ hδ α d X => ?_⟩
  have eq (n : ℕ) : wave α (d*n) = wave (d*α) n := by
    unfold wave
    push_cast
    congr 1
    ring
  simp [win,eq,Nat.Coprime]
  by_cases hX : X = 0
  · subst X
    simp only [show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,norm_zero]
    positivity
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hp : 0 < (X:ℝ) := by linarith
  rcases le_total x₀ X with h|h
  · have a := H X (d*α) h
    rw [Nat.floor_natCast] at a
    refine a.trans ?_
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (log_pwr h1) hC.le)
    rw [← mul_assoc]
    exact mul_le_mul (le_max_left ..) (rpow_le_rpow_of_exponent_le h1 (by linarith))
      (by positivity) (by positivity)
  · refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => ?_)).trans ?_
    · rw [norm_mul,wave_norm,mul_one]
      exact norm_mu n
    · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
      exact (h.trans (le_max_right ..)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_rpow h1 (by linarith)))




lemma periodic_expansion {r : ℕ} (hr : 0 < r) (f : ℕ → ℂ)
    (hper : ∀ n, f (n+r) = f n) (hf : ∀ n, ‖f n‖ ≤ 1) :
    letI : NeZero r := ⟨hr.ne'⟩
    ∃ c : ZMod r → ℂ, (∀ j, ‖c j‖ ≤ 1) ∧
      ∀ n : ℕ, f n = ∑ j : ZMod r, c j * wave ((j.val:ℝ)/r) n := by
  let _inst : NeZero r := ⟨hr.ne'⟩
  let F : ZMod r → ℂ := fun i => f i.val
  have eq (n : ℕ) : F n = f n := by
    change f (n:ZMod r).val = f n
    rw [ZMod.val_natCast]
    have h : Function.Periodic f r := hper
    have e := h.nat_mul (n/r) (n % r)
    rw [Nat.cast_id, mul_comm (n/r), Nat.mod_add_div] at e
    exact e.symm
  refine ⟨fun j => (r:ℂ)⁻¹ * ZMod.dft F j, ?_, ?_⟩
  · intro j
    rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one,ZMod.dft_apply]
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans ?_
    · rw [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
      exact hf _
    · simp [ZMod.card]
  · intro n
    have e := congrFun (ZMod.dft.symm_apply_apply F) (n:ZMod r)
    rw [eq,ZMod.invDFT_apply,smul_eq_mul,mul_sum] at e
    refine e.symm.trans (sum_congr rfl fun j _ => ?_)
    have h : ZMod.stdAddChar (j * (n:ZMod r)) = wave ((j.val:ℝ)/r) n := by
      rw [show j * (n:ZMod r) = ((j.val*n:ℕ):ZMod r) by simp, ZMod.stdAddChar_apply,
        ZMod.toCircle_natCast,wave]
      push_cast
      congr 1
      ring
    rw [smul_eq_mul,h]
    ring


lemma periodic_reduce {r : ℕ} (hr : 0 < r) (f : ℕ → ℂ)
    (hper : ∀ n, f (n+r) = f n) (hf : ∀ n, ‖f n‖ ≤ 1)
    (X : ℕ) (a : ℕ → ℂ) {R : ℝ} (h : ∀ α : ℝ, ‖∑ n ∈ Icc 1 X, a n * wave α n‖ ≤ R) :
    ‖∑ n ∈ Icc 1 X, a n * f n‖ ≤ (r:ℝ) * R := by
  let _inst : NeZero r := ⟨hr.ne'⟩
  obtain ⟨c,hc,hf'⟩ := periodic_expansion hr f hper hf
  have eq : (∑ n ∈ Icc 1 X, a n * f n) =
      ∑ j : ZMod r, c j * ∑ n ∈ Icc 1 X, a n * wave ((j.val:ℝ)/r) n := by
    simp only [hf',mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl fun n _ => by ring)
  rw [eq]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (g := fun _ => R) (fun i _ => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (h _)
  · simp [nsmul_eq_mul,ZMod.card]

def raw (b : Bool) (M : ℕ) (f : ℕ → ℂ) (n : ℕ) := if M.Coprime n then (rho b n:ℂ) * f n else 0
def saving (N : ℕ) (δ : ℝ) := 0 ≤ δ ∧ δ ≤ 1/8 ∧ 2 * log (1 + log N) * δ ≤ 1

lemma periodic_saving (hi : ExponentialInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : Bool) (N M r X : ℕ) (δ : ℝ), 1 ≤ N → 0 < M → M ≤ N^16 → 2 ∣ M →
    0 < r → saving N δ → ∀ f : ℕ → ℂ, (∀ n, f (n+r) = f n) → (∀ n, ‖f n‖ ≤ 1) →
      ‖∑ n ∈ Icc 1 X, raw b M f n‖ ≤ K * (1 + log N)^24 * r * (X:ℝ)^(1-δ) := by
  obtain ⟨C,hC,ht⟩ := decay hi
  refine ⟨C * exp 140 * universal,by unfold universal; positivity,?_⟩
  intro b N M r X δ hN hm h hev hr hd f hper hf
  obtain ⟨h0,h1,h2⟩ := hd
  let a := fun n => if M.Coprime n then (rho b n:ℂ) else 0
  have e (g : ℕ → ℂ) (n : ℕ) : a n * g n = raw b M g n := by
    simp only [a,raw,ite_mul,zero_mul]
  rw [show (∑ n ∈ Icc 1 X, raw b M f n) = ∑ n ∈ Icc 1 X, a n * f n from
    sum_congr rfl (fun n _ => (e f n).symm)]
  have hb (α : ℝ) : ‖∑ n ∈ Icc 1 X, a n * wave α n‖ ≤
      C * (X:ℝ)^(1-δ) * (exp 140 * (1 + log N)^24) * universal := by
    simp only [e]
    exact rho_sum b h0 (by linarith) hC.le hN hm h hev h2 _ (ht δ h1 α) X
  exact (periodic_reduce hr f hper hf X a hb).trans (le_of_eq (by ring))


def excluded (Z : ℝ) (a : ℕ → ℂ) (n : ℕ) :=
  if Z < (n:ℝ) then a n else 0

def pref (a : ℕ → ℂ) (X : ℕ) := ∑ n ∈ Icc 1 X, a n

lemma delete_pref (Z : ℝ) (a : ℕ → ℂ) (X : ℕ) :
    pref (excluded Z a) X = pref a X - pref a (min X ⌊Z⌋₊) := by
  have eq : Icc 1 (min X ⌊Z⌋₊) = (Icc 1 X).filter (fun n : ℕ => (n:ℝ) ≤ Z) := by
    ext n
    rw [mem_filter, mem_Icc, mem_Icc, le_min_iff]
    by_cases h : 1 ≤ n
    · simp only [h,true_and,Nat.le_floor_iff' (by omega : n ≠ 0)]
    · simp [h]
  rw [pref,pref,pref,eq,sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rcases lt_or_ge Z (n:ℝ) with h|h
  · rw [excluded,ite_eq_left h,ite_eq_right (not_le.mpr h),sub_zero]
  · rw [excluded,ite_eq_right (not_lt.mpr h),ite_eq_left h,sub_self]

lemma truncated_bound {a : ℕ → ℂ} {K δ Z : ℝ} (hk : 0 ≤ K)
    (hd : 0 ≤ δ) (he : δ ≤ 1) (hz : 0 < Z)
    (h : ∀ X : ℕ, ‖pref a X‖ ≤ K * (X:ℝ)^(1-δ)) (X : ℕ) :
    ‖pref (excluded Z a) X‖ ≤ 2 * K / (Z^δ) * X := by
  by_cases hx : (X:ℝ) ≤ Z
  · rw [delete_pref,min_eq_left (Nat.le_floor hx),sub_self,norm_zero]
    positivity
  have hxp : 0 < (X:ℝ) := by linarith
  have ha : ((min X ⌊Z⌋₊:ℕ):ℝ) ≤ X := by exact_mod_cast min_le_left ..
  rw [delete_pref]
  refine (norm_sub_le ..).trans ?_
  have hh := (h _).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) ha (sub_nonneg.mpr he)) hk)
  refine (add_le_add (h X) hh).trans ?_
  rw [rpow_sub hxp, rpow_one]
  have z := rpow_le_rpow hz.le (le_of_not_ge hx) hd
  have e := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hxp.le (rpow_pos_of_pos hz δ) z) hk
  calc
    _ ≤ K * ((X:ℝ)/Z^δ) + K * ((X:ℝ)/Z^δ) := add_le_add e e
    _ = _ := by ring

lemma pref_succ (f : ℕ → ℂ) (X : ℕ) : pref f (X+1) = pref f X + f (X+1) := by
  exact sum_Icc_succ_top (by omega) f


lemma divide_pref {a : ℕ → ℂ} {R : ℝ} (hr : 0 ≤ R)
    (ha : ∀ X : ℕ, ‖pref a X‖ ≤ R * X) (X : ℕ) :
    ‖pref (fun n => a n / n) X‖ ≤ R * (1 + ∑ n ∈ Icc 1 X, (n:ℝ)⁻¹) := by
  let E := fun x : ℕ => pref (fun n => a n / n) x - pref a x / (x+1:ℂ)
  have h (x : ℕ) : ‖E x‖ ≤ R * ∑ n ∈ Icc 1 x, (n:ℝ)⁻¹ := by
    induction x with
    | zero => simp [E,pref]
    | succ x ih =>
      have hx : (x:ℂ) + 1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by omega)
      have hx' : (x:ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (show x+1+1 ≠ 0 by omega)
      have e : E (x+1) = E x + pref a (x+1) / (x+1:ℂ) / (x+1+1:ℂ) := by
        unfold E
        rw [pref_succ,pref_succ]
        push_cast
        field_simp
        ring
      rw [e,sum_Icc_succ_top (by omega),mul_add]
      refine (norm_add_le ..).trans (add_le_add ih ?_)
      rw [norm_div,norm_div,show ‖(x:ℂ)+1‖ = (x:ℝ)+1 by
        simpa using Complex.norm_natCast (x+1),show ‖(x:ℂ)+1+1‖ = (x:ℝ)+1+1 by
        simpa using Complex.norm_natCast (x+1+1)]
      push_cast
      have z : ‖pref a (x+1)‖ / (x+1:ℝ) ≤ R :=
        (div_le_iff₀ (by positivity)).mpr (by simpa using ha (x+1))
      rw [← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right z (by positivity)).trans
        (div_le_div_of_nonneg_left hr (by positivity) (by linarith))
  rw [show pref (fun n => a n / n) X = pref a X / (X+1:ℂ) + E X by
    unfold E; abel,mul_add,mul_one]
  refine (norm_add_le ..).trans (add_le_add ?_ (h X))
  rw [norm_div,show ‖(X:ℂ)+1‖ = (X:ℝ)+1 by simpa using Complex.norm_natCast (X+1)]
  exact (div_le_iff₀ (by positivity)).mpr ((ha X).trans
    (mul_le_mul_of_nonneg_left (by linarith) hr))

lemma pref_condition (a : ℕ → ℂ) (X Y : ℕ) :
    (∑ n ∈ Icc 1 X, if n ≤ Y then a n else 0) = pref a (min X Y) := by
  rw [← sum_filter,pref]
  congr 1
  ext n
  simp [le_min_iff,and_assoc]

lemma reverse_intervals {N k X : ℕ} (hk : 0 < k) (hx : k*X < N)
    (a F : ℕ → ℂ) (W R : ℝ) (hr : 0 ≤ R)
    (ha : ∀ x : ℕ, ‖pref a x‖ ≤ R * x)
    (hf : ‖F 1‖ + (∑ j ∈ Ico 1 N, ‖F (j+1)-F j‖) ≤ W) :
    ‖∑ n ∈ Icc 1 X, a n * F (N-k*n)‖ ≤ R * X * W := by
  let Δ := fun j => F (j+1) - F j
  have eq (n : ℕ) (hn : n ∈ Icc 1 X) :
      F (N-k*n) = F 1 + ∑ j ∈ Ico 1 N, if n ≤ (N-1-j)/k then Δ j else 0 := by
    have hxn := Nat.mul_le_mul_left k (mem_Icc.mp hn).2
    rw [← sum_filter]
    have h : (Ico 1 N).filter (fun j => n ≤ (N-1-j)/k) = Ico 1 (N-k*n) := by
      ext j
      rw [mem_filter,mem_Ico,mem_Ico,Nat.le_div_iff_mul_le hk,mul_comm n k]
      have h1 := Nat.mul_pos hk (mem_Icc.mp hn).1
      omega
    rw [h]
    unfold Δ
    rw [sum_Ico_sub F (by omega)]
    abel
  have e : (∑ n ∈ Icc 1 X, a n * F (N-k*n)) =
      pref a X * F 1 + ∑ j ∈ Ico 1 N, pref a (min X ((N-1-j)/k)) * Δ j := by
    rw [sum_congr rfl (fun n hn => congrArg (a n * ·) (eq n hn))]
    simp only [mul_add,mul_sum,sum_add_distrib,mul_ite,mul_zero]
    rw [← sum_mul, sum_comm]
    refine congrArg (pref a X * F 1 + ·) (sum_congr rfl fun j _ => ?_)
    rw [← pref_condition, sum_mul]
    simp only [ite_mul,zero_mul]
  have hR : 0 ≤ R * X := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hR)
  rw [e,mul_add,mul_sum]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans
    (sum_le_sum fun j _ => ?_)))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha X) (norm_nonneg _)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((ha _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left ..) hr




lemma certified : ExponentialInput := by
  obtain ⟨C,x,hC,hx,H⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  exact ⟨C,x,hC,hx,fun y α hy => (H y α hy).1⟩

open RS (L τ)
open scoped Classical

def I (N : ℕ) := Icc 1 N
def slope (n : ℕ) : ℂ := rho false n
def blockSum (Z : ℝ) (M Q X : ℕ) (f : ℕ → ℂ) :=
  ∑ x ∈ I X, if Z < (x:ℝ) ∧ M.Coprime x then slope x * f (Q*x) else 0

def Cancel (N A : ℕ) (Z R : ℝ) : Prop :=
  ∀ (b : Bool) (M r : ℕ), 0 < M → M ≤ N^16 → 2 ∣ M → 0 < r → r ≤ A →
    ∀ f : ℕ → ℂ, (∀ n, f (n+r) = f n) → (∀ n, ‖f n‖ ≤ 1) →
    ∀ X : ℕ, ‖pref (excluded Z (raw b M f)) X‖ ≤ R * X

lemma get_cancel (hi : ExponentialInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N A : ℕ) (Z δ : ℝ), 1 ≤ N → 0 < Z → saving N δ →
      Cancel N A Z (2 * (K * L N^24 * A) / Z^δ) := by
  obtain ⟨K,hk,h⟩ := periodic_saving hi
  refine ⟨K,hk,?_⟩
  intro N A Z δ hN hz hd b M r hm hM he hr hA f hf hg X
  have hl := RS.L_pos N
  refine truncated_bound (by positivity) hd.1 (by linarith [hd.2.1]) hz ?_ X
  intro x
  exact (h b N M r x δ hN hm hM he hr hd f hf hg).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)) (by positivity))

lemma harm {N x : ℕ} (h : x ≤ N) :
    ∑ i ∈ I x, (i:ℝ)⁻¹ ≤ L N := by
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun _ _ _ => by positivity)).trans hh

lemma phi_bound {q N : ℕ} (hq : 0 < q) (hv : q ≤ N) :
    (q:ℝ) ≤ 2 * L N * q.totient := by
  exact (Low.phi q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (log_le_log (by positivity) (by exact_mod_cast hv))) (by norm_num)) (by positivity))

lemma block_zero (Z : ℝ) (M Q : ℕ) (f : ℕ → ℂ) :
    blockSum Z M Q 0 f = 0 := by simp [blockSum,I]

lemma block_linear (Z : ℝ) (M Q X : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    blockSum Z M Q X (fun q => c * f q) = c * blockSum Z M Q X f := by
  unfold blockSum
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma block_add (Z : ℝ) (M Q X : ℕ) (f g : ℕ → ℂ) :
    blockSum Z M Q X (fun q => f q + g q) =
      blockSum Z M Q X f + blockSum Z M Q X g := by
  unfold blockSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma block_swap {ι : Type} (Z : ℝ) (M Q X : ℕ) (T : Finset ι) (f : ι → ℕ → ℂ) :
    blockSum Z M Q X (fun q => ∑ i ∈ T, f i q) = ∑ i ∈ T, blockSum Z M Q X (f i) := by
  unfold blockSum
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [mul_sum]
  · simp


def centered (w q : ℕ) : ℂ := if w.Coprime q then (q.totient:ℂ)⁻¹ else 0
def Cn (N u : ℕ) (F : ℕ → ℂ) (w : ℕ → ℕ) (q : ℕ) :=
  (∑ n ∈ Ico 1 N, if u ∣ n ∧ (w n).Coprime q then F n else 0) / (q.totient:ℂ)
def Hit (N u : ℕ) (F : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ Ico 1 N, if u ∣ n ∧ q ∣ N-n then F n else 0

lemma slope_over {x : ℕ} (hx : 0 < x) :
    slope x * (x.totient:ℂ)⁻¹ = (rho true x:ℂ) / x := by
  have hp := Nat.totient_pos.mpr hx
  unfold slope rho num
  simp only [Bool.false_eq_true, ite_false,ite_true]
  push_cast
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = ((ArithmeticFunction.moebius x:ℝ):ℂ) * (psi x:ℂ)⁻¹ *
        ((x.totient:ℂ)*(x.totient:ℂ)⁻¹) := by push_cast;ring
    _ = _ := by
      rw [mul_inv_cancel₀ (by exact_mod_cast hp.ne' : (x.totient:ℂ) ≠ 0)]
      push_cast
      have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp

lemma cut_center {Z : ℝ} {M Q w : ℕ} (hd : Q ∣ M) (hw : w.Coprime Q) (X : ℕ) :
    blockSum Z M Q X (centered w) =
      pref (fun n => excluded Z (raw true (M*w) (fun _ => 1)) n / n) X / (Q.totient:ℂ) := by
  rw [pref,sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hn1 := (mem_Icc.mp hn).1
  have e : w.Coprime (Q*n) ↔ w.Coprime n := Nat.coprime_mul_iff_right.trans (and_iff_right hw)
  by_cases hz : Z < n
  · rw [excluded,ite_eq_left hz]
    by_cases hm : M.Coprime n
    · rw [ite_eq_left (And.intro hz hm), centered,raw]
      by_cases hc : w.Coprime n
      · rw [ite_eq_left (e.mpr hc), ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hm,hc⟩),
           Nat.totient_mul (hm.coprime_dvd_left hd),Nat.cast_mul,mul_one,← slope_over hn1]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      · rw [ite_eq_right (mt e.mp hc), ite_eq_right (show ¬(M*w).Coprime n from
            fun h => hc (Nat.coprime_mul_iff_left.mp h).2)]
        simp
    · rw [ite_eq_right (show ¬(Z < n ∧ M.Coprime n) from fun h => hm h.2),raw,
        ite_eq_right (show ¬(M*w).Coprime n from fun h => hm (Nat.coprime_mul_iff_left.mp h).1)]
      simp
  · rw [excluded,ite_eq_right hz,
        ite_eq_right (show ¬(Z < n ∧ M.Coprime n) from fun h => hz h.1)]
    simp

lemma cap_prod {N M w : ℕ} (hN : 1 ≤ N) (hm : M ≤ N^8) (hw : w ≤ N) : M*w ≤ N^16 :=
  (Nat.mul_le_mul hm hw).trans (by
    rw [← pow_succ];exact Nat.pow_le_pow_right hN (by decide))

lemma centered_bound {N A M Q w X : ℕ} {Z R : ℝ}
    (hN : 1 ≤ N) (hA : 1 ≤ A) (hm : 0 < M) (hM : M ≤ N^8) (he : 2 ∣ M)
    (hq : Q ∈ I N) (hd : Q ∣ M) (hw : w ∈ I N) (hx : X ≤ N)
    (hr : 0 ≤ R) (h : Cancel N A Z R) :
    ‖blockSum Z M Q X (centered w)‖ ≤ 4 * R * L N ^ 2 / Q := by
  have hL := RS.L_pos N
  obtain ⟨hp,hq⟩ := mem_Icc.mp hq
  obtain ⟨hw1,hw2⟩ := mem_Icc.mp hw
  by_cases hc : w.Coprime Q
  · rw [cut_center hd hc, norm_div,Complex.norm_natCast]
    have h1 := h true (M*w) 1 (Nat.mul_pos hm hw1) (cap_prod hN hM hw2)
      (dvd_mul_of_dvd_left he w) one_pos hA (fun _ => 1) (fun _ => rfl) (fun _ => by simp)
    refine (div_le_div_of_nonneg_right (divide_pref hr h1 X) (by positivity)).trans ?_
    have ht := Nat.totient_pos.mpr hp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ R * (2 * L N) * (2 * L N * Q.totient) := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith [harm hx,RS.L_one N] : 1 +
          ∑ n ∈ I X, (n:ℝ)⁻¹ ≤ 2 * L N) hr)
        (phi_bound hp hq) (by positivity) (by positivity)
      _ = _ := by ring
  · have hb : blockSum Z M Q X (centered w) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      have hu : ¬ w.Coprime (Q*n) := fun h => hc (Nat.coprime_mul_iff_right.mp h).1
      simp [centered,hu]
    rw [hb,norm_zero]
    positivity


def Control (N : ℕ) (Z : ℝ) (f : ℕ → ℂ) (E : ℝ) : Prop :=
  ∀ M Q X : ℕ, 0 < M → M ≤ N^6 → 2 ∣ M → Q ∈ I N → Q ∣ M → X ≤ N →
    ‖blockSum Z M Q X f‖ ≤ E / Q

lemma mult_count (N u : ℕ) :
    (((Ico 1 N).filter (fun n : ℕ => u ∣ n)).card:ℝ) ≤ (N:ℝ) / u := by
  have sub : (Ico 1 N).filter (fun n => u ∣ n) ⊆
      (range N.succ).filter (fun n => n ≠ 0 ∧ u ∣ n) := by
    intro n hn
    simp only [mem_filter,mem_Ico,mem_range] at hn ⊢
    exact ⟨by omega,by omega,hn.2⟩
  have ht := card_le_card sub
  rw [Nat.card_multiples'] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.cast_div_le (α:=ℝ))

lemma center_control {N A u : ℕ} {Z R W : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A)
    (hr : 0 ≤ R) (h : Cancel N A Z R) (hw : 0 ≤ W)
    {F : ℕ → ℂ} {w : ℕ → ℕ} (hf : ∀ n ∈ Ico 1 N, ‖F n‖ ≤ W)
    (hW : ∀ n ∈ Ico 1 N, w n ∈ I N) :
    Control N Z (Cn N u F w) (4 * R * L N ^ 2 * W * (N:ℝ) / u) := by
  let T := (Ico 1 N).filter (fun n => u ∣ n)
  have e (q : ℕ) : Cn N u F w q = ∑ n ∈ T, F n * centered (w n) q := by
    unfold T
    rw [Cn, sum_div,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold centered
    split_ifs <;> simp_all only [div_eq_mul_inv,zero_mul,mul_zero] <;> tauto
  intro M Q X hm hM he hq hd hx
  rw [show Cn N u F w = _ from funext e,
      block_swap Z M Q X T (fun n q => F n * centered (w n) q)]
  have hl := RS.L_pos N
  have hM' := hM.trans (Nat.pow_le_pow_right hN (by decide : 6 ≤ 8))
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => W * (4 * R * L N^2 / Q))
    (fun n hn => ?_)).trans ?_)
  · have hn' := (mem_filter.mp hn).1
    rw [block_linear,norm_mul]
    exact mul_le_mul (hf n hn') (centered_bound hN hA hm hM' he hq hd (hW n hn') hx hr h)
      (norm_nonneg _) hw
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (mult_count N u) (by positivity :
      0 ≤ W * (4 * R * L N^2 / Q))).trans ?_
    exact le_of_eq (by ring)

def masked (N a d z : ℕ) (F χ : ℕ → ℂ) (q : ℕ) :=
  if q.Coprime z then χ q * MX.S N a q d F χ else 0

def piece (N a z t : ℕ) (F χ : ℕ → ℂ) (q : ℕ) :=
  if a*q*t < N ∧ q.Coprime z then χ q * F (N-a*q*t) else 0

lemma masked_eq (N a d z : ℕ) (F χ : ℕ → ℂ) (q : ℕ) :
    masked N a d z F χ q = ∑ t ∈ (Ico 1 N).filter (fun t => t.Coprime d),
      χ t * piece N a z t F χ q := by
  by_cases h : q.Coprime z
  · rw [masked,MX.S,sum_filter,mul_sum,ite_eq_left h]
    refine sum_congr rfl fun t _ => ?_
    unfold piece
    split_ifs <;> first | ring1 | (exfalso; tauto)
  · simp [masked,piece,h]


lemma piece_eq {N a z t M Q X : ℕ} {F χ : ℕ → ℂ} {Z : ℝ} (hq : Q.Coprime z) :
    blockSum Z M Q X (piece N a z t F χ) = ∑ x ∈ I X,
    if a*Q*t*x < N then excluded Z (raw false (M*z) (fun i => χ (Q*i))) x *
      F (N-a*Q*t*x) else 0 := by
  refine sum_congr rfl fun x _ => ?_
  have e1 : (Q*x).Coprime z ↔ z.Coprime x :=
    Nat.coprime_mul_iff_left.trans ((and_iff_right hq).trans Nat.coprime_comm)
  have e2 : (M*z).Coprime x ↔ M.Coprime x ∧ z.Coprime x := Nat.coprime_mul_iff_left
  unfold piece excluded raw slope
  rw [show a*(Q*x)*t = a*Q*t*x by ring]
  split_ifs <;> first | ring1 | (exfalso; tauto)

lemma hit_slice {N A a t M z Q r X : ℕ} {Z R W : ℝ}
    (hN : 2 ≤ N) (ha : 0 < a) (ht : 0 < t) (hz : z ∈ I N)
    (hm : 0 < M) (hM : M ≤ N^6) (he : 2 ∣ M) (hq : Q ∈ I N)
    (hr : 0 ≤ R) (h : Cancel N A Z R) (hw : 0 ≤ W)
    {F χ : ℕ → ℂ} (hf : ‖F 1‖ + (∑ j ∈ Ico 1 N, ‖F (j+1)-F j‖) ≤ W)
    (hrp : 0 < r) (hra : r ≤ A) (hp : ∀ n, χ (n+r) = χ n) (hc : ∀ n, ‖χ n‖ ≤ 1) :
    ‖blockSum Z M Q X (piece N a z t F χ)‖ ≤ R * W * N / a / Q * (t:ℝ)⁻¹ := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  obtain ⟨hzp,hzN⟩ := mem_Icc.mp hz
  by_cases hqz : Q.Coprime z
  · let k := a * Q * t
    let b := excluded Z (raw false (M*z) (fun i => χ (Q*i)))
    have hper : ∀ n, χ (Q*(n+r)) = χ (Q*n) := by
      intro n
      have H : Function.Periodic χ r := hp
      have e := H.nat_mul Q (Q*n)
      rwa [Nat.cast_id, ← mul_add] at e
    have hk : 0 < k := Nat.mul_pos (Nat.mul_pos ha h1) ht
    have hb : ∀ x, ‖pref b x‖ ≤ R * x := h false (M*z) r (Nat.mul_pos hm hzp)
      (cap_prod (by omega) (hM.trans (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 8))) hzN)
      (dvd_mul_of_dvd_left he z) hrp hra _ hper (fun _ => hc _)
    let J := min X ((N-1)/k)
    have eq : blockSum Z M Q X (piece N a z t F χ) =
        ∑ x ∈ Icc 1 J, b x * F (N-k*x) := by
      have hpref := pref_condition (fun x => b x * F (N-k*x)) X ((N-1)/k)
      unfold pref at hpref
      unfold J
      rw [piece_eq hqz,← hpref]
      refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
      rw [Nat.le_div_iff_mul_le hk,mul_comm x]
      change k*x < N ↔ k*x ≤ N-1
      omega
    have hJ : k*J < N := by
      have e := (Nat.le_div_iff_mul_le hk).mp (show J ≤ (N-1)/k from min_le_right ..)
      rw [mul_comm J] at e
      omega
    rw [eq]
    refine (reverse_intervals hk hJ b F W R hr hb hf).trans ?_
    have hz' : (J:ℝ) ≤ (N:ℝ) / k := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show J*k ≤ N by rw [mul_comm]; exact hJ.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hr) hw).trans ?_
    unfold k
    push_cast
    exact le_of_eq (by rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]; ring)
  · have e : blockSum Z M Q X (piece N a z t F χ) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have hz' : ¬(Q*x).Coprime z := fun h => hqz (Nat.coprime_mul_iff_left.mp h).1
      simp [piece,hz']
    rw [e,norm_zero]
    positivity


lemma masked_bound {N A a d z r : ℕ} {Z R W : ℝ}
    (hN : 2 ≤ N) (ha : 0 < a) (hz : z ∈ I N)
    (hr : 0 ≤ R) (h : Cancel N A Z R) (hw : 0 ≤ W)
    {F χ : ℕ → ℂ} (hf : ‖F 1‖ + (∑ j ∈ Ico 1 N, ‖F (j+1)-F j‖) ≤ W)
    (hrp : 0 < r) (hra : r ≤ A) (hp : ∀ n, χ (n+r) = χ n) (hc : ∀ n, ‖χ n‖ ≤ 1) :
    Control N Z (masked N a d z F χ) (R * W * N * L N / a) := by
  intro M Q X hm hM he hq hd hx
  let T := (Ico 1 N).filter fun t => t.Coprime d
  have hs : T ⊆ I N := by
    intro t ht
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp ht).1
    exact mem_Icc.mpr ⟨l,u.le⟩
  have h1 : ∑ t ∈ T, (t:ℝ)⁻¹ ≤ L N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (harm le_rfl)
  rw [show masked N a d z F χ = _ from funext (masked_eq N a d z F χ),
    block_swap Z M Q X T (fun t q => χ t * piece N a z t F χ q)]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (g := fun t : ℕ => R * W * N / a / Q * (t:ℝ)⁻¹) (fun t ht => ?_)).trans ?_
  · rw [block_linear,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc t)).trans
      (hit_slice hN ha (mem_Icc.mp (hs ht)).1 hz hm hM he hq hr h hw hf hrp hra hp hc)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))

def principal (N u : ℕ) (F : ℕ → ℂ) :=
  masked N (MX.a N u) (MX.v N u) u F (fun _ => 1)

def lowhits {k : ℕ → ℕ} (χ : MX.Family k) (N A u : ℕ) (F : ℕ → ℂ) (q : ℕ) :=
  ((principal N u F q) +
    ∑ r ∈ (MX.v N u).divisors.filter (fun r => r ≤ A), ∑ i : Fin (k r),
    star (χ r i (N / MX.a N u)) * MX.T N (MX.a N u) q (MX.v N u/r) F (χ r i)) /
      ((MX.v N u).totient:ℂ)

lemma split_hit {k : ℕ → ℕ} {χ : MX.Family k} (he : MX.Expansion χ)
    (N A u q : ℕ) (hN : 2 ≤ N) (hu : 1 ≤ u) (hq : 1 ≤ q) (hqn : q.Coprime N) (F : ℕ → ℂ) :
    Hit N u F q = lowhits χ N A u F q + MX.hi χ N A u F q := by
  have h := he N u q hN hu hq hqn F
  dsimp only at h
  rw [PR.second N u q hN hu hq hqn F] at h
  unfold lowhits MX.hi
  let g := fun r => ∑ i : Fin (k r), star (χ r i (N / MX.a N u)) *
    MX.T N (MX.a N u) q (MX.v N u/r) F (χ r i)
  have s := sum_filter_add_sum_filter_not (MX.v N u).divisors (fun r => r ≤ A) g
  simp only [not_le,g] at s
  rw [← add_div,add_assoc,s,add_div]
  unfold Hit principal masked MX.T MX.S MX.v MX.a
  simp only [mul_ite,mul_zero,← mul_assoc]
  by_cases hc : u.Coprime q
  · rw [ite_eq_left hc,ite_eq_left hc] at h
    rw [ite_eq_left hc.symm,one_mul]
    simp only [one_mul] at h ⊢
    linear_combination h
  · rw [ite_eq_right hc,ite_eq_right hc] at h
    rw [ite_eq_right (mt Nat.Coprime.symm hc)]
    simpa using h

lemma char_norm {k : ℕ → ℕ} {χ : MX.Family k} (hc : MX.Ch χ)
    (r : ℕ) (hr : 1 ≤ r) (i : Fin (k r)) (n : ℕ) :
    ‖χ r i n‖ ≤ 1 := by
  obtain ⟨_,_,_,a,b,_⟩ := (hc.2 r hr).2.2 i
  by_cases h : n.Coprime r
  · exact (a n h).le
  · rw [b n h,norm_zero];norm_num


lemma aux_v {u N : ℕ} (hu : u ∈ I N) :
    0 < MX.a N u ∧ MX.v N u ∈ I N ∧ MX.a N u * MX.v N u = u := by
  obtain ⟨h,h'⟩ := mem_Icc.mp hu
  have ha := Nat.gcd_pos_of_pos_right N h
  refine ⟨ha,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right N u)) ha,
    (Nat.div_le_self ..).trans h'⟩,Nat.mul_div_cancel' (Nat.gcd_dvd_right N u)⟩

lemma low_const {N u A : ℕ} (hu : u ∈ I N) (ha : 1 ≤ A)
    (R W : ℝ) (hr : 0 ≤ R) (hw : 0 ≤ W) :
    (1 + (A:ℝ)^2) * (R * W * N * L N / MX.a N u) / (MX.v N u).totient ≤
      4 * (A:ℝ)^2 * R * L N^2 * W * N / u := by
  obtain ⟨h1,h2,he⟩ := aux_v hu
  obtain ⟨hp,hv⟩ := mem_Icc.mp h2
  have ht := Nat.totient_pos.mpr hp
  have hl := RS.L_pos N
  have up := (mem_Icc.mp hu).1
  have huu : (u:ℝ) = MX.a N u * (MX.v N u:ℝ) := by exact_mod_cast he.symm
  have heq : (1 + (A:ℝ)^2) * (R * W * N * L N / MX.a N u) / (MX.v N u).totient =
      ((1 + (A:ℝ)^2) * (R * W * N * L N) * ((MX.v N u:ℝ) / (MX.v N u).totient)) / u := by
    rw [huu]
    field_simp
  rw [heq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hvb := (div_le_iff₀ (by positivity)).mpr (phi_bound hp hv)
  have ha' : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hq : 1 + (A:ℝ)^2 ≤ 2 * (A:ℝ)^2 := by nlinarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hq (by positivity :
    0 ≤ R * W * N * L N)) hvb (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma low_control {N A u : ℕ} {Z R W : ℝ} (hN : 2 ≤ N) (hA : 1 ≤ A) (hu : u ∈ I N)
    (hr : 0 ≤ R) (h : Cancel N A Z R) (hw : 0 ≤ W)
    {F : ℕ → ℂ} (hf : ‖F 1‖ + (∑ j ∈ Ico 1 N, ‖F (j+1)-F j‖) ≤ W)
    {k : ℕ → ℕ} {χ : MX.Family k} (hc : MX.Ch χ) :
    Control N Z (lowhits χ N A u F) (4 * (A:ℝ)^2 * R * L N^2 * W * N / u) := by
  intro M Q X hm hM he hq hd hx
  obtain ⟨ha,hv,_⟩ := aux_v hu
  have hl := RS.L_pos N
  let v := MX.v N u
  let a := MX.a N u
  let B := R * W * N * L N / a
  let T := v.divisors.filter (fun r => r ≤ A)
  let g := fun (r : ℕ) (i : Fin (k r)) (q : ℕ) =>
    star (χ r i (N/a)) * MX.T N a q (v/r) F (χ r i)
  have nn : 0 ≤ B := by unfold B; positivity
  have sub : T ⊆ I A := fun r hr => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
  have z (r : ℕ) (hrr : r ∈ T) (i : Fin (k r)) :
      ‖blockSum Z M Q X (g r i)‖ ≤ B / Q := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (sub hrr)
    have hz : v/r ∈ I N := mem_Icc.mpr ⟨Nat.div_pos
      (Nat.le_of_dvd (mem_Icc.mp hv).1 (Nat.dvd_of_mem_divisors (mem_filter.mp hrr).1)) h1,
      (Nat.div_le_self ..).trans (mem_Icc.mp hv).2⟩
    have hh := masked_bound (d := v/r) hN ha hz hr h hw hf h1 h2
      ((hc.2 r h1).2.2 i).2.2.1 (char_norm hc r h1 i) M Q X hm hM he hq hd hx
    change ‖blockSum Z M Q X (fun q => star (χ r i (N/a)) *
      masked N a (v/r) (v/r) F (χ r i) q)‖ ≤ _
    rw [block_linear,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (char_norm hc _ h1 i _)).trans hh
  have hb : ‖blockSum Z M Q X (fun q => ∑ r ∈ T, ∑ i, g r i q)‖ ≤ (A:ℝ)^2 * (B/Q) := by
    rw [block_swap Z M Q X T (fun r q => ∑ i, g r i q)]
    refine (norm_sum_le ..).trans ((sum_le_sum
      (g := fun _ => (A:ℝ) * (B/Q)) (fun r hrr => ?_)).trans ?_)
    · rw [block_swap Z M Q X univ (g r)]
      refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => z r hrr i)).trans ?_)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      obtain ⟨h1,h2⟩ := mem_Icc.mp (sub hrr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hc.2 r h1).1.trans h2)
        (by positivity)
    · rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
      have hs := card_le_card sub
      rw [I,Nat.card_Icc,Nat.add_sub_cancel] at hs
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have hpri : ‖blockSum Z M Q X (principal N u F)‖ ≤ B / Q :=
    masked_bound (d := v) hN ha hu hr h hw hf one_pos hA
      (fun _ => rfl) (fun _ => by simp) M Q X hm hM he hq hd hx
  let f := fun q => ∑ r ∈ T, ∑ i, g r i q
  have e : lowhits χ N A u F =
      fun q => (v.totient:ℂ)⁻¹ * (principal N u F q + f q) := by
    funext q
    rw [mul_comm, ← div_eq_mul_inv]
    rfl
  rw [e,block_linear,block_add,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hpri hb))
    (by positivity : 0 ≤ (v.totient:ℝ)⁻¹)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (low_const hu hA R W hr hw) (by positivity : 0 ≤ (Q:ℝ)))
  change _ ≤ (1+(A:ℝ)^2) * B / v.totient / Q
  exact le_of_eq (by ring)


open RS (ad_arm D)
def total (N j k X Y P : ℕ) (Z : ℝ) (b f : ℕ → ℂ) :=
  ∑ d ∈ D (N*j) X, ∑ e ∈ D (N*k) Y,
    let g := Nat.gcd d e
    let q := Nat.lcm d e
    if q ≤ P ∧ Z < ((max (d/g) (e/g) : ℕ) : ℝ) then
      b g * ((RS.slope d * RS.slope e:ℝ):ℂ) * f q else 0

lemma extend_D (N j X : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ D (N*j) X, f d) = ∑ d ∈ D N X, if j.Coprime d then f d else 0 := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [D,mem_filter,Nat.coprime_mul_iff_right,Nat.coprime_comm (m:=j)]
  tauto

def common (N j k : ℕ) (b : ℕ → ℂ) (g : ℕ) :=
  b g * (ad_arm N j g * ad_arm N k g)

def trm (N j k X Y P : ℕ) (test : ℕ → ℕ → Prop) (b f : ℕ → ℂ) (g x y : ℕ) :=
  if g*x ≤ X ∧ g*y ≤ Y ∧ g*x*y ≤ P ∧ test x y then
    common N j k b g * ad_arm N j x * ad_arm N k y * f (g*x*y) else 0

def rel (g x y : ℕ) := g.Coprime x ∧ g.Coprime y ∧ x.Coprime y
def sepSum (N : ℕ) (f : ℕ → ℕ → ℕ → ℂ) :=
  ∑ g ∈ I N, ∑ x ∈ I N, ∑ y ∈ I N, if rel g x y then f g x y else 0

lemma sep_extend (N j k X Y P : ℕ) (test : ℕ → ℕ → Prop) (b f : ℕ → ℂ) :
    (∑ g ∈ D N N, ∑ x ∈ D N N, ∑ y ∈ D N N,
      if rel g x y then trm N j k X Y P test b f g x y else 0) =
      sepSum N (trm N j k X Y P test b f) := by
  let t := fun a : ℕ × ℕ × ℕ =>
    if rel a.1 a.2.1 a.2.2 then trm N j k X Y P test b f a.1 a.2.1 a.2.2 else 0
  suffices (∑ a ∈ D N N ×ˢ D N N ×ˢ D N N,t a) =
      ∑ a ∈ I N ×ˢ I N ×ˢ I N,t a by simpa only [sum_product,sepSum] using this
  have hs : D N N ⊆ I N := filter_subset ..
  refine sum_subset (product_subset_product hs (product_subset_product hs hs)) ?_
  rintro ⟨g,x,y⟩ _ ha
  simp only [mem_product] at ha
  by_cases hg : g ∈ D N N
  · by_cases hx : x ∈ D N N
    · have hy : y ∉ D N N := fun h => ha ⟨hg,hx,h⟩
      simp [t,trm,ad_arm,hy]
    · simp [t,trm,ad_arm,hx]
  · simp [t,trm,common,ad_arm,hg]

def off (Z : ℝ) (x y : ℕ) := Z < ((max x y:ℕ):ℝ)

lemma total_triple {N j k X Y P : ℕ} (hX : X ≤ N) (hY : Y ≤ N) (Z : ℝ) (b f : ℕ → ℂ) :
    total N j k X Y P Z b f = sepSum N (trm N j k X Y P (off Z) b f) := by
  let a := fun d e q : ℕ =>
    let g := Nat.gcd d e
    if j.Coprime d ∧ k.Coprime e ∧ q ≤ P ∧ off Z (d/g) (e/g) then
      b g * ((RS.slope d * RS.slope e:ℝ):ℂ) * f q else 0
  have e : total N j k X Y P Z b f =
      ∑ d ∈ D N X, ∑ e ∈ D N Y, a d e (Nat.lcm d e) := by
    unfold total
    rw [extend_D]
    refine sum_congr rfl fun d _ => ?_
    rw [extend_D]
    by_cases hd : j.Coprime d
    · rw [ite_eq_left hd]
      refine sum_congr rfl fun e _ => ?_
      dsimp only [a,off]
      by_cases hk : k.Coprime e
      · rw [ite_eq_left hk]
        exact if_congr (by tauto) rfl rfl
      · rw [ite_eq_right hk]
        symm
        exact ite_eq_right (fun h => hk h.2.1)
    · rw [ite_eq_right hd]
      exact (sum_eq_zero fun i _ => ite_eq_right (fun h => hd h.1)).symm
  rw [e, RS.double_split hX hY a, ← sep_extend]
  refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  obtain ⟨pg,_⟩ := mem_Icc.mp (mem_filter.mp hg).1
  have px := (mem_Icc.mp (mem_filter.mp hx).1).1
  have py := (mem_Icc.mp (mem_filter.mp hy).1).1
  by_cases t : rel g x y
  · obtain ⟨u,v,w⟩ := t
    have e : (g*x).gcd (g*y) = g := by rw [Nat.gcd_mul_left, w.gcd_eq_one,mul_one]
    dsimp only [a]
    rw [e, Nat.mul_div_cancel_left _ pg, Nat.mul_div_cancel_left _ pg, ite_eq_left
      (show rel g x y from ⟨u,v,w⟩)]
    simp only [trm,common,ad_arm,hg,hx,hy,true_and,RS.slope_mul pg px u,RS.slope_mul pg py v,
      Complex.ofReal_mul,Nat.coprime_mul_iff_right]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  · rw [ite_eq_right t,ite_eq_right (show ¬ (g*x ≤ X ∧ g*y ≤ Y ∧ g.Coprime x ∧
      g.Coprime y ∧ x.Coprime y) from fun h => t h.2.2)]


def wing (Z : ℝ) (T x y : ℕ) := Z < (x:ℝ) ∧ y ≤ T

def side (N j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) :=
  sepSum N (trm N j k X Y P (wing Z T) b f)

lemma side_flip (N j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) :
    side N k j Y X P Z T b f =
    sepSum N (trm N j k X Y P (fun x y => wing Z T y x) b f) := by
  unfold side sepSum
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have e : rel g y x ↔ rel g x y := by
    unfold rel
    rw [Nat.coprime_comm (m:=y) (n:=x)]
    tauto
  refine if_congr e ?_ rfl
  unfold trm common
  rw [show g*y*x = g*x*y by ring]
  exact if_congr (by tauto) (by ring) rfl

lemma total_split {N j k X Y P : ℕ} (hX : X ≤ N) (hY : Y ≤ N) (Z : ℝ) (b f : ℕ → ℂ) :
    total N j k X Y P Z b f =
      side N j k X Y P Z N b f + side N k j Y X P Z ⌊Z⌋₊ b f := by
  rw [total_triple hX hY,side_flip N j k X Y P Z ⌊Z⌋₊ b f]
  unfold side sepSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : rel g x y
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    have hn : 0 < x := (mem_Icc.mp hx).1
    have h' : x ≤ ⌊Z⌋₊ ↔ (x:ℝ) ≤ Z := Nat.le_floor_iff' hn.ne'
    have hy' := (mem_Icc.mp hy).2
    unfold trm off wing
    simp only [Nat.cast_max, lt_max_iff, h', hy',and_true]
    by_cases hz : Z < (x:ℝ)
    · simp [hz,not_le.mpr hz]
    · simp [hz,le_of_not_gt hz]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,add_zero]

lemma side_hits {N A u : ℕ} {k' : ℕ → ℕ} {χ : MX.Family k'} (he : MX.Expansion χ)
    (hN : 2 ≤ N) (hu : 1 ≤ u) (j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b F : ℕ → ℂ) :
    side N j k X Y P Z T b (Hit N u F) =
      side N j k X Y P Z T b (lowhits χ N A u F) +
      side N j k X Y P Z T b (MX.hi χ N A u F) := by
  unfold side sepSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g hg => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases hq : (g*x*y).Coprime N
  · have pos := Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hg).1 (mem_Icc.mp hx).1) (mem_Icc.mp hy).1
    unfold trm
    rw [split_hit he N A u _ hN hu pos hq F]
    split_ifs <;> ring
  · have h : ¬g.Coprime N ∨ ¬x.Coprime N ∨ ¬y.Coprime N := by
      simp only [Nat.coprime_mul_iff_left] at hq
      tauto
    rcases h with h|h|h <;> simp [trm,common,RS.ad_arm_zero h]

lemma arm_test {N j x : ℕ} (hx : x ∈ I N) :
    ad_arm N j x = if (N*j).Coprime x then slope x else 0 := by
  by_cases hs : Squarefree x
  · unfold ad_arm slope
    refine if_congr ?_ rfl rfl
    simp only [D,mem_filter,show x ∈ Icc 1 N from hx,hs,true_and,Nat.coprime_mul_iff_left]
    rw [Nat.coprime_comm (m:=x) (n:=N)]
  · have h : x ∉ D N N := fun u => hs (mem_filter.mp u).2.1
    simp [ad_arm,h,slope,rho,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

lemma common_bound {N : ℕ} (he : Even N) {b : ℕ → ℂ} (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1)
    (j k g : ℕ) :
    ‖common N j k b g‖ ≤ L N^6 := by
  by_cases hg : g ∈ I N
  · rw [common,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb g hg)).trans (RS.ad_common_bound he j k g)
  · have h : g ∉ D N N := fun v => hg (mem_filter.mp v).1
    simp [common,ad_arm,h]
    positivity


lemma fixed_y {N j k X Y P T g y : ℕ} {b f : ℕ → ℂ} {Z : ℝ}
    (hg : g ∈ I N) (hy : y ∈ I N) :
    (∑ x ∈ I N, if rel g x y then trm N j k X Y P (wing Z T) b f g x y else 0) =
      if g*y ≤ Y ∧ y ≤ T ∧ g.Coprime y then
        common N j k b g * ad_arm N k y *
          blockSum Z (N*j*(g*y)) (g*y) (min N (min (X/g) (P/(g*y)))) f else 0 := by
  have pg := (mem_Icc.mp hg).1
  have py := (mem_Icc.mp hy).1
  have hp := Nat.mul_pos pg py
  by_cases h : g*y ≤ Y ∧ y ≤ T ∧ g.Coprime y
  · rw [ite_eq_left h]
    unfold blockSum I
    rw [← show (Icc 1 N).filter (fun x => x ≤ min (X/g) (P/(g*y))) =
        Icc 1 (min N (min (X/g) (P/(g*y)))) by ext; simp [and_assoc,le_min_iff],
      sum_filter,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have rel' : rel g x y ↔ (g*y).Coprime x := by
      unfold rel
      rw [Nat.coprime_mul_iff_left, Nat.coprime_comm (m:=x) (n:=y),and_iff_right h.2.2]
    have cut : x ≤ min (X/g) (P/(g*y)) ↔ g*x ≤ X ∧ g*y*x ≤ P := by
      rw [le_min_iff,Nat.le_div_iff_mul_le pg,Nat.le_div_iff_mul_le hp,mul_comm x,mul_comm x]
    unfold trm wing
    rw [arm_test hx,show g*x*y = g*y*x by ring]
    have hk : (N*j*(g*y)).Coprime x ↔ (N*j).Coprime x ∧ (g*y).Coprime x :=
      Nat.coprime_mul_iff_left
    split_ifs <;> first | ring1 | (exfalso;tauto)
  · rw [ite_eq_right h]
    refine sum_eq_zero fun x _ => ?_
    unfold trm wing rel
    split_ifs <;> first | rfl | (exfalso; tauto)

lemma side_control {N j k X Y P T : ℕ} {b f : ℕ → ℂ} {Z E : ℝ}
    (hN : 1 ≤ N) (he : Even N) (hj : j ∈ I N) (hY : Y ≤ N)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (hE : 0 ≤ E) (hf : Control N Z f E) :
    ‖side N j k X Y P Z T b f‖ ≤ L N^11 * E := by
  have hl := RS.L_pos N
  have hu := harm (le_refl N)
  have charge (g : ℕ) (hg : g ∈ I N) (y : ℕ) (hy : y ∈ I N) :
      ‖∑ x ∈ I N, if rel g x y then trm N j k X Y P (wing Z T) b f g x y else 0‖ ≤
        L N^9 * E * (g:ℝ)⁻¹ * (y:ℝ)⁻¹ := by
    rw [fixed_y hg hy]
    split
    next h =>
      have iq : g*y ∈ I N := mem_Icc.mpr
        ⟨Nat.mul_pos (mem_Icc.mp hg).1 (mem_Icc.mp hy).1,h.1.trans hY⟩
      have em : 2 ∣ N*j*(g*y) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (even_iff_two_dvd.mp he) _) _
      have hm : 0 < N*j*(g*y) :=
        Nat.mul_pos (Nat.mul_pos hN (mem_Icc.mp hj).1) (mem_Icc.mp iq).1
      have hM : N*j*(g*y) ≤ N^6 := by
        refine (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (mem_Icc.mp hj).2) (mem_Icc.mp iq).2).trans ?_
        rw [← sq,← pow_succ]
        exact Nat.pow_le_pow_right hN (by decide)
      have hc := hf _ _ (min N (min (X/g) (P/(g*y)))) hm hM em iq (dvd_mul_left ..)
        (min_le_left ..)
      rw [norm_mul,norm_mul]
      refine (mul_le_mul (mul_le_mul (common_bound he hb j k g) (RS.ad_arm_bound he k y)
        (norm_nonneg _) (by positivity)) hc (norm_nonneg _) (by positivity)).trans ?_
      rw [Nat.cast_mul, div_eq_mul_inv,mul_inv_rev]
      exact le_of_eq (by ring)
    next => rw [norm_zero];positivity
  unfold side sepSum
  refine (norm_sum_le ..).trans ((sum_le_sum
    (g := fun g : ℕ => L N ^ 9 * E * (g:ℝ)⁻¹ * L N) fun g hg => ?_).trans ?_)
  · rw [sum_comm]
    refine (norm_sum_le ..).trans ((sum_le_sum (charge g hg)).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · rw [← sum_mul, ← mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ L N^9 * E)) hl.le).trans (le_of_eq (by ring))


def region (N U A : ℕ) := (MX.us N U A).filter (fun u => τ u ^ 2 ≤ L N^180)

lemma region_sub {N U A : ℕ} : region N U A ⊆ I U :=
  (filter_subset ..).trans (filter_subset ..)

def Valid (N U : ℕ) (F : ℕ → ℕ → ℂ) :=
  ∀ u ∈ I U, ∀ i ∈ I N, ‖F u i‖ + (∑ n ∈ Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2

lemma hi_scaled {k : ℕ → ℕ} (χ : MX.Family k) (N A u : ℕ) (f : ℕ → ℂ) (c : ℂ) (q : ℕ) :
    MX.hi χ N A u (fun n => f n / c) q = MX.hi χ N A u f q / c := by
  rw [MX.hi,MX.hi,div_right_comm]
  refine congrArg (· / ((MX.v N u).totient:ℂ)) ?_
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc]
  apply congrArg (star (χ r i (N / MX.a N u)) * ·)
  unfold MX.T
  split
  · rw [mul_div_assoc,MX.S,MX.S,sum_div]
    apply congrArg (χ r i q * ·)
    refine sum_congr rfl fun t _ => ?_
    split
    · exact (mul_div_assoc ..).symm
    · exact (zero_div _).symm
  · exact (zero_div _).symm

lemma row_normalize (N B J K P Y : ℕ) (α β γ f : ℕ → ℂ) (t : ℝ) :
    MX.row N B J K P (fun n => α n / (t:ℂ)^6) (fun n => β n / (t:ℂ)^3)
      (fun n => γ n / (t:ℂ)^3) (MX.big Y) (fun n => f n / (t:ℂ)^180) =
    MX.row N B J K P α β γ (MX.big Y) f / (t:ℂ)^192 := by
  unfold MX.row
  simp only [sum_div]
  refine sum_congr rfl fun g _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,← pow_add]
  · exact (zero_div _).symm

def normalized (N U A : ℕ) (F : ℕ → ℕ → ℂ) (u : ℕ) :=
  if u ∈ region N U A then fun n => F u n / (L N:ℂ)^180 else fun _ => 0

lemma norm_div_L (N n : ℕ) (z : ℂ) : ‖z / (L N:ℂ)^n‖ = ‖z‖ / L N^n := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (RS.L_pos _)]

lemma normalized_ok {N U A : ℕ} {F : ℕ → ℕ → ℂ} (hf : Valid N U F) (u : ℕ) :
    MX.FunOK N (normalized N U A F u) := by
  intro i hi
  unfold normalized
  split
  next hu =>
    simp only [← sub_div,norm_div_L,← sum_div,← add_div]
    have hl := RS.L_pos N
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (hf u (region_sub hu) i hi).trans (mem_filter.mp hu).2
  next => simp

def HBound (C : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (χ : MX.Family k), MX.Ch χ →
    ∀ N U A B H Y : ℕ, 2 ≤ N → U ∈ I N → A ∈ I N → 1 ≤ B → 1 ≤ Y →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ),
      (∀ i ∈ I N, ‖α i‖ ≤ L N^6 ∧ ‖β i‖ ≤ L N^3 ∧ ‖γ i‖ ≤ L N^3) →
      (∀ u ∈ I U, J u ≤ H ∧ K u ≤ H ∧ P u ≤ N) →
      Valid N U F →
      (∑ u ∈ region N U A, ‖MX.row N B (J u) (K u) (P u) α β γ (MX.big Y)
        (MX.hi χ N A u (F u))‖) ≤ C * L N ^ 217 * MX.W N B H A U Y

lemma high_input : ∃ C : ℝ, 0 < C ∧ HBound C := by
  obtain ⟨C,hC,h⟩ := MX.high_bound
  refine ⟨C,hC,?_⟩
  intro k χ hc N U A B H Y hN hU hA hB hY α β γ F J K P hcoef hj hf
  have hl := RS.L_pos N
  have q := h k χ hc N U A B H Y hN hU hA hB hY
    (fun i => α i / (L N:ℂ)^6) (fun i => β i / (L N:ℂ)^3) (fun i => γ i / (L N:ℂ)^3)
    (normalized N U A F) J K P (by
      intro i hi
      simp only [norm_div_L,div_le_iff₀ (by positivity : 0 < L N ^ 6),
        div_le_iff₀ (by positivity : 0 < L N ^ 3),one_mul]
      exact hcoef i hi) hj (fun u _ => normalized_ok hf u)
  let a := fun u => ‖MX.row N B (J u) (K u) (P u) (fun i => α i / (L N:ℂ)^6)
    (fun i => β i / (L N:ℂ)^3) (fun i => γ i / (L N:ℂ)^3)
    (MX.big Y) (MX.hi χ N A u (normalized N U A F u))‖
  have g : ∑ u ∈ region N U A, a u ≤ C * L N^25 * MX.W N B H A U Y :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => norm_nonneg _)).trans q
  have eq (u : ℕ) (hu : u ∈ region N U A) :
      a u = ‖MX.row N B (J u) (K u) (P u) α β γ (MX.big Y)
        (MX.hi χ N A u (F u))‖ / L N^192 := by
    unfold a normalized
    rw [ite_eq_left hu, show MX.hi χ N A u (fun n => F u n / (L N:ℂ)^180) = _ from
      funext (hi_scaled χ N A u (F u) ((L N:ℂ)^180)),row_normalize,norm_div_L]
  rw [sum_congr rfl eq,← sum_div,div_le_iff₀ (by positivity)] at g
  exact g.trans (le_of_eq (by ring))


def width (A B : ℕ) := if B ≤ A^2 then A^2 else 1

lemma width_pos {A : ℕ} (hA : 1 ≤ A) (B : ℕ) : 1 ≤ width A B := by
  unfold width
  split
  · exact Nat.one_le_pow _ _ hA
  · exact le_rfl

lemma above_width {A B D' z x y : ℕ} {Z : ℝ}
    (hz : 0 < z) (hx : 0 < x) (hd : D' ≤ B) (hZ : (A:ℝ)^4 ≤ Z) (h : Z < (↑(D'*x):ℝ)) :
    MX.big (width A B) z x y := by
  left
  refine le_trans ?_ (Nat.le_mul_of_pos_left x hz)
  unfold width
  split
  next e =>
    by_contra! a
    have t : D'*x ≤ A^4 := by
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact Nat.mul_le_mul (hd.trans e) a.le
    exact h.not_ge ((show (↑(D'*x):ℝ) ≤ (A:ℝ)^4 by exact_mod_cast t).trans hZ)
  next => exact hx

def scaled (N j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) (G D' V : ℕ) :=
  ∑ g ∈ I (N/G), ∑ x ∈ I (N/D'), ∑ y ∈ I (N/V),
    trm N j k X Y P (wing Z T) b f (G*g) (D'*x) (V*y)

lemma scaled_full {N G D' V P : ℕ} (hG : 0 < G) (hD : 0 < D') (hV : 0 < V)
    (hP : P ≤ N) (j k X Y : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) :
    scaled N j k X Y P Z T b f G D' V =
      ∑ g ∈ I N, ∑ x ∈ I N, ∑ y ∈ I N,
        trm N j k X Y P (wing Z T) b f (G*g) (D'*x) (V*y) := by
  let a := fun v : ℕ × ℕ × ℕ => trm N j k X Y P (wing Z T) b f
    (G*v.1) (D'*v.2.1) (V*v.2.2)
  suffices (∑ v ∈ I (N/G) ×ˢ I (N/D') ×ˢ I (N/V), a v) =
      ∑ v ∈ I N ×ˢ I N ×ˢ I N, a v by simpa only [sum_product,scaled] using this
  have hsub (t : ℕ) : I (N/t) ⊆ I N := Icc_subset_Icc le_rfl (Nat.div_le_self ..)
  refine sum_subset (product_subset_product (hsub _) (product_subset_product (hsub _) (hsub _))) ?_
  rintro ⟨g,x,y⟩ ha hb
  simp only [mem_product,I,mem_Icc] at ha hb
  simp only [a,trm]
  split
  next h =>
    have hg := ha.1.1
    have hx := ha.2.1.1
    have hy := ha.2.2.1
    have h1 : G*g*(D'*x)*(V*y) ≤ N := h.2.2.1.trans hP
    have h2 := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hV hy)).trans h1
    have h3 := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hG hg) (Nat.mul_pos hD hx))).trans h1
    have h4 := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hx)).trans h2
    have h5 := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hG hg)).trans h2
    exfalso
    apply hb
    rw [Nat.le_div_iff_mul_le hG,Nat.le_div_iff_mul_le hD,Nat.le_div_iff_mul_le hV,
      mul_comm g,mul_comm x,mul_comm y]
    exact ⟨⟨hg,h4⟩,⟨hx,h5⟩,hy,h3⟩
  next => rfl

def alpha (N j k : ℕ) (b : ℕ → ℂ) (G i : ℕ) := common N j k b (G*i)
def beta (N j : ℕ) (Z : ℝ) (D' i : ℕ) :=
  if Z < ((D'*i:ℕ):ℝ) then ad_arm N j (D'*i) else 0
def gamma (N k T V i : ℕ) :=
  if V*i ≤ T then ad_arm N k (V*i) else 0

lemma scaled_row {N A G D' V P : ℕ} (hG : 0 < G) (hD : 0 < D') (hV : 0 < V)
    (hP : P ≤ N) (j k X Y : ℕ) {Z : ℝ} (hZ : (A:ℝ)^4 ≤ Z) (T : ℕ) (b f : ℕ → ℂ) :
    scaled N j k X Y P Z T b f G D' V =
      MX.row N (G*D'*V) (X/(G*D')) (Y/(G*V)) P (alpha N j k b G)
        (beta N j Z D') (gamma N k T V) (MX.big (width A (G*D'*V))) f := by
  rw [scaled_full hG hD hV hP]
  refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
  have i : g*x ≤ X/(G*D') ↔ G*g*(D'*x) ≤ X := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hG hD),show g*x*(G*D') = G*g*(D'*x) by ring]
  have l : g*y ≤ Y/(G*V) ↔ G*g*(V*y) ≤ Y := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hG hV), show g*y*(G*V) = G*g*(V*y) by ring]
  have bd : D' ≤ G*D'*V := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_right _ hV)
  have e : G*D'*V*g*x*y = G*g*(D'*x)*(V*y) := by ring
  unfold trm wing MX.cond alpha beta gamma
  rw [e]
  by_cases cp : (G*g*(D'*x)*(V*y)).Coprime N
  · have a := above_width (y:=y) (mem_Icc.mp hg).1 (mem_Icc.mp hx).1 bd hZ
    by_cases hx' : Z < ((D'*x:ℕ):ℝ)
    · have h := a hx'
      by_cases hy' : V*y ≤ T
      · rw [ite_eq_left hx', ite_eq_left hy']
        split <;> split <;> first | (exfalso;tauto) | rfl
      · rw [ite_eq_right hy']
        simp only [hy',and_false,ite_false,mul_zero,zero_mul,ite_self]
    · rw [ite_eq_right hx']
      simp only [hx',false_and,and_false,ite_false,mul_zero,zero_mul,ite_self]
  · have h' : ¬(G*g).Coprime N ∨ ¬(D'*x).Coprime N ∨ ¬(V*y).Coprime N := by
      simp only [Nat.coprime_mul_iff_left] at cp ⊢
      tauto
    rcases h' with h|h|h <;> simp [common,RS.ad_arm_zero h]


lemma scaled_high {N U A H G D' V : ℕ} {Z C : ℝ}
    {k' : ℕ → ℕ} {χ : MX.Family k'} {F : ℕ → ℕ → ℂ} {X Y P : ℕ → ℕ}
    {b : ℕ → ℂ} (hN : 2 ≤ N) (he : Even N) (hU : U ∈ I N) (hA : A ∈ I N)
    (hG : 0 < G) (hD : 0 < D') (hV : 0 < V) (hZ : (A:ℝ)^4 ≤ Z)
    (h : HBound C) (hc : MX.Ch χ) (hv : Valid N U F)
    (hcut : ∀ u ∈ I U, X u ≤ H ∧ Y u ≤ H ∧ P u ≤ N)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (j k T : ℕ) :
    (∑ u ∈ region N U A, ‖scaled N j k (X u) (Y u) (P u) Z T b
      (MX.hi χ N A u (F u)) G D' V‖) ≤
      C * L N ^ 217 * MX.W N (G*D'*V) H A U (width A (G*D'*V)) := by
  have hl := RS.L_pos N
  have hw := width_pos (mem_Icc.mp hA).1 (G*D'*V)
  have hu := h k' χ hc N U A (G*D'*V) H _ hN hU hA (by positivity : 0 < G*D'*V) hw
    (alpha N j k b G) (beta N j Z D') (gamma N k T V) F
    (fun u => X u / (G*D')) (fun u => Y u / (G*V)) P (by
      intro i _
      refine ⟨common_bound he hb j k _,?_,?_⟩
      · unfold beta
        split
        · exact RS.ad_arm_bound he _ _
        · rw [norm_zero]; positivity
      · unfold gamma
        split
        · exact RS.ad_arm_bound he _ _
        · rw [norm_zero]; positivity)
    (fun u hu => ⟨(Nat.div_le_self ..).trans (hcut u hu).1,
      (Nat.div_le_self ..).trans (hcut u hu).2.1,(hcut u hu).2.2⟩) hv
  refine le_trans (le_of_eq (sum_congr rfl (fun u hr => ?_))) hu
  exact congrArg norm (scaled_row hG hD hV (hcut u (region_sub hr)).2.2 _ _ _ _ hZ _ _ _)

lemma W_bound {N A B H U : ℕ} (hb : 0 < B) (ha : 1 ≤ A) (hH : H*A^4 ≤ N) :
    MX.W N B H A U (width A B) ≤
      (3 * (N:ℝ) / A + U * Real.sqrt N) / Real.sqrt B := by
  have hA : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hs : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have ht : Real.sqrt ((N:ℝ)*H) * (A:ℝ)^2 ≤ N := by
    have h : (H:ℝ)*(A:ℝ)^4 ≤ N := by exact_mod_cast hH
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)
    have e : (Real.sqrt ((N:ℝ)*H) * (A:ℝ)^2)^2 ≤ (N:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
      simpa [sq, mul_assoc,pow_succ] using h'
    exact le_of_sq_le_sq e (Nat.cast_nonneg _)
  have h1 : (A:ℝ) * Real.sqrt ((N:ℝ) * H / B) ≤ ((N:ℝ)/A) / Real.sqrt B := by
    rw [Real.sqrt_div (by positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) ht
  have h2 : 1/(A:ℝ) + 1/Real.sqrt (width A B) ≤ 2*Real.sqrt B / A := by
    unfold width
    split
    next e =>
      rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    next e =>
      have h : (A:ℝ)^2 ≤ B := by exact_mod_cast (le_of_not_ge e)
      have h' := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h'
      rw [Nat.cast_one,Real.sqrt_one,div_one,le_div_iff₀ (by positivity),add_mul,
        div_mul_cancel₀ _ (by positivity),one_mul]
      linarith
  unfold MX.W
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (N:ℝ) / B by positivity)
  refine (add_le_add (add_le_add h1 h3) (le_refl _)).trans ?_
  rw [Real.sqrt_div (by positivity)]
  have hs0 := Real.sq_sqrt (Nat.cast_nonneg B)
  have hs' : 0 < Real.sqrt B := by positivity
  apply le_of_eq
  field_simp
  nlinarith only [congrArg ((N:ℝ) * ·) hs0]


open RS (idx edges leg leftLeg rightLeg blockSize)

lemma index_range {N : ℕ} (e : ℕ × ℕ × ℕ) (he : e ∈ edges N) : idx e ∈ I (N^3) := by
  rcases e with ⟨i,j,k⟩
  simp only [edges,mem_product,mem_Icc] at he
  have h := Nat.lcm_pos he.1.1 (Nat.lcm_pos he.2.1.1 he.2.2.1)
  have hp := Nat.mul_pos he.1.1 (Nat.mul_pos he.2.1.1 he.2.2.1)
  have hd : Nat.lcm i (Nat.lcm j k) ∣ i*(j*k) := Nat.lcm_dvd
    (dvd_mul_right ..) (dvd_mul_of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)) _)
  exact mem_Icc.mpr ⟨h,(Nat.le_of_dvd hp hd).trans
    (by rw [show N^3 = N*(N*N) by ring]
        exact Nat.mul_le_mul he.1.2 (Nat.mul_le_mul he.2.1.2 he.2.2.2))⟩

lemma block_pos {N : ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ edges N) :
    0 < blockSize e := by
  obtain ⟨h1,h2,h3⟩ := RS.legs_pos he
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

lemma finite_edge_mass (N : ℕ) (hN : 1 ≤ N) :
    ∑ e ∈ edges N, (Real.sqrt (blockSize e))⁻¹ ≤ (3 * L N)^8 := by
  have hh : L (N^3) ≤ 3 * L N := by
    unfold L
    rw [Nat.cast_pow,log_pow]
    push_cast
    linarith
  have hv := RS.harmonic (N^3) 3 (by positivity : 0 < N^3)
  rw [← sum_fiberwise_of_maps_to (fun e he => index_range (N:=N) e he)]
  refine le_trans ?_ (hv.trans (pow_le_pow_left₀ (RS.L_pos _).le hh 8))
  refine sum_le_sum fun d hd => ?_
  let B := (edges N).filter fun e => idx e = d
  have hp : 0 < d := (mem_Icc.mp hd).1
  have sub : B ⊆ d.divisors ×ˢ d.divisors ×ˢ d.divisors := by
    intro e he
    have h : Nat.lcm e.1 (Nat.lcm e.2.1 e.2.2) = d := (mem_filter.mp he).2
    have h₁ : e.1 ∣ d := h ▸ Nat.dvd_lcm_left _ _
    have h₂ : Nat.lcm e.2.1 e.2.2 ∣ d := h ▸ Nat.dvd_lcm_right _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hp.ne'⟩,mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left ..).trans h₂,hp.ne'⟩,
       Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right ..).trans h₂,hp.ne'⟩⟩⟩
  refine le_trans (b := ∑ _ ∈ d.divisors ×ˢ d.divisors ×ˢ d.divisors, (d:ℝ)⁻¹) ?_ ?_
  · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    intro e he
    have eq := (mem_filter.mp he).2
    have hv : d^2 ∣ blockSize e := eq ▸ RS.idx_square e.1 e.2.1 e.2.2
    have hs : (d:ℝ)^2 ≤ blockSize e := by exact_mod_cast Nat.le_of_dvd (block_pos (mem_filter.mp he).1) hv
    have h := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact inv_anti₀ (by positivity) h
  · simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,τ]
    exact le_of_eq (by ring)

def edgeTerm (N j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) (e : ℕ × ℕ × ℕ) :=
  scaled N j k X Y P Z T b f (leg e) (leftLeg e) (rightLeg e)

lemma side_abs (N j k X Y P : ℕ) (Z : ℝ) (T : ℕ) (b f : ℕ → ℂ) :
    ‖side N j k X Y P Z T b f‖ ≤
    ∑ e ∈ edges N, ‖edgeTerm N j k X Y P Z T b f e‖ := by
  have identity (a : ℕ → ℕ → ℕ → ℂ) : sepSum N a =
      ∑ g ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then a g x y else 0 := by
    unfold sepSum I
    refine sum_congr rfl fun g _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold rel
    congr 1
  rw [side,identity]
  rw [RS.mobius_triple]
  simp only [edges,sum_product]
  refine (norm_sum_le ..).trans <| sum_le_sum fun i _ => ?_
  refine (norm_sum_le ..).trans <| sum_le_sum fun m _ => ?_
  refine (norm_sum_le ..).trans <| sum_le_sum fun l _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (RS.mu_prod i m l)


def highPrice (N U A : ℕ) (C : ℝ) :=
  C * L N^217 * (3 * N / (A:ℝ) + U * Real.sqrt N) * (3 * L N)^8

lemma side_high {N U A H : ℕ} {Z C : ℝ}
    {k' : ℕ → ℕ} {χ : MX.Family k'} {F : ℕ → ℕ → ℂ} {X Y P : ℕ → ℕ}
    {b : ℕ → ℂ} (hN : 2 ≤ N) (he : Even N) (hU : U ∈ I N) (hA : A ∈ I N)
    (hZ : (A:ℝ)^4 ≤ Z) (hH : H*A^4 ≤ N) (hC : 0 < C)
    (h : HBound C) (hc : MX.Ch χ) (hv : Valid N U F)
    (hcut : ∀ u ∈ I U, X u ≤ H ∧ Y u ≤ H ∧ P u ≤ N)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (j k T : ℕ) :
    (∑ u ∈ region N U A, ‖side N j k (X u) (Y u) (P u) Z T b
      (MX.hi χ N A u (F u))‖) ≤ highPrice N U A C := by
  have hl := RS.L_pos N
  let E := C * L N^217 * (3 * (N:ℝ) / A + U * Real.sqrt N)
  have e0 : 0 ≤ E := by unfold E; positivity
  have ha := (mem_Icc.mp hA).1
  refine (sum_le_sum fun u _ => side_abs N j k (X u) (Y u) (P u) Z T b
    (MX.hi χ N A u (F u))).trans ?_
  rw [sum_comm]
  refine le_trans (b := E * ∑ i ∈ edges N, (Real.sqrt (blockSize i))⁻¹) ?_
    (mul_le_mul_of_nonneg_left (finite_edge_mass N (by omega)) e0)
  rw [mul_sum]
  refine sum_le_sum fun e hmem => ?_
  obtain ⟨h1,h2,h3⟩ := RS.legs_pos hmem
  have w := W_bound (U:=U) (block_pos hmem) ha hH
  refine (scaled_high hN he hU hA h1 h2 h3 hZ h hc hv hcut hb j k T).trans ?_
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ C * L N^217)).trans ?_
  unfold E
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_assoc])

def lowPrice (N A : ℕ) (R : ℝ) := 4 * (A:ℝ)^2 * R * L N^194 * N

lemma region_harm {N U A : ℕ} (hU : U ∈ I N) :
    ∑ u ∈ region N U A, (u:ℝ)⁻¹ ≤ L N :=
  (sum_le_sum_of_subset_of_nonneg region_sub (fun _ _ _ => by positivity)).trans
    (harm (mem_Icc.mp hU).2)

lemma sum_control {N U A : ℕ} {Z E : ℝ}
    {F : ℕ → ℕ → ℂ} {X Y P : ℕ → ℕ} {b : ℕ → ℂ}
    (hN : 2 ≤ N) (he : Even N) (hU : U ∈ I N) (hE : 0 ≤ E)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (hY : ∀ u ∈ I U, Y u ≤ N)
    (hf : ∀ u ∈ region N U A, Control N Z (F u) (E/u))
    {j : ℕ} (hj : j ∈ I N) (k T : ℕ) :
    (∑ u ∈ region N U A, ‖side N j k (X u) (Y u) (P u) Z T b (F u)‖) ≤ L N^12 * E := by
  refine (sum_le_sum (g := fun u : ℕ => L N^11 * E * (u:ℝ)⁻¹) fun u hu => ?_).trans ?_
  · exact (side_control (by omega) he hj (hY u (region_sub hu)) hb (by positivity)
      (hf u hu)).trans (le_of_eq (by ring))
  · rw [← mul_sum]
    have hl := RS.L_pos N
    exact (mul_le_mul_of_nonneg_left (region_harm (A:=A) hU)
      (by positivity : 0 ≤ L N^11*E)).trans (le_of_eq (by ring))


def expense (N j k X Y P u : ℕ) (Z : ℝ) (b F : ℕ → ℂ) (w : ℕ → ℕ) :=
  ‖total N j k X Y P Z b (Hit N u F)‖ + ‖total N j k X Y P Z b (Cn N u F w)‖

def costSide (N j k X Y P u : ℕ) (Z : ℝ) (T : ℕ) (b F : ℕ → ℂ) (w : ℕ → ℕ) :=
  ‖side N j k X Y P Z T b (Hit N u F)‖ + ‖side N j k X Y P Z T b (Cn N u F w)‖

lemma cost_le {N j k X Y P u : ℕ} (hX : X ≤ N) (hY : Y ≤ N) (Z : ℝ)
    (b F : ℕ → ℂ) (w : ℕ → ℕ) :
    expense N j k X Y P u Z b F w ≤
      costSide N j k X Y P u Z N b F w + costSide N k j Y X P u Z ⌊Z⌋₊ b F w := by
  unfold expense costSide
  rw [total_split hX hY,total_split hX hY,add_add_add_comm]
  exact add_le_add (norm_add_le ..) (norm_add_le ..)

lemma abs_valid {N U u : ℕ} {F : ℕ → ℕ → ℂ} (hf : Valid N U F) (hu : u ∈ I U)
    (n : ℕ) (hn : n ∈ Ico 1 N) : ‖F u n‖ ≤ τ u^2 := by
  have hx := mem_Ico.mp hn
  exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => norm_nonneg _))).trans
    (hf u hu n (mem_Icc.mpr ⟨hx.1,hx.2.le⟩))

lemma cost_side_sum {N U A H j : ℕ} {Z C R : ℝ}
    {k' : ℕ → ℕ} {χ : MX.Family k'} {F : ℕ → ℕ → ℂ} {X Y P : ℕ → ℕ}
    {b : ℕ → ℂ} {w : ℕ → ℕ → ℕ} (hN : 2 ≤ N) (he : Even N) (hU : U ∈ I N)
    (hA : A ∈ I N) (hj : j ∈ I N) (hZ : (A:ℝ)^4 ≤ Z) (hH : H*A^4 ≤ N) (hC : 0 < C)
    (h : HBound C) (hc : MX.Ch χ) (ha : MX.Expansion χ) (hv : Valid N U F)
    (hcut : ∀ u ∈ I U, X u ≤ H ∧ Y u ≤ H ∧ P u ≤ N)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (hw : ∀ u ∈ I U, ∀ n ∈ Ico 1 N, w u n ∈ I N)
    (hr : 0 ≤ R) (hR : Cancel N A Z R) (k T : ℕ) :
    (∑ u ∈ region N U A, costSide N j k (X u) (Y u) (P u) u Z T b (F u) (w u)) ≤
      2 * lowPrice N A R + highPrice N U A C := by
  have a1 := (mem_Icc.mp hA).1
  have hl := RS.L_pos N
  have hy (u) (hu : u ∈ I U) : Y u ≤ N :=
    (hcut u hu).2.1.trans ((Nat.le_mul_of_pos_right _ (pow_pos a1 4)).trans hH)
  have hu (u) (hu : u ∈ region N U A) : u ∈ I N :=
    Icc_subset_Icc le_rfl (mem_Icc.mp hU).2 (region_sub hu)
  have high := side_high hN he hU hA hZ hH hC h hc hv hcut hb j k T
  have low := sum_control (X:=X) (P:=P) (F:=fun u => lowhits χ N A u (F u)) (A:=A)
    (E:=4 * (A:ℝ)^2 * R * L N^2 * L N^180 * N) (Z:=Z)
    hN he hU (by positivity) hb hy (fun u hmem =>
      low_control hN a1 (hu u hmem) hr hR (by positivity)
        ((hv u (region_sub hmem) 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)).trans
          (mem_filter.mp hmem).2) hc) hj k T
  have cent := sum_control (X:=X) (P:=P) (F:=fun u => Cn N u (F u) (w u)) (A:=A)
    (E:=4 * R * L N^2 * L N^180 * N) (Z:=Z)
    hN he hU (by positivity) hb hy (fun u hmem =>
      center_control (by omega) a1 hr hR (by positivity)
        (fun n hn => (abs_valid hv (region_sub hmem) n hn).trans (mem_filter.mp hmem).2)
        (hw u (region_sub hmem))) hj k T
  have br : L N^12 * (4 * R * L N^2 * L N^180 * N) ≤ lowPrice N A R := by
    refine le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀
      (by exact_mod_cast a1 : (1:ℝ) ≤ A) (n:=2))) ?_
    unfold lowPrice
    exact le_of_eq (by ring)
  unfold costSide
  rw [sum_add_distrib, two_mul, add_right_comm]
  refine add_le_add ?_ (cent.trans br)
  refine le_trans ?_ (add_le_add (low.trans (le_of_eq (by unfold lowPrice;ring))) high)
  rw [← sum_add_distrib]
  refine sum_le_sum fun u hmem => ?_
  rw [side_hits (A:=A) ha hN (mem_Icc.mp (hu u hmem)).1]
  exact norm_add_le ..


def qval (p : ℕ × ℕ) := Nat.lcm p.1 p.2

lemma count_pairs {m : ℕ} (hm : 0 < m) (T : Finset (ℕ × ℕ)) :
    ((T.filter (fun p => qval p ∣ m)).card:ℝ) ≤ τ m^2 := by
  have hs : T.filter (fun p => qval p ∣ m) ⊆ m.divisors ×ˢ m.divisors := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left ..).trans h,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right ..).trans h,hm.ne'⟩⟩
  have h := card_le_card hs
  rw [card_product] at h
  rw [sq,τ]
  exact_mod_cast h

lemma pairs_hits (N u : ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ p ∈ T, RS.hits N u (qval p) ≤ RS.row N u := by
  have h (p) : RS.hits N u (qval p) = ∑ n ∈ Ico 1 N, if u ∣ n ∧ qval p ∣ N-n
      then (1:ℝ) else 0 := by rw [sum_boole];rfl
  simp only [h]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  by_cases hd : u ∣ n
  · simp only [hd,true_and,ite_true]
    rw [sum_boole]
    exact count_pairs (Nat.sub_pos_of_lt (mem_Ico.mp hn).2) T
  · simp [hd]

lemma pairs_center {N : ℕ} (hN : 1 ≤ N) (u : ℕ)
    {T : Finset (ℕ × ℕ)} (ht : ∀ p ∈ T, qval p ∈ I N) :
    (∑ p ∈ T, (N:ℝ) / u / (qval p).totient) ≤ (N:ℝ) / u * L N^8 := by
  simp only [div_eq_mul_inv, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans ?_ (RS.sum_phi N hN)
  refine sum_le_sum fun q hq => ?_
  let V := T.filter (fun p => qval p = q)
  have h : (V.card:ℝ) ≤ τ q^2 := by
    have eq : V.filter (fun p => qval p ∣ q) = V := by
      refine filter_true_of_mem fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    have h := count_pairs (mem_Icc.mp hq).1 V
    rwa [eq] at h
  rw [show (∑ p ∈ V, ((qval p).totient:ℝ)⁻¹) = ∑ _p ∈ V, (q.totient:ℝ)⁻¹ from
    sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]]
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma raw_abs {N u : ℕ} {F : ℕ → ℂ} (hf : ∀ n ∈ Ico 1 N, ‖F n‖ ≤ τ u ^ 2)
    (w : ℕ → ℕ) (q : ℕ) :
    ‖Hit N u F q‖ + ‖Cn N u F w q‖ ≤ τ u^2 *
      (RS.hits N u q + (N:ℝ) / u / q.totient) := by
  have aux (p : ℕ → Prop) [DecidablePred p] :
      ‖∑ n ∈ Ico 1 N, if p n then F n else 0‖ ≤
        τ u ^ 2 * (((Ico 1 N).filter p).card:ℝ) := by
    rw [←sum_filter,mul_comm]
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => τ u^2)
      (fun n hn => hf n (mem_filter.mp hn).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
  have hs : (Ico 1 N).filter (fun n => u ∣ n ∧ (w n).Coprime q) ⊆
      (Ico 1 N).filter (fun n => u ∣ n) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  rw [Cn,norm_div,Complex.norm_natCast,mul_add,← mul_div_assoc]
  refine add_le_add (aux _) (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (aux _).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (card_le_card hs)).trans (mult_count N u)) (sq_nonneg _))


def pairs (N j k X Y P : ℕ) (Z : ℝ) :=
  (D (N*j) X ×ˢ D (N*k) Y).filter fun t =>
    let g := Nat.gcd t.1 t.2
    qval t ≤ P ∧ Z < ((max (t.1/g) (t.2/g):ℕ):ℝ)

def pairWeight (b : ℕ → ℂ) (p : ℕ × ℕ) :=
  b (Nat.gcd p.1 p.2) * ((RS.slope p.1 * RS.slope p.2:ℝ):ℂ)

lemma total_pairs (N j k X Y P : ℕ) (Z : ℝ) (b f : ℕ → ℂ) :
    total N j k X Y P Z b f =
      ∑ p ∈ pairs N j k X Y P Z, pairWeight b p * f (qval p) := by
  rw [pairs,sum_filter,sum_product]
  rfl

lemma subset_D {N x j : ℕ} (hx : x ≤ N) : D (N*j) x ⊆ D N N := by
  intro d hd
  obtain ⟨h,h1,h2⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl hx h,h1,(Nat.coprime_mul_iff_right.mp h2).1⟩

lemma pair_data {N j k X Y P : ℕ} {Z : ℝ} {b : ℕ → ℂ} (he : Even N)
    (hx : X ≤ N) (hy : Y ≤ N) (hp : P ≤ N) (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1)
    (p : ℕ × ℕ) (h : p ∈ pairs N j k X Y P Z) :
    qval p ∈ I N ∧ ‖pairWeight b p‖ ≤ L N^6 := by
  obtain ⟨hm,hq,_⟩ := mem_filter.mp h
  have hd := subset_D hx (mem_product.mp hm).1
  have hf := subset_D hy (mem_product.mp hm).2
  obtain ⟨hd1,hdN⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hf1 := (mem_Icc.mp (mem_filter.mp hf).1).1
  refine ⟨mem_Icc.mpr ⟨Nat.lcm_pos hd1 hf1,hq.trans hp⟩,?_⟩
  have hgg : Nat.gcd p.1 p.2 ∈ I N := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left _ hd1, (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left ..)).trans hdN⟩
  rw [pairWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,show 6 = 3+3 by decide,pow_add]
  exact (mul_le_of_le_one_left (by positivity) (hb _ hgg)).trans
    (mul_le_mul (RS.slope_bound he le_rfl hd) (RS.slope_bound he le_rfl hf)
      (abs_nonneg _) (pow_nonneg (RS.L_pos N).le _))

lemma expense_bound {N j k X Y P u : ℕ} {b F : ℕ → ℂ} (hN : 1 ≤ N) (he : Even N)
    (hx : X ≤ N) (hy : Y ≤ N) (hp : P ≤ N) (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1)
    (hf : ∀ n ∈ Ico 1 N, ‖F n‖ ≤ τ u^2) (Z : ℝ) (w : ℕ → ℕ) :
    expense N j k X Y P u Z b F w ≤ L N^6 * (τ u^2 * RS.envelope N u) := by
  let T := pairs N j k X Y P Z
  have hc (p) (hm : p ∈ T) := pair_data he hx hy hp hb p hm
  have ht := pairs_center hN u (fun p h => (hc p h).1)
  have hl := RS.L_pos N
  unfold expense
  rw [total_pairs,total_pairs]
  refine (add_le_add (norm_sum_le ..) (norm_sum_le ..)).trans ?_
  unfold RS.envelope
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (pairs_hits N u T) ht) (sq_nonneg (τ u))) (pow_nonneg hl.le 6))
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun p hm => ?_
  rw [norm_mul,norm_mul,← mul_add]
  exact mul_le_mul (hc p hm).2 (raw_abs hf w (qval p)) (by positivity) (by positivity)


def SmallGcdTail (N A : ℕ) :=
  (∑ d ∈ N.divisors.filter (fun d : ℕ => (A:ℝ) < (d:ℝ)), τ d ^ 4 / d) ≤ 1 / L N^100

lemma gcd_decay {N A : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hd : saving N δ)
    (hs : 5000 * RS.J N ≤ log A * δ) : SmallGcdTail N A := by
  obtain ⟨hp,he,hc⟩ := hd
  have g := RS.rankin N hp (by linarith : δ ≤ 1/2) (log A)
  have ha : 0 < (A:ℝ) := by positivity
  rw [Real.exp_log ha] at g
  have h := sum_masses (N:=N) (M:=N) hN hN (Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) N)
    hp (by linarith) hc
  change (∑ p ∈ N.primeFactors, RS.rwgt δ p) ≤ 35 + 6 * log (L N) at h
  have e : 64 * (∑ p ∈ N.primeFactors, RS.rwgt δ p) - log A * δ ≤
      -((100:ℕ) * log (L N)) := by
    have hl := log_nonneg (RS.L_one N)
    unfold RS.J at hs
    push_cast
    linarith
  refine g.trans ((exp_le_exp.mpr e).trans ?_)
  rw [exp_neg,exp_nat_mul,exp_log (RS.L_pos _),one_div]

set_option maxRecDepth 8000 in
lemma discarded {N U A : ℕ} (hN : 2 ≤ N) (hu : U ≤ N) (hg : SmallGcdTail N A) :
    (∑ u ∈ I U \ region N U A, τ u^2 * RS.envelope N u) ≤ 5 * N / L N^51 := by
  let B := (I N).filter (fun u => L N^180 < τ u^2)
  let D' := (I N).filter (fun u => (A:ℝ) < (Nat.gcd N u:ℝ))
  let f := fun u => τ u^2 * RS.envelope N u
  have nn (u) : 0 ≤ f u := mul_nonneg (sq_nonneg _) (RS.env_pos _ _)
  have hl := RS.L_pos N
  have h1 : (∑ u ∈ B, f u) ≤ 2 * N / L N^51 := by
    have h := RS.env_high hN (L N^180)
    rw [show L N^180 = (L N^90)^2 by rw [← pow_mul], Real.sqrt_sq (by positivity),
      show (L N^90)^2 = L N^180 by rw [←pow_mul]] at h
    have h' : (∑ u ∈ B, f u) ≤ 2 * N * L N^39 / L N^90 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact h
    refine h'.trans (le_of_eq ?_)
    field_simp
  have h2 : (∑ u ∈ D', f u) ≤ 3 * N / L N^51 := by
    have h := RS.env_gcd_tail (N:=N) (by omega) (A:ℝ)
    refine (h.trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (RS.L_one _) (by decide)) (by positivity)
  have sub : I U \ region N U A ⊆ B ∪ D' := by
    intro u hu'
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hu'
    have hn : u ∈ I N := Icc_subset_Icc le_rfl hu hx
    by_cases hw : τ u ^ 2 ≤ L N^180
    · have e : A < Nat.gcd N u := by
        by_contra! h
        exact hy (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hw⟩)
      exact mem_union_right B (mem_filter.mpr ⟨hn, by exact_mod_cast e⟩)
    · have e : L N ^ 180 < τ u ^ 2 := not_le.mp hw
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,e⟩))
  have H : (∑ u ∈ B ∪ D', f u) ≤ (∑ u ∈ B, f u) + ∑ u ∈ D', f u := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => nn i))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => nn u)).trans
    (H.trans ((add_le_add h1 h2).trans ?_))
  exact le_of_eq (by ring)


lemma expense_total {N U A H j k : ℕ} {Z C R : ℝ}
    {k' : ℕ → ℕ} {χ : MX.Family k'} {F : ℕ → ℕ → ℂ} {X Y P : ℕ → ℕ}
    {b : ℕ → ℂ} {w : ℕ → ℕ → ℕ} (hN : 2 ≤ N) (he : Even N) (hU : U ∈ I N)
    (hA : A ∈ I N) (hj : j ∈ I N) (hk : k ∈ I N) (hZ : (A:ℝ)^4 ≤ Z) (hH : H*A^4 ≤ N)
    (hC : 0 < C) (h : HBound C) (hc : MX.Ch χ) (ha : MX.Expansion χ) (hv : Valid N U F)
    (hcut : ∀ u ∈ I U, X u ≤ H ∧ Y u ≤ H ∧ P u ≤ N)
    (hb : ∀ i ∈ I N, ‖b i‖ ≤ 1) (hw : ∀ u ∈ I U, ∀ n ∈ Ico 1 N, w u n ∈ I N)
    (hr : 0 ≤ R) (hR : Cancel N A Z R) (hg : SmallGcdTail N A) :
    (∑ u ∈ I U, expense N j k (X u) (Y u) (P u) u Z b (F u) (w u)) ≤
      (2 * lowPrice N A R + highPrice N U A C) +
      (2 * lowPrice N A R + highPrice N U A C) + 5 * N / L N^45 := by
  have hHN : H ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (mem_Icc.mp hA).1 4)).trans hH
  rw [← sum_sdiff (region_sub (N:=N) (A:=A) (U:=U)), add_comm (∑ _ ∈ _ \ _, _)]
  apply add_le_add
  · refine (sum_le_sum fun u hu => cost_le (u:=u) (P:=P u) (j:=j) (k:=k)
      ((hcut u (region_sub hu)).1.trans hHN) ((hcut u (region_sub hu)).2.1.trans hHN)
      Z b (F u) (w u)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add
      (cost_side_sum hN he hU hA hj hZ hH hC h hc ha hv hcut hb hw hr hR k N)
      (cost_side_sum (X:=Y) (Y:=X) (P:=P) hN he hU hA hk hZ hH hC h hc ha hv
        (fun u hu => ⟨(hcut u hu).2.1,(hcut u hu).1,(hcut u hu).2.2⟩) hb hw hr hR j ⌊Z⌋₊)
  · have hl := RS.L_pos N
    refine (sum_le_sum fun u hu => expense_bound (u:=u) (j:=j) (k:=k) (by omega) he
      ((hcut u (mem_sdiff.mp hu).1).1.trans hHN) ((hcut u (mem_sdiff.mp hu).1).2.1.trans hHN)
      (hcut u (mem_sdiff.mp hu).1).2.2 hb (abs_valid hv (mem_sdiff.mp hu).1) Z (w u)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (discarded hN (mem_Icc.mp hU).2 hg)
      (show 0 ≤ L N^6 by positivity)).trans (le_of_eq ?_)
    field_simp

open Filter
lemma L_top : Tendsto L atTop atTop := by
  change Tendsto (fun n:ℕ => 1 + Real.log (n:ℝ)) atTop atTop
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma growth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 4000000 * (RS.J N)^3 ≤ (L N)^ε := by
  have small := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hε).bound
    (by norm_num : (0:ℝ) < 1/32000000)
  filter_upwards [L_top.eventually small,RS.J_top.eventually (eventually_ge_atTop 2)] with N h hj
  have hl := RS.L_pos N
  have hp := log_nonneg (RS.L_one N)
  change ‖log (L N) ^ (3:ℝ)‖ ≤ 1/32000000 * ‖L N ^ ε‖ at h
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast,norm_of_nonneg (by positivity),
    norm_of_nonneg (by positivity)] at h
  have e : RS.J N ≤ 2 * log (L N) := by unfold RS.J at *; linarith
  have p := pow_le_pow_left₀ (by linarith : 0 ≤ RS.J N) e 3
  linarith only [h,p]



set_option maxHeartbeats 1800000 in
lemma choices {N : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hl : 2 ≤ L N) (he : ε < 1)
    (hbig : 4000000 * (RS.J N)^3 ≤ (L N)^ε) :
    ∃ (A : ℕ) (δ : ℝ), A ∈ I N ∧ saving N δ ∧ SmallGcdTail N A ∧
      L N ^ 270 ≤ (A:ℝ) ∧ (A:ℝ)^4 ≤ exp (L N ^ ε) ∧ (A:ℝ)^10 ≤ exp (L N ^ ε) ^ δ := by
  let A := ⌈exp (40000 * (RS.J N)^2)⌉₊
  let δ := 1 / (8 * RS.J N)
  have hj := RS.j_one N
  have hjp : 0 < RS.J N := by linarith
  have hj2 : RS.J N ≤ (RS.J N)^2 := le_self_pow₀ hj (by decide)
  have ha : exp (40000 * (RS.J N)^2) ≤ (A:ℝ) := Nat.le_ceil _
  have hp := (exp_pos _).trans_le ha
  have hnat : 1 ≤ A := Nat.cast_pos.mp hp
  have hlo : 40000 * (RS.J N)^2 ≤ log A := by
    simpa only [log_exp] using log_le_log (exp_pos _) ha
  have hhi : log A ≤ 40001 * (RS.J N)^2 := by
    have E := add_one_le_exp (40000 * (RS.J N)^2)
    have e := add_one_le_exp ((RS.J N)^2)
    have t : (A:ℝ) ≤ exp (40001 * (RS.J N)^2) := by
      refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
      rw [show 40001 * (RS.J N)^2 = 40000 * (RS.J N)^2 + (RS.J N)^2 by ring, exp_add]
      nlinarith only [show 1 ≤ exp (40000 * (RS.J N)^2) by linarith [sq_nonneg (RS.J N)],
        show 2 ≤ exp ((RS.J N)^2) by linarith]
    simpa only [log_exp] using log_le_log hp t
  have hd : saving N δ := by
    refine ⟨by unfold δ; positivity, ?_, ?_⟩
    · unfold δ
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · change 2 * log (L N) * (1 / (8 * RS.J N)) ≤ 1
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      unfold RS.J at hj ⊢
      linarith
  have hs : 5000 * RS.J N ≤ log A * δ := by
    unfold δ
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hlo]
  have hten : 10 * log A ≤ (L N)^ε * δ := by
    unfold δ
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hbig,mul_le_mul_of_nonneg_right hhi hjp.le,
      show 0 ≤ (RS.J N)^3 by positivity]
  have hlp := RS.L_pos N
  have hfour : 4 * log A ≤ (L N)^ε := by
    linarith only [hten,mul_le_mul_of_nonneg_left hd.2.1
      (show 0 ≤ (L N)^ε by positivity),show 0 ≤ (L N)^ε by positivity]
  have hlN : log A ≤ log N := by
    have t := hfour.trans (rpow_le_self_of_one_le (RS.L_one N) he.le)
    unfold RS.L at hl t
    linarith only [hl,t]
  have hA : A ≤ N := by
    exact_mod_cast (log_le_log_iff hp (by positivity)).mp hlN
  refine ⟨A,δ,mem_Icc.mpr ⟨hnat,hA⟩,hd,gcd_decay (by omega) hnat hd hs,?_,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hp,log_pow]
    unfold RS.J at hj hj2 hlo
    push_cast
    linarith only [hj,hj2,hlo]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    exact_mod_cast hfour
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (exp_pos _),log_exp,
      mul_comm δ]
    exact_mod_cast hten


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
lemma combine {N U A : ℕ} {Z C K δ : ℝ} (hZ : 0 < Z) (hc : 0 < C) (hk : 0 < K)
    (hu : (U:ℝ) * L N^270 ≤ Real.sqrt N) (ha : L N^270 ≤ (A:ℝ))
    (hz : (A:ℝ)^10 ≤ Z^δ) (hbig : 32*K + 8*3^8*C + 5 ≤ L N) :
    let R := 2 * (K * L N^24 * A) / Z^δ
    (2 * lowPrice N A R + highPrice N U A C) +
      (2 * lowPrice N A R + highPrice N U A C) + 5 * N / L N^45 ≤ N / L N^42 := by
  intro R
  have hl := RS.L_pos N
  have hl1 := RS.L_one N
  have hA : 1 ≤ (A:ℝ) := (one_le_pow₀ hl1).trans ha
  have hAp : 0 < (A:ℝ) := by linarith
  have lo : lowPrice N A R ≤ 8*K*N / L N^45 := by
    have key : (A:ℝ)^3 * L N^263 ≤ Z^δ := by
      refine (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl1 (by decide : 263 ≤ 270)).trans ha)
        (show 0 ≤ (A:ℝ)^3 by positivity)).trans ?_
      rw [← pow_succ]
      exact (pow_le_pow_right₀ hA (by decide)).trans hz
    unfold lowPrice R
    field_simp
    linarith only [mul_le_mul_of_nonneg_left key (show 0 ≤ (N:ℝ) by positivity)]
  have hi : highPrice N U A C ≤ (4*3^8)*C*N / L N^45 := by
    have h1 : (U:ℝ) * Real.sqrt N ≤ N / L N^270 := by
      rw [le_div_iff₀ (by positivity),mul_right_comm]
      simpa only [Real.mul_self_sqrt (Nat.cast_nonneg _)] using
        mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (N:ℝ))
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ 3*(N:ℝ) by positivity)
      (show 0 < L N^270 by positivity) ha
    unfold highPrice
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add h2 h1) (by positivity)) (by positivity)).trans ?_
    have e : L N^270 = L N^225 * L N^45 := by rw [← pow_add]
    rw [e]
    exact le_of_eq (by field_simp; ring)
  have h3 := hbig.trans (le_self_pow₀ hl1 (by decide : (3:ℕ) ≠ 0))
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (N:ℝ) / L N^45 by positivity)
  have e : L N^3 * ((N:ℝ) / L N^45) = N / L N^42 := by field_simp
  rw [e] at h4
  apply le_trans _ h4
  have h := add_le_add (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 2)) hi
  refine (add_le_add (add_le_add h h) le_rfl).trans (le_of_eq ?_)
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma main (hi : ExponentialInput) : (by
  classical
  exact
    let D := fun M X : ℕ => (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime M)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
    let ρ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / ψ d
    let τ := fun u : ℕ => (u.divisors.card : ℝ)
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
    let L := 1 + Real.log N
    let Z := Real.exp (L ^ ε)
    ∀ j k U : ℕ, j ∈ Finset.Icc 1 N → k ∈ Finset.Icc 1 N →
      1 ≤ U → (U : ℝ) * L^270 ≤ Real.sqrt N →
    ∀ (X Y P : ℕ → ℕ) (b : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℕ),
      (∀ u ∈ Finset.Icc 1 U, (X u : ℝ) * Z ≤ (N : ℝ) ∧
        (Y u : ℝ) * Z ≤ (N : ℝ) ∧ P u ≤ N) →
      (∀ g ∈ Finset.Icc 1 N, ‖b g‖ ≤ 1) →
      (∀ u ∈ Finset.Icc 1 U, ∀ i ∈ Finset.Icc 1 N, ‖F u i‖ +
        (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2) →
    (∀ u ∈ Finset.Icc 1 U, ∀ n ∈ Finset.Ico 1 N, w u n ∈ Finset.Icc 1 N) →
    let H := fun u q : ℕ =>
      ∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0
    let C := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ (w u n).Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun (A : ℕ → ℕ → ℂ) (u : ℕ) =>
      ∑ d ∈ D (N*j) (X u), ∑ e ∈ D (N*k) (Y u),
        let g := Nat.gcd d e
        let q := Nat.lcm d e
        if q ≤ P u ∧ Z < ((max (d/g) (e/g) : ℕ) : ℝ) then
          b g * ((ρ d * ρ e : ℝ) : ℂ) * A u q else 0
    (∑ u ∈ Finset.Icc 1 U, (‖S H u‖ + ‖S C u‖)) ≤ (N : ℝ)/L^42) := by
  intro D₀ ψ ρ t ε hp he
  obtain ⟨C,hC,h⟩ := high_input
  obtain ⟨K,hK,hc⟩ := get_cancel hi
  obtain ⟨k',χ,h1,h2,ha⟩ := Conjectures.Goldbach.RoughPrimitiveReflectedCharacterExpansion
  have hχ : MX.Ch χ := ⟨h1,h2⟩
  have hexp : MX.Expansion χ := ha
  apply eventually_atTop.mp
  filter_upwards [L_top.eventually (eventually_ge_atTop 2),growth hp,
    L_top.eventually (eventually_ge_atTop (32*K + 8*3^8*C + 5))] with N hl hg hbig
  intro hN heven ℓ Z j k U hj hk hu hU X Y P b F w hcut hb hv hw
  obtain ⟨A,δ,hA,hd,hta,haL,hZ,hz⟩ := choices hN hl he hg
  have hlp := RS.L_pos N
  have hZp : 0 < Z := exp_pos _
  let H := ⌊(N:ℝ) / Z⌋₊
  have hH : H * A^4 ≤ N := by
    have hf : (H:ℝ) ≤ (N:ℝ)/Z := Nat.floor_le (by positivity)
    have ht := (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg H)).trans
      ((le_div_iff₀ hZp).mp hf)
    exact_mod_cast ht
  have cut (u : ℕ) (hu' : u ∈ I U) : X u ≤ H ∧ Y u ≤ H ∧ P u ≤ N :=
    ⟨Nat.le_floor ((le_div_iff₀ hZp).mpr (hcut u hu').1),
     Nat.le_floor ((le_div_iff₀ hZp).mpr (hcut u hu').2.1),(hcut u hu').2.2⟩
  have um : U ∈ I N := by
    have hs : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,le_self_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by decide)⟩
    have t₁ : (U:ℝ) ≤ U * L N^270 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (RS.L_one _))
    exact mem_Icc.mpr ⟨hu,by exact_mod_cast (t₁.trans hU).trans hs⟩
  have hR := hc N A Z δ (by omega) hZp hd
  exact (expense_total (F:=F) (b:=b) (w:=w) hN heven um hA hj hk hZ hH hC h hχ
    hexp hv cut hb hw (by positivity) hR hta).trans (combine hZp hC hK hU haL hz hbig)

end OffAxis
end

theorem Conjectures.Goldbach.RoughLcmOffDiagonalReflectedHitsAndCenters : (by
  classical
  exact
    let D := fun M X : ℕ => (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime M)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
    let ρ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / ψ d
    let τ := fun u : ℕ => (u.divisors.card : ℝ)
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
    let L := 1 + Real.log N
    let Z := Real.exp (L ^ ε)
    ∀ j k U : ℕ, j ∈ Finset.Icc 1 N → k ∈ Finset.Icc 1 N →
      1 ≤ U → (U : ℝ) * L^270 ≤ Real.sqrt N →
    ∀ (X Y P : ℕ → ℕ) (b : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℕ),
      (∀ u ∈ Finset.Icc 1 U, (X u : ℝ) * Z ≤ (N : ℝ) ∧
        (Y u : ℝ) * Z ≤ (N : ℝ) ∧ P u ≤ N) →
      (∀ g ∈ Finset.Icc 1 N, ‖b g‖ ≤ 1) →
      (∀ u ∈ Finset.Icc 1 U, ∀ i ∈ Finset.Icc 1 N, ‖F u i‖ +
        (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2) →
    (∀ u ∈ Finset.Icc 1 U, ∀ n ∈ Finset.Ico 1 N, w u n ∈ Finset.Icc 1 N) →
    let H := fun u q : ℕ =>
      ∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0
    let C := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ (w u n).Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun (A : ℕ → ℕ → ℂ) (u : ℕ) =>
      ∑ d ∈ D (N*j) (X u), ∑ e ∈ D (N*k) (Y u),
        let g := Nat.gcd d e
        let q := Nat.lcm d e
        if q ≤ P u ∧ Z < ((max (d/g) (e/g) : ℕ) : ℝ) then
          b g * ((ρ d * ρ e : ℝ) : ℂ) * A u q else 0
    (∑ u ∈ Finset.Icc 1 U, (‖S H u‖ + ‖S C u‖)) ≤ (N : ℝ)/L^42) := by
  exact OffAxis.main OffAxis.certified
