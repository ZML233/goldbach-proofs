import Mathlib

import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSError

namespace PrimeVariation
noncomputable section
open Finset Filter Real
open scoped Classical Topology
variable {N m n p r q j k a b l t K i : ℕ} {η z X Y C : ℝ} {S T : Finset ℕ} {w : ℕ → ℕ → ℝ}
open ConvBV PrimeSimplex.Upper


/- Use the rectangular distribution theorem of ConvBV and the rough
   cofactor exclusion bound of PrimeSimplex.Upper, via FSError in
   FixedEvenRoughFactorMarkerOneSidedBoundaryDebit. The squarefree divisor
   count is as in RoughRoughMinorExceptionCount. We select only the least
   prime. Each of its paired divisor kernels is monotone, so a single
   variation bound pays for the moving endpoints, the weight and the
   excluded primes together. -/

def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def rank := fun n : ℕ => n.primeFactorsList.length
def W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)

def μ (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)

lemma divisor_size (hs : Squarefree m) : m.divisors.card = 2^(rank m) := by
  have h : m.primeFactors.card = rank m := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
    rfl
  rw [Nat.card_divisors hs.ne_zero, ← h, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hp',-⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hp']

lemma μabs (d : ℕ) : |μ d| ≤ 1 := by
  unfold μ
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

def kernel (n d : ℕ) : ℝ := (max (1 - 2 * log d / log n) 0)^2

lemma kernel_unit (n d : ℕ) : kernel n d ∈ Set.Icc (0:ℝ) 1 := by
  have e := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_natCast_nonneg d))
    (log_natCast_nonneg n)
  exact ⟨sq_nonneg _, pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ e) zero_le_one)⟩

def pair (m p d : ℕ) := kernel (p*m) d - kernel (p*m) (p*d)
def swing (m p : ℕ) := ∑ d ∈ m.divisors, pair m p d
def mark (m p : ℕ) := max (∑ d ∈ m.divisors, μ d * pair m p d) 0

lemma pair_nonneg (m p d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) : 0 ≤ pair m p d := by
  refine sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_left d hp : (d:ℝ) ≤ ↑(p*d))) (by norm_num))
      (log_natCast_nonneg _)) _) le_rfl

lemma pair_le (m p d : ℕ) : pair m p d ≤ 1 :=
  (sub_le_self _ (kernel_unit _ _).1).trans (kernel_unit _ _).2

set_option maxHeartbeats 1200000 in
lemma mark_eq (hp : p.Prime) (hc : p.Coprime m) : mark m p = W (p*m) := by
  let g := fun d : ℕ => μ d * kernel (p*m) d
  suffices (∑ d ∈ m.divisors, μ d * pair m p d) = ∑ d ∈ (p*m).divisors, g d from
    congrArg (fun u : ℝ => max u 0) this
  rw [hc.divisors_mul, sum_map]
  change _ = ∑ d ∈ (p.divisors ×ˢ m.divisors).attach, g (d.val.1*d.val.2)
  rw [sum_attach _ (fun d : ℕ × ℕ => g (d.1*d.2)),sum_product,hp.divisors]
  rw [sum_insert (by simpa using hp.ne_one.symm),sum_singleton,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hpd := hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1
  have he : μ (p*d) = -μ d := by
    simp [μ,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpd,
      ArithmeticFunction.moebius_apply_prime hp]
  dsimp only [g]
  rw [one_mul,he,pair]
  ring

set_option maxHeartbeats 1200000 in
lemma pair_mono (hp : 2 ≤ p) (hpr : p ≤ r) (hm : 1 ≤ m) {d : ℕ} (hd : d ∈ m.divisors) :
    pair m p d ≤ pair m r d := by
  have hd₁ : 0 < d := Nat.pos_of_mem_divisors hd
  have hdm : d ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1
  have h₁ : 0 < log ↑(p*m) :=
    log_pos (by exact_mod_cast (hp.trans (Nat.le_mul_of_pos_right p hm)))
  have hl : log ↑(p*m) ≤ log ↑(r*m) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right m hpr)
  have h₂ := h₁.trans_le hl
  have he (u : ℕ) (hu : 2 ≤ u) (h : 0 < log ↑(u*m)) :
      2 * log ↑(u*d) / log ↑(u*m) = 2 - 2 * (log m - log d) / log ↑(u*m) := by
    field_simp
    rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  apply sub_le_sub
  · refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (log_natCast_nonneg _)) h₁ hl) _
  · refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left ?_ _) le_rfl) 2
    rw [he p hp h₁, he r (hp.trans hpr) h₂]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hdm)))) h₁ hl) _

lemma swing_unit (hp : 1 ≤ p) (hc : m.divisors.card ≤ 4) : swing m p ∈ Set.Icc (0:ℝ) 4 := by
  refine ⟨sum_nonneg fun d hd => pair_nonneg _ _ _ hp (Nat.pos_of_mem_divisors hd),?_⟩
  exact (sum_le_sum (s:=m.divisors) (fun d _ => pair_le m p d)).trans (by simpa using hc)

lemma mark_unit (hp : 1 ≤ p) (hc : m.divisors.card ≤ 4) : mark m p ∈ Set.Icc (0:ℝ) 4 := by
  refine ⟨le_max_right _ _,max_le (le_trans ?_ (swing_unit hp hc).2) (by norm_num)⟩
  refine sum_le_sum fun d hd => mul_le_of_le_one_left
    (pair_nonneg _ _ _ hp (Nat.pos_of_mem_divisors hd)) ((le_abs_self _).trans (μabs _))

lemma mark_change (hp : 2 ≤ p) (hpr : p ≤ r) (hm : 1 ≤ m) :
    |mark m p - mark m r| ≤ swing m r - swing m p := by
  refine (abs_max_sub_max_le_abs ..).trans ?_
  unfold swing
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pair_mono hp hpr hm hd))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (pair_mono hp hpr hm hd)) (μabs _)

def primes (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun p => p.Prime ∧ z ≤ p

def rowOK (N m : ℕ) := 1 < m ∧ Squarefree m ∧ m.Coprime N ∧ (rank m = 1 ∨ rank m = 2)
def start (N m p : ℕ) := (N:ℝ) ≤ ↑(p*m) * log N ^ 3
def past (N m p : ℕ) := m.minFac ≤ p ∨ N ≤ p*m ∨ (↑(N-p*m:ℕ):ℝ) * log N ^ 3 < N
def good (N m p : ℕ) := start N m p ∧ ¬past N m p ∧ p ∉ N.primeFactors
def entry (N p m : ℕ) := if rowOK N m ∧ good N m p then mark m p else 0

lemma rank_mul (hp : p.Prime) (hm : 1 ≤ m) : rank (p*m) = 1 + rank m := by
  unfold rank
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : m ≠ 0)).length_eq,
    List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton]

lemma least (hp : p.Prime) (hm : 1 < m) (hlt : p < m.minFac) :
    (p*m).minFac = p ∧ p.Coprime m := by
  have h2 := hp.two_le
  have hpm : 2 ≤ p*m := h2.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨le_antisymm (Nat.minFac_le_of_dvd h2 (dvd_mul_right _ _)) ?_,
    hp.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.minFac_le_of_dvd h2 h))⟩
  have hf := Nat.minFac_prime (by omega : p*m ≠ 1)
  rcases hf.dvd_mul.mp (Nat.minFac_dvd _) with hd | hd
  · exact ((Nat.prime_dvd_prime_iff_eq hf hp).mp hd).symm.le
  exact hlt.le.trans (Nat.minFac_le_of_dvd hf.two_le hd)

set_option maxHeartbeats 1200000 in
lemma rows_factor (hN : 1 ≤ N) (hp : p ∈ primes N ((N:ℝ)^η)) (hm : 1 ≤ m) :
    (p*m ∈ U η N ∧ (p*m).minFac = p) ↔ rowOK N m ∧ good N m p := by
  obtain ⟨_,hp,hz⟩ := mem_filter.mp hp
  have h2 := hp.two_le
  have hpm : 2 ≤ p*m := h2.trans (Nat.le_mul_of_pos_right _ hm)
  simp only [U,A,mem_filter,mem_Ico,rowOK,good,start,past,Nat.squarefree_mul_iff,
    Nat.coprime_mul_iff_left, rank_mul hp hm, not_or,not_le,not_lt,Nat.mem_primeFactors,
    hp.coprime_iff_not_dvd, hp, true_and]
  constructor
  · rintro ⟨⟨⟨⟨-,hU⟩,⟨hc,-,hs⟩,⟨hpn,hmn⟩,hl,hr,-⟩,hk⟩,he⟩
    have h1 : 1 < m := by
      by_contra! h
      obtain rfl : m = 1 := by omega
      simp [rank] at hk
    have hlt : p < m.minFac := by
      have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime h1.ne').two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd m) p)
      rw [he] at hle
      exact lt_of_le_of_ne hle fun e => hc (e ▸ Nat.minFac_dvd m)
    exact ⟨⟨h1,hs,hmn,by omega⟩,hl,⟨hlt,hU,hr⟩,fun h => hpn h.1⟩
  rintro ⟨⟨h1,hs,hmn,hk⟩,hl,⟨hlt,hU,hr⟩,hpn⟩
  obtain ⟨he,hc⟩ := least hp h1 hlt
  exact ⟨⟨⟨⟨hpm,hU⟩,⟨hp.coprime_iff_not_dvd.mp hc,hp.squarefree,hs⟩,⟨fun h => hpn ⟨h,by omega⟩,hmn⟩,
    hl,hr,he.symm ▸ hz⟩,by omega⟩,he⟩

set_option maxHeartbeats 1200000 in
lemma split_sum (hN : 1 ≤ N) (η : ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ primes N ((N:ℝ)^η), ∑ m ∈ Icc 1 N, entry N p m * f (p*m) =
      ∑ n ∈ U η N, W n * f n := by
  let B := primes N ((N:ℝ)^η) ×ˢ Icc 1 N
  let D := B.filter (fun x => x.1*x.2 ∈ U η N ∧ (x.1*x.2).minFac = x.1)
  calc
    _ = ∑ x ∈ D, W (x.1*x.2) * f (x.1*x.2) := by
      unfold D B
      rw [sum_filter,sum_product]
      refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => ?_
      simp only [entry,rows_factor hN hp (mem_Icc.mp hm).1,ite_mul,zero_mul]
      split
      · rename_i h
        have hl : p < m.minFac := lt_of_not_ge fun e => h.2.2.1 (Or.inl e)
        exact congrArg (· * f (p*m)) (mark_eq (mem_filter.mp hp).2.1
          (least (mem_filter.mp hp).2.1 h.1.1 hl).2)
      rfl
    _ = _ := by
      refine sum_bij' (fun x _ => x.1*x.2) (fun n _ => (n.minFac,n/n.minFac))
        (fun x hx => (mem_filter.mp hx).2.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        have h := mem_filter.mp (mem_filter.mp hn).1
        obtain ⟨h2,hlt⟩ := mem_Ico.mp h.1
        have hp := Nat.minFac_prime (show n ≠ 1 by omega)
        have he := Nat.minFac_le (by omega : 0 < n)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp.pos,he.trans hlt.le⟩,hp,h.2.2.2.2.2⟩,
          mem_Icc.mpr ⟨Nat.div_pos he hp.pos,(Nat.div_le_self _ _).trans hlt.le⟩⟩,?_⟩
        simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd n),and_true] using hn
      · rintro ⟨p,m⟩ hx
        have h := mem_filter.mp hx
        have hp := (mem_filter.mp (mem_product.mp h.1).1).2.1
        have he : (p*m).minFac = p := h.2.2
        simp only [he,Nat.mul_div_cancel_left m hp.pos]
      intro n _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd n)

lemma few_factors (hN : 1 ≤ N) : (N.primeFactors.card:ℝ) ≤ 2 * log N := by
  have h : 2 ^ N.primeFactors.card ≤ N := by
    rw [← prod_const]
    exact (prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  have v := log_le_log (by positivity) (show (2:ℝ)^N.primeFactors.card ≤ N by exact_mod_cast h)
  rw [log_pow] at v
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) N.primeFactors.card]

def seen (N p : ℕ) :=
  (N.primeFactors.filter (· < p)).card + (N.primeFactors.filter (· ≤ p)).card

def switches (N m p : ℕ) := seen N p +
  (if start N m p then 1 else 0) + (if past N m p then 1 else 0)

lemma seen_mono (N : ℕ) (h : p ≤ r) : seen N p ≤ seen N r := by
  exact Nat.add_le_add
    (card_le_card (monotone_filter_right _ fun _ _ h' => h'.trans_le h))
    (card_le_card (monotone_filter_right _ fun _ _ h' => h'.trans h))

set_option maxHeartbeats 1200000 in
lemma seen_same (h : p ≤ r) (he : seen N p = seen N r) :
    p ∈ N.primeFactors ↔ r ∈ N.primeFactors := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  have h₁ : N.primeFactors.filter (· < p) ⊆ N.primeFactors.filter (· < r) :=
    monotone_filter_right _ fun _ _ h' => h'.trans h
  have h₂ : N.primeFactors.filter (· ≤ p) ⊆ N.primeFactors.filter (· ≤ r) :=
    monotone_filter_right _ fun _ _ h' => h'.trans h.le
  have hl := card_le_card h₁
  have hr := card_le_card h₂
  unfold seen at he
  have e₁ := eq_of_subset_of_card_le h₁ (by omega)
  have e₂ := eq_of_subset_of_card_le h₂ (by omega)
  constructor
  · intro hp
    have hh : p ∈ N.primeFactors.filter (· < r) := mem_filter.mpr ⟨hp,h⟩
    rw [← e₁] at hh
    exact (lt_irrefl _ (mem_filter.mp hh).2).elim
  intro hr
  have hh : r ∈ N.primeFactors.filter (· ≤ r) := mem_filter.mpr ⟨hr,le_rfl⟩
  rw [← e₂] at hh
  exact (h.not_ge (mem_filter.mp hh).2).elim

lemma bit_mono {a b : Prop} [Decidable a] [Decidable b] (h : a → b) :
    (if a then 1 else 0 : ℕ) ≤ (if b then 1 else 0) ∧
    ((if a then 1 else 0 : ℕ) = (if b then 1 else 0) → (a ↔ b)) := by
  split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
lemma switches_mono (h : p ≤ r) (N m : ℕ) :
    switches N m p ≤ switches N m r ∧
    (switches N m p = switches N m r → (good N m p ↔ good N m r)) := by
  have ha : start N m p → start N m r := fun hh =>
    le_trans hh (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ h))
      (pow_nonneg (log_natCast_nonneg _) _))
  have hb : past N m p → past N m r := by
    rintro (hc|hc|hc)
    · exact Or.inl (hc.trans h)
    · exact Or.inr (Or.inl (hc.trans (Nat.mul_le_mul_right _ h)))
    exact Or.inr (Or.inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) N))
      (pow_nonneg (log_natCast_nonneg _) _)) hc))
  have hc := seen_mono N h
  obtain ⟨ha',he⟩ := bit_mono ha
  obtain ⟨hb',hf⟩ := bit_mono hb
  unfold switches
  refine ⟨by omega,fun heq => ?_⟩
  unfold good
  have h1 := he (by omega)
  have h2 := hf (by omega)
  rw [h1,h2,seen_same h (by omega)]

lemma switches_le (N m p : ℕ) :
    switches N m p ≤ 2 * N.primeFactors.card + 2 := by
  have h₁ := card_filter_le N.primeFactors (· < p)
  have h₂ := card_filter_le N.primeFactors (· ≤ p)
  unfold switches seen
  split_ifs <;> omega

/-- A majorant for variation along the prime coordinate. There is no
regularity assumption across different cofactors. -/
structure Rows (N : ℕ) (z : ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  unit : ∀ p ∈ primes N z, ∀ m ∈ Icc 1 N, w p m ∈ Set.Icc (0:ℝ) 4
  support : ∀ p ∈ primes N z, ∀ m ∈ Icc 1 N, w p m ≠ 0 →
    p*m ≤ N ∧ z ≤ (m:ℝ) ∧ ∀ d : ℕ, d.Prime → d ∣ m → z ≤ d
  variation : ∀ m ∈ Icc 1 N, ∃ V : ℕ → ℝ,
    (∀ p ∈ primes N z, V p ∈ Set.Icc (0:ℝ) (32 * log N)) ∧
    (∀ p ∈ primes N z, ∀ r ∈ primes N z, p ≤ r → |w p m - w r m| ≤ V r - V p)

lemma row_small (h : rowOK N m) : m.divisors.card ≤ 4 := by
  rw [divisor_size h.2.1]
  rcases h.2.2.2 with he|he <;> rw [he] <;> norm_num

lemma entry_unit (hp : 1 ≤ p) (N m : ℕ) : entry N p m ∈ Set.Icc (0:ℝ) 4 := by
  unfold entry
  split
  · rename_i h
    exact mark_unit hp (row_small h.1)
  exact ⟨le_rfl,by norm_num⟩

set_option maxHeartbeats 1200000 in
lemma entry_rows (hN : 1 ≤ N) (hl : 1 ≤ log N) (z : ℝ) : Rows N z (entry N) := by
  refine ⟨fun p hp m _ => entry_unit (mem_Icc.mp (mem_filter.mp hp).1).1 _ _,?_,?_⟩
  · intro p hp m hm he
    have hc : rowOK N m ∧ good N m p := by
      by_contra h
      exact he (by simp [entry,h])
    have h1 : p < m.minFac := lt_of_not_ge fun e => hc.2.2.1 (Or.inl e)
    have h2 : p*m < N := lt_of_not_ge fun e => hc.2.2.1 (Or.inr (Or.inl e))
    have hz := (mem_filter.mp hp).2.2
    have hv := hz.trans (Nat.cast_le.mpr h1.le)
    exact ⟨h2.le,hv.trans (Nat.cast_le.mpr (Nat.minFac_le (mem_Icc.mp hm).1)),
      fun d hd hd' => hv.trans (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hd.two_le hd'))⟩
  intro m hm
  by_cases hc : rowOK N m
  · refine ⟨fun p => swing m p + 4 * switches N m p, ?_, ?_⟩
    · intro p hp
      have hb := swing_unit (mem_Icc.mp (mem_filter.mp hp).1).1 (row_small hc)
      have hs : (switches N m p:ℝ) ≤ 2 * N.primeFactors.card + 2 := by
        exact_mod_cast switches_le N m p
      exact ⟨add_nonneg hb.1 (by positivity),by linarith [hb.2,few_factors hN]⟩
    intro p hp r hr h
    have h2 := (mem_filter.mp hp).2.1.two_le
    have hd := mark_change h2 h (mem_Icc.mp hm).1
    obtain ⟨hs,hg⟩ := switches_mono h N m
    dsimp only
    rcases hs.eq_or_lt with he | he
    · simp only [entry,hg he,he]
      split
      · linarith
      simpa using (show 0 ≤ swing m r - swing m p from (abs_nonneg _).trans hd)
    have hh : (switches N m p:ℝ) + 1 ≤ switches N m r := by exact_mod_cast he
    obtain ⟨h₁,h₂⟩ := entry_unit (show 1 ≤ p by omega) N m
    obtain ⟨h₃,h₄⟩ := entry_unit (show 1 ≤ r by omega) N m
    have hb := (abs_nonneg _).trans hd
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨fun _ => 0,fun _ _ => ⟨le_rfl,by linarith⟩,?_⟩
  intro p hp r hr _
  simp [entry,hc]

def scale (N : ℕ) := (log N)^32
def tag (N p : ℕ) := ⌊log p * scale N⌋₊
def tags (N : ℕ) (z : ℝ) := (primes N z).image (tag N)
def slice (N : ℕ) (z : ℝ) (i : ℕ) := (primes N z).filter fun p => tag N p = i

lemma scale_big (hl : 2 ≤ log N) : 2 ≤ scale N := by
  exact hl.trans (le_self_pow₀ (by linarith) (by decide : (32:ℕ) ≠ 0))

lemma tag_mono (N : ℕ) (hp : 1 ≤ p) (hr : p ≤ r) : tag N p ≤ tag N r :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr hr)) (by unfold scale; positivity))

lemma tags_small (hl : 2 ≤ log N) (z : ℝ) : ((tags N z).card:ℝ) ≤ 2 * log N ^ 33 := by
  have hs : tags N z ⊆ range (tag N N + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hh := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_range.mpr (Nat.lt_succ_of_le (tag_mono N hh.1 hh.2))
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_range,Nat.cast_add_one]
  have hf : (tag N N:ℝ) ≤ log N * scale N :=
    Nat.floor_le (mul_nonneg (log_natCast_nonneg _) (by unfold scale; positivity))
  unfold scale at hf
  have h₁ : 1 ≤ log N ^ 33 := one_le_pow₀ (by linarith)
  linarith

set_option maxHeartbeats 1200000 in
lemma small_width (hl : 2 ≤ log N) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : tag N a = tag N b) :
    ((b:ℝ)-a)*scale N ≤ b ∧ (b:ℝ) ≤ 2*a := by
  have h : log b * scale N ≤ log a * scale N + 1 := by
    have hf : (tag N a:ℝ) ≤ log a * scale N :=
      Nat.floor_le (mul_nonneg (log_natCast_nonneg _) (by unfold scale; positivity))
    have hg : log b * scale N < (tag N b:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← he] at hg
    linarith
  have hv := log_le_sub_one_of_pos (by positivity : (0:ℝ) < a / (b:ℝ))
  rw [log_div (by positivity) (by positivity)] at hv
  have hd := mul_le_mul_of_nonneg_right hv (show 0 ≤ scale N by unfold scale; positivity)
  have hb' : (0:ℝ) < b := by positivity
  have ht : (1 - (a:ℝ)/b)*scale N ≤ 1 := by linarith
  field_simp at ht
  refine ⟨by linarith,?_⟩
  by_cases hl' : (b:ℝ) ≤ a
  · linarith [Nat.cast_nonneg (α:=ℝ) a]
  nlinarith [scale_big hl]

lemma slice_sub (N : ℕ) (z : ℝ) (i : ℕ) : slice N z i ⊆ primes N z :=
  filter_subset _ _

lemma slice_ne (hi : i ∈ tags N z) : (slice N z i).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩

lemma slice_lt (hp : p ∈ slice N z i) (hr : r ∈ slice N z j) (h : i < j) : p < r := by
  by_contra! h'
  have h₁ := mem_filter.mp hp
  have h₂ := mem_filter.mp hr
  have hv := tag_mono N (mem_Icc.mp (mem_filter.mp h₂.1).1).1 h'
  rw [h₁.2,h₂.2] at hv
  omega

def high (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (m : ℕ) :=
  if h : S.Nonempty then S.sup' h (fun p => w p m) else 0

def low (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (m : ℕ) :=
  if h : S.Nonempty then S.inf' h (fun p => w p m) else 0

def spread (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (m : ℕ) := high S w m - low S w m

lemma sandwich (hp : p ∈ S) (w : ℕ → ℕ → ℝ) (m : ℕ) :
    low S w m ≤ w p m ∧ w p m ≤ high S w m := by
  simp only [low,high,dite_eq_left (show S.Nonempty from ⟨p,hp⟩)]
  exact ⟨inf'_le _ hp,le_sup' (fun p => w p m) hp⟩

lemma attained (hs : S.Nonempty) (w : ℕ → ℕ → ℝ) (m : ℕ) :
    (∃ p ∈ S, low S w m = w p m) ∧ (∃ p ∈ S, high S w m = w p m) := by
  simp only [low,high,dite_eq_left hs]
  exact ⟨exists_mem_eq_inf' hs _,exists_mem_eq_sup' hs _⟩

lemma spread_nn (hs : S.Nonempty) (w : ℕ → ℕ → ℝ) (m : ℕ) :
    0 ≤ spread S w m := by
  obtain ⟨p,hp⟩ := hs
  exact sub_nonneg.mpr ((sandwich hp w m).1.trans (sandwich hp w m).2)

lemma budget (S : Finset ℕ) (u v : ℕ → ℝ) (hC : 0 ≤ C)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ i ∈ S, v i ≤ C)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → v i ≤ u j) :
    (∑ i ∈ S, (v i - u i)) ≤ C := by
  induction S using Finset.induction_on_max generalizing C with
  | empty => simpa
  | insert a S ha ih =>
    have hs (i : ℕ) (hi : i ∈ S) : i ∈ insert a S := mem_insert_of_mem hi
    have hb := ih (hu a (mem_insert_self ..)) (fun i hi => hu i (hs i hi))
      (fun i hi => h i (hs i hi) a (mem_insert_self ..) (ha i hi))
      (fun i hi j hj => h i (hs i hi) j (hs j hj))
    rw [sum_insert (fun hh => lt_irrefl _ (ha a hh))]
    linarith [hv a (mem_insert_self ..)]

def leftEnd (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0
def rightEnd (S : Finset ℕ) := if h : S.Nonempty then S.max' h else 0

lemma edges (hs : S.Nonempty) : leftEnd S ∈ S ∧ rightEnd S ∈ S ∧
    ∀ p ∈ S, leftEnd S ≤ p ∧ p ≤ rightEnd S := by
  simp only [leftEnd,rightEnd,dite_eq_left hs]
  exact ⟨min'_mem S hs,max'_mem S hs,fun p hp => ⟨min'_le _ _ hp,le_max' _ _ hp⟩⟩

set_option maxHeartbeats 1200000 in
lemma total_spread (hw : Rows N z w) (hm : m ∈ Icc 1 N) :
    ∑ i ∈ tags N z, spread (slice N z i) w m ≤ 32 * log N := by
  obtain ⟨V,hV,hd⟩ := hw.variation m hm
  have hmono (p) (hp : p ∈ primes N z) (r) (hr : r ∈ primes N z) (hle : p ≤ r) :
      V p ≤ V r := sub_nonneg.mp ((abs_nonneg _).trans (hd p hp r hr hle))
  let u := fun i => V (leftEnd (slice N z i))
  let v := fun i => V (rightEnd (slice N z i))
  have hl (i) (hi : i ∈ tags N z) := slice_sub _ _ _ (edges (slice_ne hi)).1
  have hr (i) (hi : i ∈ tags N z) := slice_sub _ _ _ (edges (slice_ne hi)).2.1
  refine le_trans ?_ (budget (tags N z) u v (by have := log_natCast_nonneg N; positivity)
    (fun i hi => (hV _ (hl i hi)).1) (fun i hi => (hV _ (hr i hi)).2)
    (fun i hi j hj h => hmono _ (hr i hi) _ (hl j hj)
      (slice_lt (edges (slice_ne hi)).2.1 (edges (slice_ne hj)).1 h).le))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨⟨p,hp,he⟩,r,hr',hf⟩ := attained (slice_ne hi) w m
  have h₁ := slice_sub _ _ _ hp
  have h₂ := slice_sub _ _ _ hr'
  have hm := (edges (slice_ne hi)).2.2
  unfold spread
  rw [he,hf]
  rcases le_total p r with h | h
  · have hab := (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hd p h₁ r h₂ h))
    exact hab.trans (sub_le_sub (hmono _ h₂ _ (hr i hi) (hm _ hr').2)
      (hmono _ (hl i hi) _ h₁ (hm _ hp).1))
  exact ((le_abs_self _).trans (hd r h₂ p h₁ h)).trans (sub_le_sub
    (hmono _ h₁ _ (hr i hi) (hm _ hp).2) (hmono _ (hl i hi) _ h₂ (hm _ hr').1))

set_option maxHeartbeats 1200000 in
lemma slice_size (hw : Rows N z w) (hl : 2 ≤ log N) (hi : i ∈ tags N z)
    (hm : m ∈ Icc 1 N) (h : 0 < spread (slice N z i) w m) :
    ((slice N z i).card:ℝ) ≤ 4 * N / scale N * (m:ℝ)⁻¹ := by
  let S := slice N z i
  let a := leftEnd S
  let b := rightEnd S
  obtain ⟨ha,hb,he⟩ := edges (slice_ne hi)
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1).1
  have hab : a ≤ b := (he _ ha).2
  have hlt : a < b := by
    by_contra! hba
    have hh (p : ℕ) (hp : p ∈ S) : p = a :=
      le_antisymm ((he _ hp).2.trans hba) (he _ hp).1
    obtain ⟨⟨p,hp,ep⟩,r,hr,er⟩ := attained (slice_ne hi) w m
    rw [spread,ep,er,hh p hp,hh r hr,sub_self] at h
    exact lt_irrefl _ h
  have h₁ : (S.card:ℝ) ≤ 2*((b:ℝ)-a) := by
    have hs : S ⊆ Icc a b := fun p hp => mem_Icc.mpr (he p hp)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add_one]
    have : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
    linarith
  obtain ⟨h₂,h₃⟩ := small_width hl ha' (ha'.trans hab)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hm' := (mem_Icc.mp hm).1
  have hsm : a*m ≤ N := by
    obtain ⟨⟨p,hp,ep⟩,r,hr,er⟩ := attained (slice_ne hi) w m
    rw [spread,ep,er] at h
    have hv : w r m ≠ 0 := (lt_of_le_of_lt (hw.unit _ (slice_sub _ _ _ hp) _ hm).1
      (sub_pos.mp h)).ne'
    exact (Nat.mul_le_mul_right _ (he _ hr).1).trans
      (hw.support _ (slice_sub _ _ _ hr) _ hm hv).1
  have hsm' : (a:ℝ) * m ≤ N := by exact_mod_cast hsm
  have hsc : 0 < scale N := lt_of_lt_of_le (by norm_num) (scale_big hl)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ hsc]
  change ((S.card:ℝ)*m)*scale N ≤ _
  have hu : (S.card:ℝ)*scale N ≤ 4*a :=
    (mul_le_mul_of_nonneg_right h₁ hsc.le).trans (by linarith)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ m)).trans (by linarith)

def loss (N : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ m ∈ Icc 1 N, (S.card:ℝ) * spread S w m

lemma loss_nn (N : ℕ) (hs : S.Nonempty) (w : ℕ → ℕ → ℝ) :
    0 ≤ loss N S w :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (spread_nn hs _ _)

set_option maxHeartbeats 1200000 in
lemma loss_total (hw : Rows N z w) (hl : 2 ≤ log N) :
    ∑ i ∈ tags N z, loss N (slice N z i) w ≤
      4 * N / scale N * (1+log N) * (32*log N) := by
  unfold loss
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ Icc 1 N, (4*N / scale N * (m:ℝ)⁻¹) * (32*log N) := by
      refine sum_le_sum fun m hm => ?_
      have hf : 0 ≤ 4 * N / scale N * (m:ℝ)⁻¹ := by unfold scale; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_spread hw hm) hf)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (spread_nn (slice_ne hi) w m).eq_or_lt with he | he
      · rw [← he,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (slice_size hw hl hi hm he) he.le
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      have hh := harmonic_le_one_add_log N
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by unfold scale; positivity))
        (by have := log_natCast_nonneg N; positivity)

def total (N : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ p ∈ S, ∑ m ∈ Icc 1 N, w p m

def hits (N q : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ p ∈ S, ∑ m ∈ Icc 1 N, if (p*m) % q = N % q then w p m else 0

def deviation (N q : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  |hits N q S w - total N S w / q.totient|

def mods (N : ℕ) := (Icc 1 ⌊(N:ℝ)^(0.499:ℝ)⌋₊).filter fun q => q.Coprime N
def bill3 (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ mods N, (q.divisors.card:ℝ)^3 * f q
def price (N : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) := bill3 N (fun q => deviation N q S w)

lemma bill_add (N : ℕ) (f g : ℕ → ℝ) : bill3 N (fun q => f q + g q) = bill3 N f + bill3 N g := by
  simp only [bill3,mul_add,sum_add_distrib]

lemma bill_mono {f g : ℕ → ℝ} (h : ∀ q ∈ mods N, f q ≤ g q) : bill3 N f ≤ bill3 N g :=
  sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h q hq) (by positivity)

lemma mod_sub (hN : 1 ≤ N) : mods N ⊆ Icc 1 N := by
  refine (filter_subset _ _).trans (Icc_subset_Icc_right ?_)
  exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num))

lemma bill_phi (hN : 1 ≤ N) (hX : 0 ≤ X) :
    bill3 N (fun q => X / q.totient) ≤ 2*(1+log N)^9 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ExceptionalModuli.sum_divisors_pow_div_totient_le 3 N hN) hX)
  unfold bill3
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mod_sub hN)
    (fun _ _ _ => by positivity))
  exact sum_le_sum (fun q _ => le_of_eq (by ring))

lemma bill_exc (hN : 1 ≤ N) (hX : 0 ≤ X) :
    bill3 N (fun q => q.divisors.card * X / q.totient) ≤ 2*(1+log N)^17 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ExceptionalModuli.sum_divisors_pow_div_totient_le 4 N hN) hX)
  unfold bill3
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mod_sub hN)
    (fun _ _ _ => by positivity))
  exact sum_le_sum (fun q _ => le_of_eq (by ring))

lemma counts_mono {u : ℕ → ℕ → ℝ}
    (h : ∀ p ∈ S, ∀ m ∈ Icc 1 N, w p m ≤ u p m) (q : ℕ) :
    hits N q S w ≤ hits N q S u ∧ total N S w ≤ total N S u := by
  refine ⟨sum_le_sum fun p hp => sum_le_sum fun m hm => ?_,
    sum_le_sum fun p hp => sum_le_sum (h p hp)⟩
  split
  · exact h p hp m hm
  exact le_rfl

set_option maxHeartbeats 1200000 in
lemma price_box (hN : 1 ≤ N) (hs : S.Nonempty) (w : ℕ → ℕ → ℝ) :
    price N S w ≤ price N S (fun _ => high S w) + price N S (fun _ => low S w) +
      2*(1+log N)^9 * loss N S w := by
  have hL : loss N S w = total N S (fun _ => high S w) - total N S (fun _ => low S w) := by
    simp only [loss,spread,mul_sub,total,sum_const,nsmul_eq_mul,sum_sub_distrib,mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (bill_phi hN (loss_nn N hs w)))
  unfold price
  rw [← bill_add,← bill_add]
  refine bill_mono fun q _ => ?_
  have h1 := counts_mono (N:=N) (S:=S) (w:=w) (u:=fun _ => high S w)
    (fun p hp m _ => (sandwich hp w m).2) q
  have h2 := counts_mono (N:=N) (S:=S) (u:=w) (w:=fun _ => low S w)
    (fun p hp m _ => (sandwich hp w m).1) q
  unfold deviation
  rw [hL,sub_div]
  have hq : (0:ℝ) ≤ q.totient := by positivity
  have hu := div_le_div_of_nonneg_right h1.2 hq
  have hd := div_le_div_of_nonneg_right h2.2 hq
  let ha := hits N q S (fun _ => low S w) - total N S (fun _ => low S w)/q.totient
  let hb := hits N q S (fun _ => high S w) - total N S (fun _ => high S w)/q.totient
  change _ ≤ |hb| + |ha| + _
  apply abs_le.mpr
  constructor
  · linarith [h2.1,show -ha ≤ |ha| from neg_le_abs _,abs_nonneg hb]
  linarith [h1.1,le_abs_self hb,abs_nonneg ha]

def used (N : ℕ) (f : ℕ → ℝ) := (Icc 1 N).filter (fun m => f m ≠ 0)

structure Column (N : ℕ) (z : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : Prop where
  unit : ∀ m ∈ Icc 1 N, f m ∈ Set.Icc (0:ℝ) 4
  support : ∀ m ∈ used N f, leftEnd S*m ≤ N ∧ z ≤ (m:ℝ) ∧
    ∀ d : ℕ, d.Prime → d ∣ m → z ≤ d

lemma make_column (hw : Rows N z w) (hi : i ∈ tags N z) (f : ℕ → ℝ)
    (hf : ∀ m, ∃ p ∈ slice N z i, f m = w p m) :
    Column N z (slice N z i) f := by
  constructor
  · intro m hm
    obtain ⟨p,hp,he⟩ := hf m
    exact he.symm ▸ hw.unit _ (slice_sub _ _ _ hp) _ hm
  intro m hm
  obtain ⟨p,hp,he⟩ := hf m
  obtain ⟨hm,hn⟩ := mem_filter.mp hm
  rw [he] at hn
  obtain ⟨h₁,h₂⟩ := hw.support _ (slice_sub _ _ _ hp) _ hm hn
  exact ⟨(Nat.mul_le_mul_right m ((edges (slice_ne hi)).2.2 _ hp).1).trans h₁,h₂⟩

lemma shorten {f : ℕ → ℝ} (hk : K ≤ N) (hd : used N f ⊆ Icc 1 K)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ m ∈ Icc 1 N, if P m then f m else 0) =
    (∑ m ∈ Icc 1 K, if P m then f m else 0) := by
  symm
  refine sum_subset (Icc_subset_Icc_right hk) fun m hm hn => ?_
  have h : f m = 0 := by
    by_contra hv
    exact hn (hd (mem_filter.mpr ⟨hm,hv⟩))
  simp [h]

set_option maxHeartbeats 1200000 in
lemma omitted {f : ℕ → ℝ} (hf : Column N z S f) (q : ℕ) :
    |total N S (fun _ => f) -
      ∑ p ∈ S, ∑ m ∈ Icc 1 N, if (p*m).Coprime q then f m else 0| ≤
      4 * (excluded S (used N f) q).card := by
  have he : (excluded S (used N f) q).card =
      ((S ×ˢ Icc 1 N).filter fun x => f x.2 ≠ 0 ∧ ¬(x.1*x.2).Coprime q).card := by
    congr 1
    ext x
    simp only [excluded,used,mem_product,mem_filter]
    tauto
  rw [he,card_filter,Nat.cast_sum,sum_product,mul_sum]
  unfold total
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  have hb := hf.unit m hm
  have h₁ := hb.1
  have h₂ := hb.2
  by_cases hz : f m = 0
  · simp [hz]
  by_cases hc : (p*m).Coprime q
  · split_ifs <;> simp_all only [sub_self,abs_zero,Nat.cast_zero,mul_zero,le_refl]
  split_ifs <;> first | tauto | (simp [abs_of_nonneg h₁]; linarith)

set_option maxHeartbeats 1200000 in
lemma rect_deviation {f : ℕ → ℝ} (hz : 0 < z) (hf : Column N z S f)
    (he : S = (Ioc l r).filter Nat.Prime)
    (hp : SmoothRows S r z) (hm : SmoothRows (used N f) K z)
    (hk : K ≤ N) (ha : (r:ℝ)*K ≤ 2*N) (hq : q ∈ mods N) :
    deviation N q S (fun _ => f) ≤ convAPError (Ioc l r) K f q +
      q.divisors.card * (16*N/z) / q.totient := by
  obtain ⟨hq,hc⟩ := mem_filter.mp hq
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have hmod : (N % q).Coprime q := by
    unfold Nat.Coprime
    exact (Nat.gcd_rec q N).symm.trans hc
  have hb := abs_conv_sub_main_le_convAPError (Ioc l r) K f (Nat.mod_lt N hq') hmod
  rw [← he,one_div,inv_mul_eq_div] at hb
  let M := ∑ p ∈ S, ∑ m ∈ Icc 1 N, if (p*m).Coprime q then f m else 0
  have hv : |hits N q S (fun _ => f) - M/q.totient| ≤ convAPError (Ioc l r) K f q := by
    unfold hits M
    simp_rw [shorten hk hm.sub (fun m => _)]
    exact hb
  unfold deviation
  refine (abs_sub_le _ (M/q.totient) _).trans (add_le_add hv ?_)
  rw [abs_sub_comm,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient by positivity)]
  refine div_le_div_of_nonneg_right ((omitted hf q).trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (excluded_card hp hm hz hq') (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_left_comm,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith) hz.le) (by positivity)

def Engine (N : ℕ) (η C : ℝ) : Prop :=
  ∀ (l r K : ℕ) (f : ℕ → ℝ), (N:ℝ)^η ≤ l → (N:ℝ)^η ≤ r →
    (r:ℝ) ≤ 2 * (N:ℝ)^(1-η) → (N:ℝ)^η ≤ K → (K:ℝ) ≤ 2 * (N:ℝ)^(1-η) →
    (r:ℝ) * K ≤ 2 * N → (∀ m ∈ Icc 1 K, |f m| ≤ 4) →
      bill3 N (convAPError (Ioc l r) K f) ≤ C * N / log N ^ 80

lemma engine_eventually (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, Engine N η C := by
  obtain ⟨C,hC,hb⟩ := rectangular_conv_bv η 0.499 2 4 hη (by norm_num) (by norm_num)
    (by norm_num) 3 (80:ℕ) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N h
  intro l r K f hl hr hr' hK hK' ha hf
  have hh := h l r r K f le_rfl (Or.inr hl) hr hr' hK hK' ha hf
  rw [rpow_neg (log_natCast_nonneg N),rpow_natCast,← div_eq_mul_inv] at hh
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (by positivity) (convAPError_nonneg _ _ _ _))) hh

set_option maxHeartbeats 1200000 in
lemma slice_interval (hi : i ∈ tags N z) :
    slice N z i = (Ioc (leftEnd (slice N z i)-1) (rightEnd (slice N z i))).filter Nat.Prime := by
  obtain ⟨ha,hb,he⟩ := edges (slice_ne hi)
  obtain ⟨⟨h₁,h₂⟩,_,hz⟩ := (show (_ ∧ _) ∧ _ from
    And.intro (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1)
      (mem_filter.mp (slice_sub _ _ _ ha)).2)
  have h₃ := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ hb)).1).2
  ext p
  constructor
  · intro hp
    obtain ⟨hp₁,hp₂⟩ := he _ hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hp₂⟩,(mem_filter.mp (slice_sub _ _ _ hp)).2.1⟩
  intro hp
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp'
  have hv : leftEnd (slice N z i) ≤ p := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁.trans hv,hr.trans h₃⟩,
    hp,hz.trans (Nat.cast_le.mpr hv)⟩,?_⟩
  exact le_antisymm ((tag_mono N (h₁.trans hv) hr).trans_eq (mem_filter.mp hb).2)
    ((mem_filter.mp ha).2.ge.trans (tag_mono N h₁ hv))

lemma side_length (hN : 1 ≤ N) (ha : X*Y ≤ 2*N) (hy : (N:ℝ)^η ≤ Y) (hx : 0 ≤ X) :
    X ≤ 2*(N:ℝ)^(1-η) := by
  have h : (0:ℝ) < N := by positivity
  rw [rpow_sub h,rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hy hx).trans ha

def fee (N : ℕ) (z C : ℝ) :=
  C * N / log N ^ 80 + 2*(1+log N)^17 * (16*N/z)

lemma fee_nn (N : ℕ) (hz : 0 < z) (hC : 0 < C) : 0 ≤ fee N z C := by
  have := log_natCast_nonneg N
  unfold fee
  positivity

set_option maxHeartbeats 1200000 in
lemma column_cost (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine N η C) (hi : i ∈ tags N z)
    {f : ℕ → ℝ} (hf : Column N z (slice N z i) f) :
    price N (slice N z i) (fun _ => f) ≤ fee N z C := by
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hz'' : (N:ℝ)^η ≤ z := by linarith
  let S := slice N z i
  let a := leftEnd S
  let r := rightEnd S
  let K := N/a
  obtain ⟨ha,hr,he⟩ := edges (slice_ne hi)
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1).1
  have har : a ≤ r := (he _ ha).2
  have h₁ : (N:ℝ)^η ≤ ↑(a-1:ℕ) := by
    have hv : z ≤ (a:ℝ) := (mem_filter.mp (slice_sub _ _ _ ha)).2.2
    rw [Nat.cast_sub ha',Nat.cast_one]
    linarith
  have h₂ : (N:ℝ)^η ≤ r :=
    hz''.trans (mem_filter.mp (slice_sub _ _ _ hr)).2.2
  have hK : K ≤ N := Nat.div_le_self _ _
  have haK : (r:ℝ)*K ≤ 2*N := by
    have hu : (r:ℝ) ≤ 2*a := (small_width hl ha' (ha'.trans har)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hr).2.symm)).2
    have hv : (a:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N a
    exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ K)).trans (by linarith)
  have hpm : SmoothRows S r z := by
    constructor
    · intro p hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ hp)).1).1,(he _ hp).2⟩
    intro p hp d hd hd'
    obtain ⟨-,hpr,hz₁⟩ := mem_filter.mp (slice_sub _ _ _ hp)
    exact ((Nat.prime_dvd_prime_iff_eq hd hpr).mp hd').symm ▸ hz₁
  have hmk : SmoothRows (used N f) K z := by
    constructor
    · intro m hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,
        (Nat.le_div_iff_mul_le ha').mpr (by rw [mul_comm]; exact (hf.support _ hm).1)⟩
    exact fun m hm => (hf.support _ hm).2.2
  rcases (used N f).eq_empty_or_nonempty with hem | ⟨m,hm⟩
  · have hf₀ : ∀ m ∈ Icc 1 N, f m = 0 := by
      intro m hm
      by_contra hn
      have hm' : m ∈ used N f := mem_filter.mpr ⟨hm,hn⟩
      rw [hem] at hm'
      exact notMem_empty m hm'
    have heq : price N S (fun _ => f) = 0 := by
      unfold price bill3
      refine sum_eq_zero fun q _ => ?_
      have ht : total N S (fun _ => f) = 0 := sum_eq_zero fun _ _ => sum_eq_zero hf₀
      have hhi : hits N q S (fun _ => f) = 0 :=
        sum_eq_zero fun _ _ => sum_eq_zero (fun m hm => by simp [hf₀ m hm])
      simp [deviation,ht,hhi]
    exact heq.le.trans (fee_nn _ hz' hC)
  have h₃ : (N:ℝ)^η ≤ K :=
    hz''.trans ((hf.support _ hm).2.1.trans (Nat.cast_le.mpr (mem_Icc.mp (hmk.sub hm)).2))
  have hconv := hB (a-1) r K f h₁ h₂ (side_length hN haK h₃ (by positivity)) h₃
    (side_length hN (by rw [mul_comm];exact haK) h₂ (by positivity)) haK
    (fun m hm => by
      have hh := hf.unit m (Icc_subset_Icc_right hK hm)
      rw [abs_of_nonneg hh.1]; exact hh.2)
  refine le_trans ?_ (add_le_add hconv (bill_exc hN (show 0 ≤ 16*(N:ℝ)/z by positivity)))
  rw [← bill_add]
  exact bill_mono (fun q hq => rect_deviation hz' hf (slice_interval hi) hpm hmk hK haK hq)

lemma slice_cost (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine N η C) (hi : i ∈ tags N z)
    (hw : Rows N z w) :
    price N (slice N z i) w ≤ 2*fee N z C + 2*(1+log N)^9 * loss N (slice N z i) w := by
  refine (price_box hN (slice_ne hi) w).trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  exact add_le_add
    (column_cost hN hl hC hz hB hi (make_column hw hi _ (fun m => (attained (slice_ne hi) w m).2)))
    (column_cost hN hl hC hz hB hi (make_column hw hi _ (fun m => (attained (slice_ne hi) w m).1)))

set_option maxHeartbeats 1200000 in
lemma price_partition (N : ℕ) (z : ℝ) (w : ℕ → ℕ → ℝ) :
    price N (primes N z) w ≤ ∑ i ∈ tags N z, price N (slice N z i) w := by
  unfold price bill3
  rw [sum_comm (s:=tags N z)]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h (f : ℕ → ℝ) : (∑ i ∈ tags N z, ∑ p ∈ slice N z i, f p) =
      ∑ p ∈ primes N z, f p :=
    sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem _ hp) f
  unfold deviation
  refine le_trans ?_ (abs_sum_le_sum_abs _ _)
  rw [sum_sub_distrib,← sum_div]
  unfold hits total
  rw [h,h]

lemma global_bound (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine N η C) (hw : Rows N z w) :
    price N (primes N z) w ≤ 2 * log N^33 * (2 * fee N z C) +
      2*(1+log N)^9 * (4 * N / scale N * (1+log N) * (32*log N)) := by
  refine (price_partition N z w).trans ((sum_le_sum fun i hi =>
    slice_cost hN hl hC hz hB hi hw).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hf := fee_nn N (lt_of_lt_of_le (by positivity) hz) hC
  have hh : 0 < log N := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_right (tags_small hl z) (by positivity))
    (mul_le_mul_of_nonneg_left (loss_total hw hl) (by positivity))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma fee_paid (hN : 1 ≤ N) (hl : 33554432 ≤ log N) (hC : C ≤ log N)
    (hz : log N ^ 60 ≤ z) :
    2 * log N^33 * (2 * fee N z C) +
    2*(1+log N)^9 * (4 * N / scale N * (1+log N) * (32*log N)) ≤
    (N:ℝ) / log N ^ 4 := by
  let L := log N
  have hL : 1 ≤ L := by unfold L; linarith
  have hp : 0 < L := zero_lt_one.trans_le hL
  have h₁ : 1 + L ≤ 2*L := by linarith
  have hz' : 0 < z := lt_of_lt_of_le (by positivity : 0 < L^60) hz
  have hf : fee N z C ≤ L * N / L ^ 80 + 2*(2*L)^17 * (16*N/L^60) := by
    unfold fee
    change C * N / L ^ 80 + 2*(1+L)^17 * (16*N/z) ≤ _
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
      (mul_le_mul (by gcongr)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hz) (by positivity) (by positivity))
  have hh : 4 * N / scale N * (1+log N) * (32*log N) ≤
      4 * N / L ^ 32 * (2*L) * (32*L) := by
    change 4 * N / L ^ 32 * (1+L) * (32*L) ≤ _
    gcongr
  calc
    _ ≤ 2 * L^33 * (2 * (L * N / L ^ 80 + 2*(2*L)^17 * (16*N/L^60))) +
        2*(2*L)^9 * (4*N/L^32 * (2*L) * (32*L)) := by
      change 2 * L^33 * (2 * fee N z C) +
        2*(1+L)^9 * (4 * N / L^32 * (1+L) * (32*L)) ≤ _
      gcongr
    _ = 4 * (N / L^46) + 16777216 * (N / L^10) + 262144 * (N / L^21) := by
      field_simp
      ring
    _ ≤ 4 * (N / L^5) + 16777216 * (N / L^5) + 262144 * (N / L^5) := by
      have hh' (n : ℕ) (hn : 5 ≤ n) : (N:ℝ)/L^n ≤ N/L^5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hL hn)
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hh' 46 (by decide)) (by norm_num))
        (mul_le_mul_of_nonneg_left (hh' 10 (by decide)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hh' 21 (by decide)) (by norm_num))
    _ ≤ _ := by
      change _ ≤ N / L^4
      field_simp
      linarith

lemma log_cut (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, log N ^ 60 ≤ (N:ℝ)^η ∧ (N:ℝ)^(η/2)+1 ≤ (N:ℝ)^η := by
  have he := (isLittleO_log_rpow_rpow_atTop (60:ℕ) hη).bound (by norm_num : (0:ℝ) < 1)
  have hg := (tendsto_rpow_atTop (by linarith : 0 < η/2)).eventually (eventually_ge_atTop 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    tendsto_natCast_atTop_atTop.eventually hg, eventually_ge_atTop 1] with N hb hg hN
  constructor
  · simpa [Real.norm_of_nonneg (show 0 ≤ (N:ℝ)^η by positivity)] using
      (le_trans (le_abs_self _) (show |log N ^ ((60:ℕ):ℝ)| ≤ 1 * ‖(N:ℝ)^η‖ from hb))
  have heq : (N:ℝ)^η = (N:ℝ)^(η/2) * (N:ℝ)^(η/2) := by
    rw [← rpow_add (by positivity),add_halves]
  rw [heq]
  change 2 ≤ (N:ℝ)^(η/2) at hg
  nlinarith

/-- A level of distribution bound for arbitrary rough, hyperbolically
supported rows with bounded variation in the prime coordinate. The comparison
uses two ordinary rectangles per logarithmic interval, irrespective of the
number and location of the discontinuities along the rows. -/
theorem prime_variation_bv (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ → ℝ, Rows N ((N:ℝ)^η) w →
      price N (primes N ((N:ℝ)^η)) w ≤ (N:ℝ)/log N ^ 4 := by
  obtain ⟨C,hC,hB⟩ := engine_eventually (by linarith : 0 < η/2)
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,hB,log_cut hη,hlog.eventually (eventually_ge_atTop C),
    hlog.eventually (eventually_ge_atTop 33554432)] with N hN hb hz hc hl
  change 33554432 ≤ log N at hl
  intro w hw
  exact (global_bound hN (by linarith) hC hz.2 hb hw).trans (fee_paid hN hl hc hz.1)

def Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)

set_option maxHeartbeats 1200000 in
lemma recover (hN : 1 ≤ N) (η : ℝ) (q : ℕ) :
    deviation N q (primes N ((N:ℝ)^η)) (entry N) = |Δ η N q| := by
  have ht : total N (primes N ((N:ℝ)^η)) (entry N) = ∑ n ∈ U η N, W n := by
    simpa only [total,mul_one] using split_sum hN η (fun _ => 1)
  have hh : hits N q (primes N ((N:ℝ)^η)) (entry N) =
      ∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n := by
    have he := split_sum hN η (fun n => if n % q = N % q then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at he
    refine he.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hle := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).2.le
    have hc : n % q = N % q ↔ q ∣ N-n := Nat.modEq_iff_dvd' hle
    simp only [hc]
  rw [deviation,ht,hh,Δ]

theorem finish : ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
      (∑ q ∈ mods N, (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(log N)^4 := by
  intro η hη _
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,prime_variation_bv hη,
    hlog.eventually (eventually_ge_atTop 1)] with N hN hB hl
  intro _
  have h := hB _ (entry_rows hN hl _)
  unfold price bill3 at h
  simp_rw [recover hN] at h
  exact h

end
end PrimeVariation

theorem Conjectures.Goldbach.RoughLowRankConvolutionLevel : (by
  classical
  exact
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)
    let M := fun (η : ℝ) (N : ℕ) => Real.log N / N * ∑ n ∈ U η N, W n
    let Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
      (∑ q ∈ (Finset.Icc 1 ⌊(N:ℝ)^((0.499):ℝ)⌋₊).filter (fun q : ℕ => q.Coprime N),
        (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(Real.log N)^4) := by
  intro A rank W U M Δ
  exact PrimeVariation.finish
