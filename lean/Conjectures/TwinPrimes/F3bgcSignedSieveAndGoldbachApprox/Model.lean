import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Rosser

/-
SPDX-License-Identifier: Apache-2.0
A parity reference measure on all monic polynomials.
-/
namespace Paired
open Polynomial Finset Chowla02 Chowla05 UniqueFactorizationMonoid
open FqMonicThree.TracePolynomial
open scoped Classical
noncomputable section

variable {P Q D E M f h a : R3} {S T U V J : Batch} {n m p b j i k d x y z L r B A : ℕ}
variable {e : Bool} {lam : Field3}

theorem subset_whole (hm : f.Monic) (hn : f.natDegree ≤ n) : factors f ⊆ whole n := by
  intro P hp
  obtain ⟨hp,hi,hd⟩ := (fac_mem hm).mp hp
  exact whole_mem.mpr ⟨hp,hi,(natDegree_le_of_dvd hd hm.ne_zero).trans hn⟩

theorem whole_sub (h : m ≤ n) : whole m ⊆ whole n := by
  intro P hp
  obtain ⟨hm,hi,hp⟩ := whole_mem.mp hp
  exact whole_mem.mpr ⟨hm,hi,hp.trans h⟩

theorem whole_degree (n : ℕ) (hd : d ≤ n) :
    (whole n).filter (fun P => P.natDegree = d) = primes d := by
  ext P
  rw [mem_filter,whole_mem,prime_mem]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.le.trans hd⟩,h.2.2⟩⟩

theorem whole_pos (hp : P ∈ whole n) : P.natDegree ∈ Icc 1 n :=
  mem_Icc.mpr ⟨(whole_list n P hp).1.natDegree_pos_of_not_isUnit
    (whole_list n P hp).2.not_isUnit,(whole_mem.mp hp).2.2⟩

theorem whole_sum (n : ℕ) (w : R3 → ℝ) :
    ∑ P ∈ whole n, w P = ∑ d ∈ Icc 1 n, ∑ P ∈ primes d, w P := by
  rw [← sum_fiberwise_of_maps_to (fun P hp => whole_pos (n := n) hp) w]
  exact sum_congr rfl fun d hd => by rw [whole_degree n (mem_Icc.mp hd).2]

theorem whole_prod (n : ℕ) (w : R3 → ℝ) :
    ∏ P ∈ whole n, w P = ∏ d ∈ Icc 1 n, ∏ P ∈ primes d, w P := by
  rw [← prod_fiberwise_of_maps_to (fun P hp => whole_pos (n := n) hp) w]
  exact prod_congr rfl fun d hd => by rw [whole_degree n (mem_Icc.mp hd).2]

namespace Reference

def orderP (P : R3) : ℝ := 3^P.natDegree
def extra (h P : R3) : ℝ := if P ∣ h then -1 else 1/(orderP P-2)
def adj (h P : R3) : ℝ := extra h P / orderP P
def W (h : R3) (S : Batch) := ∏ P ∈ S, (1 + extra h P)
def value (h : R3) (f : R3) := W h (factors f)
def rate (h : R3) (S : Batch) := ∏ P ∈ S, adj h P
def norming (h : R3) (S : Batch) := ∏ P ∈ S, (1 + adj h P)
def K (h : R3) (n : ℕ) := norming h (whole n)
def part (h P : R3) :=
  (1 - (if ¬P ∣ h then (1:ℝ)/(orderP P-1) else 0))/(1-1/orderP P)

theorem order_ge (hi : Irreducible P) : 3 ≤ orderP P := by
  simpa [orderP] using pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) hi.natDegree_pos
theorem order_pos (P : R3) : 0 < orderP P := by unfold orderP;positivity
theorem good_extra (hh : ¬P ∣ h) (hi : Irreducible P) :
    0 ≤ extra h P ∧ extra h P ≤ 1 ∧ extra h P ≤ 3/orderP P := by
  have hq := order_ge hi
  have h₁ : 0 < orderP P-2 := by linarith
  rw [extra,ite_eq_right hh]
  exact ⟨by positivity,(div_le_iff₀ h₁).mpr (by linarith),
    (div_le_div_iff₀ h₁ (order_pos _)).mpr (by linarith)⟩
theorem factor_bounds (h : R3) (hi : Irreducible P) : 0 ≤ 1+extra h P ∧ 1+extra h P ≤ 2 := by
  by_cases hh : P ∣ h
  · simp [extra,hh]
  have hx := good_extra hh hi
  constructor <;> linarith [hx.1,hx.2.1]
theorem adj_pos (h : R3) (hi : Irreducible P) : 0 < 1+adj h P := by
  have h₀ := order_ge hi
  have hx : (-1:ℝ) < extra h P / orderP P :=
    (lt_div_iff₀ (order_pos P)).mpr (by linarith [(factor_bounds h hi).1])
  unfold adj;linarith
theorem norming_pos (h : R3) (hs : PList S) : 0 < norming h S :=
  prod_pos fun P hp => adj_pos _ (hs P hp).2
theorem K_pos (h : R3) (n : ℕ) : 0 < K h n := norming_pos _ (whole_list _)

theorem part_eq (h : R3) (hi : Irreducible P) : part h P = (1+adj h P)⁻¹ := by
  have hq := order_ge hi
  have h₁ : 0 < orderP P-2 := by linarith
  have h₂ : 0 < orderP P-1 := by linarith
  have h₃ := order_pos P
  rw [part,adj,extra]
  by_cases hh : P ∣ h
  · rw [ite_eq_right (not_not.mpr hh),ite_eq_left hh,sub_zero,neg_div,
      ← sub_eq_add_neg,one_div]
  rw [ite_eq_left hh,ite_eq_right hh]
  have hx : 1+ 1/(orderP P-2)/orderP P ≠ 0 := by positivity
  have hy : 1-1/orderP P ≠ 0 := (sub_pos.mpr ((div_lt_one h₃).mpr (by linarith))).ne'
  field_simp
  ring

theorem local_ratio (hh : ¬P ∣ h) (hi : Irreducible P) :
    (1+extra h P)/orderP P = density P * (1+adj h P) := by
  have hq := order_ge hi
  have h₁ : 0 < orderP P-2 := by linarith
  have h₂ : 0 < orderP P-1 := by linarith
  have h₃ := order_pos P
  change _ = 1/(orderP P-1) * _
  rw [adj,extra,ite_eq_right hh]
  field_simp
  ring

theorem order_prod (S : Batch) : ∏ P ∈ S, orderP P = 3^(size S) := by
  rw [size,primeSetDegree,← prod_pow_eq_pow_sum]
  rfl

theorem ratio (hs : PList S) (hh : avoids S h) :
    W h S / 3^(size S) = gmass S * norming h S := by
  rw [W,← order_prod,← prod_div_distrib,gmass,norming,← prod_mul_distrib]
  exact prod_congr rfl fun P hp => local_ratio (hh P hp) (hs P hp).2

theorem W_nonneg (h : R3) (hs : PList S) : 0 ≤ W h S :=
  prod_nonneg fun P hp => (factor_bounds h (hs P hp).2).1

theorem W_zero (ha : ¬avoids S h) : W h S = 0 := by
  unfold avoids at ha
  push Not at ha
  obtain ⟨P,hp,he⟩ := ha
  exact prod_eq_zero hp (by simp [extra,he])

theorem W_mul (hh : Disjoint S T) (h : R3) : W h (S ∪ T) = W h S * W h T := prod_union hh

theorem W_sub (h : R3) (hs : PList S) (ht : PList T) : W h (S ∪ T) ≤ W h S * W h T := by
  by_cases hh : avoids (S ∪ T) h
  · have hu : 1 ≤ W h (S ∩ T) := one_le_prod₀ (fun P hp => le_add_of_nonneg_right
      (good_extra (hh _ (mem_union_left _ (mem_inter.mp hp).1)) (hs _ (mem_inter.mp hp).1).2).1)
    exact (le_mul_of_one_le_right (W_nonneg _ (join_list hs ht)) hu).trans_eq prod_union_inter
  rw [W_zero hh]
  exact mul_nonneg (W_nonneg _ hs) (W_nonneg _ ht)

theorem K_mono (hh : h ≠ 0) (ha : h.natDegree ≤ m) (hm : m ≤ n) : K h m ≤ K h n := by
  have he : norming h (whole n \ whole m) * K h m = K h n := prod_sdiff (whole_sub hm)
  rw [← he]
  refine le_mul_of_one_le_left (K_pos _ _).le (one_le_prod₀ ?_)
  intro P hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hm,hi,_⟩ := whole_mem.mp hp
  have hP : ¬ P ∣ h := fun hd => hn (whole_mem.mpr
    ⟨hm,hi,(natDegree_le_of_dvd hd hh).trans ha⟩)
  exact le_add_of_nonneg_right (div_nonneg (good_extra hP hi).1 (order_pos _).le)

theorem singular_limit (hh : h ≠ 0) (ha : h.natDegree ≤ n) :
    ∃ σ : ℝ, Filter.Tendsto (fun M => ∏ d ∈ Icc 1 M, ∏ P ∈ primes d, part h P)
      Filter.atTop (nhds σ) ∧ 0 ≤ σ ∧ K h n * σ ≤ 1 := by
  let F := fun m => (K h (max n m))⁻¹
  have hF : Antitone F := fun i j hij => by
    simpa only [F,one_div] using one_div_le_one_div_of_le (K_pos h (max n i))
      (K_mono hh (ha.trans (le_max_left _ _)) (max_le_max_left n hij))
  have h₀ (m) : 0 ≤ F m := inv_nonneg.mpr (K_pos _ _).le
  have ht := tendsto_atTop_ciInf hF (show BddBelow (Set.range F) from
    ⟨0,by rintro _ ⟨m,rfl⟩;exact h₀ m⟩)
  refine ⟨⨅ m, F m, ht.congr' ?_,le_ciInf h₀,?_⟩
  · filter_upwards [Filter.eventually_ge_atTop n] with m hm
    rw [← whole_prod]
    unfold F K norming
    rw [max_eq_right hm,← prod_inv_distrib]
    exact prod_congr rfl fun P hp => (part_eq _ (whole_list m _ hp).2).symm
  have h := ciInf_le (show BddBelow (Set.range F) from ⟨0,by rintro _ ⟨m,rfl⟩;exact h₀ m⟩) n
  unfold F at h
  rw [max_self] at h
  exact (mul_le_mul_of_nonneg_left h (K_pos _ _).le).trans_eq (mul_inv_cancel₀ (K_pos _ _).ne')

theorem exp_product {v : R3 → ℝ} (h₀ : ∀ P ∈ U, 0 ≤ 1+v P) :
    ∏ P ∈ U, (1+v P) ≤ Real.exp (∑ P ∈ U, v P) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ h₀ fun P _ => by rw [add_comm];exact Real.add_one_le_exp _

def rad (B : ℕ) : ℝ := 1+1/B

theorem rad_bounds (hB : 2 ≤ B) : 1 ≤ rad B ∧ rad B ≤ 3/2 := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hh : 1/(B:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb
  unfold rad;exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem rad_pow (hB : 2 ≤ B) : 2 ≤ rad B^B ∧ rad B^B ≤ 3 := by
  have hb : (0:ℝ) < B := by exact_mod_cast (by omega : 0<B)
  constructor
  · have h := one_add_mul_le_pow (by linarith [show 0 ≤ 1/(B:ℝ) by positivity] : (-2:ℝ) ≤ 1/B) B
    rwa [mul_one_div_cancel hb.ne',one_add_one_eq_two] at h
  have h : rad B ≤ Real.exp (1/B) := by rw [rad,add_comm];exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (zero_le_one.trans (rad_bounds hB).1) h B).trans ?_
  rw [← Real.exp_nat_mul,mul_one_div_cancel hb.ne']
  exact Real.exp_one_lt_three.le

def reg (P : R3) := 3/(orderP P)^2
def scaled (B : ℕ) (h P : R3) := |adj h P| * rad B ^ P.natDegree

theorem reg_bound {v : R3 → ℝ} (hv : ∀ P ∈ whole n, v P ≤ reg P * (3/2)^P.natDegree) :
    ∑ P ∈ whole n, v P ≤ 3 := by
  rw [whole_sum]
  have hh (d : ℕ) (hd : d ∈ Icc 1 n) : ∑ P ∈ primes d, v P ≤ 3 * (1/2:ℝ)^d := by
    refine (sum_le_card_nsmul _ _ (3/((3:ℝ)^d)^2 * (3/2)^d) ?_).trans ?_
    · intro P hp
      have hu : P ∈ whole n := by rw [← whole_degree _ (mem_Icc.mp hd).2] at hp;exact (mem_filter.mp hp).1
      simpa only [reg,orderP,(prime_mem.mp hp).2.2] using hv P hu
    have hc : ((primes d).card:ℝ) ≤ (3:ℝ)^d := by
      rw [← box_real];exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [div_pow,div_pow,one_pow]
    field_simp
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,show Icc 1 n = Ico 1 (n+1) by ext;rw [mem_Icc,mem_Ico,Nat.lt_succ_iff]]
  exact (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)) (by norm_num : (0:ℝ)≤3)).trans (by norm_num)

theorem adj_good (hi : Irreducible P) (hh : ¬ P ∣ h) : |adj h P| ≤ reg P := by
  rw [adj,abs_of_nonneg (div_nonneg (good_extra hh hi).1 (order_pos P).le)]
  exact (div_le_div_of_nonneg_right (good_extra hh hi).2.2 (order_pos P).le).trans_eq (by
    unfold reg;ring)

theorem adj_bad (hh : P ∣ h) : |adj h P| = 1/orderP P := by
  rw [adj,extra,ite_eq_left hh,neg_div,abs_neg,abs_of_nonneg (div_nonneg zero_le_one (order_pos _).le)]

theorem exp_bound (k : ℕ) : Real.exp k ≤ (3:ℝ)^k := by
  rw [← mul_one (k:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

theorem norming_le (hs : S ⊆ whole n) (h : R3) : norming h S ≤ 27 := by
  have hu := p_sub (whole_list n) hs
  refine (exp_product (v := adj h) (fun P hp => (adj_pos h (hu P hp).2).le)).trans ?_
  have hh (P : R3) (hp : P ∈ S) : adj h P ≤ reg P * (3/2)^P.natDegree := by
    have hr : 0 ≤ reg P := div_nonneg (by norm_num) (sq_nonneg _)
    refine le_trans ?_ (le_mul_of_one_le_right hr (one_le_pow₀ (by norm_num : (1:ℝ)≤3/2)))
    by_cases hq : P ∣ h
    · rw [adj,extra,ite_eq_left hq,neg_div]
      exact (neg_nonpos.mpr (div_nonneg zero_le_one (order_pos _).le)).trans hr
    exact (le_abs_self _).trans (adj_good (hu P hp).2 hq)
  have ht : (∑ P ∈ S, adj h P) ≤ 3 := by
    refine (sum_le_sum hh).trans ((sum_le_sum_of_subset_of_nonneg hs ?_).trans (reg_bound (fun _ _ => le_rfl)))
    exact fun _ _ _ => mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  exact (Real.exp_le_exp.mpr ht).trans (by have := exp_bound 3;norm_num at this;exact this)

theorem K_le (h : R3) (n : ℕ) : K h n ≤ 27 := norming_le Subset.rfl h

theorem scaled_pos (B : ℕ) (h P : R3) : 0 ≤ scaled B h P := by unfold scaled rad;positivity

theorem regular_sum (hB : 2 ≤ B) (h : R3) (n : ℕ) :
    ∑ P ∈ (whole n).filter (fun P => ¬P ∣ h), scaled B h P ≤ 3 := by
  rw [sum_filter]
  refine reg_bound fun P hp => ?_
  split
  next hh =>
    exact mul_le_mul (adj_good (whole_list n P hp).2 hh)
      (pow_le_pow_left₀ (zero_le_one.trans (rad_bounds hB).1) (rad_bounds hB).2 _)
      (pow_nonneg (zero_le_one.trans (rad_bounds hB).1) _) (div_nonneg (by norm_num) (sq_nonneg _))
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (by positivity)

theorem prime_harmonic (hB : 2 ≤ B) :
    ∑ P ∈ whole B, rad B ^ P.natDegree / orderP P ≤ 3*(1+Real.log B) := by
  rw [whole_sum]
  have hh := harmonic_le_one_add_log B
  simp_rw [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hx⟩ := mem_Icc.mp hd
  have he (P : R3) (hp : P ∈ primes d) : rad B^P.natDegree/orderP P = rad B^d/3^d := by
    rw [orderP,(prime_mem.mp hp).2.2]
  have hc : (d:ℝ)*(primes d).card ≤ 3^d := by exact_mod_cast prime_mass hd
  have hu := (pow_le_pow_right₀ (rad_bounds hB).1 hx).trans (rad_pow hB).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd₀,mul_comm _ (d:ℝ),← mul_assoc,mul_comm (3:ℝ)]
  exact mul_le_mul hc hu (by unfold rad;positivity) (by positivity)

theorem bad_tail (hB : 2 ≤ B) (hh : h ≠ 0) (hn : h.natDegree ≤ n) (hb : n ≤ 2^B) :
    ∑ P ∈ ((whole n).filter (· ∣ h)).filter (fun P => ¬ P.natDegree ≤ B), scaled B h P ≤ 1 := by
  refine (sum_le_card_nsmul _ _ ((1/2:ℝ)^B) ?_).trans ?_
  · intro P hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    rw [scaled,adj_bad (mem_filter.mp hp).2,one_div,inv_mul_eq_div,orderP,← div_pow]
    have hw := rad_bounds hB
    refine (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hw.1) (by norm_num))
      (by linarith [hw.2] : rad B/3 ≤ 1/2) _).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (card_filter_le _ _).trans ((prime_count_bad (whole_list n) hh).trans (hn.trans hb))

theorem scaled_sum (hB : 2 ≤ B) (hh : h ≠ 0) (hn : h.natDegree ≤ n) (hb : n ≤ 2^B) :
    ∑ P ∈ whole n, scaled B h P ≤ 7+3*Real.log B := by
  let H := (whole n).filter (· ∣ h)
  have hx : ∑ P ∈ H.filter (fun P => P.natDegree ≤ B), scaled B h P ≤ 3*(1+Real.log B) := by
    refine le_trans ?_ (prime_harmonic hB)
    have ht : H.filter (fun P => P.natDegree ≤ B) ⊆ whole B := by
      intro P hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      have h := whole_list n P (mem_filter.mp hp).1
      exact whole_mem.mpr ⟨h.1,h.2,hd⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun P _ _ =>
      div_nonneg (pow_nonneg (zero_le_one.trans (rad_bounds hB).1) _) (order_pos _).le))
    exact le_of_eq (sum_congr rfl fun P hp => by
      rw [scaled,adj_bad (mem_filter.mp (mem_filter.mp hp).1).2,one_div,inv_mul_eq_div])
  rw [← sum_filter_add_sum_filter_not (whole n) (· ∣ h),← sum_filter_add_sum_filter_not H
    (fun P => P.natDegree ≤ B)]
  exact (add_le_add (add_le_add hx (bad_tail hB hh hn hb)) (regular_sum hB h n)).trans_eq (by ring)

theorem scaled_exp (hB : 100 ≤ B) (hh : h ≠ 0) (hn : h.natDegree ≤ n) (hb : n ≤ 2^B)
    (ht : T ⊆ whole n) :
    ∏ P ∈ T, (1+scaled B h P) ≤ (B:ℝ)^6 := by
  have hh₀ : (100:ℝ) ≤ B := by exact_mod_cast hB
  have hp : (0:ℝ) < B := by linarith
  have h₀ : (3:ℝ)^7 ≤ (B:ℝ)^3 :=
    (by norm_num : (3:ℝ)^7 ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hh₀ 3)
  have he := (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => scaled_pos B h _)).trans
    (scaled_sum (by omega) hh hn hb)
  refine (exp_product (fun _ _ => add_nonneg zero_le_one (scaled_pos _ _ _))).trans
    ((Real.exp_le_exp.mpr he).trans ?_)
  have hx : Real.exp 7 ≤ (B:ℝ)^3 := le_trans (by simpa using exp_bound 7 : Real.exp 7 ≤ 3^7) h₀
  rw [Real.exp_add,show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (B:ℝ)^3)).trans_eq (by ring)

theorem scaled_series (hB : 100 ≤ B) (hh : h ≠ 0) (hn : h.natDegree ≤ n) (hb : n ≤ 2^B)
    (ht : T ⊆ whole n) :
    (∑ S ∈ T.powerset, |rate h S| * (rad B)^(size S)) ≤ (B:ℝ)^6 := by
  refine le_trans ?_ (scaled_exp hB hh hn hb ht)
  rw [prod_one_add]
  refine le_of_eq (sum_congr rfl fun S _ => ?_)
  rw [rate,Finset.abs_prod,size,primeSetDegree,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rfl

theorem subset_factors (hf : f.Monic) (hs : PList S) :
    combined S ∣ f ↔ S ⊆ factors f := by
  constructor
  · intro h
    have hu := fac_mono hf (combined_monic hs) h
    rwa [factors_combined hs] at hu
  intro h
  refine prod_dvd_of_coprime ?_ fun P hp => ((fac_mem hf).mp (h hp)).2.2
  intro P hp Q hq hne
  exact (hs P hp).2.coprime_iff_not_dvd.mpr fun hd =>
    hne (eq_of_monic_of_associated (hs P hp).1 (hs Q hq).1
      ((hs P hp).2.associated_of_dvd (hs Q hq).2 hd))

theorem W_expansion (hf : f.Monic) (hs : PList S) (hh : V ⊆ factors f)
    (hu : factors f ⊆ S ∪ V) (hd : Disjoint V S) (h : R3) :
    value h f = W h V *
      ∑ T ∈ S.powerset, (∏ P ∈ T, extra h P) * tests T f := by
  have he : V ∪ (S ∩ factors f) = factors f := by
    ext P
    rw [mem_union,mem_inter]
    exact ⟨fun h => h.elim (fun hp => hh hp) And.right,fun hp =>
      (mem_union.mp (hu hp)).symm.imp_right (fun hv => ⟨hv,hp⟩)⟩
  rw [value,← he,W_mul (hd.mono_right inter_subset_left)]
  refine congrArg (W h V * ·) ?_
  unfold W
  rw [prod_one_add]
  have hu' : (S ∩ factors f).powerset = S.powerset.filter (· ⊆ factors f) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,subset_inter_iff]
  rw [hu',sum_filter]
  refine sum_congr rfl fun T ht => ?_
  rw [tests,subset_factors hf (p_sub hs (mem_powerset.mp ht))]
  split <;> simp

theorem value_mark (hf : f.Monic) (hs : S ⊆ whole n) (hn : f.natDegree ≤ n) (h : R3) :
    value h f * tests S f =
    W h S * ∑ T ∈ (whole n \ S).powerset, (∏ P ∈ T, extra h P) * tests (S ∪ T) f := by
  have hS := p_sub (whole_list n) hs
  by_cases hd : combined S ∣ f
  · have he : whole n \ S ∪ S = whole n := sdiff_union_of_subset hs
    have hh : factors f ⊆ whole n \ S ∪ S := he.symm ▸ subset_whole hf hn
    rw [W_expansion hf (p_sub (whole_list n) sdiff_subset) ((subset_factors hf hS).mp hd) hh
      disjoint_sdiff_self_right h,tests,ite_eq_left hd,mul_one]
    refine congrArg (W h S * ·) (sum_congr rfl fun T ht => ?_)
    have hT := mem_powerset.mp ht
    have hd' : Disjoint S T := disjoint_sdiff_self_right.mono_right hT
    rw [test_join hS (p_sub (whole_list n) (hT.trans sdiff_subset)) hd',show tests S f = 1 from ite_eq_left hd,
      one_mul]
  rw [tests,ite_eq_right hd,mul_zero,sum_eq_zero,mul_zero]
  intro T _
  rw [tests,ite_eq_right (show ¬combined (S ∪ T) ∣ f from fun hg =>
    hd ((combined_dvd subset_union_left).trans hg)),mul_zero]

theorem tested_mean (hs : PList S) (m : ℕ) (u : R3 → ℝ) :
    mean m (fun f => u f * tests S f) = if size S ≤ m then
      mean (m-size S) (fun g => u (combined S * g)) / 3^(size S) else 0 := by
  have hd : combined S ∈ box (size S) := box_spec.mpr ⟨combined_monic hs,degree_combined hs⟩
  rw [mean]
  simp only [tests,mul_ite,mul_one,mul_zero,← sum_filter]
  split
  next hh =>
    have he : ∑ f ∈ (box m).filter (combined S ∣ ·), u f =
        ∑ g ∈ box (m-size S), u (combined S * g) := by
      symm
      refine sum_bij (fun g _ => combined S*g) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun _ hg => mem_filter.mpr ⟨by simpa only [Nat.add_sub_of_le hh] using box_mul hd hg,
          dvd_mul_right _ _⟩
      · exact fun _ _ _ _ he => mul_left_cancel₀ (combined_monic hs).ne_zero he
      exact fun _ hf => ⟨_,div_box (mem_filter.mp hf).1 hd (mem_filter.mp hf).2,
        mul_quot (combined_monic hs) (mem_filter.mp hf).2⟩
    rw [mean,he,show (3:ℝ)^m = 3^(m-size S)*3^(size S) from
      ((congrArg ((3:ℝ)^·) (Nat.sub_add_cancel hh)).symm.trans (pow_add _ _ _))]
    ring
  next hh =>
    have h₀ : (box m).filter (combined S ∣ ·) = ∅ := by
      ext f
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hf,h⟩
      have ha := box_spec.mp hf
      exact hh ((degree_combined hs).symm.le.trans ((natDegree_le_of_dvd h ha.1.ne_zero).trans ha.2.le))
    rw [h₀,sum_empty,zero_div]

end Reference

variable {u v : R3 → ℝ}
theorem mean_congr (h : ∀ f ∈ box n, u f = v f) : mean n u = mean n v :=
  congrArg (· / (3:ℝ)^n) (sum_congr rfl h)

theorem mean_scale (n : ℕ) (a : ℝ) (u : R3 → ℝ) :
    mean n (fun f => a * u f) = a * mean n u := by rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_add (n : ℕ) (u v : R3 → ℝ) :
    mean n (fun f => u f+v f) = mean n u+mean n v := by rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_sub (n : ℕ) (u v : R3 → ℝ) :
    mean n (fun f => u f-v f) = mean n u-mean n v := by
  rw [mean,mean,mean,sum_sub_distrib];ring

theorem mean_const (n : ℕ) (a : ℝ) : mean n (fun _ => a) = a := by
  rw [mean,sum_const,nsmul_eq_mul,box_real,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem mean_mono (h : ∀ f ∈ box n, u f ≤ v f) : mean n u ≤ mean n v :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mean_nonneg (h : ∀ f ∈ box n, 0 ≤ u f) : 0 ≤ mean n u :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem mean_abs (h : ∀ f ∈ box n, |u f| ≤ v f) : |mean n u| ≤ mean n v := by
  rw [mean,mean,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^n)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) (by positivity)

theorem mean_sum {α : Type*} (n : ℕ) (I : Finset α) (U : α → R3 → ℝ) :
    mean n (fun f => ∑ i ∈ I, U i f) = ∑ i ∈ I, mean n (U i) := by
  simp only [mean,← sum_div];rw [sum_comm]

namespace Reference

theorem liou_average (n : ℕ) : |mean n liou| * root n ≤ 3 := by
  rw [mean,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^n),div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp only [liou_cast]
  exact (mul_le_mul_of_nonneg_right (parity_sum n) (root_nonneg _)).trans_eq
    (by rw [mul_assoc,← sq,root_sq])

theorem gate_average (e : Bool) (n : ℕ) : |mean n (gateParity e) - 1| * root n ≤ 3 := by
  have he : mean n (gateParity e) = 1 - direction e * mean n liou := by
    unfold gateParity
    rw [mean_sub,mean_const,mean_scale]
  rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,show |direction e|=1 by cases e <;> norm_num [direction],
    one_mul]
  exact liou_average n

def reduced (e : Bool) (r : ℕ) (T : Batch) :=
  if size T ≤ r then mean (r-size T) (gateParity (turn e T.card)) else 0

theorem reduce_limit (hB : 2 ≤ B) (e : Bool) (r : ℕ) (T : Batch) :
    |reduced e r T - 1| * rad B ^ r ≤ 3 * rad B ^ size T := by
  have hr := rad_bounds hB
  have hr₀ := zero_le_one.trans hr.1
  rw [reduced]
  split
  next h =>
    have hh (k : ℕ) : rad B ^ k ≤ root k := by
      apply le_of_sq_le_sq _ (root_nonneg _)
      rw [root_sq,← pow_mul,mul_comm k,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [hr.1,hr.2]) k
    rw [show rad B ^ r = rad B ^ (r-size T) * rad B ^ size T from
      (congrArg ((rad B)^·) (Nat.sub_add_cancel h)).symm.trans (pow_add _ _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)).trans
      (gate_average _ _)) (pow_nonneg hr₀ _)
  next h =>
    rw [zero_sub,abs_neg,abs_one,one_mul]
    exact (pow_le_pow_right₀ hr.1 (le_of_not_ge h)).trans
      (le_mul_of_one_le_left (pow_nonneg hr₀ _) (by norm_num))

theorem tested_gate (hs : PList S) (e : Bool) (m : ℕ) :
    mean m (fun f => gateParity e f * tests S f) = reduced e m S / 3^(size S) := by
  rw [tested_mean hs m (gateParity e),reduced]
  split
  · refine congrArg (· / (3:ℝ)^size S) (mean_congr fun g hg => gate_mul hs (box_spec.mp hg).1 e)
  rw [zero_div]

theorem divisor_factor (h : R3) (T : Batch) :
    (∏ P ∈ T, extra h P) = rate h T * 3^(size T) := by
  rw [rate,← order_prod,← prod_mul_distrib]
  exact prod_congr rfl fun P _ => (div_mul_cancel₀ _ (order_pos P).ne').symm

theorem tested_pair (hs : PList S) (ht : PList T) (hd : Disjoint S T) (e : Bool) (h : R3)
    (hm : size S ≤ m) :
    (∏ P ∈ T, extra h P) * mean m (fun f => gateParity e f * tests (S ∪ T) f) =
    (rate h T * reduced (turn e S.card) (m-size S) T) / 3^(size S) := by
  have he : reduced e m (S ∪ T) = reduced (turn e S.card) (m-size S) T := by
    rw [reduced,reduced,card_union_of_disjoint hd,turn_add,size_join hd,Nat.sub_sub]
    simp only [show size S+size T ≤ m ↔ size T ≤ m-size S by omega]
  rw [divisor_factor,tested_gate (join_list hs ht),he,size_join hd,pow_add]
  field_simp

def model (e : Bool) (h : R3) (f : R3) := value h f * gateParity e f

theorem model_expand (e : Bool) (h : R3) (hn : m ≤ n) (hs : S ⊆ whole n) (hm : size S ≤ m) :
    mean m (fun f => model e h f * tests S f) =
    W h S / 3^(size S) * ∑ T ∈ (whole n \ S).powerset, rate h T * reduced (turn e S.card) (m-size S) T := by
  let V := (whole n \ S).powerset
  let w := fun T : Batch => ∏ P ∈ T, extra h P
  let u := fun T f => gateParity e f * tests (S ∪ T) f
  have he (f) (hf : f ∈ box m) :
      model e h f * tests S f = W h S * ∑ T ∈ V, w T * u T f := by
    obtain ⟨hf,hd⟩ := box_spec.mp hf
    rw [model,mul_right_comm,value_mark hf hs (hd.le.trans hn),mul_assoc]
    refine congrArg (W h S * ·) ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by unfold w u;ring
  rw [mean_congr he,mean_scale,mean_linear,div_mul_eq_mul_div,mul_div_assoc,sum_div]
  refine congrArg (W h S * ·) (sum_congr rfl fun T ht => ?_)
  have hT := mem_powerset.mp ht
  exact tested_pair (p_sub (whole_list n) hs) (p_sub (whole_list n) (hT.trans sdiff_subset))
    (disjoint_sdiff_self_right.mono_right hT) e h hm

structure Window (n B : ℕ) (h : R3) : Prop where
  large : 100 ≤ B
  top : B ≤ n
  exp : tax n 100 ≤ 2^B
  ne : h ≠ 0
  deg : h.natDegree ≤ n

theorem Window.power (H : Window n B h) : n ≤ 2^B := by
  have h₀ : (n:ℝ) ≤ 2^B :=
    (show (n:ℝ) ≤ tax n 1 by simp [tax]).trans ((tax_mono _ (by decide : 1≤100)).trans H.exp)
  exact_mod_cast h₀

theorem reduce_series (H : Window n B h) (ht : T ⊆ whole n) (r : ℕ) (e : Bool) :
    |(∑ S ∈ T.powerset, rate h S * reduced e r S) - norming h T| * rad B ^ r ≤ 3*(B:ℝ)^6 := by
  have hr := rad_bounds (show 2 ≤ B by have := H.large;omega)
  have hr₀ := pow_nonneg (zero_le_one.trans hr.1) r
  rw [norming,prod_one_add,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hr₀).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scaled_series H.large H.ne H.deg H.power ht)
    (by norm_num : (0:ℝ) ≤ 3))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun S _ => ?_
  change |rate h S * reduced e r S - rate h S| * _ ≤ _
  rw [← mul_sub_one,abs_mul,mul_assoc,mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (reduce_limit (by have := H.large;omega) e r S) (abs_nonneg _)

def bias (h : R3) (n m : ℕ) (e : Bool) (S : Batch) :=
  mean m (fun f => model e h f * tests S f) - K h n * gmass S

theorem Window.bias (H : Window n B h) (hs : S ⊆ whole n) (hh : avoids S h)
    (hm : size S ≤ m) (ht : m ≤ n) (e : Bool) :
    |Reference.bias h n m e S| * rad B^(m-size S) ≤ (B:ℝ)^8 * gmass S := by
  have hS := p_sub (whole_list n) hs
  have he : K h n = norming h S * norming h (whole n \ S) :=
    (prod_sdiff hs).symm.trans (mul_comm _ _)
  have hB : (100:ℝ) ≤ B := by exact_mod_cast H.large
  have hb : 81 ≤ (B:ℝ)^2 := by nlinarith
  conv =>
    lhs
    rw [Reference.bias,model_expand e h ht hs hm,ratio hS hh,he,
      mul_comm (norming h S * _) (gmass S),← mul_assoc (gmass S) (norming h S),← mul_sub,
      abs_mul,abs_of_pos (mul_pos (gmass_pos hS) (norming_pos h hS)),mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norming_le hs h) (gmass_pos hS).le)
    (reduce_series H sdiff_subset (m-size S) (turn e S.card)) (mul_nonneg (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans (rad_bounds (by have := H.large;omega : 2≤B)).1) _))
    (mul_nonneg (gmass_pos hS).le (by norm_num))).trans ?_
  calc
    _ = (81 * (B:ℝ)^6)*gmass S := by ring
    _ ≤ ((B:ℝ)^2*(B:ℝ)^6)*gmass S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (gmass_pos hS).le
    _ = _ := by ring

theorem Window.big_radius (H : Window n B h) (hr : B^3 < r) :
    (B:ℝ)^8 * tax n 12 ≤ rad B ^ r := by
  have hh : (B:ℝ)^8 ≤ tax n 8 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.le_succ_of_le H.top)) _
  have hB : 2 ≤ B := by have := H.large;omega
  have he : B*B ≤ r := by
    rw [← sq];exact (Nat.pow_le_pow_right (by omega : 0<B) (by decide : 2≤3)).trans hr.le
  refine (mul_le_mul_of_nonneg_right hh (tax_pos _ _).le).trans ?_
  rw [← tax_add]
  refine ((tax_mono _ (by decide : 8+12 ≤ 100)).trans H.exp).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ (rad_bounds hB).1 he)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (rad_pow hB).1 _

theorem Window.bias_small (H : Window n B h) (hs : S ⊆ whole n) (hh : avoids S h)
    (hm : size S ≤ m) (ht : m ≤ n) (e : Bool) :
    |Reference.bias h n m e S| ≤ (B:ℝ)^8 * gmass S :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀
    (rad_bounds (show 2≤B by have := H.large;omega)).1)).trans (H.bias hs hh hm ht e)

theorem Window.bias_large (H : Window n B h) (hs : S ⊆ whole n) (hh : avoids S h)
    (hr : B^3 < m-size S) (ht : m ≤ n) (e : Bool) :
    |Reference.bias h n m e S| ≤ 1/tax n 12 * gmass S := by
  have h₀ := H.large
  have hb : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (tax_pos _ _)]
  apply le_of_mul_le_mul_left _ (pow_pos hb 8)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (H.big_radius hr) (abs_nonneg _)).trans
    (H.bias hs hh (by omega) ht e)

theorem model_nonneg (e : Bool) (h : R3) (hf : f.Monic) : 0 ≤ model e h f :=
  mul_nonneg (W_nonneg _ (p_factors hf)) (gateParity_le _ _).1

theorem tested_nonneg (e : Bool) (h : R3) (m : ℕ) (S : Batch) :
    0 ≤ mean m (fun f => model e h f * tests S f) := by
  refine mean_nonneg fun f hf => mul_nonneg (model_nonneg _ _ (box_spec.mp hf).1) ?_
  rw [tests];split <;> simp

def lost (h : R3) (m z : ℕ) (e : Bool) (S : Batch) :=
  mean m (fun f => model e h f * stopMass m e (screen z h) S f)

theorem lost_ge (h : R3) (m z : ℕ) (e : Bool) (S : Batch) : 0 ≤ lost h m z e S := by
  refine mean_nonneg fun f hf => mul_nonneg (model_nonneg _ _ (box_spec.mp hf).1) ?_
  rw [stopMass];split <;> simp

theorem lost_le (h : R3) (m z : ℕ) (e : Bool) (S : Batch) :
    lost h m z e S ≤ mean m (fun f => model e h f * tests S f) := by
  refine mean_mono fun f hf => mul_le_mul_of_nonneg_left ?_ (model_nonneg _ _ (box_spec.mp hf).1)
  rw [stopMass,tests]
  split
  next h => rw [ite_eq_left h.1]
  split <;> simp

theorem triple_case (hr : room m e (screen z h)) (hs : S ∈ admissible m e (screen z h))
    (hf : f ∈ box m) (ht : model e h f * stopMass m e (screen z h) S f ≠ 0) :
    ∃ d, tie m S d ∧ ∃ P ∈ primes d, ∃ Q ∈ primes d, ∃ R ∈ primes d,
      f = combined S * (P*Q*R) := by
  have hu : model e h f ≠ 0 := left_ne_zero_of_mul ht
  have hb : blocked m e (screen z h) S f := by
    by_contra hh
    exact ht (by rw [stopMass,ite_eq_right hh,mul_zero])
  have ha : avoids (factors f) h := by_contra fun hh => hu (by rw [model,value,W_zero hh,zero_mul])
  exact blocked_case hr hs hf ha (right_ne_zero_of_mul hu) hb

theorem W_prime (h : R3) (hi : Irreducible P) (hm : P.Monic) : value h P ≤ 2 := by
  have he : factors P = {P} := by simp [factors,normalizedFactors_irreducible hi,hm.normalize_eq_self]
  rw [value,he,W,prod_singleton]
  exact (factor_bounds h hi).2

theorem value_mul (h : R3) (hf : f.Monic) (hd : D.Monic) :
    value h (f*D) ≤ value h f * value h D := by
  rw [value,fac_mul hf hd]
  exact W_sub h (p_factors hf) (p_factors hd)

theorem triple_le {R : R3} (h : R3) (hs : PList S) (hp : P ∈ primes d) (hq : Q ∈ primes d)
    (hR : R ∈ primes d) :
    model e h (combined S*(P*Q*R)) ≤ 16*W h S := by
  obtain ⟨hp,hi,_⟩ := prime_mem.mp hp
  obtain ⟨hq,hj,_⟩ := prime_mem.mp hq
  obtain ⟨hR,hk,_⟩ := prime_mem.mp hR
  have h₂ : value h (P*Q) ≤ 2*2 :=
    (value_mul h hp hq).trans (mul_le_mul (W_prime h hi hp) (W_prime h hj hq)
      (W_nonneg h (p_factors hq)) (by norm_num))
  have h₃ : value h (P*Q*R) ≤ 2*2*2 :=
    (value_mul h (hp.mul hq) hR).trans (mul_le_mul h₂ (W_prime h hk hR)
      (W_nonneg h (p_factors hR)) (by norm_num))
  have he : value h (combined S) = W h S := by rw [value,factors_combined hs]
  have h₄ := value_mul h (combined_monic hs) ((hp.mul hq).mul hR)
  rw [he] at h₄
  exact (mul_le_mul h₄ (gateParity_le e _).2 (gateParity_le e _).1
    (mul_nonneg (W_nonneg h hs) (W_nonneg h (p_factors ((hp.mul hq).mul hR))))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (W_nonneg h hs))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem lost_triple (hr : room m e (screen z h)) (hs : S ∈ admissible m e (screen z h))
    (ht : tie m S d) : lost h m z e S ≤ (primes d).card^3 * (16 * W h S) / 3^m := by
  let Y := fun f => model e h f * stopMass m e (screen z h) S f
  let I := (box m).filter (fun f => Y f ≠ 0)
  let triples := (primes d ×ˢ primes d) ×ˢ primes d
  let F := fun t : (R3 × R3) × R3 => combined S * (t.1.1 * t.1.2 * t.2)
  have hS := p_sub (screen_list z h) (adm_mem.mp hs).1
  have hc (f : R3) (hf : f ∈ I) :
      ∃ P ∈ primes d, ∃ Q ∈ primes d, ∃ R ∈ primes d, f = combined S*(P*Q*R) := by
    obtain ⟨hf,hx⟩ := mem_filter.mp hf
    obtain ⟨k,hk,he⟩ := triple_case hr hs hf hx
    rwa [show k=d by have := hk.2.1;have := ht.2.1;omega] at he
  have hu : I ⊆ triples.image F := by
    intro f hf
    obtain ⟨P,hp,Q,hq,R,hR,hf⟩ := hc f hf
    exact mem_image.mpr ⟨((P,Q),R),mem_product.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hR⟩,hf.symm⟩
  have hi : (I.card:ℝ) ≤ ((primes d).card:ℝ)^3 := by
    have hh := (card_le_card hu).trans card_image_le
    unfold triples at hh
    rw [card_product,card_product,← sq,← pow_succ] at hh
    exact_mod_cast hh
  have he : ∑ f ∈ box m, Y f = ∑ f ∈ I, Y f := by
    rw [show I=(box m).filter _ from rfl,sum_filter]
    exact sum_congr rfl fun f _ => by by_cases h : Y f = 0 <;> simp [h]
  unfold lost mean
  refine div_le_div_of_nonneg_right (he.le.trans ?_) (by positivity)
  refine (sum_le_card_nsmul _ _ (16 * W h S) ?_).trans ?_
  · intro f hf
    obtain ⟨P,hp,Q,hq,R,hR,rfl⟩ := hc f hf
    exact (mul_le_of_le_one_right (model_nonneg _ _ (box_spec.mp (mem_filter.mp hf).1).1)
      (show stopMass m e (screen z h) S _ ≤ 1 by unfold stopMass;split <;> norm_num)).trans
      (triple_le _ hS hp hq hR)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi (mul_nonneg (by norm_num) (W_nonneg _ hS))

theorem lost_bound (hr : room m e (screen z h)) (hs : S ∈ admissible m e (screen z h))
    (ht : tie m S d) : lost h m z e S ≤ 432*(gmass S / (d:ℝ)^3) := by
  have hS := p_sub (screen_list z h) (adm_mem.mp hs).1
  have hd := ht.1
  have hh := (screen_avoids z h).subset (adm_mem.mp hs).1
  have hq : (d:ℝ) * (primes d).card ≤ 3^d := by exact_mod_cast prime_mass hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hw : W h S / 3^(size S) ≤ gmass S * 27 := by
    rw [ratio hS hh]
    exact mul_le_mul_of_nonneg_left (norming_le ((adm_mem.mp hs).1.trans (screen_sub z h)) h)
      (gmass_pos hS).le
  refine (lost_triple hr hs ht).trans ?_
  have ht' : (3:ℝ)^m = 3^(size S)*(3^d)^3 := by
    rw [← pow_mul,mul_comm d,← pow_add,ht.2.1]
  rw [ht']
  calc
    _ = 16*(W h S / 3^(size S))*(((primes d).card:ℝ)/3^d)^3 := by ring
    _ ≤ 16*(gmass S * 27)*(1/(d:ℝ))^3 := by
      have hi : ((primes d).card:ℝ)/3^d ≤ 1/d :=
        (div_le_div_iff₀ (by positivity) hd').mpr (by rwa [mul_comm,one_mul])
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) (pow_le_pow_left₀ (by positivity) hi _)
        (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (gmass_pos hS).le (by norm_num)))
    _ = _ := by ring

theorem lost_large (hB : 3 ≤ B) (hr : room m e (screen z h)) (hm : m ≤ n)
    (hs : S ∈ admissible m e (screen z h)) (hh : B^3 < m-size S) :
    lost h m z e S ≤ 432 * Back.tieCost B n m S := by
  by_cases ht : ∃ d, tie m S d
  · obtain ⟨d,ht⟩ := ht
    have hd : d ∈ Icc (B^2) n := by
      have he := ht.2.1
      have hb : 3*B^2 ≤ B^3 := by rw [pow_succ' B 2];exact Nat.mul_le_mul_right _ hB
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (lost_bound hr hs ht).trans (mul_le_mul_of_nonneg_left (Back.tieCost_at
      (p_sub (screen_list z h) (adm_mem.mp hs).1) ht hd) (by norm_num))
  have he : lost h m z e S = 0 := by
    rw [lost,mean,sum_eq_zero,zero_div]
    intro f hf
    exact by_contra fun hh => by
      obtain ⟨d,hd,_⟩ := triple_case hr hs hf hh
      exact ht ⟨d,hd⟩
  rw [he]
  exact mul_nonneg (by norm_num) (Back.tieCost_pos (p_sub (screen_list z h) (adm_mem.mp hs).1) _ _ _)

def delta (h : R3) (n m z : ℕ) (e : Bool) (S : Batch) :=
  sign S.card * bias h n m e S - direction e * lost h m z e S

theorem Window.local_error (H : Window n B h) (hz : z ≤ n) (hr : room m e (screen z h))
    (hm : m ≤ n) (hs : S ∈ admissible m e (screen z h)) :
    |delta h n m z e S| ≤
      (432*(B:ℝ)^20) * Back.shortCost B m S + 432 * Back.tieCost B n m S +
        1 / tax n 12 * gmass S := by
  have h₁ := (adm_mem.mp hs).1
  have h₂ := (adm_mem.mp hs).2.size_le
  have hu := h₁.trans ((screen_sub _ _).trans (whole_sub hz))
  have hh := (screen_avoids z h).subset h₁
  have hS := p_sub (whole_list n) hu
  have hB := H.large
  have hg := (gmass_pos hS).le
  have hcost : 0 ≤ 432 * Back.tieCost B n m S :=
    mul_nonneg (by norm_num) (Back.tieCost_pos hS _ _ _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sign,one_mul,show |direction e|=1 by cases e <;> norm_num [direction],
    one_mul,abs_of_nonneg (lost_ge _ _ _ _ _)]
  rw [Back.shortCost]
  split
  next h₀ =>
    have hY := H.bias_small hu hh h₂ hm e
    have hl : lost h m z e S ≤ (B:ℝ)^8 * gmass S + 27*gmass S := by
      have hx := (le_abs_self _).trans hY
      rw [Reference.bias,sub_le_iff_le_add] at hx
      exact (lost_le _ _ _ _ _).trans (hx.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (K_le _ _) hg)))
    have ht : (1:ℝ) ≤ B := by exact_mod_cast (show 1≤B by omega)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 8 ≤ 20)) hg
    have hb' := le_mul_of_one_le_left hg (one_le_pow₀ ht (n := 20))
    have ht' := mul_nonneg (div_nonneg zero_le_one (tax_pos n 12).le) hg
    linarith
  next h₀ =>
    rw [mul_zero,zero_add,add_comm (432*_)]
    exact add_le_add (H.bias_large hu hh (by omega) hm e) (lost_large (by omega) hr hm hs (by omega))

def roughMass (h : R3) (m z : ℕ) (e : Bool) :=
  mean m (fun f => model e h f * hits (screen z h) f)

theorem delta_sum (hr : room m e (screen z h)) (n : ℕ) :
    ∑ S ∈ admissible m e (screen z h), delta h n m z e S =
      roughMass h m z e - K h n * mainTerm m e (screen z h) := by
  let U := screen z h
  let I := admissible m e U
  have he : mean m (fun f => model e h f * rule m e U f) =
      ∑ S ∈ I, sign S.card * mean m (fun f => model e h f * tests S f) := by
    simp only [rule,mul_sum,mul_left_comm (model _ _ _) (sign _)]
    exact mean_linear _ I (fun S => sign S.card) (fun S f => model e h f * tests S f)
  have hh : mean m (fun f => model e h f * rule m e U f) =
      roughMass h m z e + direction e * ∑ S ∈ I, lost h m z e S := by
    have hu : PList U := screen_list _ _
    have heq (f : R3) : model e h f * rule m e U f =
        model e h f * hits U f + direction e * ∑ S ∈ I, model e h f * stopMass m e U S f := by
      rw [rule_eq hr hu,mul_add,mul_left_comm (model _ _ _) (direction _),mul_sum]
    rw [mean_congr (fun f _ => heq f),mean_add,mean_scale,mean_sum]
    rfl
  simp only [delta,bias,mul_sub,sum_sub_distrib,mul_left_comm (sign _) (K _ _)]
  rw [← mul_sum,← mul_sum,← he,hh,mainTerm]
  unfold I U
  ring

theorem Window.compare (H : Window n B h) (hz : z ≤ n) (hr : room m e (screen z h))
    (hm : m ≤ n) (hgood : Back.nice B n m e (screen z h)) :
    n * |roughMass h m z e - K h n * mainTerm m e (screen z h)| ≤
      (432*240*Back.universal+4)/B := by
  have ht := Back.collapse (screen_list z h) B n m e (div_nonneg zero_le_one (tax_pos _ _).le)
    (fun S hs => H.local_error hz hr hm hs)
  rw [delta_sum hr] at ht
  have hB := H.large
  have hb' := H.top
  have hb : (0:ℝ) < B := by exact_mod_cast (by omega : 0<B)
  have ha : (n:ℝ) * (1/tax n 12 * ((m+1:ℝ)*4)) ≤ 4/B := by
    have h₀ : (n:ℝ) ≤ n+1 := by simp
    have h₁ : (m:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.succ_le_succ hm
    have h₂ : (B:ℝ) ≤ n+1 := by exact_mod_cast Nat.le_succ_of_le hb'
    have hh : (n:ℝ)*(m+1)*B ≤ tax n 12 :=
      (mul_le_mul (mul_le_mul h₀ h₁ (by positivity) (by positivity)) h₂
        (by positivity) (by positivity)).trans ((by unfold tax;ring : (n+1:ℝ)*(n+1)*(n+1) = tax n 3).le.trans
          (tax_mono n (by decide)))
    field_simp [tax_pos]
    linarith
  unfold Back.nice at hgood
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [add_div,mul_assoc (432:ℝ) 240,mul_div_assoc]
  linarith

end Reference

variable {r₀ s₀ a₀ : ℝ}

theorem tinyError.mono (ht : tinyError n L r₀) (hL : k ≤ L) : tinyError n k r₀ :=
  (mul_le_mul_of_nonneg_left (tax_mono n hL) (abs_nonneg _)).trans ht

theorem tinyError.of_abs (ht : tinyError n L s₀) (h : |r₀| ≤ |s₀|) : tinyError n L r₀ :=
  (mul_le_mul_of_nonneg_right h (tax_pos _ _).le).trans ht

theorem tinyError.add (hr : tinyError n (L+1) r₀) (hs : tinyError n (L+1) s₀) (hn : 1 ≤ n) :
    tinyError n L (r₀+s₀) := by
  unfold tinyError at *
  rw [tax_succ,← mul_assoc] at hr hs
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (tax_pos _ _).le).trans ?_
  rw [add_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n+1 by positivity)
  rw [add_mul,one_mul]
  exact (add_le_add hr hs).trans (by linarith [tax_big hn])

theorem tinyError.neg (hr : tinyError n L r₀) : tinyError n L (-r₀) := by
  rwa [tinyError,abs_neg]
theorem tinyError.sub (hr : tinyError n (L+1) r₀) (hs : tinyError n (L+1) s₀) (hn : 1 ≤ n) :
    tinyError n L (r₀-s₀) := by rw [sub_eq_add_neg];exact hr.add hs.neg hn

theorem tinyError.mul (hr : tinyError n (L+k) r₀) (ha : |a₀| ≤ tax n k) :
    tinyError n L (a₀*r₀) := by
  rw [tinyError,abs_mul,mul_comm |a₀|,mul_assoc]
  rw [tinyError,tax_add,mul_comm (tax n L)] at hr
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (tax_pos _ _).le)
    (abs_nonneg _)).trans hr

theorem tiny_sum {α : Type*} {I : Finset α} {v : α → ℝ} (hi : I.card ≤ n+1)
    (hv : ∀ i ∈ I, tinyError n (L+1) (v i)) : tinyError n L (∑ i ∈ I, v i) := by
  unfold tinyError
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n+1)
  rw [mul_assoc,← tax_succ,one_mul]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (tax_pos _ _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ 1 hv).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hi

theorem tax_pow (n j : ℕ) : tax n j = ((n+1:ℕ):ℝ)^j := by simp [tax]

def unweighted : Profile := fun _ => 1
def shellMass (z j m : ℕ) := gridMass z j m unweighted
def parityLayer (z m : ℕ) (e : Bool) :=
  ∑ j ∈ Icc 1 17, (1-direction e*sign j) * shellMass z j m

theorem gate_num (e : Bool) (j : ℕ) : 1-direction e*sign j = 0 ∨ 1-direction e*sign j = 2 := by
  rcases sign_cases j with h|h <;> cases e <;> norm_num [direction,h]

namespace Reference
variable {w : Profile}

theorem Window.small_tax (H : Window n B h) (hk : k ≤ 100) (hb : B ≤ b) :
    tax n k ≤ 3^b :=
  ((tax_mono _ hk).trans H.exp).trans ((pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
    (by norm_num : (2:ℝ)≤3) _).trans (pow_le_pow_right₀ (by norm_num) hb))

theorem Window.main_row (H : Window n B h) (hm : m ≤ n) (hm₀ : 1 ≤ m)
    (hz : 2*B ≤ z) (hj : j ≤ 17) (hw : capProf j m w) :
    tinyError n 20 (mean m (rowWeight z j w) - gridMass z j m w) := by
  let g : Modulus := ⟨1,monic_one⟩
  let F := rowWeight z j w
  have he : rayRow (1:Char g) z j m w = ((∑ f ∈ box m, F f:ℝ):ℂ) := by
    simp only [rayRow,ray_principal,g,isCoprime_one_right,ite_true,mul_one,Complex.ofReal_sum,F]
  have ht := row_pr (g := g) (by simp [g]) hw le_rfl hm₀ hz
  rw [he,nominal] at ht
  let Y := (∑ f ∈ box m, F f) - (3:ℝ)^m*gridMass z j m w
  have hx : (3:ℝ)^B * |Y| ≤ 3^m*tax m (3*j+1) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    unfold Y
    push_cast
    simpa only [Complex.ofReal_sum] using ht
  have h₀ := H.small_tax (by omega : 3*j+1+20 ≤ 100) (le_refl B)
  have h₁ : tax m (3*j+1)*tax n 20 ≤ 3^B :=
    (mul_le_mul_of_nonneg_right (tax_inc _ hm) (tax_pos _ _).le).trans
      ((tax_add _ _ _).symm.le.trans h₀)
  rw [tinyError,mean,div_sub' (by positivity : (3:ℝ)^m ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<3^m),div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<3^B)
  rw [← mul_assoc,mul_comm ((3:ℝ)^B) ((3:ℝ)^m)]
  exact (mul_le_mul_of_nonneg_right hx (tax_pos n 20).le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₁ (by positivity))

def countModel (z : ℕ) (e : Bool) (f : R3) :=
  ∑ j ∈ Icc 1 17, (1-direction e*sign j) * rowWeight z j unweighted f

theorem Window.count_mass (H : Window n B h) (hm : m ≤ n) (hm₀ : 1 ≤ m) (hz : 2*B ≤ z)
    (e : Bool) : tinyError n 18 (mean m (countModel z e) - parityLayer z m e) := by
  unfold countModel
  rw [mean_linear m _ _ (fun j => rowWeight z j unweighted),parityLayer,← sum_sub_distrib]
  have hn : 100 ≤ n := H.large.trans H.top
  refine tiny_sum (by rw [Nat.card_Icc];omega) fun j hj => ?_
  rw [← mul_sub]
  refine (H.main_row hm hm₀ hz (mem_Icc.mp hj).2 (w := unweighted) ?_).mul (k := 1) ?_
  · exact fun _ _ => by simp [unweighted]
  rw [tax,pow_one]
  rcases gate_num e j with hh|hh <;> rw [hh] <;> norm_num <;> linarith [tax_big (by omega : 1≤n)]

theorem om_bound (hf : f ∈ box m) (hz : m < 18*(z+1)) (hr : rough z f) : om f ≤ 17 := by
  have hh := (rough_deg (box_spec.mp hf).1 hr).trans_eq (box_spec.mp hf).2
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hh.trans_lt hz) (by omega))

theorem count_eq (hf : f ∈ box m) (hm : 1 ≤ m) (hz : m < 18*(z+1)) (e : Bool) :
    countModel z e f = if rough z f then gateParity e f*census (om f) f else 0 := by
  obtain ⟨hf',he⟩ := box_spec.mp hf
  rw [countModel]
  split
  next hr =>
    have hi := mem_Icc.mpr (show 1 ≤ om f ∧ om f ≤ 17 from
      ⟨om_not_zero hf' (by omega),om_bound hf hz hr⟩)
    rw [sum_eq_single_of_mem (om f) hi,rowWeight,ite_eq_left hr,show unweighted (degs f) = 1 from rfl,mul_one]
    · rfl
    exact fun j _ hj => by rw [rowWeight,ite_eq_left hr,census_zero hf' (Ne.symm hj),zero_mul,mul_zero]
  next hr => simp [rowWeight,hr]

theorem Window.big_nat (H : Window n B h) : 100 ≤ n := H.large.trans H.top

theorem Window.large_tax (H : Window n B h) (hk : 1 ≤ k) : 100 ≤ tax n k := by
  refine le_trans ?_ (tax_mono n hk)
  rw [tax,pow_one];linarith [show (100:ℝ) ≤ n by exact_mod_cast H.big_nat]

theorem Window.large_weight (H : Window n B h) (hz : B ≤ z) (hs : S.card ≤ 17)
    (hv : ∀ P ∈ S, 0 ≤ v P ∧ v P ≤ 3 / (3:ℝ)^z) :
    1 ≤ ∏ P ∈ S, (1+v P) ∧ (∏ P ∈ S, (1+v P)) ≤ 1 + 1/tax n 20 := by
  have h₀ (P : R3) (hp : P ∈ S) := (hv P hp).1
  refine ⟨one_le_prod₀ (fun P hp => le_add_of_nonneg_right (h₀ P hp)),?_⟩
  let Y := ∑ P ∈ S, v P
  have hy : 0 ≤ Y := sum_nonneg h₀
  have hy₁ : 2*Y ≤ 1/tax n 20 := by
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun P hp => (hv P hp).2))
      (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (tax_pos _ _)]
    have hc : (S.card:ℝ) ≤ 17 := by exact_mod_cast hs
    have hb : 102 ≤ tax n 2 := by
      rw [tax];nlinarith [show (100:ℝ) ≤ n by exact_mod_cast H.big_nat]
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*(S.card* (3:ℝ)) ≤ tax n 2)
      (tax_pos _ _).le).trans (by rw [← tax_add];exact H.small_tax (by decide) hz)
  have hy₂ : 2*Y ≤ 1 := hy₁.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show 1 ≤ tax n 20 by linarith [H.large_tax (by decide : 1 ≤ 20)]) |>.trans (by norm_num))
  refine (exp_product (v := v) (fun P hp => add_nonneg zero_le_one (h₀ P hp))).trans ?_
  refine (Real.exp_bound_div_one_sub_of_interval hy (by linarith)).trans ?_
  refine le_trans ?_ (add_le_add_right hy₁ 1)
  rw [div_le_iff₀ (by linarith : 0 < 1-Y)]
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hy₂)]

theorem Window.value_bound (H : Window n B h) (hf : f.Monic) (hz : B ≤ z)
    (hj : om f ≤ 17) (hr : rough z f) (ha : avoids (factors f) h) :
    1 ≤ value h f ∧ value h f ≤ 1 + 1/tax n 20 := by
  refine H.large_weight hz (Multiset.toFinset_card_le _ |>.trans hj) fun P hp => ?_
  have ht := (fac_mem hf).mp hp
  have ht' := good_extra (ha _ hp) ht.2.1
  exact ⟨ht'.1,ht'.2.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (hr P ht).le))⟩

def improper (z : ℕ) (h f : R3) :=
  wild z f ∨ (rough z f ∧ ¬avoids (factors f) h)

theorem Window.improper_card (H : Window n B h) (hm : m ≤ n) (_hz : z ≤ m) :
    ((box m).filter (improper z h)).card ≤ (2*n+1)*3^(m-z) := by
  let V := (whole m).filter (· ∣ h)
  let U := V.filter fun P => z < P.natDegree
  have hu : U.card ≤ n := (card_filter_le _ _).trans
    ((prime_count_bad (whole_list m) H.ne).trans H.deg)
  have hh : (box m).filter (improper z h) ⊆
      (box m).filter (wild z) ∪ U.biUnion (fun P => (box m).filter (P ∣ ·)) := by
    intro f hf
    obtain ⟨hf,hc|⟨hr,ha⟩⟩ := mem_filter.mp hf
    · exact mem_union_left _ (mem_filter.mpr ⟨hf,hc⟩)
    unfold avoids at ha
    push Not at ha
    obtain ⟨P,hp,hd⟩ := ha
    obtain ⟨hf',he⟩ := box_spec.mp hf
    have hi := (fac_mem hf').mp hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨P,mem_filter.mpr
      ⟨mem_filter.mpr ⟨subset_whole hf' he.le hp,hd⟩,hr _ hi⟩,mem_filter.mpr ⟨hf,hi.2.2⟩⟩)
  refine ((card_le_card hh).trans (card_union_le _ _)).trans ?_
  refine (add_le_add (wild_card _ _) (card_biUnion_le.trans (sum_le_card_nsmul _ _ (3^(m-z)) ?_))).trans ?_
  swap; · rw [smul_eq_mul,← add_mul];exact Nat.mul_le_mul_right _ (by omega)
  intro P hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hm,_,hs⟩ := whole_mem.mp (mem_filter.mp hp).1
  rw [multiples (box_spec.mpr ⟨hm,rfl⟩) hs]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def indicator (p : R3 → Prop) (f : R3) : ℝ := if p f then 1 else 0

theorem mean_indicator (m : ℕ) (p : R3 → Prop) :
    mean m (indicator p) = (((box m).filter p).card:ℝ)/3^m := by
  unfold mean indicator
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Window.improper_mean (H : Window n B h) (hm : m ≤ n) (hz : z ≤ m) (hb : B ≤ z) :
    tinyError n 20 (mean m (indicator (improper z h))) := by
  rw [tinyError,mean_indicator,abs_of_nonneg (by positivity : (0:ℝ) ≤ _ / 3^m),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have ht : (((box m).filter (improper z h)).card:ℝ) ≤ (2*n+1:ℝ)*3^(m-z) := by
    exact_mod_cast H.improper_card hm hz
  refine (mul_le_mul_of_nonneg_right ht (tax_pos _ _).le).trans ?_
  rw [mul_comm (2*n+1:ℝ),mul_assoc]
  have hc : (2*n+1:ℝ) ≤ tax n 2 := by rw [tax]; nlinarith
  have hd := (mul_le_mul_of_nonneg_right hc (tax_pos n 20).le).trans
    ((tax_add _ _ _).symm.le.trans (H.small_tax (by decide) hb))
  exact (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤3^(m-z))).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel hz])

theorem Window.count_compare (H : Window n B h) (hf : f ∈ box m) (hm : 1 ≤ m)
    (hz : m < 18*(z+1)) (hb : B ≤ z) (e : Bool) :
    |model e h f * hits (screen z h) f - countModel z e f| ≤
      2*(1/tax n 20) + 2*indicator (improper z h) f := by
  have hf' := (box_spec.mp hf).1
  have h₀ : 0 ≤ 1/tax n 20 := div_nonneg zero_le_one (tax_pos _ _).le
  have hi : 0 ≤ indicator (improper z h) f := by unfold indicator;split <;> norm_num
  have hh : 0 ≤ 2*(1/tax n 20) + 2*indicator (improper z h) f := by positivity
  obtain ⟨hg,hg'⟩ := gateParity_le e f
  obtain hc := census_nonneg (om f) f
  have hc' := census_le hf' (om f)
  rw [model,count_eq hf hm hz e]
  split
  next hr =>
    rw [hits_mem hr,mul_one,mul_comm (gateParity e f),← sub_mul,abs_mul,abs_of_nonneg hg]
    by_cases ha : avoids (factors f) h
    · obtain ⟨hv,hv'⟩ := H.value_bound hf' hb (om_bound hf hz hr) hr ha
      have hle : 0 ≤ value h f - census (om f) f := by linarith
      rw [abs_of_nonneg hle]
      refine (mul_le_mul_of_nonneg_left hg' hle).trans ?_
      by_cases hw : wild z f
      · rw [indicator,ite_eq_left (show improper z h f from Or.inl hw)]
        linarith
      rw [census_sf hf' (sf_rough hf' hr hw) rfl];linarith
    rw [value,W_zero ha,zero_sub,abs_neg,abs_of_nonneg hc,indicator,
      ite_eq_left (show improper z h f from Or.inr ⟨hr,ha⟩)]
    exact (mul_le_mul hc' hg' hg zero_le_one).trans (by linarith)
  next hr =>
    by_cases ha : avoids (factors f) h
    · rw [hits,ite_eq_right (fun hh => hr (rough_of_hits ha hf' hh)),mul_zero,sub_zero,abs_zero]
      exact hh
    rw [value,W_zero ha,zero_mul,zero_mul,sub_zero,abs_zero];exact hh

theorem Window.count_good (H : Window n B h) (hm : m ≤ n) (hzm : z ≤ m)
    (hz : m < 18*(z+1)) (hb : 2*B ≤ z) (e : Bool) :
    tinyError n 17 (roughMass h m z e - parityLayer z m e) := by
  have hn := H.large
  have hm₀ : 1 ≤ m := by omega
  have hn₀ : 1 ≤ n := by omega
  have hh := H.improper_mean hm hzm (by omega)
  have h₂ : |(2:ℝ)| ≤ tax n 1 := by rw [abs_of_pos (by norm_num : (0:ℝ)<2),tax,pow_one];exact tax_big hn₀
  have ht : tinyError n 20 (1/tax n 20) := by
    rw [tinyError.iff,abs_of_nonneg (div_nonneg zero_le_one (tax_pos _ _).le)]
  have hv : tinyError n 18 (roughMass h m z e - mean m (countModel z e)) := by
    rw [roughMass,← mean_sub]
    have hc := mean_abs (fun f hf => H.count_compare hf hm₀ hz (by omega) e)
    rw [mean_add,mean_const,mean_scale] at hc
    exact ((ht.mul (L := 19) h₂).add (hh.mul h₂) hn₀).of_abs (hc.trans (le_abs_self _))
  simpa only [sub_add_sub_cancel] using hv.add (H.count_mass hm hm₀ hb e) hn₀

theorem Window.tiny (H : Window n B h) (ht : tinyError n L r₀) (hk : 2 ≤ L) :
    n*|r₀| ≤ 1/B := by
  have hb : (0:ℝ) < B := by exact_mod_cast (show 0 < B by have := H.large;omega)
  rw [le_div_iff₀ hb,mul_comm (n:ℝ),mul_assoc]
  have hc : (B:ℝ) ≤ n := by exact_mod_cast H.top
  have ht' : (n:ℝ)*B ≤ tax n 2 := by rw [tax];nlinarith
  exact (mul_le_mul_of_nonneg_left ht' (abs_nonneg _)).trans (ht.mono hk)

def estimate : ℝ := 432*240*Back.universal+5

theorem Window.evaluate (H : Window n B h) (hm : m ≤ n) (hzm : z ≤ m)
    (hz : m < 18*(z+1)) (hb : 2*B ≤ z) (hr : room m e (screen z h))
    (hg : Back.nice B n m e (screen z h)) :
    n*|K h n * mainTerm m e (screen z h) - parityLayer z m e| ≤ estimate/B := by
  have h₀ := H.tiny (H.count_good hm hzm hz hb e) (by decide)
  have hc := H.compare (hzm.trans hm) hr hm hg
  rw [abs_sub_comm] at hc
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (roughMass h m z e) _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add hc h₀).trans_eq (by rw [← add_div,add_assoc];unfold estimate;norm_num)

end Reference

/- Degree profiles and marked submultisets. -/
variable {s t : Multiset ℕ} {w w₁ w₂ : Profile} {l : ℕ}

structure Simplex (z j n : ℕ) (s : Multiset ℕ) : Prop where
  cnt : s.card = j
  tot : s.sum = n
  big : ∀ d ∈ s, z < d

theorem Simplex.cons (hd : d ∈ Ioc z n) (ht : Simplex z j (n-d) s) :
    Simplex z (j+1) n (d ::ₘ s) := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
  refine ⟨by rw [Multiset.card_cons,ht.cnt],by rw [Multiset.sum_cons,ht.tot,Nat.add_sub_of_le hb],?_⟩
  intro b hb
  exact (Multiset.mem_cons.mp hb).elim (fun h => h.symm ▸ ha) (ht.big b)

theorem Simplex.lower (h : Simplex z j n s) : (z+1)*j ≤ n := by
  rw [← h.tot,← h.cnt]
  have hb := h.big
  clear h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    rw [Multiset.card_cons,Multiset.sum_cons,mul_add,mul_one,add_comm d]
    exact Nat.add_le_add (ih fun a ha => hb a (Multiset.mem_cons_of_mem ha))
      (hb d (Multiset.mem_cons_self _ _))

theorem grid_eq (he : ∀ s, Simplex z j n s → w₁ s = w₂ s) :
    gridMass z j n w₁ = gridMass z j n w₂ := by
  induction j generalizing n w₁ w₂ with
  | zero =>
    rw [gridMass,gridMass]
    split
    · subst n;exact he _ ⟨rfl,rfl,by simp⟩
    rfl
  | succ j ih =>
    rw [gridMass,gridMass]
    exact congrArg (· / _) (sum_congr rfl fun d hd =>
      congrArg (· / (d:ℝ)) (ih fun s h => he _ (h.cons hd)))

theorem grid_mono (he : ∀ s, Simplex z j n s → w₁ s ≤ w₂ s) :
    gridMass z j n w₁ ≤ gridMass z j n w₂ := by
  induction j generalizing n w₁ w₂ with
  | zero =>
    rw [gridMass,gridMass]
    split
    · subst n;exact he _ ⟨rfl,rfl,by simp⟩
    exact le_rfl
  | succ j ih =>
    rw [gridMass,gridMass]
    exact div_le_div_of_nonneg_right (sum_le_sum fun d hd =>
      div_le_div_of_nonneg_right (ih fun s h => he _ (h.cons hd)) (by positivity)) (by positivity)

theorem grid_scale (z j n : ℕ) (a : ℝ) (w : Profile) :
    gridMass z j n (fun s => a*w s) = a*gridMass z j n w := by
  induction j generalizing n w with
  | zero => rw [gridMass,gridMass];split <;> simp
  | succ j ih =>
    rw [gridMass,gridMass,← mul_div_assoc,mul_sum]
    refine congrArg (· / _) (sum_congr rfl fun d _ => ?_)
    rw [← mul_div_assoc,← ih];rfl

theorem grid_add (z j n : ℕ) (w₁ w₂ : Profile) :
    gridMass z j n (fun s => w₁ s+w₂ s) = gridMass z j n w₁ + gridMass z j n w₂ := by
  induction j generalizing n w₁ w₂ with
  | zero => rw [gridMass,gridMass,gridMass];split <;> simp
  | succ j ih =>
    rw [gridMass,gridMass,gridMass,← add_div,← sum_add_distrib]
    refine congrArg (· / _) (sum_congr rfl fun d _ => ?_)
    rw [← add_div,← ih];rfl

theorem grid_sub (z j n : ℕ) (w₁ w₂ : Profile) :
    gridMass z j n (fun s => w₁ s-w₂ s) = gridMass z j n w₁ - gridMass z j n w₂ := by
  simp only [sub_eq_add_neg,← neg_one_mul (w₂ _),grid_add,grid_scale]
  rw [neg_one_mul]

theorem grid_sum {α : Type*} (z j n : ℕ) (I : Finset α) (U : α → Profile) :
    gridMass z j n (fun s => ∑ i ∈ I, U i s) = ∑ i ∈ I, gridMass z j n (U i) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,zero_mul] using grid_scale z j n 0 unweighted
  | insert a I ha ih => simp only [sum_insert ha,grid_add,ih]

theorem grid_const (z j n : ℕ) (a : ℝ) :
    gridMass z j n (fun _ => a) = a*shellMass z j n := by
  simpa only [unweighted,mul_one,shellMass] using grid_scale z j n a unweighted

theorem grid_zero (z j n : ℕ) : gridMass z j n (fun _ => 0) = 0 := by rw [grid_const,zero_mul]

theorem grid_nonneg (hn : ∀ s, Simplex z j n s → 0 ≤ w s) : 0 ≤ gridMass z j n w :=
  (grid_zero _ _ _).symm.le.trans (grid_mono hn)

theorem shell_nonneg (z j n : ℕ) : 0 ≤ shellMass z j n :=
  grid_nonneg (w := unweighted) fun _ _ => zero_le_one

theorem grid_empty (h : n < (z+1)*j) (w : Profile) : gridMass z j n w = 0 :=
  (grid_eq (w₂ := fun _ => 0) fun _ hs => (h.not_ge hs.lower).elim).trans (grid_zero _ _ _)

theorem shell_empty (h : n < (z+1)*j) : shellMass z j n = 0 := grid_empty h _

def subMark (k : ℕ) (w : Profile) : Profile := fun s =>
  ((s.powersetCard k).map w).sum

theorem subMark_cons (k d : ℕ) (w : Profile) :
    front (subMark (k+1) w) d = fun s => subMark (k+1) w s + subMark k (front w d) s := by
  funext s
  simp only [front,subMark,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  rfl

theorem subMark_self (hc : s.card = k) (w : Profile) : subMark k w s = w s := by
  simp [subMark,← hc,Multiset.powersetCard_self]

theorem subMark_zero (w : Profile) : subMark 0 w = fun _ => w 0 := by
  funext s;simp [subMark,Multiset.powersetCard_zero_left]

theorem subMark_batch (k : ℕ) (w : Profile) (S : Batch) :
    subMark k w (S.val.map natDegree) = ∑ T ∈ S.powersetCard k, w (T.val.map natDegree) := by
  rw [subMark,Multiset.powersetCard_map,← map_val_val_powersetCard]
  simp only [Multiset.map_map]
  rfl

namespace Grids

def prod (u v : ℕ → ℝ) (n : ℕ) := ∑ d ∈ range (n+1), u d * v (n-d)
def step (z : ℕ) (U : ℕ → ℕ → ℝ) (n : ℕ) := ∑ d ∈ Ioc z n, U d (n-d)/d
def one (n : ℕ) : ℝ := if n=0 then 1 else 0

theorem prod_comm (u v : ℕ → ℝ) (n : ℕ) : prod u v n = prod v u n := by
  rw [prod,prod,← sum_range_reflect]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_range.mp hd
  rw [Nat.add_sub_cancel,show n-(n-d)=d by omega,mul_comm]

theorem prod_one (u : ℕ → ℝ) (n : ℕ) : prod one u n = u n := by
  rw [prod,sum_eq_single_of_mem 0 (by simp)]
  · simp [one]
  exact fun d _ hd => by simp [one,hd]

theorem prod_step (U : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (z n : ℕ) :
    prod (step z U) v n = step z (fun d => prod (U d) v) n := by
  rw [prod_comm]
  unfold prod step
  simp only [mul_sum,sum_div]
  rw [sum_comm' (s' := fun d => range (n-d+1)) (t' := Ioc z n)
    (by intro x y;simp only [mem_Ioc,mem_range];omega)]
  refine sum_congr rfl fun d _ => ?_
  have ht := prod_comm (U d) v (n-d)
  unfold prod at ht
  rw [← sum_div,ht,sum_div]
  exact sum_congr rfl fun r _ => by rw [Nat.sub_right_comm,mul_div_assoc]


theorem prod_scale (a : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    prod (fun d => a * u d) v n = a * prod u v n := by simp [prod,mul_sum,mul_assoc]

theorem grid_step (w : Profile) (z j : ℕ) :
    step z (fun d n => gridMass z j n (front w d)) =
      fun n => ((j:ℝ)+1) * gridMass z (j+1) n w := by
  funext n
  rw [step,gridMass,mul_div_cancel₀ _ (by positivity)]

theorem shell_step (z j : ℕ) :
    step z (fun _ => shellMass z j) = fun n => ((j:ℝ)+1)*shellMass z (j+1) n :=
  grid_step unweighted z j

theorem shell_zero (z : ℕ) : shellMass z 0 = one := by
  funext n; rw [shellMass,gridMass,one];rfl

theorem grid_prod (z k l n : ℕ) (w : Profile) :
    gridMass z (k+l) n (subMark k w) =
      prod (fun d => gridMass z k d w) (shellMass z l) n := by
  induction k generalizing l n w with
  | zero =>
    rw [zero_add,subMark_zero,grid_const]
    have he : (fun d => gridMass z 0 d w) = fun d => w 0 * one d := by
      funext d; rw [gridMass,one]; split <;> simp
    rw [he,prod_scale,prod_one]
  | succ k ih =>
    induction l generalizing n with
    | zero =>
      rw [Nat.add_zero,shell_zero,prod_comm,prod_one]
      exact grid_eq fun s h => subMark_self h.cnt _
    | succ l ih' =>
      let u := fun d => gridMass z (k+1) d w
      let V := fun d r => gridMass z k r (front w d)
      have he : (fun d r => gridMass z (k+1+l) r (front (subMark (k+1) w) d)) =
          fun d r => prod (shellMass z l) u r + prod (V d) (shellMass z (l+1)) r := by
        funext d r
        rw [subMark_cons,grid_add,ih',prod_comm (shellMass z l)]
        rw [show k+1+l=k+(l+1) by omega,ih]
      have ha : step z (fun _ => prod (shellMass z l) u) n =
          (l+1:ℝ) * prod u (shellMass z (l+1)) n := by
        rw [← prod_step (fun _ => shellMass z l),shell_step,prod_scale,prod_comm]
      have hb : step z (fun d => prod (V d) (shellMass z (l+1))) n =
          (k+1:ℝ) * prod u (shellMass z (l+1)) n := by
        rw [← prod_step]
        unfold V
        rw [grid_step,prod_scale]
      rw [← Nat.add_assoc,gridMass]
      change step z (fun d r => gridMass z (k+1+l) r (front (subMark (k+1) w) d)) n / _ = _
      rw [he]
      unfold step at ha hb ⊢
      simp only [add_div,sum_add_distrib,ha,hb,Nat.cast_add,Nat.cast_one]
      rw [← add_div]
      change (_ * prod u (shellMass z (l+1)) n + _ * prod u (shellMass z (l+1)) n) / _ =
        prod u (shellMass z (l+1)) n
      rw [div_eq_iff (by positivity)]
      ring

end Grids

theorem grid_one (z n : ℕ) (w : Profile) :
    gridMass z 1 n w = if z < n then w {n} / n else 0 := by
  split
  next hn =>
    rw [gridMass,sum_eq_single_of_mem n (mem_Ioc.mpr ⟨hn,le_rfl⟩)]
    · rw [gridMass,ite_eq_left (Nat.sub_self _),Nat.cast_zero,zero_add,div_one];rfl
    intro d hd hdn
    rw [gridMass,ite_eq_right (by have := mem_Ioc.mp hd;omega : n-d ≠ 0),zero_div]
  next hn => exact grid_empty (by omega) _

theorem shell_one (z n : ℕ) :
    shellMass z 1 n = if z < n then 1 / (n:ℝ) else 0 := grid_one _ _ _

def selected (k : ℕ) (v : ℕ → ℝ) : Profile := subMark k fun s => v s.sum

theorem selected_one (s : Multiset ℕ) : selected 1 Nat.cast s = (s.sum:ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [selected,subMark,Multiset.powersetCard_one]
  | cons d s ih =>
    let w : Profile := fun t => t.sum
    change front (subMark (0+1) w) d s = _
    change subMark 1 w s = _ at ih
    rw [subMark_cons,subMark_zero,Multiset.sum_cons,Nat.cast_add]
    simp only [Nat.zero_add,ih]
    simp [front,w,add_comm]

theorem grid_selected (z k l n : ℕ) (v : ℕ → ℝ) :
    gridMass z (k+l) n (selected k v) =
      ∑ d ∈ range (n+1), v d * shellMass z k d * shellMass z l (n-d) := by
  rw [selected,Grids.grid_prod,Grids.prod]
  exact sum_congr rfl fun d _ => congrArg (· * _) ((grid_eq (w₂ := fun _ => v d)
      fun s h => congrArg v h.tot).trans (grid_const _ _ _ _))

theorem shell_recur (z j n : ℕ) :
    (n:ℝ)*shellMass z (j+1) n = ∑ d ∈ range (n-z), shellMass z j d := by
  have hg : gridMass z (1+j) n (selected 1 Nat.cast) = (n:ℝ)*shellMass z (j+1) n := by
    rw [add_comm 1 j,← grid_const]
    exact grid_eq fun s h => by rw [selected_one,h.tot]
  rw [← hg,grid_selected,← sum_range_reflect]
  have he : (range (n+1)).filter (fun d => d < n-z) = range (n-z) := by
    ext d;simp;omega
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_range.mp hd
  rw [Nat.add_sub_cancel,show n-(n-d)=d by omega,shell_one]
  split
  next h =>
    have ht : (n-d:ℕ) ≠ 0 := by omega
    rw [mul_one_div,div_self (by positivity),one_mul,ite_eq_left (by omega : d < n-z)]
  next h => rw [mul_zero,zero_mul,ite_eq_right (by omega : ¬d < n-z)]

def shortMark (k t : ℕ) : Profile := selected k (fun d => if d ≤ t then 1 else 0)

def convolution (z k l n t : ℕ) :=
  ∑ d ∈ range (t+1), shellMass z k d * shellMass z l (n-d)

theorem grid_short (z k l : ℕ) (ht : b ≤ n) :
    gridMass z (k+l) n (shortMark k b) = convolution z k l n b := by
  have he : (range (n+1)).filter (fun d => d ≤ b) = range (b+1) := by
    ext d;simp;omega
  rw [shortMark,grid_selected,convolution,← he,sum_filter]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem shell_normal (z j n : ℕ) : (n:ℝ)*shellMass z j n ≤ n := by
  induction j generalizing n with
  | zero =>
    rw [Grids.shell_zero,Grids.one]
    split
    · simp
    rw [mul_zero];positivity
  | succ j ih =>
    rw [shell_recur]
    have ha (d : ℕ) (_ : d ∈ range (n-z)) : shellMass z j d ≤ 1 := by
      rcases d with _|d
      · cases j
        · rw [Grids.shell_zero,Grids.one];simp
        rw [shell_empty (by positivity : 0 < (z+1)*(_+1))];norm_num
      exact le_of_mul_le_mul_left ((ih _).trans_eq (mul_one _).symm) (by positivity)
    refine (sum_le_card_nsmul _ _ 1 ha).trans ?_
    rw [card_range,nsmul_eq_mul,mul_one];exact_mod_cast Nat.sub_le _ _

