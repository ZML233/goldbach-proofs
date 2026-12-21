import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.B16Base

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

def replace (K : ℕ) (x u : X K) : X K :=
  fun i => if i.val ∈ big K then u i else x i

private lemma big_info {K p : ℕ} (hp : p ∈ big K) :
    p ≤ K ∧ p.Prime ∧ 3/4 < y K p := by
  obtain ⟨hp', hy⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp hp').1, (Nat.mem_primesLE.mp hp').2, hy⟩

private lemma split_h_pos {K p : ℕ} (hp : p ∈ big K) : 0 < h K :=
  Real.log_pos (by exact_mod_cast (big_info hp).2.1.one_lt.trans_le (big_info hp).1)

lemma big_cut_iff {K p m : ℕ} (hp : p ∈ big K) (hm : 0 < m) :
    y K m ≤ 1 - y K p ↔ p * m ≤ K := by
  have hpos := split_h_pos hp
  have hp0 := (big_info hp).2.1.pos
  have hk0 := hp0.trans_le (big_info hp).1
  rw [le_sub_iff_add_le, add_comm, y, y, ← add_div, div_le_iff₀ hpos, one_mul,
    ← Real.log_mul (Nat.cast_ne_zero.mpr hp0.ne') (Nat.cast_ne_zero.mpr hm.ne'),
    ← Nat.cast_mul, h, Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.mul_pos hp0 hm))
      (Nat.cast_pos.mpr hk0), Nat.cast_le]

private lemma no_big_dvd {K p m : ℕ} (hp : p ∈ big K) (hm : 0 < m)
    (hcut : y K m ≤ 1 - y K p) : ∀ q ∈ big K, ¬ q ∣ m := by
  intro q hq hqm
  have hle : y K q ≤ y K m :=
    div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (big_info hq).2.1.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hm hqm))) (split_h_pos hp).le
  linarith only [hcut, hle, (big_info hp).2.2, (big_info hq).2.2]

private lemma a_replace_of_small {K m : ℕ} (x u : X K)
    (hs : ∀ p ∈ big K, ¬ p ∣ m) :
    SM4.a K (replace K x u) m = SM4.a K x m := by
  have he : arg K (replace K x u) m = arg K x m := by
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i.val ∈ big K
    · simp [Nat.factorization_eq_zero_of_not_dvd (hs _ hi)]
    · simp [replace, hi]
  rw [SM4.a, SM4.a, mult, mult, he]

lemma pre_replace {K p : ℕ} (x u : X K) (hp : p ∈ big K) :
    pre K (replace K x u) (1-y K p) = pre K x (1-y K p) := by
  refine sum_congr rfl ?_
  intro m hm
  obtain ⟨hm', hcut⟩ := mem_filter.mp hm
  exact a_replace_of_small x u (no_big_dvd hp (mem_Icc.mp hm').1 hcut)

theorem S_replace (K : ℕ) (x u : X K) : S K (replace K x u) = S K x := by
  unfold S varS
  refine congrArg Real.sqrt ?_
  refine sum_congr rfl ?_
  intro p hp
  rw [pre_replace x u hp]

private lemma mult_replace_prime {K p : ℕ} (x u : X K) (hp : p ∈ big K) :
    mult K (replace K x u) p = e (2*Real.pi*u (Fin.ofNat (K+1) p)) := by
  obtain ⟨hle, hpr, _⟩ := big_info hp
  have hi : (Fin.ofNat (K+1) p).val = p := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
  rw [mult, arg, sum_eq_single (Fin.ofNat (K+1) p)]
  · rw [hi, hpr.factorization, Finsupp.single_eq_same]
    simp only [Nat.cast_one, one_mul, replace, hi, ite_eq_left hp]
  · intro i _ hne
    have hne' : p ≠ i.val := fun he => hne (Fin.ext (he.symm.trans hi.symm))
    simp [hpr.factorization, hne'.symm]
  · simp

private lemma big_slice {K p : ℕ} (x u : X K) (hp : p ∈ big K) :
    (∑ n ∈ Icc 1 K with p ∣ n, SM4.a K (replace K x u) n) =
      pre K x (1-y K p) / (Real.sqrt p : ℂ) * e (2*Real.pi*u (Fin.ofNat (K+1) p)) := by
  have hp0 := (big_info hp).2.1.pos
  rw [← pre_replace x u hp, pre, sum_div, sum_mul]
  symm
  refine sum_bij (fun m _ => p*m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm', hcut⟩ := mem_filter.mp hm
    have hm0 : 0 < m := (mem_Icc.mp hm').1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 hm0,
      (big_cut_iff hp hm0).mp hcut⟩, dvd_mul_right p m⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hp0 he
  · intro n hn
    obtain ⟨hn', m, rfl⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn'
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hlo)
    exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0, (Nat.le_mul_of_pos_left m hp0).trans hhi⟩,
      (big_cut_iff hp hm0).mpr hhi⟩, rfl⟩
  · intro m hm
    have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [SM4.a, SM4.a, mult_mul K _ hp0 hm0, mult_replace_prime x u hp, Nat.cast_mul,
      Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private lemma big_unique {K p q n : ℕ} (hn : n ∈ Icc 1 K)
    (hp : p ∈ big K) (hq : q ∈ big K) (hpn : p ∣ n) (hqn : q ∣ n) : q = p := by
  obtain ⟨m, rfl⟩ := hpn
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hlo)
  rcases (big_info hq).2.1.dvd_mul.mp hqn with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq (big_info hq).2.1 (big_info hp).2.1).mp hd
  · exact (no_big_dvd hp hm0 ((big_cut_iff hp hm0).mpr hhi) q hq hd).elim

theorem sumF_replace (K : ℕ) (x : X K) :
    ∃ b : ℂ, ∀ u : X K, sumF K (replace K x u) = b +
      ∑ p ∈ big K, pre K x (1-y K p) / (Real.sqrt p : ℂ) *
        e (2*Real.pi*u (Fin.ofNat (K+1) p)) := by
  let small (n : ℕ) := ∀ p ∈ big K, ¬ p ∣ n
  refine ⟨∑ n ∈ Icc 1 K with small n, SM4.a K x n, ?_⟩
  intro u
  calc
    sumF K (replace K x u) = (∑ n ∈ Icc 1 K with small n, SM4.a K x n) +
        ∑ p ∈ big K, ∑ n ∈ Icc 1 K with p ∣ n, SM4.a K (replace K x u) n := by
      simp only [sumF, sum_filter]
      rw [sum_comm (s := big K), ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro n hn
      by_cases hs : small n
      · rw [ite_eq_left hs, sum_eq_zero (fun p hp => ite_eq_right (hs p hp)), add_zero]
        exact a_replace_of_small x u hs
      · rw [ite_eq_right hs, zero_add]
        unfold small at hs
        push Not at hs
        obtain ⟨p, hp, hpn⟩ := hs
        rw [sum_eq_single_of_mem p hp, ite_eq_left hpn]
        intro q hq hne
        exact ite_eq_right (fun hd => hne (big_unique hn hp hq hpn hd))
    _ = _ := by
      refine congrArg (fun z : ℂ => (∑ n ∈ Icc 1 K with small n, SM4.a K x n) + z) ?_
      exact sum_congr rfl (fun _ hp => big_slice x u hp)

private lemma upper_big {K : ℕ} (hk : 0 < K) (hh : 4 * Real.log 2 < h K) :
    Am16.Small.upperPrimes K ⊆ big K := by
  intro p hp
  obtain ⟨hle, h2, hpr⟩ := Am16.Small.upper_spec K p hp
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr hk)
    (show (K : ℝ) < 2 * (p : ℝ) by exact_mod_cast h2)
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hpr.ne_zero)] at hlog
  have hpos : 0 < h K :=
    Real.log_pos (by exact_mod_cast hpr.one_lt.trans_le hle)
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hpr⟩, ?_⟩
  rw [y, lt_div_iff₀ hpos]
  unfold h at hh ⊢
  linarith only [hh, hlog]

private lemma pre_upper {K p : ℕ} (x : X K)
    (hp : p ∈ big K) (h2 : K < 2*p) : pre K x (1-y K p) = 1 := by
  have hle := (big_info hp).1
  have hk := (big_info hp).2.1.pos.trans_le hle
  have h1 : 1 ∈ (Icc 1 K).filter (fun m => y K m ≤ 1 - y K p) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hk⟩,
      (big_cut_iff hp Nat.one_pos).mpr (by simpa using hle)⟩
  rw [pre, sum_eq_single_of_mem 1 h1]
  · simp [SM4.a, mult_one]
  · intro m hm hne
    have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hpm := (big_cut_iff hp hm0).mp (mem_filter.mp hm).2
    have hge : 2*p ≤ p*m := by
      rw [mul_comm p m]
      exact Nat.mul_le_mul_right p (by omega)
    omega

private lemma upper_varS {K : ℕ} (x : X K) (hs : Am16.Small.upperPrimes K ⊆ big K) :
    Am16.Small.V (Am16.Small.upperPrimes K) ≤ 2 * varS K x := by
  rw [Am16.Small.V, varS, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity))
  refine sum_le_sum (fun p hp => ?_)
  rw [pre_upper x (hs hp) (Am16.Small.upper_spec K p hp).2.1, norm_one, one_pow]
  exact le_of_eq (by ring)

theorem eventually_S_lower : ∀ᶠ K : ℕ in atTop, ∀ x : X K,
    1 / (100 * Real.sqrt (h K)) ≤ S K x := by
  filter_upwards [Am16.Small.eventually_var, h_tendsto.eventually
    (eventually_gt_atTop (4 * Real.log 2))] with K hk hh x
  have hpos : 0 < h K := by linarith only [hk.2.1]
  have hv := hk.2.2.trans (mul_le_mul_of_nonneg_right
    (upper_varS x (upper_big hk.1 hh)) (by positivity))
  unfold S
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hpos.le, div_le_iff₀ (by positivity)]
  linarith only [hv]

end SM4
end
end
