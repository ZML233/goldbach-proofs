import Mathlib

import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace DenEuler
noncomputable section
open Finset Filter Real
open scoped Topology Classical

def Cfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def c := ∏' p, Cfac p
def S (N : ℕ) := 2*c*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def D (N T : ℕ) := (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ (d : ℕ) := ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z (N T : ℕ) := ∑ k ∈ D N T, (ψ k)⁻¹

def a (N p : ℕ) : ℝ := if p ∣ N then 0 else ((p:ℝ)-2)⁻¹
def b (N p : ℕ) := a N p - (p:ℝ)⁻¹
def d (N p : ℕ) := -a N p/p
def m (N p : ℕ) := 1 + b N p + d N p
def e (N p : ℕ) := |b N p| + |d N p|
def E (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1+e N p)
def W (N : ℕ) (P : Finset ℕ) := 1+∑ p ∈ P, (2*e N p*log p)
def M (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P, m N p
def L (x : ℝ) := max (log x) 0

def fac (N p k : ℕ) : ℝ :=
  if p ∣ k then (if p*p ∣ k then 0 else (p:ℝ)*a N p) else 1
def f (N : ℕ) (P : Finset ℕ) (k : ℕ) := (∏ p ∈ P, fac N p k)/(k:ℝ)
def F (N : ℕ) (P : Finset ℕ) (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, f N P k

variable {N p k r : ℕ} {P : Finset ℕ} {x : ℝ}

lemma f_mul (hr : ∀ q ∈ P, q.Coprime r) :
    f N P (r*k) = f N P k / r := by
  have he (q : ℕ) (hq : q ∈ P) : fac N q (r*k) = fac N q k := by
    have h1 := hr q hq
    have h2 : (q*q).Coprime r := by simpa [pow_two] using h1.pow_left 2
    simp only [fac,h1.dvd_mul_left,h2.dvd_mul_left]
  rw [f,f,prod_congr rfl he,Nat.cast_mul]
  ring

set_option maxHeartbeats 1000000 in
lemma multiples (N : ℕ) (hx : 0 < x) (hr : 0 < r) (hc : ∀ q ∈ P, q.Coprime r) :
    (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (r ∣ ·), f N P k) = F N P (x/r)/r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hpre (j : ℕ) :
      j ∈ Icc 1 ⌊x/r⌋₊ ↔ r*j ∈ Icc 1 ⌊x⌋₊ := by
    rw [mem_Icc,mem_Icc,Nat.le_floor_iff (by positivity),Nat.le_floor_iff hx.le,
      le_div_iff₀ hp,Nat.cast_mul,mul_comm (j:ℝ)]
    exact and_congr (show 0 < j ↔ 0 < r*j from ⟨fun h => Nat.mul_pos hr h,
      fun h => Nat.pos_of_mul_pos_left h⟩) Iff.rfl
  rw [F,sum_div]
  symm
  apply sum_bij (fun j _ => r*j)
  · intro j hj
    exact mem_filter.mpr ⟨(hpre j).mp hj,dvd_mul_right _ _⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hr he
  · intro k hk
    obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hk
    exact ⟨j,(hpre j).mpr h,rfl⟩
  · intro j _
    exact (f_mul hc).symm


lemma step_f (hn : p ∉ P) (N k : ℕ) :
    f N (insert p P) k = f N P k +
      ((p:ℝ)*a N p-1)*(if p ∣ k then f N P k else 0) -
      ((p:ℝ)*a N p)*(if p*p ∣ k then f N P k else 0) := by
  rw [show f N (insert p P) k = fac N p k * f N P k by rw [f,prod_insert hn,f,mul_div_assoc]]
  unfold fac
  by_cases h2 : p*p ∣ k
  · simp only [h2,dvd_trans (dvd_mul_right _ _) h2, ↓reduceIte]
    ring
  by_cases h : p ∣ k <;> simp only [h,h2,↓reduceIte] <;> ring

lemma step (N : ℕ) (hp : p.Prime) (hn : p ∉ P) (hP : ∀ q ∈ P, Nat.Prime q) (hx : 0 < x) :
    F N (insert p P) x = F N P x + b N p * F N P (x/p) + d N p * F N P (x/(p*p:ℕ)) := by
  have h1 (q : ℕ) (hq : q ∈ P) := (Nat.coprime_primes (hP q hq) hp).mpr (by rintro rfl; contradiction)
  have h2 (q : ℕ) (hq : q ∈ P) : q.Coprime (p*p) := by simpa [pow_two] using (h1 q hq).pow_right 2
  unfold F
  simp only [step_f hn, sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter]
  rw [multiples N hx hp.pos h1,multiples N hx (Nat.mul_pos hp.pos hp.pos) h2]
  simp only [b,d,F,Nat.cast_mul]
  have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma initial (N : ℕ) (hx : 0 < x) : |F N ∅ x - L x| ≤ 1 := by
  have hf : F N ∅ x = (harmonic ⌊x⌋₊:ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [F,f]
  rw [hf]
  rcases le_total 1 x with h|h
  · have h1 : 1 ≤ (⌊x⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast h : ((1:ℕ):ℝ) ≤ x))
    have h2 : log x ≤ (harmonic ⌊x⌋₊:ℝ) := by
      apply le_trans _ (log_add_one_le_harmonic _)
      exact log_le_log hx (by push_cast; exact (Nat.lt_floor_add_one _).le)
    rw [L,max_eq_left (log_nonneg h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith [harmonic_le_one_add_log ⌊x⌋₊,log_le_log (zero_lt_one.trans_le h1)
      (Nat.floor_le hx.le)]
  · rw [L,max_eq_right (Real.log_nonpos hx.le h), sub_zero,abs_of_nonneg ((log_natCast_nonneg _).trans (log_add_one_le_harmonic _))]
    have h1 := harmonic_le_one_add_log ⌊x⌋₊
    linarith [log_nonpos (Nat.cast_nonneg ⌊x⌋₊) ((Nat.floor_le hx.le).trans h)]


lemma ep (N p : ℕ) : 0 ≤ e N p := by unfold e; positivity
lemma Ep (N : ℕ) (P : Finset ℕ) : 0 ≤ E N P :=
  prod_nonneg fun p _ => add_nonneg zero_le_one (ep N p)
lemma Wp (N : ℕ) (P : Finset ℕ) : 0 ≤ W N P :=
  by exact add_nonneg zero_le_one (sum_nonneg fun p _ => mul_nonneg
    (mul_nonneg (by norm_num) (ep N p)) (log_natCast_nonneg p))

lemma abs_main (N : ℕ) (P : Finset ℕ) : |M N P| ≤ E N P := by
  rw [M,abs_prod]
  apply prod_le_prod₀ fun _ _ => abs_nonneg _
  intro p _
  unfold m e
  linarith only [abs_add_le (1+b N p) (d N p),abs_add_le 1 (b N p),abs_one (α:=ℝ)]

lemma err_shift {B H : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hf : |B - M N P * L (x/r)| ≤ H) :
    |B - M N P * L x| ≤ H + E N P*log r := by
  have rh : 0 < (r:ℝ) := by exact_mod_cast hr
  have h : |L (x/r)-L x| ≤ log r := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [Real.log_div hx.ne' rh.ne',sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (log_natCast_nonneg _)]
  refine (abs_sub_le _ (M N P * L (x/r)) _).trans (add_le_add hf ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (abs_main N P) h (abs_nonneg _) (Ep _ _)

set_option maxHeartbeats 1000000 in
lemma approx (N : ℕ) (hP : ∀ q ∈ P, Nat.Prime q) (hx : 0 < x) :
    |F N P x - M N P * L x| ≤ E N P * W N P := by
  induction P using Finset.induction_on generalizing x with
  | empty => simpa [E,M,W] using initial N hx
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hh (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have ih0 := ih hh hx
    have ih1 := err_shift (r:=p) hx hp.pos (ih hh (div_pos hx hp0))
    have ih2 := err_shift (r:=p*p) hx (Nat.mul_pos hp.pos hp.pos) (ih hh (div_pos hx
      (by push_cast; positivity)))
    rw [Nat.cast_mul,log_mul hp0.ne' hp0.ne'] at ih2
    have h1 := mul_le_mul_of_nonneg_left ih1 (abs_nonneg (b N p))
    have h2 := mul_le_mul_of_nonneg_left ih2 (abs_nonneg (d N p))
    rw [← abs_mul] at h1 h2
    rw [step N hp hn hh hx,Nat.cast_mul]
    rw [show M N (insert p P) = (1+b N p+d N p)*M N P from prod_insert hn,
      show E N (insert p P) = (1+e N p)*E N P from prod_insert hn,
      show W N (insert p P) = W N P+2*e N p*log p by
        unfold W; rw [sum_insert hn]; ring]
    have he := mul_nonneg (mul_nonneg (Ep N P) (log_natCast_nonneg p)) (ep N p)
    have hb := mul_nonneg (mul_nonneg (Ep N P) (log_natCast_nonneg p)) (abs_nonneg (b N p))
    have he2 := mul_nonneg he (ep N p)
    unfold e at he2 ⊢
    rw [abs_le] at ih0 h1 h2 ⊢
    constructor <;> linarith only [ih0.1,ih0.2,h1.1,h1.2,h2.1,h2.2,hb,he2]


set_option maxHeartbeats 1000000 in
lemma f_pos_eq (hP : ∀ p ∈ P, Nat.Prime p) (hk : k ≠ 0)
    (hs : k.primeFactors ⊆ P) (hq : Squarefree k) (hc : k.Coprime N) :
    f N P k = (ψ k)⁻¹ := by
  have he : ∏ p ∈ P, fac N p k = ∏ p ∈ k.primeFactors, fac N p k := by
    symm
    apply prod_subset hs
    intro p hp hn
    exact ite_eq_right (show ¬p ∣ k from fun h =>
      hn (Nat.mem_primeFactors.mpr ⟨hP p hp,h,hk⟩))
  have hf (p : ℕ) (hp : p ∈ k.primeFactors) :
      fac N p k = (p:ℝ)*((p:ℝ)-2)⁻¹ := by
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    have h3 : ¬ p ∣ N := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,h1,h2,h⟩) hc
    simp [fac,h2,Nat.squarefree_iff_prime_squarefree.mp hq p h1,a,h3]
  rw [f, he,prod_congr rfl hf,prod_mul_distrib,← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq,
    prod_inv_distrib,ψ, mul_div_cancel_left₀ _ (by exact_mod_cast hk : (k:ℝ) ≠ 0)]

lemma f_zero (hk : k ≠ 0) (hs : k.primeFactors ⊆ P) (h : ¬ (Squarefree k ∧ k.Coprime N)) :
    f N P k = 0 := by
  suffices (∏ p ∈ P, fac N p k) = 0 by rw [f,this,zero_div]
  by_cases hs' : Squarefree k
  · have hnc := Nat.Prime.not_coprime_iff_dvd.mp (show ¬k.Coprime N from fun hc => h ⟨hs',hc⟩)
    obtain ⟨p,hp,hpk,hpn⟩ := hnc
    apply prod_eq_zero (hs (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk⟩))
    simp [fac,hpk,a,hpn]
  · rw [Nat.squarefree_iff_prime_squarefree] at hs'
    push Not at hs'
    obtain ⟨p,hp,hpp⟩ := hs'
    have hpk := dvd_trans (dvd_mul_right p p) hpp
    apply prod_eq_zero (hs (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk⟩))
    simp [fac,hpk,hpp]

lemma F_Z (N T U : ℕ) (htu : T ≤ U) : F N U.primesLE T = Z N T := by
  have sub (k : ℕ) (hk : k ∈ Icc 1 T) : k.primeFactors ⊆ U.primesLE := by
    intro p hp
    have ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2).trans ((mem_Icc.mp hk).2.trans htu),h1⟩
  rw [F,Nat.floor_natCast,Z,D,sum_filter]
  apply sum_congr rfl
  intro k hk
  have hpk : k ≠ 0 := (show 0 < k from (mem_Icc.mp hk).1).ne'
  split
  · rename_i h
    exact f_pos_eq (fun p hp => (Nat.mem_primesLE.mp hp).2) hpk (sub k hk) h.1 h.2
  · exact f_zero hpk (sub k hk) (by assumption)


def v (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)^2

lemma v_nonneg (p : ℕ) : 0 ≤ v p := by unfold v; positivity

lemma v_sum : Summable v := by
  rw [← summable_nat_add_iff 1]
  simp [v]

lemma Cfac_pos (p : ℕ) : 0 < Cfac p := by
  unfold Cfac
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)).mpr
      (by nlinarith))
  · norm_num

lemma Cfac_prod : HasProd Cfac c ∧ 0 < c := by
  let f := fun p => Cfac p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ v_sum
    intro p
    change ‖(if p.Prime ∧ 2 < p then 1-v p else 1) - 1‖ ≤ v p
    split <;> simp [abs_of_nonneg (v_nonneg p),v_nonneg p]
  have he : Cfac = fun p => 1 + f p := by ext p; simp [f]
  have hm : Multipliable Cfac := he.symm ▸ multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd,lt_of_le_of_ne (tprod_nonneg (fun p => (Cfac_pos p).le)) ?_⟩
  symm
  rw [c,he]
  exact tprod_one_add_ne_zero_of_summable (fun p => by simpa [f] using (Cfac_pos p).ne') hs


def ψratio (N p : ℕ) : ℝ := if p ∈ N.primeFactors then
    (if p = 2 then 2 else 1) * (if 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1) else 1
def corr (N : ℕ) := 2*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))

lemma corr_prod (hN : 0 < N) (he : Even N) (hs : N.primeFactors ⊆ P) :
    ∏ p ∈ P, ψratio N p = corr N := by
  have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,even_iff_two_dvd.mp he,hN.ne'⟩
  rw [← prod_subset hs (f := ψratio N) (fun p _ hp => by simp [ψratio,hp])]
  unfold ψratio
  rw [← prod_filter,filter_mem_eq_inter,inter_self,prod_mul_distrib]
  rw [prod_ite_eq' _ 2 (fun _ => (2:ℝ)),ite_eq_left h2,← prod_filter]
  rfl

set_option maxHeartbeats 1000000 in
lemma ratio_id (hN : 0 < N) (he : Even N) (hp : p.Prime) :
    m N p*Cfac p*ψratio N p = 1 := by
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    have hd := even_iff_two_dvd.mp he
    norm_num [m,b,d,a,Cfac,ψratio,Nat.mem_primeFactors,hd,hN.ne']
  have hp2 : 2 < (p:ℝ) := by exact_mod_cast h
  have hp0 : 0 < (p:ℝ) := by linarith
  have hn1 : (p:ℝ)-1 ≠ 0 := by linarith
  have hn2 : (p:ℝ)-2 ≠ 0 := by linarith
  by_cases h' : p ∣ N
  · simp [m,b,d,a,Cfac,ψratio,h,h.ne',hp,Nat.mem_primeFactors,h',hN.ne']
    field_simp
    ring
  · simp [m,b,d,a,Cfac,ψratio,h,hp,Nat.mem_primeFactors,h',hN.ne']
    field_simp
    ring


lemma corr_pos (N : ℕ) : 0 < corr N := by
  apply mul_pos (by norm_num)
  apply prod_pos
  intro p hp
  have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
lemma lim_M (hN : 0 < N) (he : Even N) :
    Tendsto (fun U : ℕ => M N U.primesLE) atTop (𝓝 (1/S N)) := by
  have eq : S N = c*corr N := by unfold S corr; ring
  have hs : 0 < S N := eq.symm ▸ mul_pos Cfac_prod.2 (corr_pos N)
  have ht : Tendsto (fun U : ℕ => ∏ p ∈ U.primesLE, Cfac p) atTop (𝓝 c) := by
    apply (Cfac_prod.1.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).congr'
    filter_upwards with U
    change (∏ p ∈ range (U+1), Cfac p) = _
    have heq : U.primesLE = (range (U+1)).filter Nat.Prime := by
      ext p
      rw [Nat.mem_primesLE,mem_filter,mem_range,Nat.lt_succ_iff]
    rw [heq]
    symm
    apply prod_subset (filter_subset _ _)
    intro p hp h
    have hnp : ¬p.Prime := fun hx => h (mem_filter.mpr ⟨hp,hx⟩)
    simp [Cfac,hnp]
  rw [eq]
  apply (tendsto_const_nhds.div (ht.mul_const (corr N)) ((eq ▸ hs : 0 < c*corr N).ne')).congr'
  filter_upwards [eventually_ge_atTop N] with U hu
  have hsub : N.primeFactors ⊆ U.primesLE := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hN h.2.1).trans hu,h.1⟩
  have hp : 0 < ∏ p ∈ U.primesLE, Cfac p := prod_pos (fun _ _ => Cfac_pos _)
  simp only [Pi.div_apply]
  rw [div_eq_iff (mul_pos hp (corr_pos N)).ne',← corr_prod hN he hsub,
    M,← prod_mul_distrib,← prod_mul_distrib]
  symm
  exact prod_eq_one fun p hx => by
    rw [← mul_assoc]
    exact ratio_id hN he (Nat.mem_primesLE.mp hx).2

def excess (N p : ℕ) : ℝ := (if p ∈ N.primeFactors then (p:ℝ)⁻¹ else 0) + 9/(p:ℝ)^2

set_option maxHeartbeats 1000000 in
lemma local_bounds (hN : 0 < N) (he : Even N) (hp : p.Prime) :
    e N p ≤ excess N p ∧ 0 ≤ ψratio N p ∧ ψratio N p ≤ 1+excess N p := by
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    have hd := even_iff_two_dvd.mp he
    norm_num [e,a,b,d,ψratio,excess,Nat.mem_primeFactors,hd,hN.ne']
  have hp3 : 3 ≤ (p:ℝ) := by exact_mod_cast h
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp2 : 0 < (p:ℝ)-2 := by linarith
  have hle : (p:ℝ) ≤ 3*((p:ℝ)-2) := by linarith
  by_cases h' : p ∣ N
  · simp [e,b,d,a,ψratio,excess,h,h.ne',hp,Nat.mem_primeFactors,h',hN.ne']
    constructor
    · positivity
    · refine ⟨div_nonneg (by linarith) hp2.le,?_⟩
      field_simp
      nlinarith
  · have h1 : 0 ≤ ((p:ℝ)-2)⁻¹ - (p:ℝ)⁻¹ := sub_nonneg.mpr
      (inv_anti₀ hp2 (by linarith))
    have h2 : 0 ≤ ((p:ℝ)-2)⁻¹ / p := by positivity
    simp [e,b,d,a,ψratio,excess,hp,Nat.mem_primeFactors,h',hN.ne',abs_of_nonneg h1,neg_div,abs_of_nonneg h2]
    constructor
    · field_simp
      linarith
    · positivity


open AnalyticNumberTheory.PrimeDistribution

def B (N : ℕ) := 1+log (log N)
def T (p : ℕ) : ℝ := (9/(p:ℝ)^2)*(1+log p)
def R := ∑' p : ℕ, T p

lemma T_nn (p : ℕ) : 0 ≤ T p :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (log_natCast_nonneg p))
lemma R_nn : 0 ≤ R := tsum_nonneg T_nn

lemma T_sum : Summable T := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)
  apply Summable.of_nonneg_of_le T_nn _ (hs.mul_left 27)
  intro n
  by_cases h : n = 0
  · norm_num [h,T]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 := log_le_rpow_div hp.le (by norm_num : 0 < (1/2:ℝ))
  have h2 := one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h)
    (by norm_num : 0 ≤ (1/2:ℝ))
  rw [show (-3/2:ℝ) = 1/2 - (2:ℕ) by norm_num,rpow_sub hp,rpow_natCast,T]
  field_simp
  linarith

lemma lsum (hN : 0 < N) : ∑ p ∈ N.primeFactors, log p ≤ log N := by
  have h1 (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← log_prod (fun p hp => (h1 p hp).ne')]
  apply log_le_log (prod_pos h1)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)

set_option maxHeartbeats 1000000 in
lemma lpart (hN : 0 < N) (hl : 1 ≤ log (log N)) (hn : 2 ≤ log N) :
    (∑ p ∈ N.primeFactors, log p / p) ≤ B N + mertensOneBound ∧
    (∑ p ∈ N.primeFactors, (p:ℝ)⁻¹) ≤ log (B N)+
      (meisselMertensConstant + 2*mertensOneBound + 1) := by
  let L := log N
  have hl0 : 0 < L := by unfold L; linarith
  let I : Finset ℕ := N.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ L
  let J : Finset ℕ := N.primeFactors.filter fun p : ℕ => ¬ (p:ℝ) ≤ L
  have hi : I ⊆ (⌊L⌋₊).primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hj : ∑ p ∈ J, log p / L ≤ 1 := by
    rw [← sum_div,div_le_iff₀ hl0,one_mul]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
      log_natCast_nonneg p)).trans (lsum hN)
  have hje (p : ℕ) (hp : p ∈ J) : log p / p ≤ log p / L :=
    div_le_div_of_nonneg_left (log_natCast_nonneg _) hl0 (le_of_not_ge (mem_filter.mp hp).2)
  have hj' : ∑ p ∈ J, (p:ℝ)⁻¹ ≤ 1 := by
    apply le_trans _ hj
    apply sum_le_sum
    intro p hp
    have hpl : L < p := lt_of_not_ge (mem_filter.mp hp).2
    rw [← one_div]
    exact le_trans (div_le_div_of_nonneg_right (hl.trans (log_le_log hl0 hpl.le))
      (Nat.cast_nonneg _)) (hje p hp)
  have h1 := le_of_abs_le (abs_mertens_one_sub_log_le (show 1 ≤ L by unfold L; linarith))
  have h2 := le_of_abs_le (abs_mertens_two_sub_le hn)
  constructor
  · have h3 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p / p) hi
      (fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
    have h4 := (sum_le_sum hje).trans hj
    rw [← sum_filter_add_sum_filter_not N.primeFactors (fun p => (p:ℝ) ≤ L)]
    change _ ≤ 1+log L + _
    dsimp [I,J] at h3 h4
    linarith only [h1,h3,h4]
  · have h3 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) hi
      (by intros; positivity)
    have h4 := div_le_self (show 0 ≤ 2*mertensOneBound from
      mul_nonneg (by norm_num) mertensOneBound_pos.le) hl
    have h5 := log_le_log (show 0 < log L from zero_lt_one.trans_le hl)
      (show log L ≤ B N by unfold L B; linarith)
    rw [← sum_filter_add_sum_filter_not N.primeFactors (fun p => (p:ℝ) ≤ L)]
    dsimp [I,J,L] at *
    linarith only [h2,h3,h4,h5,hj']

open AnalyticNumberTheory.PrimeDistribution

def cE := exp (meisselMertensConstant + 2*mertensOneBound + 1 + R)
def cW := 3 + 2*mertensOneBound + 2*R

set_option maxHeartbeats 1000000 in
lemma bounds (hN : 0 < N) (he : Even N) (hl : 1 ≤ log (log N)) (hn : 2 ≤ log N)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : N.primeFactors ⊆ P) :
    E N P ≤ B N*cE ∧ W N P ≤ B N*cW ∧ corr N ≤ B N*cE := by
  have hB : 1 ≤ B N := by unfold B; linarith
  have hr : ∑ p ∈ P, T p ≤ R := T_sum.sum_le_tsum _ (fun p _ => T_nn p)
  have hu : ∏ p ∈ P, exp (excess N p) ≤ B N*cE := by
    rw [← exp_sum, cE, ← exp_log (zero_lt_one.trans_le hB),← exp_add,exp_le_exp]
    have h0 : ∑ p ∈ P, 9/(p:ℝ)^2 ≤ R := by
      refine le_trans ?_ hr
      apply sum_le_sum
      intro p _
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_natCast_nonneg _))
    simp only [excess,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    linarith only [(lpart hN hl hn).2,h0]
  refine ⟨?_,?_,?_⟩
  · refine le_trans (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (ep N p)) ?_) hu
    intro p h
    linarith only [(local_bounds hN he (hp p h)).1, Real.add_one_le_exp (excess N p)]
  · have hh (p : ℕ) (h : p ∈ P) : e N p*log p ≤
        (if p ∈ N.primeFactors then log p / p else 0)+T p := by
      have h1 := mul_le_mul_of_nonneg_right (local_bounds hN he (hp p h)).1
        (log_natCast_nonneg p)
      have h2 : 0 ≤ 9/(p:ℝ)^2 := by positivity
      unfold T
      unfold excess at h1
      rw [show log p / p = (p:ℝ)⁻¹ * log p by ring]
      split <;> rename_i hc <;> simp only [hc,↓reduceIte] at h1 <;> linarith
    have ht := sum_le_sum hh
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs] at ht
    have h1 : 0 ≤ 1+2*mertensOneBound + 2*R :=
      by linarith [mertensOneBound_pos,R_nn]
    rw [W,cW]
    simp_rw [mul_assoc (2:ℝ), ← mul_sum]
    linarith only [ht,hr,(lpart hN hl hn).1,le_mul_of_one_le_left h1 hB]
  · rw [← corr_prod hN he hs]
    refine le_trans (prod_le_prod₀ (fun p h => (local_bounds hN he (hp p h)).2.1) ?_) hu
    intro p h
    linarith only [(local_bounds hN he (hp p h)).2.2, Real.add_one_le_exp (excess N p)]

set_option maxHeartbeats 1000000 in
lemma final_est (hN : 0 < N) (he : Even N) (hl : 1 ≤ log (log N)) (hn : 2 ≤ log N)
    {T : ℕ} (ht : 1 ≤ T) :
    |Z N T - log T / S N| ≤ cE*cW * (B N)^2 := by
  have hlim : Tendsto (fun U : ℕ => |Z N T - M N U.primesLE * L T|) atTop
      (𝓝 |Z N T - log T / S N|) := by
    have eq : log T / S N = 1/S N * L T := by
      rw [L,max_eq_left (log_natCast_nonneg _)]
      ring
    rw [eq]
    exact ((lim_M hN he).mul_const (L T) |>.const_sub (Z N T)).abs
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop T] with U hu hu'
  have hsub : N.primeFactors ⊆ U.primesLE := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hN h.2.1).trans hu,h.1⟩
  have hpr (p : ℕ) (hp : p ∈ U.primesLE) := (Nat.mem_primesLE.mp hp).2
  have hb := bounds hN he hl hn hpr hsub
  rw [← F_Z N T U hu']
  refine (approx N hpr (by exact_mod_cast ht : 0 < (T:ℝ))).trans ?_
  exact (mul_le_mul hb.1 hb.2.1 (Wp _ _) ((Ep _ _).trans hb.1)).trans_eq (by ring)

open AnalyticNumberTheory.PrimeDistribution

theorem result : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    S N ≤ C * B N ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
      |Z N T - log T/S N| ≤ C*(B N)^2 := by
  refine ⟨max (c*cE) (cE*cW), lt_of_lt_of_le
    (mul_pos Cfac_prod.2 (show 0 < cE from exp_pos _)) (le_max_left _ _), ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1] with N hN hn hl
  intro he
  have hB : 0 ≤ B N := by
    have : 1 ≤ log (log N) := hl
    unfold B
    linarith
  have hpr (p : ℕ) (hp : p ∈ N.primeFactors) := Nat.prime_of_mem_primeFactors hp
  constructor
  · have hh := (bounds hN he hl hn hpr (Subset.refl _)).2.2
    calc
      S N = c*corr N := by unfold S corr; ring
      _ ≤ c*(B N*cE) := mul_le_mul_of_nonneg_left hh Cfac_prod.2.le
      _ = c*cE*B N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  · intro t ht _
    exact (final_est hN he hl hn ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end
end DenEuler

theorem Conjectures.Goldbach.RoughUniformSelbergDenominator : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      let B := 1 + Real.log (Real.log N)
      S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
        |Z N T - Real.log T / S N| ≤ c * B^2) := by
  exact DenEuler.result
