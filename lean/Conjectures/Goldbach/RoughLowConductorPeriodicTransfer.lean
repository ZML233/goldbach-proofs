import Mathlib
namespace RefTail
open Finset
private lemma subτ (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a*b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨x,y,hx,hy,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩,
      Nat.mem_divisors.mpr ⟨hy,hb⟩⟩,he.symm⟩
  have hh := (card_le_card h).trans card_image_le
  rw [card_product] at hh
  exact_mod_cast hh

private lemma rearr (N k : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^(k+1) * f n) =
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N/a), ((a*b).divisors.card:ℝ)^k * f (a*b) := by
  have hh (n : ℕ) : (n.divisors.card:ℝ)^(k+1)*f n =
      ∑ _d ∈ n.divisors, (n.divisors.card:ℝ)^k * f n := by
    rw [sum_const,nsmul_eq_mul,pow_succ];ring
  simp_rw [hh]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun p _ => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,a⟩ hp
    obtain ⟨hn,ha⟩ := mem_sigma.mp hp
    have ap := Nat.pos_of_mem_divisors ha
    have an := Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.mem_divisors.mp ha).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ap,an.trans (mem_Icc.mp hn).2⟩,
      mem_Icc.mpr ⟨Nat.div_pos an ap,Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨ap,_⟩ := mem_Icc.mp ha
    obtain ⟨bp,bn⟩ := mem_Icc.mp hb
    have p : 0 < a*b := Nat.mul_pos ap bp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨p,by rw [mul_comm];exact (Nat.le_div_iff_mul_le ap).mp bn⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,p.ne'⟩⟩
  · rintro ⟨n,a⟩ hp
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    dsimp at *
    rw [he]
  · rintro ⟨a,b⟩ hp
    have ap := (mem_Icc.mp (mem_sigma.mp hp).1).1
    dsimp at *
    rw [Nat.mul_div_cancel_left _ ap]
  · rintro ⟨n,a⟩ hp
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    dsimp at *
    rw [he]

theorem momentDiv (N k : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^k / n) ≤ (1+Real.log N)^(2^k) := by
  induction k with
  | zero =>
    have H := harmonic_le_one_add_log N
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at H
    simpa [one_div] using H
  | succ k ih =>
    have h := rearr N k (fun n => (n:ℝ)⁻¹)
    simp only [← div_eq_mul_inv] at h
    rw [h,pow_succ 2,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ih 2)
    rw [sq,sum_mul]
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show Icc 1 (N/a) ⊆ Icc 1 N from Icc_subset_Icc_right (Nat.div_le_self _ _))
      (fun i _ _ => by positivity))
    refine sum_le_sum fun b hb => ?_
    rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (subτ a b (Nat.ne_of_gt (mem_Icc.mp ha).1) (Nat.ne_of_gt (mem_Icc.mp hb).1)) k) (by positivity)

theorem moment (N k : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^k) ≤ (N:ℝ)*(1+Real.log N)^(2^k-1) := by
  induction k generalizing N with
  | zero => simp [Nat.card_Icc]
  | succ k ih =>
    have h := rearr N k (fun _ => 1)
    simp only [mul_one] at h
    have e : 2^(k+1)-1 = 2^k+(2^k-1) := by
      rw [pow_succ];have : 0 < 2^k := by positivity
      omega
    rw [h,e,pow_add,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (momentDiv N k hN) (by positivity)) (by positivity))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨ap,an⟩ := mem_Icc.mp ha
    have p : 1 ≤ N/a := Nat.div_pos an ap
    have hp : (0:ℝ) < a := by exact_mod_cast ap
    have hq : (0:ℝ) < ↑(N/a) := by exact_mod_cast p
    calc
      _ ≤ (a.divisors.card:ℝ)^k * ∑ b ∈ Icc 1 (N/a), (b.divisors.card:ℝ)^k := by
        rw [mul_sum]
        refine sum_le_sum fun b hb => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (subτ a b (Nat.ne_of_gt ap)
          (Nat.ne_of_gt (mem_Icc.mp hb).1)) k
      _ ≤ (a.divisors.card:ℝ)^k * ((N:ℝ)/a*(1+Real.log N)^(2^k-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (ih _ p).trans
        have l := Real.log_nonneg (show (1:ℝ) ≤ ↑(N/a) by exact_mod_cast p)
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · apply (le_div_iff₀ hp).mpr
          exact_mod_cast Nat.div_mul_le_self N a
        · exact pow_le_pow_left₀ (by positivity) (add_le_add_right
            (Real.log_le_log hq (by exact_mod_cast Nat.div_le_self N a)) _) _
      _ = _ := by ring
end RefTail
namespace Low
open Finset
noncomputable section
private lemma recover (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s, q := prod_pos (fun q hq => (hs q hq).pos)
    rw [prod_insert hpnot, Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,ih hs]
    ext q; simp

private lemma sum_pf (c : ℕ) (hc : 1 ≤ c) :
    ∏ p ∈ c.primeFactors, (1 + (p:ℝ)⁻¹) ≤ 1 + Real.log c := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hf (s : Finset ℕ) (hs : s ∈ c.primeFactors.powerset) :
      f s ∈ Icc 1 c ∧ (f s).primeFactors = s := by
    have ht := mem_powerset.mp hs
    have hp (p) (h : p ∈ s) := Nat.prime_of_mem_primeFactors (ht h)
    have hpos : 0 < f s := prod_pos fun p h => (hp p h).pos
    exact ⟨mem_Icc.mpr ⟨hpos,Nat.le_of_dvd hc ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans
      (Nat.prod_primeFactors_dvd c))⟩,recover s hp⟩
  have HH := harmonic_le_one_add_log c
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at HH
  rw [Finset.prod_one_add]
  refine le_trans ?_ HH
  have hi : Set.InjOn f ↑c.primeFactors.powerset := by
    intro s hs t ht he
    exact (hf s hs).2.symm.trans ((congrArg Nat.primeFactors he).trans (hf t ht).2)
  trans ∑ i ∈ c.primeFactors.powerset.image f, (i:ℝ)⁻¹
  · rw [sum_image hi]
    simp only [f,Nat.cast_prod,Finset.prod_inv_distrib]
    exact le_rfl
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (hf s hs).1

private lemma telescope (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 2 n, (1 - ((i:ℝ)⁻¹)^2) = ((n:ℝ)+1)/(2*n) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1),ih,Nat.cast_add,Nat.cast_one]
    have h0 : (0:ℝ) < n := by exact_mod_cast h
    field_simp
    ring

lemma phi (c : ℕ) (hc : 1 ≤ c) : (c:ℝ) ≤ 2 * (1 + Real.log c) * c.totient := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hprod : (1:ℝ)/2 ≤ ∏ p ∈ c.primeFactors, (1 - ((p:ℝ)⁻¹)^2) := by
    trans ∏ p ∈ Icc 2 c, (1 - ((p:ℝ)⁻¹)^2)
    · rw [telescope c hc]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2*c)).mpr
      linarith
    · refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ (fun i _ _ => sub_le_self _ (sq_nonneg _))
      · intro i hi
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hi).two_le,
          Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hi)⟩
      · intro i hi
        have h2 : (2:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
        have h0 : 0 < (i:ℝ) := by linarith
        have h1 : (i:ℝ)⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ i))
        nlinarith [inv_nonneg.mpr h0.le]
  have hphi := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors c)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at hphi
  have ht : (c:ℝ) * (1/2) ≤ (c.totient:ℝ) * (1 + Real.log c) := by
    calc
      _ ≤ (c:ℝ) * ∏ p ∈ c.primeFactors, (1 - ((p:ℝ)⁻¹)^2) := mul_le_mul_of_nonneg_left hprod hc0.le
      _ = (c.totient:ℝ) * ∏ p ∈ c.primeFactors, (1+(p:ℝ)⁻¹) := by
        rw [hphi,mul_assoc,← Finset.prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun p _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pf c hc) (by positivity)
  linarith

end
end Low

noncomputable section
namespace Low
open Finset
open scoped Classical
def τ (m : ℕ) := (m.divisors.card : ℝ)
def μ (h : ℕ) := (ArithmeticFunction.moebius h : ℂ)
def S (f : ℕ → ℂ) (x : ℕ) := ∑ t ∈ Icc 1 x, f t
def V (N b d x : ℕ) (f : ℕ → ℂ) :=
  ∑ t ∈ Ico 1 N, if b*t ≤ x ∧ t.Coprime d then f t else 0
def Z (N b d : ℕ) (f : ℕ → ℂ) (lo hi : ℕ) := V N b d hi f - V N b d lo f

lemma mu_le (h : ℕ) : ‖μ h‖ ≤ 1 := by
  rw [μ,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=h))

lemma mob (d t : ℕ) (hd : 0 < d) :
    (∑ h ∈ d.divisors, if h ∣ t then μ h else 0) = if t.Coprime d then 1 else 0 := by
  have he : (d.divisors.filter fun h => h ∣ t) = (Nat.gcd d t).divisors := by
    ext h
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,(Nat.gcd_pos_of_pos_left _ hd).ne'⟩,
      fun h => ⟨⟨h.1.1,hd.ne'⟩,h.1.2⟩⟩
  rw [← sum_filter,he]
  have hh := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta (Nat.gcd d t)
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  unfold μ
  rw [← Int.cast_sum,hh,Nat.gcd_comm]
  simp [Nat.Coprime]

lemma vm (N b d x : ℕ) (hb : 0 < b) (hd : 0 < d) (hx : x < N)
    (f : ℕ → ℂ) (hf : ∀ m n, f (m*n) = f m * f n) :
    V N b d x f = ∑ h ∈ d.divisors, μ h * f h * S f (x/(b*h)) := by
  trans ∑ t ∈ Ico 1 N, ∑ h ∈ d.divisors, if b*t ≤ x ∧ h ∣ t then μ h * f t else 0
  · refine sum_congr rfl fun t _ => ?_
    by_cases ht : b*t ≤ x
    · simp only [ht,true_and]
      have hh := congrArg (fun z => z * f t) (mob d t hd)
      simpa only [sum_mul,ite_mul,zero_mul,one_mul] using hh.symm
    · simp [ht]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp := Nat.pos_of_mem_divisors hh
  rw [← sum_filter,S,mul_sum]
  symm
  refine sum_bij (fun t _ => h*t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
    have hl := (Nat.le_div_iff_mul_le (Nat.mul_pos hb hp)).mp ht'
    rw [Nat.mul_comm t,Nat.mul_assoc] at hl
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp ht,
      ((Nat.le_mul_of_pos_left _ hb).trans hl).trans_lt hx⟩,hl,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp
  · intro t ht
    obtain ⟨ht,hl,k,rfl⟩ := mem_filter.mp ht
    refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at ht),?_⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hb hp),Nat.mul_comm k,Nat.mul_assoc]
    exact hl
  · intro t _
    rw [hf,mul_assoc]

lemma per (r : ℕ) (hr : 0 < r) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hp : ∀ t, f (t+r) = f t) (hz : S f r = 0) (x : ℕ) : ‖S f x‖ ≤ r := by
  have hs (n : ℕ) : S f (n+r) = S f n := by
    induction n with
    | zero => simpa [S] using (show ∑ t ∈ Icc 1 r, f t = 0 from hz)
    | succ n ih =>
      unfold S at *
      rw [Nat.succ_add,sum_Icc_succ_top (by omega : 1 ≤ n+r+1),ih,
        sum_Icc_succ_top (by omega : 1 ≤ n+1), show n+r+1 = n+1+r by omega, hp]
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : r ≤ x
    · rw [← Nat.sub_add_cancel hx,hs]
      exact ih _ (by omega)
    refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => hf t).trans ?_)
    simpa using (show (x:ℝ) ≤ r by exact_mod_cast le_of_not_ge hx)

lemma char (N b d x : ℕ) (hb : 0 < b) (hd : 0 < d) (hx : x < N)
    (r : ℕ) (hr : 0 < r) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hm : ∀ m n, f (m*n) = f m * f n) (hp : ∀ t, f (t+r) = f t) (hz : S f r = 0) :
    ‖V N b d x f‖ ≤ τ d * r := by
  rw [vm N b d x hb hd hx f hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (r:ℝ)) ?_).trans_eq (by simp [τ]))
  intro h _
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (mu_le h) (norm_nonneg _) (hf h))).trans (per r hr f hf hp hz _)
end Low
end
noncomputable section
namespace Low
open Finset
open scoped Classical
lemma tot (d : ℕ) (hd : 0 < d) :
    (d.totient:ℂ) = ∑ h ∈ d.divisors, μ h * ((d:ℂ)/h) := by
  have h := vm (d+1) 1 d d one_pos hd (by omega) (fun _ => 1) (by simp)
  have hleft : V (d+1) 1 d d (fun _ => 1) = (d.totient:ℂ) := by
    rw [V,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.filter_coprime_Ico_eq_totient d 1]
    congr 2
    ext t
    simp only [mem_filter,mem_Ico,one_mul,Nat.coprime_comm (n:=t) (m:=d)]
    constructor <;> rintro ⟨⟨ht,hx⟩,hh⟩ <;> exact ⟨⟨ht,by omega⟩,by grind⟩
  rw [← hleft,h]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_one,one_mul,S,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hi)]

lemma trunc (x m : ℕ) (hm : 0 < m) : ‖((x/m:ℕ):ℂ) - (x:ℂ)/m‖ ≤ 1 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div,← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hm' : (0:ℝ) < m := by positivity
  have ha : ((x/m:ℕ):ℝ) * m ≤ x := by exact_mod_cast Nat.div_mul_le_self x m
  have hb : (x:ℝ) < (((x/m:ℕ):ℝ)+1)*m := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (x/m))
  constructor <;> linarith [(div_lt_iff₀ hm').mpr hb,(le_div_iff₀ hm').mpr ha]

lemma plain (N b d x : ℕ) (hb : 0 < b) (hd : 0 < d) (hx : x < N) :
    ‖V N b d x (fun _ => 1) / (d.totient:ℂ) - (x:ℂ)/(b*d:ℕ)‖ ≤ τ d / d.totient := by
  have hf : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hdiv (a z : ℂ) : a / (d.totient:ℂ) - z = (a - z * d.totient) / d.totient := by field_simp
  rw [hdiv,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [vm N b d x hb hd hx (fun _ => 1) (by simp), tot d hd]
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp [τ]))
  intro h hh
  have hp := Nat.pos_of_mem_divisors hh
  rw [S,sum_const,nsmul_eq_mul,mul_one,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  have eq : (x:ℂ) / (b*d:ℕ) * (μ h * ((d:ℂ)/h)) = μ h * ((x:ℂ)/(b*h:ℕ)) := by
    push_cast
    field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne', show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne', show (h:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  rw [eq,← mul_sub,norm_mul]
  exact mul_le_one₀ (mu_le h) (norm_nonneg _) (trunc x _ (Nat.mul_pos hb hp))

end Low
end
noncomputable section
namespace Low
open Finset
open scoped Classical

def Comb (N : ℕ) (F X : ℕ → ℂ) :=
  F N * X (N-1) + ∑ j ∈ Ico 1 N, (F j - F (j+1)) * X j

def lo (N : ℕ) (m : Bool) (j : ℕ) := if m then N-1-j else 0
def hi (N : ℕ) (m : Bool) (j : ℕ) := if m then N-1 else j
def loc (N : ℕ) (m : Bool) (u : ℕ) := if m then N-u else u
def W (N b d : ℕ) (f : ℕ → ℂ) (m : Bool) (F : ℕ → ℂ) :=
  ∑ t ∈ Ico 1 N, if b*t < N ∧ t.Coprime d then f t * F (loc N m (b*t)) else 0
def X (N b d : ℕ) (f : ℕ → ℂ) (m : Bool) (j : ℕ) :=
  Z N b d f (lo N m j) (hi N m j)

lemma w_eq (N b d : ℕ) (hb : 0 < b) (f : ℕ → ℂ) (m : Bool) (F : ℕ → ℂ) :
    W N b d f m F = Comb N F (X N b d f m) := by
  have hX (j : ℕ) (hj : j < N) : X N b d f m j =
      ∑ t ∈ Ico 1 N, if (b*t < N ∧ t.Coprime d) ∧ loc N m (b*t) ≤ j then f t else 0 := by
    unfold X Z V
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have hp := Nat.mul_pos hb (mem_Ico.mp ht).1
    cases m <;> simp only [lo,hi,loc,Bool.false_eq_true,↓reduceIte] <;>
      split_ifs <;> simp <;> grind
  by_cases hN : N = 0
  · simp [W,Comb,X,Z,V,hN]
  unfold Comb
  rw [hX (N-1) (by omega)]
  rw [sum_congr (s₁:=Ico 1 N) (s₂:=Ico 1 N) (f:=fun j => (F j - F (j+1)) * X N b d f m j)
    (g:=fun j => (F j - F (j+1)) * ∑ t ∈ Ico 1 N, if (b*t < N ∧ t.Coprime d) ∧
    loc N m (b*t) ≤ j then f t else 0) rfl (fun j hj => by rw [hX j (mem_Ico.mp hj).2])]
  simp only [mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  by_cases h : b*t < N ∧ t.Coprime d
  · have hp := Nat.mul_pos hb (mem_Ico.mp ht).1
    have hloc : loc N m (b*t) ∈ Ico 1 N := by
      have := h.1
      cases m <;> simp only [loc,mem_Ico,Bool.false_eq_true,↓reduceIte] <;> omega
    obtain ⟨ha,hh⟩ := mem_Ico.mp hloc
    rw [if_pos h, if_pos (And.intro h (show loc N m (b*t) ≤ N-1 by omega))]
    have eq (j : ℕ) : (if (b*t < N ∧ t.Coprime d) ∧ loc N m (b*t) ≤ j then f t else 0) = (if loc N m (b*t) ≤ j then f t else 0) := by split_ifs <;> tauto
    simp only [eq,mul_ite,mul_zero]
    rw [← sum_filter]
    have he : (Ico 1 N).filter (fun j => loc N m (b*t) ≤ j) = Ico (loc N m (b*t)) N := by
      ext j; simp;omega
    rw [he,← sum_mul]
    have hz : ∑ j ∈ Ico (loc N m (b*t)) N, (F j - F (j+1)) = F (loc N m (b*t)) - F N := by
      rw [← neg_sub (F N),← sum_Ico_sub F hh.le,← sum_neg_distrib]
      simp only [neg_sub]
    rw [hz]
    ring
  · simp [h]

lemma comb_norm (N : ℕ) (hN : 1 ≤ N) (F X : ℕ → ℂ) (K M : ℝ) (hM : 0 ≤ M)
    (hF : ‖F N‖ + (∑ n ∈ Ico 1 N, ‖F (n+1) - F n‖) ≤ K)
    (hX : ∀ j < N, ‖X j‖ ≤ M) : ‖Comb N F X‖ ≤ K*M := by
  refine (norm_add_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hF hM)
  rw [add_mul,sum_mul,norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hX _ (by omega)) (norm_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
  rw [norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (hX _ (mem_Ico.mp hj).2) (norm_nonneg _)

lemma comb_div (N : ℕ) (F X : ℕ → ℂ) (a : ℂ) :
    Comb N F X / a = Comb N F (fun j => X j / a) := by
  simp only [Comb,div_eq_mul_inv,add_mul,sum_mul,mul_assoc]

lemma comb_sub (N : ℕ) (F X Y : ℕ → ℂ) :
    Comb N F X - Comb N F Y = Comb N F (fun j => X j - Y j) := by
  simp only [Comb,mul_sub,sum_sub_distrib]
  ring
end Low
end
noncomputable section
namespace Low
open Finset
open scoped Classical

lemma prefix_plain (N b d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (m : Bool) (j : ℕ) (hj : j < N) :
    ‖X N b d (fun _ => 1) m j / (d.totient:ℂ) - (j:ℂ)/(b*d:ℕ)‖ ≤
      2*τ d / d.totient := by
  have hlo : lo N m j < N := by unfold lo; split <;> omega
  have hhi : hi N m j < N := by unfold hi; split <;> omega
  have he : (hi N m j:ℂ) - (lo N m j:ℂ) = (j:ℂ) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show hi N m j = j + lo N m j by cases m <;> simp [hi,lo] <;> omega)
  unfold X Z
  rw [sub_div]
  have e := (norm_sub_le _ _).trans (add_le_add
    (plain N b d _ hb hd hhi) (plain N b d _ hb hd hlo))
  rw [sub_sub_sub_comm, ← sub_div (hi N m j:ℂ) (lo N m j:ℂ), he,← two_mul] at e
  rw [mul_div_assoc]
  exact e

lemma main_pair (N b d u q : ℕ) (hN : 1 ≤ N) (hb : 0 < b) (hd : 0 < d)
    (hu : 0 < u) (hq : 0 < q) (he : b*d = u*q) (F : ℕ → ℂ) (K : ℝ)
    (hF : ‖F N‖ + (∑ n ∈ Ico 1 N, ‖F (n+1) - F n‖) ≤ K) :
    ‖W N b d (fun _ => 1) true F / (d.totient:ℂ) -
      W N u q (fun _ => 1) false F / (q.totient:ℂ)‖ ≤
      K*(2*τ d/d.totient + 2*τ q/q.totient) := by
  rw [w_eq _ _ _ hb,w_eq _ _ _ hu,comb_div,comb_div,comb_sub]
  apply comb_norm _ hN _ _ _ _ (by unfold τ; positivity) hF
  intro j hj
  have hh := prefix_plain N b d hb hd true j hj
  rw [he] at hh
  have e := (norm_sub_le _ _).trans (add_le_add hh (prefix_plain N u q hu hq false j hj))
  rwa [sub_sub_sub_cancel_right] at e

lemma special (N b d r : ℕ) (hN : 1 ≤ N) (hb : 0 < b) (hd : 0 < d)
    (hr : 0 < r) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hm : ∀ m n, f (m*n) = f m * f n) (hp : ∀ t, f (t+r) = f t) (hz : S f r = 0)
    (F : ℕ → ℂ) (K : ℝ)
    (hF : ‖F N‖ + (∑ n ∈ Ico 1 N, ‖F (n+1) - F n‖) ≤ K) :
    ‖W N b d f true F‖ ≤ K*(2*(τ d*r)) := by
  rw [w_eq _ _ _ hb]
  apply comb_norm _ hN _ _ _ _ (by unfold τ; positivity) hF
  intro j hj
  unfold X Z
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (char N b d _ hb hd (by simp [hi];omega) r hr f hf hm hp hz)
    (char N b d _ hb hd (by simp [lo];omega) r hr f hf hm hp hz))
end Low
end
noncomputable section
namespace Low
open Finset
open scoped Classical
abbrev Family := (r : ℕ) → Fin r → ℕ → ℂ
def Ch (A : ℕ) (χ : Family) : Prop :=
  ∀ r ∈ Icc 2 A, ∀ i : Fin r,
    (∀ n : ℕ, ‖χ r i n‖ ≤ 1) ∧ (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
    (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧ S (χ r i) r = 0

def R (N A b d : ℕ) (χ : Family) (F : ℕ → ℂ) :=
  ∑ r ∈ d.divisors.filter (fun r => 2 ≤ r ∧ r ≤ A),
    ∑ i : Fin r, ‖W N b (d/r) (χ r i) true F‖

def LL (N : ℕ) := 1 + Real.log N

lemma tt (x : ℕ) : 0 ≤ τ x := by unfold τ; positivity
lemma tt1 {x : ℕ} (hx : 0 < x) : 1 ≤ τ x := by
  have h : 0 < x.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hx.ne'⟩⟩
  unfold τ
  exact_mod_cast h
lemma tt_mono {x y : ℕ} (h : x ∣ y) (hy : 0 < y) : τ x ≤ τ y := by
  unfold τ
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hy.ne' h)

lemma r_bound {N A b d : ℕ} (hN : 1 ≤ N) (hA : 1 ≤ A) (hb : 0 < b) (hd : 0 < d)
    {χ : Family} (hc : Ch A χ) (F : ℕ → ℂ) (K : ℝ) (hk : 0 ≤ K)
    (hF : ‖F N‖ + (∑ n ∈ Ico 1 N, ‖F (n+1) - F n‖) ≤ K) :
    K * (2*τ d) + R N A b d χ F ≤ K * (2 * (A:ℝ)^2 * (τ d)^2) := by
  let I := d.divisors.filter (fun r => 2 ≤ r ∧ r ≤ A)
  let M := K*(2*(τ d * A)) * A
  have ht := tt d
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : insert 1 I ⊆ d.divisors := by
    exact insert_subset (Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩) (filter_subset _ _)
  trans ∑ _i ∈ insert 1 I, M
  · rw [sum_insert (by simp [I])]
    apply add_le_add
    · have h1 : (1:ℝ) ≤ A := by exact_mod_cast hA
      unfold M
      calc
        _ = K*(2*(τ d * 1)) * 1 := by ring
        _ ≤ _ := by gcongr
    · apply sum_le_sum
      intro r hr
      obtain ⟨hr,hra⟩ := mem_filter.mp hr
      have hrp := Nat.pos_of_mem_divisors hr
      have hrd := Nat.dvd_of_mem_divisors hr
      have hp := Nat.div_pos (Nat.le_of_dvd hd hrd) hrp
      have hle := tt_mono (Nat.div_dvd_of_dvd hrd) hd
      have hh : (r:ℝ) ≤ A := by exact_mod_cast hra.2
      have hnn := tt (d/r)
      calc
        _ ≤ ∑ _i : Fin r, K*(2*(τ (d/r)*r)) := by
          refine sum_le_sum fun i _ => ?_
          obtain ⟨h1,h2,h3,h4⟩ := hc r (mem_Icc.mpr hra) i
          exact special N b _ r hN hb hp hrp _ h1 h2 h3 h4 F K hF
        _ = K*(2*(τ (d/r)*r))*r := by simp [mul_comm]
        _ ≤ M := by unfold M; gcongr
  · refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hm)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    unfold M τ
    exact le_of_eq (by ring)

lemma inv_phi {N d : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    1 / (d.totient:ℝ) ≤ 2 * LL N / d := by
  have hp := Nat.totient_pos.mpr hd
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (phi d hd).trans
  unfold LL
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hn)))
    (by norm_num)) (by positivity)

def E (N A u q : ℕ) : ℝ :=
  4 * LL N * ((A:ℝ)^3 * (τ u ^4/u) * τ q ^2 + τ u ^2 * (τ q ^4/q))

lemma e_nonneg {N : ℕ} (hN : 1 ≤ N) (A u q : ℕ) : 0 ≤ E N A u q := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  unfold E LL
  positivity

set_option maxHeartbeats 1600000 in
lemma price {N A u q a d : ℕ} (hu : 0 < u) (hun : u ≤ N) (hq : 0 < q) (hqn : q ≤ N)
    (ha : 0 < a) (haA : a ≤ A) (hd : 0 < d) (he : a*d = u) :
    τ q ^2 * (τ u^2*(2*(A:ℝ)^2*τ d^2) / d.totient + τ u^2*(2*τ q)/q.totient)
      ≤ E N A u q := by
  have hdu : d ∣ u := ⟨a,by rw [Nat.mul_comm,he]⟩
  have hdN := (Nat.le_of_dvd hu hdu).trans hun
  have htd := tt_mono hdu hu
  have htq := tt1 hq
  have htd0 := tt d
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (hu.trans_le hun))
  have hL : 0 ≤ LL N := by unfold LL; positivity
  have hA : 1/(d.totient:ℝ) ≤ 2 * LL N * A / u := by
    apply (inv_phi hd hdN).trans
    rw [← he, Nat.cast_mul]
    have hle : (a:ℝ) ≤ A := by exact_mod_cast haA
    field_simp
    gcongr
  have heq := inv_phi hq hqn
  rw [div_eq_mul_one_div _ (d.totient:ℝ),div_eq_mul_one_div _ (q.totient:ℝ)]
  trans τ q ^2 * (τ u^2*(2*(A:ℝ)^2*τ u^2) * (2*LL N*A/u) + τ u^2*(2*τ q^2)*(2*LL N/q))
  · have h2 : τ q ≤ τ q^2 := by nlinarith
    gcongr
  · unfold E
    exact le_of_eq (by ring)
end Low
end
noncomputable section
namespace Low
open Finset
open scoped Classical

lemma sum_bound (N U Q A : ℕ) (hU : U ∈ Icc 1 N) (hQ : Q ∈ Icc 1 N) :
    ∑ u ∈ Icc 1 U, ∑ q ∈ Icc 1 Q, E N A u q ≤
    4 * ((Q:ℝ)*(A:ℝ)^3 + U) * (LL N)^25 := by
  obtain ⟨hu,hun⟩ := mem_Icc.mp hU
  obtain ⟨hq,hqn⟩ := mem_Icc.mp hQ
  have hl : 1 ≤ LL N := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast (hu.trans hun) : 1 ≤ (N:ℝ)))
  have ht (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
      (∑ x ∈ Icc 1 n, τ x ^2) ≤ n * LL N ^3 := by
    refine (RefTail.moment n 2 hn).trans ?_
    have h1 := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hnN))) 3) (by positivity)
  have hd (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
      (∑ x ∈ Icc 1 n, τ x ^4 / x) ≤ LL N ^16 := by
    refine (RefTail.momentDiv n 4 hn).trans ?_
    have h1 := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hnN))) 16
  unfold E
  simp only [← mul_sum,sum_add_distrib,← sum_mul]
  trans 4 * LL N * ((A:ℝ)^3 * LL N^16 * (Q * LL N^3) + (U * LL N^3) * LL N^16)
  · have hq2 := ht Q hq hqn
    have hu2 := ht U hu hun
    have hq4 := hd Q hq hqn
    have hu4 := hd U hu hun
    gcongr
  · rw [show 4 * LL N * ((A:ℝ)^3 * LL N^16 * (Q * LL N^3) + (U * LL N^3) * LL N^16) =
        4 * ((Q:ℝ)*(A:ℝ)^3 + U) * (LL N)^20 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by positivity)

set_option maxHeartbeats 1600000 in
lemma local_bound (N A u q a d : ℕ) (hN : 1 ≤ N) (hA : 1 ≤ A) (hu : 0 < u) (hun : u ≤ N)
    (hq : 0 < q) (hqn : q ≤ N) (ha : 0 < a) (haA : a ≤ A) (hd : 0 < d) (he : a*d = u)
    (χ : Family) (hc : Ch A χ) (F : ℕ → ℂ)
    (hF : ‖F N‖ + (∑ n ∈ Ico 1 N, ‖F (n+1) - F n‖) ≤ τ u ^ 2) :
    τ q^2 * (‖W N (a*q) d (fun _ => 1) true F / (d.totient:ℂ) -
      W N u q (fun _ => 1) false F / (q.totient:ℂ)‖ +
      R N A (a*q) d χ F / d.totient) ≤ E N A u q := by
  have hp := main_pair N (a*q) d u q hN (Nat.mul_pos ha hq) hd hu hq
    (by rw [← he];ring) F _ hF
  have hr := r_bound hN hA (Nat.mul_pos ha hq) hd hc F _ (sq_nonneg _) hF
  apply le_trans _ (price hu hun hq hqn ha haA hd he)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (add_le_add hp le_rfl).trans
  have ht := div_le_div_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) d.totient)
  rw [add_div] at ht
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,add_right_comm]
  exact add_le_add ht le_rfl
end Low
end
set_option maxHeartbeats 1700000 in

theorem Conjectures.Goldbach.RoughLowConductorPeriodicTransfer : (by
  classical
  exact
    let τ := fun m : ℕ => (m.divisors.card : ℝ)
    ∀ N Q U A : ℕ, 2 ≤ N → Q ∈ Finset.Icc 1 N →
      U ∈ Finset.Icc 1 N → A ∈ Finset.Icc 1 N →
    ∀ (χ : (r : ℕ) → Fin r → ℕ → ℂ) (F : ℕ → ℕ → ℂ),
      (∀ r ∈ Finset.Icc 2 A, ∀ i : Fin r,
        (∀ n : ℕ, ‖χ r i n‖ ≤ 1) ∧
        (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
        (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
        (∑ j ∈ Finset.Icc 1 r, χ r i j) = 0) →
      (∀ u ∈ Finset.Icc 1 U, ∀ j ∈ Finset.Icc 1 N,
        ‖F u j‖ + (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2) →
    let I := Finset.Ico 1 N
    let a := fun u : ℕ => Nat.gcd N u
    let v := fun u : ℕ => u / a u
    let T := fun (u q d : ℕ) (f : ℕ → ℂ) =>
      ∑ t ∈ I, if a u * q * t < N ∧ t.Coprime d then
        f t * F u (N - a u * q * t) else 0
    let P := fun u q : ℕ =>
      T u q (v u) (fun _ => 1) / ((v u).totient : ℂ)
    let C := fun u q : ℕ =>
      (∑ k ∈ I, if u*k < N ∧ k.Coprime q then F u (u*k) else 0) /
        (q.totient : ℂ)
    let D := fun u q : ℕ =>
      (∑ r ∈ (v u).divisors.filter (fun r : ℕ => 2 ≤ r ∧ r ≤ A),
        ∑ i : Fin r, ‖T u q (v u / r) (χ r i)‖) / ((v u).totient : ℝ)
    (∑ u ∈ (Finset.Icc 1 U).filter (fun u : ℕ => a u ≤ A),
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => u.Coprime q),
        τ q ^ 2 * (‖P u q - C u q‖ + D u q)) ≤
      4 * ((Q : ℝ) * (A : ℝ)^3 + U) * (1 + Real.log N)^25) := by
  intro τ N Q U A hN hQ hU hA χ F hχ hF I a v T P C D
  have hn : 1 ≤ N := by omega
  refine le_trans ?_ (Low.sum_bound N U Q A hU hQ)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun u : ℕ => a u ≤ A) (Finset.Icc 1 U))
    (fun u _ _ => Finset.sum_nonneg fun q _ => Low.e_nonneg hn A u q))
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hu
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun q : ℕ => u.Coprime q) (Finset.Icc 1 Q))
    (fun q _ _ => Low.e_nonneg hn A u q))
  refine Finset.sum_le_sum fun q hq => ?_
  have hp := (Finset.mem_Icc.mp hu).1
  have hqq := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hap : 0 < a u := Nat.gcd_pos_of_pos_right _ hp
  have hd : a u ∣ u := Nat.gcd_dvd_right _ _
  have he : a u * v u = u := Nat.mul_div_cancel' hd
  have hv : 0 < v u := Nat.div_pos (Nat.le_of_dvd hp hd) hap
  have h := Low.local_bound N A u q (a u) (v u) hn (Finset.mem_Icc.mp hA).1 hp
    ((Finset.mem_Icc.mp hu).2.trans (Finset.mem_Icc.mp hU).2) hqq.1
    (hqq.2.trans (Finset.mem_Icc.mp hQ).2) hap ha hv he χ hχ (F u)
    (hF u hu N (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))
  unfold Low.R at h
  simp only [Low.W,Low.loc,Bool.false_eq_true,↓reduceIte,one_mul] at h
  simp only [P,C,D,T,I,one_mul]
  exact h
