import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAllSpectral.PartB01
import Conjectures.Goldbach.ZwsAllSpectral.PartA01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- BonfNormalize -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
lemma normal (h : Uniform N m q z c) (hm : 0 < m)
    (hd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : m.Coprime (J ++ I).prod) (hs : (J.map g).sum ≤ 1) (k : ℕ) :
    |prob N J * mass N m q z I J k - prob N (J ++ I) * ((N:ℝ)/6/m.totient * main k J)| ≤
      prob N (J ++ I) * (√N * rate I J k m c) := by
  have hj : ∀ p ∈ J, 3 ≤ p := fun p ht => (hp p (List.mem_append_left _ ht)).2.1
  have hi : ∀ p ∈ I, 3 ≤ p := fun p ht => (hp p (List.mem_append_right _ ht)).2.1
  have hh := prob_range (N:=N) (List.nodup_append.mp hd).1 hj
  have h₁ := hh.2.2.le.trans hh.1
  have h₂ := (prob_range (N:=N) (List.nodup_append.mp hd).2.1 hi).1
  have hv := mix_bound h hm hd hp hc hs k
  have hr : 0 ≤ rate I J k m c :=
    rate_nonneg hj (by linarith only [h.pos,log_natCast_nonneg I.prod]) k
  rw [prob_mul N hd,mul_assoc (prob N J),←mul_assoc (prob N I),←mul_sub,abs_mul,
    abs_of_nonneg h₁,mul_assoc (prob N J)]
  apply mul_le_mul_of_nonneg_left _ h₁
  rw [mul_assoc (v I)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sqrt_nonneg _) hr))
set_option maxHeartbeats 1200000 in
lemma balance (hn : 0 < N) (z a x t : ℝ) :
    B .first N z * a * (x + rho N * t) =
    V N z * a * ((N:ℝ)/6*x + √N*t) := by
  have hh := gross_eq hn z
  unfold B at *
  linear_combination a*t*hh
set_option maxHeartbeats 1200000 in
lemma prefix_comparison (N : ℕ) (F : Frame z P) (hi : P = K ++ (J ++ I)) :
    prob N (J ++ I) ≤ v J * (V N z * (v I/v P)) := by
  have h := init_segment N F.nodup (fun p h => ((F.exact_mask p).mp h).2.1) hi
  rw [F.full,v_mul] at h
  have h₀ := F.positive
  field_simp
  linarith only [h]
set_option maxHeartbeats 1200000 in
lemma expand_upper (hn : 0 < N) (F : Frame z P) (hi : P = K ++ (J ++ I))
    (hj : 0 < v J) (x t r : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (h : v J * r ≤ prob N (J ++ I) * ((N:ℝ)/6*x+√N*t)) :
    r ≤ B .first N z * (v I/v P) * (x + rho N * t) := by
  rw [balance hn]
  apply le_of_mul_le_mul_left _ hj
  rw [←mul_assoc (v J)]
  exact h.trans (mul_le_mul_of_nonneg_right (prefix_comparison N F hi) (by positivity))
set_option maxHeartbeats 1200000 in
lemma expand_lower (hn : 0 < N) (F : Frame z P) (hi : P = J ++ I)
    (hj : 0 < v J) (hi' : 0 < v I) (x t r : ℝ)
    (h : prob N (J ++ I)*((N:ℝ)/6*x-√N*t) ≤ v J*r) :
    B .first N z * (v I/v P) * (x - rho N * (t+0.5/v I)) ≤ r - 0.5*√N := by
  rw [sub_eq_add_neg,←mul_neg,balance hn,hi,v_mul]
  have he : V N z = prob N (J ++ I) := by rw [←F.full,hi]
  have h₀ := F.minimal N
  rw [hi,v_mul] at h₀
  rw [←he] at h
  apply le_of_mul_le_mul_left _ hj
  have ha : v J * (V N z * (v I/(v J*v I)) *
      ((N:ℝ)/6*x+√N * -(t+0.5/v I))) =
      V N z*((N:ℝ)/6*x-√N*t) - (V N z/v I) * (0.5*√N) := by
    field_simp
    ring
  rw [ha,mul_sub (v J)]
  exact sub_le_sub h (mul_le_mul_of_nonneg_right ((le_div_iff₀ hi').mpr h₀) (by positivity))
end Mixed
end Wide
end ChenLoghat
end
end

/- Bonferroni -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
theorem marked (hk : k=0 ∨ k=2) (F : Frame z P) (hi : P = K ++ (J ++ I))
    (hs : (J.map g).sum ≤ 1) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hp : q.Prime) (hq : 11 ≤ q) (hzq : z < q) (ha : log q ≤ log N/2)
    (he : m=q ∨ m=q^2) :
    hS N z m ≤ B .first N z * (v I/v P) *
      (main k J / (m.totient:ℝ) + rho N * rate I J k m (-0.37)) := by
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  have hn := start_size hL
  have hn' : 0 < N := by omega
  have hsub : J ++ I ⊆ P := by rw [hi]; exact List.subset_append_right _ _
  have hd : (J ++ I).Nodup := by
    have := F.nodup; rw [hi] at this; exact (List.nodup_append.mp this).2.1
  have hi' : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z :=
    fun p h => (F.exact_mask p).mp (hsub h)
  have hJ : ∀ p ∈ J, 3 ≤ p := fun p h => (hi' p (List.mem_append_left _ h)).2.1
  have hI : ∀ p ∈ I, 3 ≤ p := fun p h => (hi' p (List.mem_append_right _ h)).2.1
  have hv := F.positive
  have hv' := (prob_range (N:=N) (List.nodup_append.mp hd).2.1 hI).2.2
  have hvJ := (prob_range (N:=N) (List.nodup_append.mp hd).1 hJ).2.2
  have hx := main_nonneg k hJ hs
  have hr := rate_nonneg (I:=I) (m:=m) (c:=(-0.37)) hJ (by
    rw [←sub_eq_add_neg]; exact factor_pos hm _) k
  by_cases hu : N.Coprime m
  · have hcp : q.Coprime (J ++ I).prod := by
      apply list_coprime
      intro p hh
      obtain ⟨hpr,_,hb⟩ := hi' p hh
      exact hp.coprime_iff_not_dvd.mpr (fun h => (hb.trans_lt hzq).not_ge
        (Nat.cast_le.mpr (Nat.le_of_dvd hpr.pos h)))
    have hc : m.Coprime (J ++ I).prod := by
      rcases he with e|e <;> rw [e]
      · exact hcp
      · exact hcp.pow_left 2
    have hdiv : q ∣ m := by rcases he with e|e <;> simp [e]
    have h₀ := unused_marked hL hz hp hq ha he hu
    have h₁ := (abs_le.mp (normal h₀ (by omega) hd hi' hc hs k)).2
    apply (prime_upper hdiv F hsub).trans
    apply expand_upper hn' F hi hvJ _ _ _ (by positivity) hr
    have htop := sandwich (N:=N) (m:=m) (q:=q) (z:=z) (I:=I) hJ (List.nodup_append.mp hd).1
    have hh : v J * tower N m q z (J ++ I) ≤ prob N J * mass N m q z I J k := by
      rcases hk with rfl|rfl
      · exact htop.2.2.1
      · exact htop.1
    apply hh.trans
    rw [show (N:ℝ)/6 * (main k J / m.totient) = (N:ℝ)/6/m.totient * main k J by ring]
    linarith only [h₁]
  · rw [hS_inactive hu]
    have hB := (B_pos (by omega : 4 ≤ N) .first z).le
    have hρ : 0 ≤ rho N := by unfold rho; positivity
    positivity
set_option maxHeartbeats 1200000 in
theorem plain (hk : k=1 ∨ k=3) (F : Frame z P) (hi : P = J ++ I)
    (hs : (J.map g).sum ≤ 1) (he : Even N) (hl : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    B .first N z * (v I/v P) * (main k J - rho N * (rate I J k 1 0.074 + 0.5/v I)) ≤
      hS N z 1 := by
  have hn := start_size hl
  have hn' : 0 < N := by omega
  have hd : (J ++ I).Nodup := hi ▸ F.nodup
  have hi' : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z := by
    rw [←hi]; exact fun p => (F.exact_mask p).mp
  have hJ : ∀ p ∈ J, 3 ≤ p := fun p h => (hi' p (List.mem_append_left _ h)).2.1
  have hI : ∀ p ∈ I, 3 ≤ p := fun p h => (hi' p (List.mem_append_right _ h)).2.1
  have hvI := (prob_range (N:=N) (List.nodup_append.mp hd).2.1 hI).2.2
  have hvJ := (prob_range (N:=N) (List.nodup_append.mp hd).1 hJ).2.2
  have ht := (abs_le.mp (normal (unused_plain hl hz) (by decide) hd hi'
    (Nat.coprime_one_left _) hs k)).1
  norm_num only [Nat.totient_one,Nat.cast_one,div_one] at ht
  apply le_trans _ (lower_half F he hn hl)
  apply expand_lower hn' F hi hvJ hvI
  have htop := sandwich (N:=N) (m:=1) (q:=1) (z:=z) (I:=I) hJ (List.nodup_append.mp hd).1
  have hh : prob N J * mass N 1 1 z I J k ≤ v J * tower N 1 1 z (J ++ I) := by
    rcases hk with rfl|rfl
    · exact htop.2.2.2
    · exact htop.2.1
  rw [hi]
  exact le_trans (by linarith only [ht]) hh
end Mixed
end Wide
end ChenLoghat
end
end

/- LoghatFits -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
variable {P K : List ℕ} {t : Line} {k : ℕ}
set_option maxHeartbeats 1200000 in
theorem Fits.pays (hf : Fits t P I J k) (hk : k = 0 ∨ k = 2)
    (F : Frame z P) (hi : P = K ++ (J ++ I)) (hs : (J.map g).sum ≤ 1) :
    t.pays z := by
  intro N q m hL hz hp hq hzq ha he
  apply (Mixed.marked hk F hi hs hL hz hp hq hzq ha he).trans
  have hB := B_pos (le_trans (by decide) (start_size hL)) .first z
  rw [mul_assoc (B .first N z)]
  apply mul_le_mul_of_nonneg_left _ hB.le
  rw [mul_add,←mul_div_assoc,mul_left_comm (v I/v P) (rho N)]
  exact add_le_add (div_le_div_of_nonneg_right hf.1 (by positivity))
    (mul_le_mul_of_nonneg_left (hf.2 _) (by unfold rho; positivity))
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatWheel52 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def z52 := exp (52/16)
set_option maxHeartbeats 1200000 in
def wheel52 : Wheel := ⟨[23,19,17,13,11,7,5,3],1785,(fun | 0 => 1785 | 1 => 1870 | 2 => 1980 | 3 => 2112 | 4 => 2304 | 5 => 2560 | 6 => 3072 | 7 => 4096 | _ => 8192),
  26,36000⟩
set_option maxHeartbeats 1200000 in
theorem z52_range : 25 ≤ z52 ∧ z52 < 26 := by
  have a := Finite.log_bound (a:=52) (b:=16) (x:=25) (by decide) (by decide) (by decide +kernel)
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<25)).mp (by linarith only [a])
  · simpa only [z52,Nat.cast_ofNat] using Rough.upper_exp (j:=52) (L:=26) (by norm_num)
set_option maxHeartbeats 1200000 in
lemma good52 : wheel52.Good z52 := by
  obtain ⟨a,b⟩ := z52_range
  refine ⟨⟨by linarith,by decide,?_⟩,by decide,by decide,by norm_num [wheel52];exact ⟨a,b⟩,
    by decide,?_⟩
  · intro p
    change p ∈ [23,19,17,13,11,7,5,3] ↔ _
    constructor
    · intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rintro ⟨hp,hl,hu⟩
      have hu' : p < 26 := by exact_mod_cast hu.trans_lt b
      interval_cases p <;> norm_num at *
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => norm_num [wheel52,ratio,Wheel.picked,v,g]
    | k+8 =>
      have e : ([23,19,17,13,11,7,5,3]:List ℕ).drop (k+8) = [] :=
        List.drop_eq_nil_of_le (by simp)
      norm_num [wheel52,ratio,Wheel.picked,e,v,g]
set_option maxHeartbeats 1200000 in
theorem density52 (N : ℕ) : 1785/8192 ≤ V N z52 := by
  rw [show (1785:ℝ)/8192 = v wheel52.primes by norm_num [wheel52,v,g]]
  exact good52.frame.minimal N
set_option maxHeartbeats 1200000 in
theorem below52 (hl : 26 ≤ log N) : z52 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 1200000 in
private lemma correction52 (m : ℕ) (hm : m = 1) :
    v [7,5,3] / v wheel52.primes *
      (Mixed.rate [7,5,3] [23,19,17,13,11] 3 m 0.074 + 0.5 / v [7,5,3]) ≤ 858 := by
  subst m
  have h₁ := Finite.log_bound (a:=46540) (b:=10000) (x:=105) (by decide) (by decide) (by decide +kernel)
  have h₂ := Finite.log_bound (a:=23980) (b:=10000) (x:=11) (by decide) (by decide) (by decide +kernel)
  have h₃ := Finite.log_bound (a:=25650) (b:=10000) (x:=13) (by decide) (by decide) (by decide +kernel)
  have h₄ := Finite.log_bound (a:=28333) (b:=10000) (x:=17) (by decide) (by decide) (by decide +kernel)
  have h₅ := Finite.log_bound (a:=29445) (b:=10000) (x:=19) (by decide) (by decide) (by decide +kernel)
  have h₆ := Finite.log_bound (a:=31355) (b:=10000) (x:=23) (by decide) (by decide) (by decide +kernel)
  norm_num [wheel52,v,g,Mixed.rate,Mixed.alpha,Mixed.beta,Mixed.poly,Mixed.disc] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
set_option maxHeartbeats 1200000 in
theorem gross52 (he : Even N) (hl : 26 ≤ log N) :
    B .first N z52 * (0.99985 - rho N * 858) ≤ hS N z52 1 := by
  have h := Mixed.plain (k:=3) (I:=[7,5,3]) (J:=[23,19,17,13,11]) (by decide)
    good52.frame rfl (by norm_num [g]) he (by linarith only [hl]) (below52 hl)
  apply le_trans _ h
  rw [mul_assoc (B .first N z52)]
  refine mul_le_mul_of_nonneg_left ?_ (B_pos (le_trans (by decide)
    (start_size (by linarith only [hl] : 21 ≤ log N))) _ _).le
  rw [mul_sub,mul_left_comm (v _ / _) (rho N)]
  apply sub_le_sub
  · norm_num [wheel52,v,g,Mixed.main,Mixed.poly]
  · exact mul_le_mul_of_nonneg_left (correction52 1 rfl) (by unfold rho; positivity)
end Wide
end ChenLoghat
end
end

/- LoghatWheel50 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
set_option maxHeartbeats 1200000 in
def z50 := exp (50/16)
set_option maxHeartbeats 1200000 in
def wheel50 : Wheel := ⟨[19,17,13,11,7,5,3],935,(fun | 0 => 935 | 1 => 990 | 2 => 1056 | 3 => 1152 | 4 => 1280 | 5 => 1536 | 6 => 2048 | _ => 4096),
  23,36000⟩
set_option maxHeartbeats 1200000 in
theorem z50_range : 22 ≤ z50 ∧ z50 < 23 := by
  have a := Finite.log_bound (a:=50) (b:=16) (x:=22) (by decide) (by decide) (by decide +kernel)
  have b := Mark.log_lower (x:=(23:ℝ)) (by norm_num) 145
  constructor
  · norm_num at a
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<22)).mp (by linarith only [a])
  · rw [z50,←lt_log_iff_exp_lt (by norm_num)]
    norm_num at b
    linarith only [b]
set_option maxHeartbeats 1200000 in
lemma good50 : wheel50.Good z50 := by
  obtain ⟨a,b⟩ := z50_range
  refine ⟨⟨by linarith,by decide,?_⟩,by decide,by decide,by norm_num [wheel50];exact ⟨a,b⟩,
    by decide,?_⟩
  · intro p
    change p ∈ [19,17,13,11,7,5,3] ↔ _
    constructor
    · intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> linarith
    · rintro ⟨hp,hl,hu⟩
      have hu' : p < 23 := by exact_mod_cast hu.trans_lt b
      interval_cases p <;> norm_num at *
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [wheel50,ratio,Wheel.picked,v,g]
    | k+7 =>
      have e : ([19,17,13,11,7,5,3]:List ℕ).drop (k+7) = [] :=
        List.drop_eq_nil_of_le (by simp)
      norm_num [wheel50,ratio,Wheel.picked,e,v,g]
set_option maxHeartbeats 1200000 in
theorem density50 (N : ℕ) : 935/4096 ≤ V N z50 := by
  rw [show (935:ℝ)/4096 = v wheel50.primes by norm_num [wheel50,v,g]]
  exact good50.frame.minimal N
set_option maxHeartbeats 1200000 in
theorem below50 (hl : 25 ≤ log N) : z50 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 1200000 in
private lemma correction50 (m : ℕ) (hm : m = 1) :
    v [7,5,3] / v wheel50.primes *
      (Mixed.rate [7,5,3] [19,17,13,11] 3 m 0.074 + 0.5 / v [7,5,3]) ≤ 427 := by
  subst m
  have h₁ := Finite.log_bound (a:=46540) (b:=10000) (x:=105) (by decide) (by decide) (by decide +kernel)
  have h₂ := Finite.log_bound (a:=23980) (b:=10000) (x:=11) (by decide) (by decide) (by decide +kernel)
  have h₃ := Finite.log_bound (a:=25650) (b:=10000) (x:=13) (by decide) (by decide) (by decide +kernel)
  have h₄ := Finite.log_bound (a:=28333) (b:=10000) (x:=17) (by decide) (by decide) (by decide +kernel)
  have h₅ := Finite.log_bound (a:=29445) (b:=10000) (x:=19) (by decide) (by decide) (by decide +kernel)
  norm_num [wheel50,v,g,Mixed.rate,Mixed.alpha,Mixed.beta,Mixed.poly,Mixed.disc] at *
  linarith only [h₁,h₂,h₃,h₄,h₅]
set_option maxHeartbeats 1200000 in
theorem gross50 (he : Even N) (hl : 25 ≤ log N) :
    B .first N z50 * (0.99996 - rho N * 427) ≤ hS N z50 1 := by
  have h := Mixed.plain (k:=3) (I:=[7,5,3]) (J:=[19,17,13,11]) (by decide)
    good50.frame rfl (by norm_num [g]) he (by linarith only [hl]) (below50 hl)
  apply le_trans _ h
  rw [mul_assoc (B .first N z50)]
  refine mul_le_mul_of_nonneg_left ?_ (B_pos (le_trans (by decide)
    (start_size (by linarith only [hl] : 21 ≤ log N))) _ _).le
  rw [mul_sub,mul_left_comm (v _ / _) (rho N)]
  apply sub_le_sub
  · norm_num [wheel50,v,g,Mixed.main,Mixed.poly]
  · exact mul_le_mul_of_nonneg_left (correction50 1 rfl) (by unfold rho; positivity)
end Wide
end ChenLoghat
end
end

/- LoghatPlan28 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
set_option maxHeartbeats 1200000 in
theorem good28 : Good plan28 z47 := by
  refine ⟨by decide,z47_range.2,?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_0.pays (K:=[17, 13]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_1.pays (K:=[17]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_2.pays (K:=[]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_3.pays (K:=[17, 13, 11, 7]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_4.pays (K:=[17]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_5.pays (K:=[]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_6.pays (K:=[17, 13, 11]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | j+7 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits28_7.pays (K:=[]) (by decide) good47.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatTable29 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def plan29 : Allowance.Plan := ⟨23,fun
  | 0 => ⟨12412121214,84992511089,206626286389⟩
  | 1 => ⟨11529887108,134627245254,417293704406⟩
  | 2 => ⟨10982293525,201383174238,731621184132⟩
  | 3 => ⟨16427807488,30115456686,16483929187⟩
  | 4 => ⟨11316934048,152250364351,548992603999⟩
  | 5 => ⟨10649554369,239208745527,1022057346227⟩
  | 6 => ⟨10113368985,350970551445,1668022700712⟩
  | _ => ⟨13689839574,50192427809,76294859315⟩⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_0 : List Term :=
  [⟨23,6,313550,459698591,2768490864768⟩,
  ⟨29,6,336730,361191750,2849845838593⟩,
  ⟨31,6,343399,337112300,2873252064669⟩,
  ⟨37,6,361092,280926917,2935349284336⟩,
  ⟨41,6,371358,252834225,2971379921148⟩,
  ⟨43,6,376121,240794500,2988096648513⟩,
  ⟨47,6,385015,219855848,3019311969358⟩,
  ⟨53,6,397030,194487866,3061481081115⟩,
  ⟨59,6,407754,174368431,3099119163052⟩,
  ⟨61,6,411088,168556150,3110820521237⟩,
  ⟨67,6,420470,153232864,3143748578373⟩,
  ⟨71,6,426268,144476700,3164097850946⟩,
  ⟨73,6,429046,140463459,3173847812865⟩,
  ⟨79,6,436945,129658577,3201570976724⟩,
  ⟨83,6,441885,123333769,3218908921965⟩,
  ⟨89,6,448864,114924648,3243403156751⟩,
  ⟨97,6,457472,105347594,3273614701819⟩,
  ⟨101,6,461513,101133690,3287797421803⟩,
  ⟨103,6,463473,99150677,3294676444611⟩,
  ⟨107,6,467283,95409142,3308048422621⟩,
  ⟨109,6,469135,93642306,3314548397234⟩,
  ⟨113,6,472739,90297938,3327197375908⟩,
  ⟨127,5,484419,84520273,2180829959222⟩,
  ⟨131,5,487520,81919649,2188247822421⟩,
  ⟨137,5,491999,78305547,2198961982133⟩,
  ⟨139,5,493448,77170684,2202428116856⟩,
  ⟨149,5,500395,71956449,2219045948407⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_0 : Allowance.Span plan29 false 23 151 4474770544 79618121247448 :=
  Allowance.paid (xs:=terms29_0) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_1 : List Term :=
  [⟨151,5,501728,70997030,2222234600985⟩,
  ⟨157,5,505625,68266375,2231556565798⟩,
  ⟨163,5,509376,65737990,2240529285843⟩,
  ⟨167,5,511800,64153942,2246327705835⟩,
  ⟨173,2,515330,63850544,1769409095933⟩,
  ⟨179,2,518739,61698279,1776274248343⟩,
  ⟨181,2,519850,61012742,1778511615409⟩,
  ⟨191,4,525228,59562811,1348654147673⟩,
  ⟨193,4,526270,58942365,1350240596470⟩,
  ⟨197,4,528321,57739460,1353363251442⟩,
  ⟨199,4,529331,57156233,1354900980122⟩,
  ⟨211,4,535186,53890163,1363815238955⟩,
  ⟨223,4,540718,50977181,1372237729111⟩,
  ⟨227,4,542496,50074930,1374944740589⟩,
  ⟨229,4,543373,49635676,1376279976284⟩,
  ⟨233,4,545104,48779889,1378915430091⟩,
  ⟨239,1,547647,48444904,1154575774223⟩,
  ⟨241,1,548480,48041197,1155697219176⟩,
  ⟨251,1,552546,46119549,1161171162968⟩,
  ⟨257,1,554908,45038622,1164351058501⟩,
  ⟨263,1,557216,44007203,1167458255321⟩,
  ⟨269,1,559472,43021967,1170495445974⟩,
  ⟨271,1,560212,42703286,1171491687589⟩,
  ⟨277,1,562402,41774954,1174440024260⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_1 : Allowance.Span plan29 false 151 279 1301627292 35857875836895 :=
  Allowance.paid (xs:=terms29_1) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_2 : List Term :=
  [⟨281,1,563836,41178169,1176370578957⟩,
  ⟨283,1,564545,40886125,1177325086126⟩,
  ⟨293,1,568018,39485915,1182000690353⟩,
  ⟨307,1,572685,37679370,1188283743889⟩,
  ⟨311,1,573980,37193185,1190027166715⟩,
  ⟨313,1,574621,36954767,1190890127357⟩,
  ⟨317,1,575891,36486985,1192599893372⟩,
  ⟨331,1,580212,34939052,1198417136640⟩,
  ⟨337,1,582009,34315141,1200836388237⟩,
  ⟨347,1,584933,33323374,1204772888888⟩,
  ⟨349,1,585508,33131860,1205546995548⟩,
  ⟨353,1,586647,32755362,1207080399872⟩,
  ⟨359,1,588333,32206389,1209350215227⟩,
  ⟨367,1,590537,31502424,1212317399712⟩,
  ⟨373,1,592158,30994321,1214499707358⟩,
  ⟨379,1,593754,30502347,1216648358192⟩,
  ⟨383,1,594804,30182951,1218061944267⟩,
  ⟨389,1,596358,29716204,1220154051658⟩,
  ⟨397,1,598394,29115877,1222895062372⟩,
  ⟨401,1,599397,28824718,1224245373642⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_2 : Allowance.Span plan29 false 279 407 681374536 24052323208382 :=
  Allowance.paid (xs:=terms29_2) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_3 : List Term :=
  [⟨409,1,601372,28259528,1226904261735⟩,
  ⟨419,1,603788,27583462,1230156855981⟩,
  ⟨421,1,604264,27452113,1230797681668⟩,
  ⟨431,0,606611,28865399,722200207832⟩,
  ⟨433,0,607074,28731763,722593723158⟩,
  ⟨439,0,608450,28338177,723763220111⟩,
  ⟨443,0,609357,28081723,724534102186⟩,
  ⟨449,0,610703,27705628,725678101385⟩,
  ⟨457,0,612469,27219565,727179069131⟩,
  ⟨461,0,613340,26982873,727919353903⟩,
  ⟨463,0,613773,26866064,728287371476⟩,
  ⟨467,0,614633,26635454,729018307071⟩,
  ⟨479,0,617171,25966781,731175417003⟩,
  ⟨487,0,618827,25539345,732582892986⟩,
  ⟨491,0,619645,25330860,733278131727⟩,
  ⟨499,0,621261,24923939,734651610706⟩,
  ⟨503,0,622060,24725342,735330700870⟩,
  ⟨509,0,623245,24433310,736337862126⟩,
  ⟨521,0,625576,23869464,738319037560⟩,
  ⟨523,0,625959,23778010,738644558877⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_3 : Allowance.Span plan29 false 407 535 531288800 16099352467492 :=
  Allowance.paid (xs:=terms29_3) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_4 : List Term :=
  [⟨541,0,629342,22985410,741519855527⟩,
  ⟨547,0,630445,22732823,742457322925⟩,
  ⟨557,0,632257,22323960,743997387225⟩,
  ⟨563,0,633328,22085625,744907657019⟩,
  ⟨569,0,634389,21852327,745809427562⟩,
  ⟨571,0,634739,21775652,746106901351⟩,
  ⟨577,0,635785,21548822,746995923017⟩,
  ⟨587,0,637503,21181095,748456094357⟩,
  ⟨593,0,638520,20966421,749320468195⟩,
  ⟨599,0,639527,20756056,750176342782⟩,
  ⟨601,0,639860,20686869,750459367844⟩,
  ⟨607,0,640853,20482049,751303343479⟩,
  ⟨613,0,641837,20281244,752139669788⟩,
  ⟨617,0,642487,20149548,752692121110⟩,
  ⟨619,0,642811,20084339,752967496846⟩,
  ⟨631,0,644731,19701780,754599353059⟩,
  ⟨641,0,646303,19393940,755935435333⟩,
  ⟨643,0,646615,19333523,756200611968⟩,
  ⟨647,0,647235,19213810,756727565536⟩,
  ⟨653,0,648158,19036996,757512046414⟩,
  ⟨659,0,649073,18863407,758289727890⟩,
  ⟨661,0,649376,18806245,758547255199⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_4 : Allowance.Span plan29 false 535 663 454241941 16517121374426 :=
  Allowance.paid (xs:=terms29_4) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_5 : List Term :=
  [⟨673,0,651175,18470419,760076270473⟩,
  ⟨677,0,651768,18361127,760580276064⟩,
  ⟨683,0,652650,18199592,761329910012⟩,
  ⟨691,0,653814,17988582,762319222841⟩,
  ⟨701,0,655251,17731602,763540565225⟩,
  ⟨709,0,656386,17531245,764505230226⟩,
  ⟨719,0,657787,17287077,765695975307⟩,
  ⟨727,0,658893,17096586,766635992479⟩,
  ⟨733,0,659715,16956450,767334630920⟩,
  ⟨739,0,660530,16818593,768027319886⟩,
  ⟨743,0,661070,16727927,768486279446⟩,
  ⟨751,0,662141,16549495,769396549239⟩,
  ⟨757,0,662937,16418150,770073089628⟩,
  ⟨761,0,663464,16331739,770521000161⟩,
  ⟨769,0,664510,16161617,771410021827⟩,
  ⟨773,0,665028,16077878,771850283034⟩,
  ⟨787,0,666823,15791503,773375898609⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_5 : Allowance.Span plan29 false 663 791 290499582 13035158515377 :=
  Allowance.paid (xs:=terms29_5) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_6 : List Term :=
  [⟨797,0,668086,15593118,774449354024⟩,
  ⟨809,0,669580,15361537,775719142139⟩,
  ⟨811,0,669827,15323607,775929073642⟩,
  ⟨821,0,671053,15136734,776971081828⟩,
  ⟨823,0,671296,15099905,777177613630⟩,
  ⟨827,0,671781,15026782,777589827308⟩,
  ⟨829,0,672023,14990485,777795509185⟩,
  ⟨839,0,673222,14811601,778814569393⟩,
  ⟨853,0,674876,14568218,780220345526⟩,
  ⟨857,0,675344,14500142,780618110478⟩,
  ⟨859,0,675577,14466342,780816143029⟩,
  ⟨863,0,676042,14399213,781211358206⟩,
  ⟨877,7,677651,15627671,416424348287⟩,
  ⟨881,7,678106,15556636,416652723834⟩,
  ⟨883,7,678333,15521361,416766660645⟩,
  ⟨887,7,678785,15451287,416993530419⟩,
  ⟨907,7,681015,15110199,418112821559⟩,
  ⟨911,7,681455,15043780,418333668241⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_6 : Allowance.Span plan29 false 791 919 271588618 11840595881373 :=
  Allowance.paid (xs:=terms29_6) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_7 : List Term :=
  [⟨919,7,682329,14912680,418772350060⟩,
  ⟨929,7,683411,14751983,419315432129⟩,
  ⟨937,7,684269,14625897,419746083160⟩,
  ⟨941,7,684695,14563660,419959902902⟩,
  ⟨947,7,685330,14471290,420278624819⟩,
  ⟨953,7,685962,14380084,420595840963⟩,
  ⟨967,7,687420,14171677,421327646560⟩,
  ⟨971,7,687833,14113237,421534941287⟩,
  ⟨977,7,688449,14026475,421844126642⟩,
  ⟨983,7,689061,13940774,422151304300⟩,
  ⟨991,7,689872,13828121,422558364890⟩,
  ⟨997,7,690476,13744819,422861527154⟩,
  ⟨1009,7,691672,13581191,423461828591⟩,
  ⟨1013,7,692068,13527510,423660590605⟩,
  ⟨1019,7,692658,13447780,423956725929⟩,
  ⟨1021,7,692854,13421412,424055103087⟩,
  ⟨1031,7,693829,13291107,424544479258⟩,
  ⟨1033,7,694023,13265349,424641852568⟩,
  ⟨1039,7,694602,13188671,424932466725⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_7 : Allowance.Span plan29 false 919 1047 265253717 8020199191629 :=
  Allowance.paid (xs:=terms29_7) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_8 : List Term :=
  [⟨1049,7,695560,13062825,425413310184⟩,
  ⟨1051,7,695750,13037943,425508675797⟩,
  ⟨1061,7,696697,12914943,425983998088⟩,
  ⟨1063,7,696886,12890622,426078861777⟩,
  ⟨1069,7,697448,12818202,426360943221⟩,
  ⟨1087,7,699118,12605746,427199156765⟩,
  ⟨1091,7,699485,12559486,427383362975⟩,
  ⟨1093,7,699669,12536484,427475717042⟩,
  ⟨1097,7,700034,12490730,427658919404⟩,
  ⟨1103,7,700579,12422722,427932468136⟩,
  ⟨1109,7,701122,12355451,428205013019⟩,
  ⟨1117,7,701841,12266882,428565896574⟩,
  ⟨1123,7,702376,12201284,428834426063⟩,
  ⟨1129,7,702909,12136383,429101951703⟩,
  ⟨1151,7,704839,11904209,430070665560⟩,
  ⟨1153,7,705013,11883542,430158000385⟩,
  ⟨1163,7,705876,11781274,430591161037⟩,
  ⟨1171,7,706562,11700718,430935481091⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_8 : Allowance.Span plan29 false 1047 1175 223569446 7703458008821 :=
  Allowance.paid (xs:=terms29_8) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_9 : List Term :=
  [⟨1181,7,707412,11601559,431362116728⟩,
  ⟨1187,7,707919,11542867,431616592337⟩,
  ⟨1193,7,708423,11484765,431869562173⟩,
  ⟨1201,7,709091,11408200,432204847591⟩,
  ⟨1213,7,710086,11295248,432704262247⟩,
  ⟨1217,7,710415,11258092,432869395335⟩,
  ⟨1223,7,710907,11202815,433116342080⟩,
  ⟨1229,7,711396,11148078,433361783052⟩,
  ⟨1231,7,711559,11129951,433443596709⟩,
  ⟨1237,7,712045,11075922,433687531908⟩,
  ⟨1249,7,713010,10969423,434171888836⟩,
  ⟨1259,7,713808,10882226,434572424410⟩,
  ⟨1277,7,715227,10728715,435284654961⟩,
  ⟨1279,7,715384,10711925,435363457073⟩,
  ⟨1283,7,715696,10678503,435520057447⟩,
  ⟨1289,7,716163,10628758,435754456085⟩,
  ⟨1291,7,716318,10612279,435832254348⟩,
  ⟨1297,7,716781,10563148,436064645289⟩,
  ⟨1301,7,717089,10530646,436219237967⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_9 : Allowance.Span plan29 false 1175 1303 209453120 8245019106576 :=
  Allowance.paid (xs:=terms29_9) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_10 : List Term :=
  [⟨1303,7,717243,10514470,436296534306⟩,
  ⟨1307,7,717549,10482267,436450123135⟩,
  ⟨1319,7,718463,10386829,436908881925⟩,
  ⟨1321,7,718615,10371091,436985174415⟩,
  ⟨1327,7,719068,10324163,437212546113⟩,
  ⟨1361,7,721598,10066059,438482414537⟩,
  ⟨1367,7,722038,10021845,438703261219⟩,
  ⟨1373,7,722476,9978018,438923104053⟩,
  ⟨1381,7,723057,9920174,439214722058⟩,
  ⟨1399,7,724352,9792447,439864713999⟩,
  ⟨1409,7,725064,9722898,440222084085⟩,
  ⟨1423,7,726053,9627173,440718487196⟩,
  ⟨1427,7,726333,9600169,440859025993⟩,
  ⟨1429,7,726474,9586723,440929797317⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_10 : Allowance.Span plan29 false 1303 1431 140394326 6141770870351 :=
  Allowance.paid (xs:=terms29_10) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_11 : List Term :=
  [⟨1433,7,726753,9559944,441069834190⟩,
  ⟨1439,7,727171,9520056,441279638538⟩,
  ⟨1447,7,727725,9467386,441557704589⟩,
  ⟨1451,7,728001,9441269,441696235689⟩,
  ⟨1453,7,728139,9428265,441765501240⟩,
  ⟨1459,7,728551,9389465,441972294042⟩,
  ⟨1471,7,729370,9312817,442383370026⟩,
  ⟨1481,7,730048,9249892,442723674687⟩,
  ⟨1483,7,730183,9237409,442791434464⟩,
  ⟨1487,7,730452,9212544,442926452095⟩,
  ⟨1489,7,730587,9200162,442994211872⟩,
  ⟨1493,7,730855,9175496,443128727579⟩,
  ⟨1499,7,731256,9138745,443329999214⟩,
  ⟨1511,7,732053,9066119,443730032864⟩,
  ⟨1523,7,732844,8994639,444127054968⟩,
  ⟨1531,7,733368,8947608,444390063290⟩,
  ⟨1543,7,734149,8877977,444782066151⟩,
  ⟨1549,7,734537,8843566,444976812771⟩,
  ⟨1553,7,734795,8820773,445106309235⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_11 : Allowance.Span plan29 false 1431 1559 174884132 8416731417504 :=
  Allowance.paid (xs:=terms29_11) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_12 : List Term :=
  [⟨1559,7,735180,8786804,445299550082⟩,
  ⟨1567,7,735692,8741916,445556535312⟩,
  ⟨1571,7,735947,8719644,445684526003⟩,
  ⟨1579,7,736455,8675437,445939503536⟩,
  ⟨1583,7,736708,8653502,446066490379⟩,
  ⟨1597,7,737589,8577594,446508685668⟩,
  ⟨1601,7,737839,8556150,446634166737⟩,
  ⟨1607,7,738213,8524185,446821886417⟩,
  ⟨1609,7,738337,8513582,446884125028⟩,
  ⟨1613,7,738586,8492457,447009104173⟩,
  ⟨1619,7,738957,8460964,447195318080⟩,
  ⟨1621,7,739080,8450519,447257054766⟩,
  ⟨1627,7,739450,8419336,447442766749⟩,
  ⟨1637,7,740063,8367873,447750446332⟩,
  ⟨1657,7,741277,8266812,448359782405⟩,
  ⟨1663,7,741638,8236968,448540977070⟩,
  ⟨1667,7,741879,8217191,448661940821⟩,
  ⟨1669,7,741998,8207338,448721669810⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_12 : Allowance.Span plan29 false 1559 1687 152868272 8046334529368 :=
  Allowance.paid (xs:=terms29_12) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_13 : List Term :=
  [⟨1693,7,743426,8090922,449438417679⟩,
  ⟨1697,7,743662,8071840,449556871808⟩,
  ⟨1699,7,743780,8062332,449616098873⟩,
  ⟨1709,7,744367,8015129,449910728425⟩,
  ⟨1721,7,745067,7959210,450262075419⟩,
  ⟨1723,7,745183,7949965,450320298635⟩,
  ⟨1733,7,745761,7904065,450610410868⟩,
  ⟨1741,7,746222,7867724,450841797960⟩,
  ⟨1747,7,746566,7840688,451014459912⟩,
  ⟨1753,7,746909,7813836,451186619939⟩,
  ⟨1759,7,747251,7787167,451358278043⟩,
  ⟨1777,7,748269,7708244,451869236958⟩,
  ⟨1783,7,748606,7682290,452038385439⟩,
  ⟨1787,7,748830,7665084,452150816478⟩,
  ⟨1789,7,748942,7656510,452207031997⟩,
  ⟨1801,7,749610,7605467,452542317415⟩,
  ⟨1811,7,750164,7563448,452820383465⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_13 : Allowance.Span plan29 false 1687 1815 133243921 7667744229313 :=
  Allowance.paid (xs:=terms29_13) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_14 : List Term :=
  [⟨1823,7,750824,7513634,453151653488⟩,
  ⟨1831,7,751262,7480787,453371496322⟩,
  ⟨1847,7,752132,7415948,453808170444⟩,
  ⟨1861,7,752887,7360129,454187123274⟩,
  ⟨1867,7,753209,7336463,454348742891⟩,
  ⟨1871,7,753423,7320770,454456154687⟩,
  ⟨1873,7,753530,7312949,454509860585⟩,
  ⟨1877,7,753744,7297356,454617272380⟩,
  ⟨1879,7,753850,7289585,454670476354⟩,
  ⟨1889,7,754381,7250975,454936998145⟩,
  ⟨1901,7,755014,7205179,455254716213⟩,
  ⟨1907,7,755329,7182498,455412822361⟩,
  ⟨1913,7,755643,7159958,455570426584⟩,
  ⟨1931,7,756580,7093182,456040729633⟩,
  ⟨1933,7,756683,7085839,456092427833⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_14 : Allowance.Span plan29 false 1815 1943 109305252 6820429071194 :=
  Allowance.paid (xs:=terms29_14) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_15 : List Term :=
  [⟨1949,7,757508,7027639,456506515363⟩,
  ⟨1951,7,757610,7020431,456557711639⟩,
  ⟨1973,7,758732,6942110,457120870679⟩,
  ⟨1979,7,759035,6921052,457272953736⟩,
  ⟨1987,7,759439,6893172,457475731144⟩,
  ⟨1993,7,759740,6872410,457626810352⟩,
  ⟨1997,7,759941,6858638,457727697131⟩,
  ⟨1999,7,760041,6851772,457777889559⟩,
  ⟨2003,7,760241,6838082,457878274415⟩,
  ⟨2011,7,760639,6810866,458078040278⟩,
  ⟨2017,7,760937,6790596,458227613712⟩,
  ⟨2027,7,761432,6757078,458476066230⟩,
  ⟨2029,7,761530,6750414,458525254809⟩,
  ⟨2039,7,762022,6717292,458772201554⟩,
  ⟨2053,7,762706,6671462,459115517760⟩,
  ⟨2063,7,763192,6639108,459359452960⟩,
  ⟨2069,7,763483,6619846,459505512924⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_15 : Allowance.Span plan29 false 1943 2071 115981968 7786004114245 :=
  Allowance.paid (xs:=terms29_15) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_16 : List Term :=
  [⟨2081,7,764061,6581654,459795625157⟩,
  ⟨2083,7,764157,6575332,459843809888⟩,
  ⟨2087,7,764349,6562723,459940179349⟩,
  ⟨2089,7,764445,6556437,459988364080⟩,
  ⟨2099,7,764922,6525186,460227781961⟩,
  ⟨2111,7,765492,6488076,460513878799⟩,
  ⟨2113,7,765587,6481932,460561561606⟩,
  ⟨2129,7,766341,6433196,460940012511⟩,
  ⟨2131,7,766435,6427155,460987193393⟩,
  ⟨2137,7,766716,6409101,461128234116⟩,
  ⟨2141,7,766903,6397122,461222093956⟩,
  ⟨2143,7,766997,6391149,461269274838⟩,
  ⟨2153,7,767462,6361450,461502669627⟩,
  ⟨2161,7,767833,6337889,461688883534⟩,
  ⟨2179,7,768663,6285510,462105480685⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_16 : Allowance.Span plan29 false 2071 2199 96813912 6911715043500 :=
  Allowance.paid (xs:=terms29_16) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_17 : List Term :=
  [⟨2203,7,769758,6217003,462655087770⟩,
  ⟨2207,7,769939,6205730,462745936064⟩,
  ⟨2213,7,770211,6188897,462882459467⟩,
  ⟨2221,7,770572,6166595,463063654132⟩,
  ⟨2237,7,771290,6122469,463424035764⟩,
  ⟨2239,7,771379,6116998,463468707024⟩,
  ⟨2243,7,771557,6106084,463558049546⟩,
  ⟨2251,7,771913,6084374,463736734589⟩,
  ⟨2267,7,772622,6041412,464092598902⟩,
  ⟨2269,7,772710,6036085,464136768238⟩,
  ⟨2273,7,772886,6025458,464225106911⟩,
  ⟨2281,7,773237,6004316,464401282333⟩,
  ⟨2287,7,773500,5988557,464533288418⟩,
  ⟨2293,7,773762,5972880,464664792579⟩,
  ⟨2297,7,773936,5962474,464752127403⟩,
  ⟨2309,7,774457,5931473,465013629952⟩,
  ⟨2311,7,774544,5926338,465057297364⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_17 : Allowance.Span plan29 false 2199 2327 103097143 7886411556456 :=
  Allowance.paid (xs:=terms29_17) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_18 : List Term :=
  [⟨2333,7,775492,5870429,465533121580⟩,
  ⟨2339,7,775748,5855364,465661614195⟩,
  ⟨2341,7,775834,5850359,465704779683⟩,
  ⟨2347,7,776090,5835397,465833272298⟩,
  ⟨2351,7,776260,5825464,465918599426⟩,
  ⟨2357,7,776515,5810629,466046590117⟩,
  ⟨2371,7,777107,5776304,466343729289⟩,
  ⟨2377,7,777360,5761717,466470716132⟩,
  ⟨2381,7,777528,5752034,466555039410⟩,
  ⟨2383,7,777612,5747204,466597201050⟩,
  ⟨2389,7,777864,5732764,466723685968⟩,
  ⟨2393,7,778031,5723178,466807507322⟩,
  ⟨2399,7,778281,5708858,466932988392⟩,
  ⟨2411,7,778780,5680432,467183448606⟩,
  ⟨2417,7,779029,5666325,467308427752⟩,
  ⟨2423,7,779277,5652288,467432904973⟩,
  ⟨2437,7,779853,5619803,467722013357⟩,
  ⟨2441,7,780017,5610590,467804328938⟩,
  ⟨2447,7,780262,5596828,467927300387⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_18 : Allowance.Span plan29 false 2327 2455 109075967 8866507268875 :=
  Allowance.paid (xs:=terms29_18) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_19 : List Term :=
  [⟨2459,7,780752,5569504,468173243283⟩,
  ⟨2467,7,781076,5551436,468335866749⟩,
  ⟨2473,7,781319,5537961,468457834349⟩,
  ⟨2477,7,781481,5529015,468539146082⟩,
  ⟨2503,7,782525,5471559,469063155028⟩,
  ⟨2521,7,783242,5432477,469423034735⟩,
  ⟨2531,7,783637,5411004,469621294825⟩,
  ⟨2539,7,783953,5393948,469779902897⟩,
  ⟨2543,7,784110,5385461,469858705009⟩,
  ⟨2549,7,784346,5372779,469977159138⟩,
  ⟨2551,7,784425,5368565,470016811156⟩,
  ⟨2557,7,784659,5355963,470134261437⟩,
  ⟨2579,7,785516,5310256,470564410544⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_19 : Allowance.Span plan29 false 2455 2583 70689928 6101944825232 :=
  Allowance.paid (xs:=terms29_19) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_20 : List Term :=
  [⟨2591,7,785980,5285653,470797303409⟩,
  ⟨2593,7,786058,5281574,470836453502⟩,
  ⟨2609,7,786673,5249172,471145136933⟩,
  ⟨2617,7,786979,5233120,471298725762⟩,
  ⟨2621,7,787132,5225130,471375520177⟩,
  ⟨2633,7,787588,5201307,471604397648⟩,
  ⟨2647,7,788119,5173787,471870919440⟩,
  ⟨2657,7,788496,5154308,472060144892⟩,
  ⟨2659,7,788571,5150429,472097789213⟩,
  ⟨2663,7,788721,5142690,472173077855⟩,
  ⟨2671,7,789021,5127281,472323655138⟩,
  ⟨2677,7,789246,5115785,472436588101⟩,
  ⟨2683,7,789470,5104340,472549019139⟩,
  ⟨2687,7,789619,5096739,472623805857⟩,
  ⟨2689,7,789693,5092947,472660948253⟩,
  ⟨2693,7,789842,5085379,472735734971⟩,
  ⟨2699,7,790064,5074070,472847162160⟩,
  ⟨2707,7,790360,5059069,472995731747⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_20 : Allowance.Span plan29 false 2583 2711 92852780 8496432114197 :=
  Allowance.paid (xs:=terms29_20) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_21 : List Term :=
  [⟨2711,7,790508,5051602,473070016540⟩,
  ⟨2713,7,790582,5047876,473107158936⟩,
  ⟨2719,7,790802,5036733,473217582278⟩,
  ⟨2729,7,791170,5018270,473402290412⟩,
  ⟨2731,7,791243,5014594,473438930884⟩,
  ⟨2741,7,791608,4996292,473622133246⟩,
  ⟨2749,7,791900,4981747,473768695135⟩,
  ⟨2753,7,792045,4974506,473841474155⟩,
  ⟨2767,7,792552,4949328,474095949764⟩,
  ⟨2777,7,792913,4931499,474277144429⟩,
  ⟨2789,7,793344,4910273,474493473793⟩,
  ⟨2791,7,793416,4906753,474529612341⟩,
  ⟨2797,7,793631,4896224,474637526060⟩,
  ⟨2801,7,793774,4889229,474709301232⟩,
  ⟨2803,7,793845,4885739,474744937856⟩,
  ⟨2819,7,794414,4857999,475030532770⟩,
  ⟨2833,7,794910,4833983,475279487212⟩,
  ⟨2837,7,795051,4827165,475350258535⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_21 : Allowance.Span plan29 false 2711 2839 89009812 8534616505578 :=
  Allowance.paid (xs:=terms29_21) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_22 : List Term :=
  [⟨2843,7,795262,4816974,475456164558⟩,
  ⟨2851,7,795543,4803453,475597205280⟩,
  ⟨2857,7,795753,4793362,475702609378⟩,
  ⟨2861,7,795893,4786658,475772878777⟩,
  ⟨2879,7,796520,4756720,476087585300⟩,
  ⟨2887,7,796798,4743535,476227120249⟩,
  ⟨2897,7,797144,4727155,476400786049⟩,
  ⟨2903,7,797350,4717381,476504182451⟩,
  ⟨2909,7,797557,4707648,476608080776⟩,
  ⟨2917,7,797832,4694733,476746109953⟩,
  ⟨2927,7,798174,4678688,476917768056⟩,
  ⟨2939,7,798583,4659578,477123055085⟩,
  ⟨2953,7,799058,4637480,477361469118⟩,
  ⟨2957,7,799194,4631205,477429730819⟩,
  ⟨2963,7,799396,4621823,477531119524⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_22 : Allowance.Span plan29 false 2839 2967 70776393 7147465865373 :=
  Allowance.paid (xs:=terms29_22) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_23 : List Term :=
  [⟨2969,7,799599,4612480,477633010152⟩,
  ⟨2971,7,799666,4609374,477666639079⟩,
  ⟨2999,7,800604,4566325,478137444051⟩,
  ⟨3001,7,800671,4563280,478171072978⟩,
  ⟨3011,7,801003,4548120,478337711838⟩,
  ⟨3019,7,801269,4536064,478471223696⟩,
  ⟨3023,7,801401,4530060,478537477701⟩,
  ⟨3037,7,801863,4509170,478769366718⟩,
  ⟨3041,7,801995,4503237,478835620722⟩,
  ⟨3049,7,802257,4491418,478967124883⟩,
  ⟨3061,7,802650,4473804,479164381124⟩,
  ⟨3067,7,802846,4465049,479262758283⟩,
  ⟨3079,3,803237,5337170,258382420008⟩,
  ⟨3083,3,803366,5330243,258421268948⟩,
  ⟨3089,3,803561,5319886,258479994088⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_23 : Allowance.Span plan29 false 2967 3095 70395680 6517237514269 :=
  Allowance.paid (xs:=terms29_23) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_24 : List Term :=
  [⟨3109,3,804206,5285653,258674238784⟩,
  ⟨3119,3,804527,5268701,258770909400⟩,
  ⟨3121,3,804591,5265323,258790183292⟩,
  ⟨3137,3,805103,5238460,258944374430⟩,
  ⟨3163,3,805928,5195386,259192826948⟩,
  ⟨3167,3,806055,5188822,259231073578⟩,
  ⟨3169,3,806118,5185546,259250046316⟩,
  ⟨3181,3,806496,5165978,259363882742⟩,
  ⟨3187,3,806684,5156249,259420499800⟩,
  ⟨3191,3,806809,5149783,259458144121⟩,
  ⟨3203,3,807185,5130484,259571378238⟩,
  ⟨3209,3,807372,5120888,259627694142⟩,
  ⟨3217,3,807621,5108150,259702681630⟩,
  ⟨3221,3,807745,5101804,259740024796⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_24 : Allowance.Span plan29 false 3095 3223 72561227 3629737958217 :=
  Allowance.paid (xs:=terms29_24) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_25 : List Term :=
  [⟨3229,3,807993,5089160,259814711128⟩,
  ⟨3251,3,808672,5054710,260019195079⟩,
  ⟨3253,3,808734,5051602,260037866662⟩,
  ⟨3257,3,808857,5045396,260074908674⟩,
  ⟨3259,3,808918,5042299,260093279103⟩,
  ⟨3271,3,809286,5023795,260204103983⟩,
  ⟨3299,3,810138,4981143,260460687674⟩,
  ⟨3301,3,810199,4978124,260479058103⟩,
  ⟨3307,3,810380,4969089,260533567080⟩,
  ⟨3313,3,810561,4960087,260588076056⟩,
  ⟨3319,3,810742,4951118,260642585033⟩,
  ⟨3323,3,810863,4945156,260679024735⟩,
  ⟨3329,3,811043,4936241,260733232557⟩,
  ⟨3331,3,811103,4933276,260751301831⟩,
  ⟨3343,3,811463,4915562,260859717475⟩,
  ⟨3347,3,811582,4909686,260895554869⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_25 : Allowance.Span plan29 false 3223 3351 79786444 4166866870042 :=
  Allowance.paid (xs:=terms29_25) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_26 : List Term :=
  [⟨3359,3,811940,4892141,261003368204⟩,
  ⟨3361,3,812000,4889229,261021437478⟩,
  ⟨3371,3,812297,4874721,261110880384⟩,
  ⟨3373,3,812356,4871830,261128648504⟩,
  ⟨3389,3,812830,4848822,261271395768⟩,
  ⟨3391,3,812889,4845961,261289163888⟩,
  ⟨3407,3,813359,4823197,261430706534⟩,
  ⟨3413,3,813535,4814715,261483709738⟩,
  ⟨3433,3,814119,4786658,261659584005⟩,
  ⟨3449,3,814584,4764446,261799620879⟩,
  ⟨3457,3,814816,4753417,261869488738⟩,
  ⟨3461,3,814932,4747922,261904422668⟩,
  ⟨3463,3,814990,4745179,261921889633⟩,
  ⟨3467,3,815105,4739703,261956522408⟩,
  ⟨3469,3,815163,4736969,261973989373⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_26 : Allowance.Span plan29 false 3351 3479 72134910 3922824828202 :=
  Allowance.paid (xs:=terms29_26) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_27 : List Term :=
  [⟨3491,3,815795,4707109,262164319059⟩,
  ⟨3499,3,816024,4696343,262233283455⟩,
  ⟨3511,3,816366,4680288,262336278317⟩,
  ⟨3517,3,816537,4672301,262387775748⟩,
  ⟨3527,3,816821,4659050,262473303645⟩,
  ⟨3529,3,816877,4656409,262490168300⟩,
  ⟨3533,3,816991,4651135,262524499921⟩,
  ⟨3539,3,817160,4643247,262575395043⟩,
  ⟨3541,3,817217,4640624,262592560853⟩,
  ⟨3547,3,817386,4632772,262643455975⟩,
  ⟨3557,3,817668,4619744,262728381563⟩,
  ⟨3559,3,817724,4617147,262745246219⟩,
  ⟨3571,3,818061,4601627,262846735308⟩,
  ⟨3581,3,818340,4588774,262930757432⟩,
  ⟨3583,3,818396,4586211,262947622087⟩,
  ⟨3593,3,818675,4573444,263031644212⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_27 : Allowance.Span plan29 false 3479 3607 74226225 4201651427137 :=
  Allowance.paid (xs:=terms29_27) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_28 : List Term :=
  [⟨3607,3,819064,4555688,263148793338⟩,
  ⟨3613,3,819230,4548120,263198784996⟩,
  ⟨3617,3,819341,4543089,263232213153⟩,
  ⟨3623,3,819506,4535563,263281903657⟩,
  ⟨3631,3,819727,4525567,263348458816⟩,
  ⟨3637,3,819892,4518099,263398149319⟩,
  ⟨3643,3,820057,4510656,263447839823⟩,
  ⟨3659,3,820495,4490927,263579745523⟩,
  ⟨3671,3,820822,4476242,263678223067⟩,
  ⟨3673,3,820877,4473804,263694786568⟩,
  ⟨3677,3,820986,4468936,263727612416⟩,
  ⟨3691,3,821366,4451981,263842051151⟩,
  ⟨3697,3,821528,4444754,263890838191⟩,
  ⟨3701,3,821636,4439948,263923362884⟩,
  ⟨3709,3,821852,4430369,263988412271⟩,
  ⟨3719,3,822122,4418453,264069724004⟩,
  ⟨3727,3,822336,4408967,264134171081⟩,
  ⟨3733,3,822497,4401878,264182656966⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_28 : Allowance.Span plan29 false 3607 3735 80643041 4745767727224 :=
  Allowance.paid (xs:=terms29_28) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_29 : List Term :=
  [⟨3739,3,822658,4394813,264231142851⟩,
  ⟨3761,3,823245,4369098,264407920582⟩,
  ⟨3767,3,823404,4362137,264455804158⟩,
  ⟨3769,3,823457,4359822,264471765350⟩,
  ⟨3779,3,823722,4348282,264551571311⟩,
  ⟨3793,3,824092,4332228,264662998500⟩,
  ⟨3797,3,824197,4327663,264694619730⟩,
  ⟨3803,3,824355,4320834,264742202151⟩,
  ⟨3821,3,824827,4300474,264884347107⟩,
  ⟨3823,3,824880,4298223,264900308299⟩,
  ⟨3833,3,825141,4287007,264978909641⟩,
  ⟨3847,3,825505,4271401,265088529903⟩,
  ⟨3851,3,825609,4266963,265119849978⟩,
  ⟨3853,3,825661,4264748,265135510016⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_29 : Allowance.Span plan29 false 3735 3863 60503693 3706325479577 :=
  Allowance.paid (xs:=terms29_29) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_30 : List Term :=
  [⟨3863,3,825920,4253705,265213509049⟩,
  ⟨3877,3,826282,4238341,265322527002⟩,
  ⟨3881,3,826385,4233972,265353545922⟩,
  ⟨3889,3,826591,4225260,265415583763⟩,
  ⟨3907,3,827053,4205788,265554717173⟩,
  ⟨3911,3,827155,4201486,265585434939⟩,
  ⟨3917,3,827309,4195048,265631812742⟩,
  ⟨3919,3,827360,4192907,265647171625⟩,
  ⟨3923,3,827462,4188631,265677889391⟩,
  ⟨3929,3,827615,4182233,265723966039⟩,
  ⟨3931,3,827665,4180104,265739023768⟩,
  ⟨3943,3,827970,4167379,265830875911⟩,
  ⟨3947,3,828072,4163155,265861593676⟩,
  ⟨3967,3,828577,4142161,266013676733⟩,
  ⟨3989,3,829130,4119310,266180215208⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_30 : Allowance.Span plan29 false 3863 3991 62889480 3984751542941 :=
  Allowance.paid (xs:=terms29_30) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_31 : List Term :=
  [⟨4001,3,829430,4106952,266270561578⟩,
  ⟨4003,3,829480,4104900,266285619307⟩,
  ⟨4007,3,829580,4100801,266315734763⟩,
  ⟨4013,3,829730,4094668,266360907948⟩,
  ⟨4019,3,829879,4088554,266405779979⟩,
  ⟨4021,3,829929,4086520,266420837707⟩,
  ⟨4027,3,830078,4080430,266465709738⟩,
  ⟨4049,3,830623,4058253,266629838976⟩,
  ⟨4051,3,830672,4056249,266644595550⟩,
  ⟨4057,3,830820,4050249,266689166426⟩,
  ⟨4073,3,831214,4034334,266807821325⟩,
  ⟨4079,3,831361,4028399,266852091047⟩,
  ⟨4091,3,831655,4016579,266940630489⟩,
  ⟨4093,3,831704,4014616,266955387063⟩,
  ⟨4099,3,831850,4008738,266999355630⟩,
  ⟨4111,3,832143,3997034,267087593918⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_31 : Allowance.Span plan29 false 3991 4119 64927276 4266131631444 :=
  Allowance.paid (xs:=terms29_31) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_32 : List Term :=
  [⟨4127,3,832531,3981534,267204441890⟩,
  ⟨4129,3,832580,3979605,267219198464⟩,
  ⟨4133,3,832676,3975753,267248109302⟩,
  ⟨4139,3,832821,3969988,267291776714⟩,
  ⟨4153,3,833159,3956602,267393566958⟩,
  ⟨4157,3,833255,3952793,267422477796⟩,
  ⟨4159,3,833303,3950892,267436933216⟩,
  ⟨4177,3,833735,3933862,267567031989⟩,
  ⟨4201,3,834308,3911383,267739593555⟩,
  ⟨4211,3,834546,3902093,267811268342⟩,
  ⟨4217,3,834688,3896539,267854032291⟩,
  ⟨4219,3,834736,3894692,267868487710⟩,
  ⟨4229,3,834973,3885480,267939861342⟩,
  ⟨4231,3,835020,3883643,267954015607⟩,
  ⟨4241,3,835256,3874483,268025088085⟩,
  ⟨4243,3,835303,3872657,268039242349⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_32 : Allowance.Span plan29 false 4119 4247 62821999 4282015125610 :=
  Allowance.paid (xs:=terms29_32) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_33 : List Term :=
  [⟨4253,3,835538,3863549,268110013673⟩,
  ⟨4259,3,835679,3858105,268152476466⟩,
  ⟨4261,3,835726,3856293,268166630731⟩,
  ⟨4271,3,835961,3847262,268237402054⟩,
  ⟨4273,3,836008,3845461,268251556319⟩,
  ⟨4283,3,836241,3836481,268321725333⟩,
  ⟨4289,3,836381,3831112,268363886972⟩,
  ⟨4297,3,836568,3823978,268420202876⟩,
  ⟨4327,3,837263,3797459,268629505300⟩,
  ⟨4337,3,837494,3788701,268699072005⟩,
  ⟨4339,3,837540,3786955,268712925115⟩,
  ⟨4349,3,837771,3778245,268782491820⟩,
  ⟨4357,3,837954,3771306,268837603106⟩,
  ⟨4363,3,838092,3766119,268879162436⟩,
  ⟨4373,3,838321,3757504,268948126832⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_33 : Allowance.Span plan29 false 4247 4375 57208530 4027512781038 :=
  Allowance.paid (xs:=terms29_33) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_34 : List Term :=
  [⟨4391,3,838732,3742098,269071901359⟩,
  ⟨4397,3,838868,3736990,269112858380⟩,
  ⟨4409,3,839141,3726817,269195073577⟩,
  ⟨4421,3,839413,3716699,269276987619⟩,
  ⟨4423,3,839458,3715018,269290539575⟩,
  ⟨4441,3,839864,3699957,269412808329⟩,
  ⟨4447,3,839999,3694964,269453464195⟩,
  ⟨4451,3,840089,3691643,269480568106⟩,
  ⟨4457,3,840224,3686672,269521223973⟩,
  ⟨4463,3,840358,3681714,269561578685⟩,
  ⟨4481,3,840761,3666922,269682943975⟩,
  ⟨4483,3,840805,3665286,269696194776⟩,
  ⟨4493,3,841028,3657126,269763352245⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_34 : Allowance.Span plan29 false 4375 4503 48081906 3502519494794 :=
  Allowance.paid (xs:=terms29_34) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_35 : List Term :=
  [⟨4507,3,841339,3645763,269857011315⟩,
  ⟨4513,3,841472,3640915,269897064872⟩,
  ⟨4517,3,841561,3637690,269923867629⟩,
  ⟨4519,3,841605,3636080,269937118430⟩,
  ⟨4523,3,841694,3632864,269963921186⟩,
  ⟨4547,3,842223,3613685,270123231952⟩,
  ⟨4549,3,842267,3612095,270136482753⟩,
  ⟨4561,3,842530,3602590,270215686404⟩,
  ⟨4567,3,842662,3597856,270255438807⟩,
  ⟨4583,3,843011,3585292,270360541751⟩,
  ⟨4591,3,843186,3579044,270413243800⟩,
  ⟨4597,3,843316,3574371,270452393894⟩,
  ⟨4603,3,843447,3569711,270491845142⟩,
  ⟨4621,3,843837,3555803,270609295423⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_35 : Allowance.Span plan29 false 4503 4631 50483759 3782637143358 :=
  Allowance.paid (xs:=terms29_35) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_36 : List Term :=
  [⟨4637,3,844183,3543531,270713494903⟩,
  ⟨4639,3,844226,3542003,270726444549⟩,
  ⟨4643,3,844312,3538951,270752343842⟩,
  ⟨4649,3,844441,3534382,270791192781⟩,
  ⟨4651,3,844484,3532862,270804142428⟩,
  ⟨4657,3,844613,3528310,270842991367⟩,
  ⟨4663,3,844742,3523769,270881840306⟩,
  ⟨4673,3,844956,3516226,270946287383⟩,
  ⟨4679,3,845084,3511717,270984835168⟩,
  ⟨4691,3,845341,3502731,271062231891⟩,
  ⟨4703,3,845596,3493792,271139026306⟩,
  ⟨4721,3,845978,3480468,271254067351⟩,
  ⟨4723,3,846020,3478994,271266715842⟩,
  ⟨4729,3,846147,3474579,271304962472⟩,
  ⟨4733,3,846232,3471642,271330560611⟩,
  ⟨4751,3,846612,3458486,271444999346⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_36 : Allowance.Span plan29 false 4631 4759 56132443 4336246136546 :=
  Allowance.paid (xs:=terms29_36) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_37 : List Term :=
  [⟨4759,3,846780,3452671,271495593313⟩,
  ⟨4783,3,847283,3435343,271647074060⟩,
  ⟨4787,3,847366,3432472,271672069889⟩,
  ⟨4789,3,847408,3431038,271684718381⟩,
  ⟨4793,3,847492,3428174,271710015365⟩,
  ⟨4799,3,847617,3423887,271747659686⟩,
  ⟨4801,3,847658,3422460,271760007023⟩,
  ⟨4813,3,847908,3413926,271835295665⟩,
  ⟨4817,3,847991,3411090,271860291494⟩,
  ⟨4831,3,848281,3401203,271947626318⟩,
  ⟨4861,3,848900,3380208,272134040995⟩,
  ⟨4871,3,849106,3373267,272196078836⟩,
  ⟨4877,3,849229,3369116,272233120847⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_37 : Allowance.Span plan29 false 4759 4887 44374855 3533923591872 :=
  Allowance.paid (xs:=terms29_37) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_38 : List Term :=
  [⟨4889,3,849475,3360845,272307204871⟩,
  ⟨4903,3,849761,3351246,272393335077⟩,
  ⟨4909,3,849883,3347150,272430075934⟩,
  ⟨4919,3,850087,3340344,272491511466⟩,
  ⟨4931,3,850330,3332213,272564692026⟩,
  ⟨4933,3,850371,3330862,272577039363⟩,
  ⟨4937,3,850452,3328162,272601432883⟩,
  ⟨4943,3,850573,3324122,272637872585⟩,
  ⟨4951,3,850735,3318749,272686659625⟩,
  ⟨4957,3,850856,3314732,272723099328⟩,
  ⟨4967,3,851058,3308057,272783932550⟩,
  ⟨4969,3,851098,3306725,272795978733⟩,
  ⟨4973,3,851178,3304065,272820071098⟩,
  ⟨4987,3,851459,3294787,272904695532⟩,
  ⟨4993,3,851580,3290827,272941135234⟩,
  ⟨4999,3,851700,3286877,272977273782⟩,
  ⟨5003,3,851780,3284248,273001366148⟩,
  ⟨5009,3,851900,3280313,273037504696⟩,
  ⟨5011,3,851940,3279004,273049550878⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_38 : Allowance.Span plan29 false 4887 5015 62983328 5181724431809 :=
  Allowance.paid (xs:=terms29_38) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_39 : List Term :=
  [⟨5021,3,852139,3272472,273109480637⟩,
  ⟨5023,3,852179,3271169,273121526820⟩,
  ⟨5039,3,852497,3260780,273217293972⟩,
  ⟨5051,3,852735,3253032,273288968759⟩,
  ⟨5059,3,852893,3247887,273336551180⟩,
  ⟨5077,3,853248,3236369,273443461052⟩,
  ⟨5081,3,853327,3233821,273467252262⟩,
  ⟨5087,3,853445,3230006,273502788501⟩,
  ⟨5099,3,853680,3222403,273573559825⟩,
  ⟨5101,3,853720,3221139,273585606007⟩,
  ⟨5107,3,853837,3217354,273620841092⟩,
  ⟨5113,3,853955,3213578,273656377330⟩,
  ⟨5119,3,854072,3209810,273691612415⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_39 : Allowance.Span plan29 false 5015 5143 42089820 3554615319852 :=
  Allowance.paid (xs:=terms29_39) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_40 : List Term :=
  [⟨5147,3,854617,3192346,273855741654⟩,
  ⟨5153,3,854734,3188628,273890976738⟩,
  ⟨5167,3,855005,3179986,273972589626⟩,
  ⟨5171,3,855083,3177526,273996079682⟩,
  ⟨5179,3,855237,3172617,274042457485⟩,
  ⟨5189,3,855430,3166502,274100580317⟩,
  ⟨5197,3,855584,3161626,274146958120⟩,
  ⟨5209,3,855815,3154341,274216524825⟩,
  ⟨5227,3,856160,3143477,274320423150⟩,
  ⟨5231,3,856236,3141073,274343310897⟩,
  ⟨5233,3,856275,3139872,274355055926⟩,
  ⟨5237,3,856351,3137473,274377943673⟩,
  ⟨5261,3,856808,3123158,274515571310⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_40 : Allowance.Span plan29 false 5143 5271 41078625 3564134213403 :=
  Allowance.paid (xs:=terms29_40) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_41 : List Term :=
  [⟨5273,3,857036,3116049,274584234551⟩,
  ⟨5279,3,857150,3112507,274618566172⟩,
  ⟨5281,3,857188,3111328,274630010045⟩,
  ⟨5297,3,857490,3101928,274720958724⟩,
  ⟨5303,3,857603,3098418,274754989190⟩,
  ⟨5309,3,857716,3094915,274789019656⟩,
  ⟨5323,3,857980,3086774,274868524462⟩,
  ⟨5333,3,858167,3080985,274924840366⟩,
  ⟨5347,3,858430,3072916,275004044017⟩,
  ⟨5351,3,858504,3070619,275026329455⟩,
  ⟨5381,3,859063,3053496,275194674858⟩,
  ⟨5387,3,859175,3050095,275228404169⟩,
  ⟨5393,3,859286,3046701,275261832326⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_41 : Allowance.Span plan29 false 5271 5399 40096731 3573606427991 :=
  Allowance.paid (xs:=terms29_41) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_42 : List Term :=
  [⟨5399,3,859397,3043314,275295260483⟩,
  ⟨5407,3,859545,3038811,275339831359⟩,
  ⟨5413,3,859656,3035442,275373259516⟩,
  ⟨5417,3,859730,3033200,275395544954⟩,
  ⟨5419,3,859767,3032080,275406687673⟩,
  ⟨5431,3,859988,3025379,275473242832⟩,
  ⟨5437,3,860099,3022040,275506670989⟩,
  ⟨5441,3,860172,3019818,275528655273⟩,
  ⟨5443,3,860209,3018708,275539797992⟩,
  ⟨5449,3,860319,3015384,275572924994⟩,
  ⟨5471,3,860722,3003256,275694290284⟩,
  ⟨5477,3,860832,2999965,275727417287⟩,
  ⟨5479,3,860868,2998870,275738258851⟩,
  ⟨5483,3,860941,2996682,275760243135⟩,
  ⟨5501,3,861269,2986875,275859021832⟩,
  ⟨5503,3,861305,2985789,275869863397⟩,
  ⟨5507,3,861378,2983620,275891847680⟩,
  ⟨5519,3,861596,2977131,275957499376⟩,
  ⟨5521,3,861632,2976053,275968340940⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_42 : Allowance.Span plan29 false 5399 5527 57192417 5236898658847 :=
  Allowance.paid (xs:=terms29_42) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_43 : List Term :=
  [⟨5527,3,861741,2972821,276001166788⟩,
  ⟨5531,3,861813,2970671,276022849917⟩,
  ⟨5557,3,862282,2956769,276164091409⟩,
  ⟨5563,3,862390,2953580,276196616102⟩,
  ⟨5569,3,862498,2950397,276229140795⟩,
  ⟨5573,3,862569,2948279,276250522769⟩,
  ⟨5581,3,862713,2944052,276293889027⟩,
  ⟨5591,3,862892,2938785,276347795694⟩,
  ⟨5623,3,863463,2922058,276519754952⟩,
  ⟨5639,3,863747,2913766,276605282849⟩,
  ⟨5641,3,863782,2912732,276615823259⟩,
  ⟨5647,3,863888,2909637,276647745643⟩,
  ⟨5651,3,863959,2907577,276669127617⟩,
  ⟨5653,3,863995,2906548,276679969182⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_43 : Allowance.Span plan29 false 5527 5655 41107672 3869243776003 :=
  Allowance.paid (xs:=terms29_43) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_44 : List Term :=
  [⟨5657,3,864065,2904493,276701050001⟩,
  ⟨5659,3,864101,2903466,276711891566⟩,
  ⟨5669,3,864277,2898343,276764894770⟩,
  ⟨5683,3,864524,2891202,276839279948⟩,
  ⟨5689,3,864629,2888152,276870901177⟩,
  ⟨5693,3,864700,2886123,276892283151⟩,
  ⟨5701,3,864840,2882072,276934444791⟩,
  ⟨5711,3,865015,2877025,276987146840⟩,
  ⟨5717,3,865120,2874005,277018768069⟩,
  ⟨5737,3,865470,2863984,277124172168⟩,
  ⟨5741,3,865539,2861988,277144951833⟩,
  ⟨5743,3,865574,2860991,277155492243⟩,
  ⟨5749,3,865679,2858005,277187113472⟩,
  ⟨5779,3,866199,2843166,277343713847⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_44 : Allowance.Span plan29 false 5655 5783 40293015 3877676103876 :=
  Allowance.paid (xs:=terms29_44) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_45 : List Term :=
  [⟨5783,3,866268,2841199,277364493512⟩,
  ⟨5791,3,866407,2837273,277406353997⟩,
  ⟨5801,3,866579,2832381,277458152582⟩,
  ⟨5807,3,866682,2829454,277489171503⟩,
  ⟨5813,3,866786,2826533,277520491578⟩,
  ⟨5821,3,866923,2822648,277561749753⟩,
  ⟨5827,3,867026,2819741,277592768674⟩,
  ⟨5839,3,867232,2813945,277654806515⟩,
  ⟨5843,3,867300,2812018,277675285025⟩,
  ⟨5849,3,867403,2809133,277706303946⟩,
  ⟨5851,3,867437,2808173,277716543201⟩,
  ⟨5857,3,867540,2805295,277747562121⟩,
  ⟨5861,3,867608,2803381,277768040632⟩,
  ⟨5867,3,867710,2800513,277798758398⟩,
  ⟨5869,3,867744,2799559,277808997653⟩,
  ⟨5879,3,867915,2794796,277860495084⟩,
  ⟨5881,3,867949,2793845,277870734339⟩,
  ⟨5897,3,868220,2786264,277952347227⟩,
  ⟨5903,3,868322,2783431,277983064993⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_45 : Allowance.Span plan29 false 5783 5911 53419582 5275936120733 :=
  Allowance.paid (xs:=terms29_45) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_46 : List Term :=
  [⟨5923,3,868660,2774031,278084855236⟩,
  ⟨5927,3,868728,2772158,278105333747⟩,
  ⟨5939,3,868930,2766556,278166166969⟩,
  ⟨5953,3,869166,2760049,278237239447⟩,
  ⟨5981,3,869635,2747125,278378480939⟩,
  ⟨5987,3,869735,2744372,278408596395⟩,
  ⟨6007,3,870069,2735233,278509182021⟩,
  ⟨6011,3,870135,2733413,278529058222⟩,
  ⟨6029,3,870434,2725251,278619103438⟩,
  ⟨6037,3,870567,2721639,278659156995⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_46 : Allowance.Span plan29 false 5911 6039 27479827 2783697173409 :=
  Allowance.paid (xs:=terms29_46) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_47 : List Term :=
  [⟨6043,3,870666,2718936,278688971297⟩,
  ⟨6047,3,870732,2717137,278708847499⟩,
  ⟨6053,3,870831,2714443,278738661801⟩,
  ⟨6067,3,871062,2708178,278808228506⟩,
  ⟨6073,3,871161,2705502,278838042808⟩,
  ⟨6079,3,871260,2702832,278867857110⟩,
  ⟨6089,3,871424,2698392,278917246459⟩,
  ⟨6091,3,871457,2697506,278927184560⟩,
  ⟨6101,3,871621,2693084,278976573909⟩,
  ⟨6113,3,871818,2687796,279035901358⟩,
  ⟨6121,3,871949,2684283,279075352607⟩,
  ⟨6131,3,872112,2679904,279124440801⟩,
  ⟨6133,3,872144,2679030,279134077747⟩,
  ⟨6143,3,872307,2674668,279183165941⟩,
  ⟨6151,3,872437,2671189,279222316035⟩,
  ⟨6163,3,872632,2665987,279281041176⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_47 : Allowance.Span plan29 false 6039 6167 43098867 4463527909614 :=
  Allowance.paid (xs:=terms29_47) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_48 : List Term :=
  [⟨6173,3,872795,2661667,279330129370⟩,
  ⟨6197,3,873183,2651357,279446977342⟩,
  ⟨6199,3,873215,2650502,279456614288⟩,
  ⟨6203,3,873279,2648792,279475888180⟩,
  ⟨6211,3,873408,2645380,279514737120⟩,
  ⟨6217,3,873505,2642827,279543949113⟩,
  ⟨6221,3,873569,2641127,279563223005⟩,
  ⟨6229,3,873698,2637735,279602071944⟩,
  ⟨6247,3,873986,2630133,279688804459⟩,
  ⟨6257,3,874146,2625929,279736989190⟩,
  ⟨6263,3,874242,2623413,279765900028⟩,
  ⟨6269,3,874338,2620902,279794810867⟩,
  ⟨6271,3,874370,2620065,279804447813⟩,
  ⟨6277,3,874465,2617561,279833057497⟩,
  ⟨6287,3,874624,2613397,279880941073⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_48 : Allowance.Span plan29 false 6167 6295 39530787 4194438541289 :=
  Allowance.paid (xs:=terms29_48) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_49 : List Term :=
  [⟨6299,3,874815,2608417,279938461595⟩,
  ⟨6301,3,874847,2607589,279948098541⟩,
  ⟨6311,3,875005,2603457,279995680963⟩,
  ⟨6317,3,875100,2600983,280024290647⟩,
  ⟨6323,3,875195,2598515,280052900331⟩,
  ⟨6329,3,875290,2596051,280081510014⟩,
  ⟨6337,3,875417,2592773,280119756644⟩,
  ⟨6343,3,875511,2590320,280148065174⟩,
  ⟨6353,3,875669,2586242,280195647595⟩,
  ⟨6359,3,875763,2583802,280223956125⟩,
  ⟨6361,3,875795,2582989,280233593071⟩,
  ⟨6367,3,875889,2580555,280261901600⟩,
  ⟨6373,3,875983,2578125,280290210129⟩,
  ⟨6379,3,876077,2575699,280318518659⟩,
  ⟨6389,3,876234,2571667,280365799926⟩,
  ⟨6397,3,876359,2568451,280403444246⟩,
  ⟨6421,3,876733,2558849,280516076054⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_49 : Allowance.Span plan29 false 6295 6423 43984484 4763117911314 :=
  Allowance.paid (xs:=terms29_49) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_50 : List Term :=
  [⟨6427,3,876827,2556460,280544384584⟩,
  ⟨6449,3,877169,2547737,280647379446⟩,
  ⟨6451,3,877200,2546947,280656715237⟩,
  ⟨6469,3,877478,2539859,280740436207⟩,
  ⟨6473,3,877540,2538290,280759107790⟩,
  ⟨6481,3,877664,2535156,280796450956⟩,
  ⟨6491,3,877818,2531250,280842828759⟩,
  ⟨6521,3,878279,2519603,280981661015⟩,
  ⟨6529,3,878401,2516515,281018401872⟩,
  ⟨6547,3,878677,2509595,281101520532⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_50 : Allowance.Span plan29 false 6423 6551 25341412 2808088886398 :=
  Allowance.paid (xs:=terms29_50) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_51 : List Term :=
  [⟨6551,3,878738,2508063,281119890961⟩,
  ⟨6553,3,878768,2507297,281128925598⟩,
  ⟨6563,3,878921,2503476,281175002247⟩,
  ⟨6569,3,879012,2501189,281202407312⟩,
  ⟨6571,3,879043,2500428,281211743104⟩,
  ⟨6577,3,879134,2498146,281239148169⟩,
  ⟨6581,3,879195,2496628,281257518598⟩,
  ⟨6599,3,879468,2489817,281339733795⟩,
  ⟨6607,3,879589,2486802,281376173497⟩,
  ⟨6619,3,879770,2482292,281430682474⟩,
  ⟨6637,3,880042,2475559,281512596516⟩,
  ⟨6653,3,880283,2469605,281585174767⟩,
  ⟨6659,3,880373,2467379,281612278678⟩,
  ⟨6661,3,880403,2466638,281621313315⟩,
  ⟨6673,3,880583,2462202,281675521137⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_51 : Allowance.Span plan29 false 6551 6679 37315521 4220488110168 :=
  Allowance.paid (xs:=terms29_51) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_52 : List Term :=
  [⟨6679,3,880673,2459990,281702625048⟩,
  ⟨6689,3,880822,2456311,281747497078⟩,
  ⟨6691,3,880852,2455577,281756531715⟩,
  ⟨6701,3,881002,2451912,281801704900⟩,
  ⟨6703,3,881032,2451180,281810739537⟩,
  ⟨6709,3,881121,2448988,281837542294⟩,
  ⟨6719,3,881270,2445342,281882414324⟩,
  ⟨6733,3,881478,2440257,281945054474⟩,
  ⟨6737,3,881538,2438808,281963123748⟩,
  ⟨6761,3,881893,2430150,282070033619⟩,
  ⟨6763,3,881923,2429431,282079068256⟩,
  ⟨6779,3,882159,2423696,282150140734⟩,
  ⟨6781,3,882188,2422981,282158874217⟩,
  ⟨6791,3,882336,2419413,282203445092⟩,
  ⟨6793,3,882365,2418700,282212178575⟩,
  ⟨6803,3,882512,2415144,282256448296⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_52 : Allowance.Span plan29 false 6679 6807 39007880 4511577421907 :=
  Allowance.paid (xs:=terms29_52) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_53 : List Term :=
  [⟨6823,3,882806,2408064,282344987739⟩,
  ⟨6827,3,882865,2406653,282362755858⟩,
  ⟨6829,3,882894,2405948,282371489341⟩,
  ⟨6833,3,882952,2404539,282388956306⟩,
  ⟨6841,3,883069,2401727,282424191390⟩,
  ⟨6857,3,883303,2396122,282494661559⟩,
  ⟨6863,3,883390,2394027,282520862006⟩,
  ⟨6869,3,883478,2391935,282547363608⟩,
  ⟨6871,3,883507,2391239,282556097090⟩,
  ⟨6883,3,883681,2387069,282608497985⟩,
  ⟨6899,3,883914,2381532,282678666999⟩,
  ⟨6907,3,884030,2378774,282713600929⟩,
  ⟨6911,3,884087,2377397,282730766739⟩,
  ⟨6917,3,884174,2375334,282756967186⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_53 : Allowance.Span plan29 false 6807 6935 33500360 3955499864735 :=
  Allowance.paid (xs:=terms29_53) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_54 : List Term :=
  [⟨6947,3,884607,2365075,282887367114⟩,
  ⟨6949,3,884636,2364394,282896100596⟩,
  ⟨6959,3,884780,2360996,282939466854⟩,
  ⟨6961,3,884808,2360318,282947899182⟩,
  ⟨6967,3,884894,2358285,282973798475⟩,
  ⟨6971,3,884952,2356931,282991265439⟩,
  ⟨6977,3,885038,2354904,283017164732⟩,
  ⟨6983,3,885124,2352880,283043064025⟩,
  ⟨6991,3,885238,2350188,283077395646⟩,
  ⟨6997,3,885324,2348172,283103294938⟩,
  ⟨7001,3,885381,2346830,283120460749⟩,
  ⟨7013,3,885553,2342814,283172259334⟩,
  ⟨7019,3,885638,2340811,283197857472⟩,
  ⟨7027,3,885752,2338146,283232189093⟩,
  ⟨7039,3,885923,2334159,283283686524⟩,
  ⟨7043,3,885979,2332833,283300551180⟩,
  ⟨7057,3,886178,2328205,283360480938⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_54 : Allowance.Span plan29 false 6935 7063 39935941 4812544302291 :=
  Allowance.paid (xs:=terms29_54) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_55 : List Term :=
  [⟨7069,3,886348,2324252,283411677215⟩,
  ⟨7079,3,886489,2320968,283454140009⟩,
  ⟨7103,3,886828,2313125,283556231407⟩,
  ⟨7109,3,886912,2311172,283581528390⟩,
  ⟨7121,3,887081,2307277,283632423512⟩,
  ⟨7127,3,887165,2305334,283657720496⟩,
  ⟨7129,3,887193,2304687,283666152824⟩,
  ⟨7151,3,887501,2297596,283758908430⟩,
  ⟨7159,3,887613,2295028,283792637742⟩,
  ⟨7177,3,887864,2289271,283868227538⟩,
  ⟨7187,3,888003,2286086,283910088023⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_55 : Allowance.Span plan29 false 7063 7191 25354796 3120289735586 :=
  Allowance.paid (xs:=terms29_55) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_56 : List Term :=
  [⟨7193,3,888087,2284178,283935385006⟩,
  ⟨7207,3,888281,2279741,283993808992⟩,
  ⟨7211,3,888337,2278476,284010673648⟩,
  ⟨7213,3,888365,2277844,284019105976⟩,
  ⟨7219,3,888448,2275951,284044101805⟩,
  ⟨7229,3,888586,2272802,284085661135⟩,
  ⟨7237,3,888697,2270289,284119089292⟩,
  ⟨7243,3,888780,2268408,284144085121⟩,
  ⟨7247,3,888835,2267156,284160648623⟩,
  ⟨7253,3,888918,2265280,284185644452⟩,
  ⟨7283,3,889330,2255948,284309720133⟩,
  ⟨7297,3,889522,2251619,284367541810⟩,
  ⟨7307,3,889659,2248537,284408799986⟩,
  ⟨7309,3,889687,2247922,284417232313⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_56 : Allowance.Span plan29 false 7191 7319 31744151 3978201498292 :=
  Allowance.paid (xs:=terms29_56) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_57 : List Term :=
  [⟨7321,3,889851,2244236,284466621662⟩,
  ⟨7331,3,889987,2241175,284507578684⟩,
  ⟨7333,3,890014,2240563,284515709857⟩,
  ⟨7349,3,890232,2235685,284581361552⟩,
  ⟨7351,3,890260,2235076,284589793880⟩,
  ⟨7369,3,890504,2229616,284663275595⟩,
  ⟨7393,3,890829,2222377,284761150829⟩,
  ⟨7411,3,891073,2216979,284834632543⟩,
  ⟨7417,3,891153,2215185,284858724908⟩,
  ⟨7433,3,891369,2210416,284923774295⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_57 : Allowance.Span plan29 false 7319 7447 22291308 2846702623805 :=
  Allowance.paid (xs:=terms29_57) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_58 : List Term :=
  [⟨7451,3,891611,2205075,284996653700⟩,
  ⟨7457,3,891691,2203301,285020746065⟩,
  ⟨7459,3,891718,2202710,285028877239⟩,
  ⟨7477,3,891959,2197407,285101455489⟩,
  ⟨7481,3,892013,2196231,285117717836⟩,
  ⟨7487,3,892093,2194471,285141810201⟩,
  ⟨7489,3,892120,2193885,285149941375⟩,
  ⟨7499,3,892253,2190959,285189994932⟩,
  ⟨7507,3,892360,2188624,285222218471⟩,
  ⟨7517,3,892493,2185712,285262272028⟩,
  ⟨7523,3,892573,2183969,285286364393⟩,
  ⟨7529,3,892652,2182228,285310155604⟩,
  ⟨7537,3,892758,2179911,285342077988⟩,
  ⟨7541,3,892812,2178755,285358340335⟩,
  ⟨7547,3,892891,2177022,285382131546⟩,
  ⟨7549,3,892918,2176446,285390262719⟩,
  ⟨7559,3,893050,2173566,285430015122⟩,
  ⟨7561,3,893076,2172991,285437845141⟩,
  ⟨7573,3,893235,2169547,285485728717⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_58 : Allowance.Span plan29 false 7447 7575 41552810 5419654608901 :=
  Allowance.paid (xs:=terms29_58) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_59 : List Term :=
  [⟨7577,3,893288,2168402,285501689909⟩,
  ⟨7583,3,893367,2166686,285525481120⟩,
  ⟨7589,3,893446,2164972,285549272330⟩,
  ⟨7591,3,893472,2164402,285557102349⟩,
  ⟨7603,3,893630,2160985,285604684771⟩,
  ⟨7607,3,893683,2159849,285620645963⟩,
  ⟨7621,3,893867,2155881,285676058403⟩,
  ⟨7639,3,894103,2150800,285747130881⟩,
  ⟨7643,3,894155,2149674,285762790918⟩,
  ⟨7649,3,894234,2147988,285786582129⟩,
  ⟨7669,3,894495,2142385,285865183471⟩,
  ⟨7673,3,894547,2141268,285880843508⟩,
  ⟨7681,3,894651,2139038,285912163583⟩,
  ⟨7687,3,894729,2137368,285935653640⟩,
  ⟨7691,3,894781,2136256,285951313677⟩,
  ⟨7699,3,894885,2134036,285982633752⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_59 : Allowance.Span plan29 false 7575 7703 34419990 4571859230404 :=
  Allowance.paid (xs:=terms29_59) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_60 : List Term :=
  [⟨7703,3,894937,2132928,285998293789⟩,
  ⟨7717,3,895119,2129058,286053103921⟩,
  ⟨7723,3,895196,2127404,286076292822⟩,
  ⟨7727,3,895248,2126302,286091952860⟩,
  ⟨7741,3,895429,2122456,286146461836⟩,
  ⟨7753,3,895584,2119171,286193140794⟩,
  ⟨7757,3,895636,2118078,286208800832⟩,
  ⟨7759,3,895661,2117532,286216329696⟩,
  ⟨7789,3,896047,2109375,286332575359⟩,
  ⟨7793,3,896099,2108292,286348235396⟩,
  ⟨7817,3,896406,2101818,286440689848⟩,
  ⟨7823,3,896483,2100206,286463878750⟩,
  ⟨7829,3,896560,2098596,286487067652⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_60 : Allowance.Span plan29 false 7703 7831 27511216 3721056823555 :=
  Allowance.paid (xs:=terms29_60) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_61 : List Term :=
  [⟨7841,3,896713,2095384,286533144300⟩,
  ⟨7853,3,896866,2092182,286579220949⟩,
  ⟨7867,3,897044,2088458,286632826462⟩,
  ⟨7873,3,897120,2086866,286655714209⟩,
  ⟨7877,3,897171,2085806,286671073092⟩,
  ⟨7879,3,897196,2085277,286678601956⟩,
  ⟨7883,3,897247,2084219,286693960839⟩,
  ⟨7901,3,897475,2079470,286762624080⟩,
  ⟨7907,3,897551,2077892,286785511827⟩,
  ⟨7919,3,897703,2074743,286831287321⟩,
  ⟨7927,3,897803,2072648,286861402778⟩,
  ⟨7933,3,897879,2071081,286884290525⟩,
  ⟨7937,3,897930,2070037,286899649408⟩,
  ⟨7949,3,898081,2066911,286945123748⟩,
  ⟨7951,3,898106,2066391,286952652612⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_61 : Allowance.Span plan29 false 7831 7959 31197365 4301367084106 :=
  Allowance.paid (xs:=terms29_61) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_62 : List Term :=
  [⟨7963,3,898257,2063277,286998126951⟩,
  ⟨7993,3,898633,2055532,287111361069⟩,
  ⟨8009,3,898833,2051425,287171591982⟩,
  ⟨8011,3,898858,2050913,287179120846⟩,
  ⟨8017,3,898932,2049378,287201406284⟩,
  ⟨8039,3,899206,2043769,287283922635⟩,
  ⟨8053,3,899380,2040215,287336323530⟩,
  ⟨8059,3,899455,2038696,287358910123⟩,
  ⟨8069,3,899579,2036169,287396253289⟩,
  ⟨8081,3,899728,2033145,287441125319⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_62 : Allowance.Span plan29 false 7959 8087 20462519 2872478142028 :=
  Allowance.paid (xs:=terms29_62) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_63 : List Term :=
  [⟨8087,3,899802,2031636,287463410757⟩,
  ⟨8089,3,899827,2031134,287470939621⟩,
  ⟨8093,3,899876,2030130,287485696195⟩,
  ⟨8101,3,899975,2028125,287515510497⟩,
  ⟨8111,3,900098,2025624,287552552509⟩,
  ⟨8117,3,900172,2024127,287574837947⟩,
  ⟨8123,3,900246,2022631,287597123385⟩,
  ⟨8147,3,900541,2016672,287685963982⟩,
  ⟨8161,3,900713,2013212,287737762568⟩,
  ⟨8167,3,900786,2011733,287759746851⟩,
  ⟨8171,3,900835,2010748,287774503425⟩,
  ⟨8179,3,900933,2008781,287804016572⟩,
  ⟨8191,3,901080,2005838,287848286294⟩,
  ⟨8209,3,901299,2001439,287914239144⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_63 : Allowance.Span plan29 false 8087 8215 28261830 4027184589747 :=
  Allowance.paid (xs:=terms29_63) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_64 : List Term :=
  [⟨8219,3,901421,1999004,287950980001⟩,
  ⟨8221,3,901445,1998517,287958207711⟩,
  ⟨8231,3,901567,1996089,287994948568⟩,
  ⟨8233,3,901591,1995604,288002176277⟩,
  ⟨8237,3,901640,1994635,288016932851⟩,
  ⟨8243,3,901712,1993183,288038615980⟩,
  ⟨8263,3,901955,1988358,288111796540⟩,
  ⟨8269,3,902027,1986915,288133479669⟩,
  ⟨8273,3,902076,1985954,288148236242⟩,
  ⟨8287,3,902245,1982599,288199131364⟩,
  ⟨8291,3,902293,1981642,288213586783⟩,
  ⟨8293,3,902317,1981164,288220814493⟩,
  ⟨8297,3,902365,1980209,288235269912⟩,
  ⟨8311,3,902534,1976873,288286165034⟩,
  ⟨8317,3,902606,1975446,288307848163⟩,
  ⟨8329,3,902750,1972600,288351214420⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_64 : Allowance.Span plan29 false 8215 8343 31788792 4610169404008 :=
  Allowance.paid (xs:=terms29_64) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_65 : List Term :=
  [⟨8353,3,903038,1966931,288437946936⟩,
  ⟨8363,3,903158,1964579,288474085484⟩,
  ⟨8369,3,903229,1963171,288495467458⟩,
  ⟨8377,3,903325,1961296,288524378296⟩,
  ⟨8387,3,903444,1958957,288560215690⟩,
  ⟨8389,3,903468,1958490,288567443399⟩,
  ⟨8419,3,903825,1951510,288674955580⟩,
  ⟨8423,3,903873,1950583,288689410999⟩,
  ⟨8429,3,903944,1949195,288710792973⟩,
  ⟨8431,3,903968,1948732,288718020683⟩,
  ⟨8443,3,904110,1945962,288760784631⟩,
  ⟨8447,3,904157,1945040,288774938896⟩,
  ⟨8461,3,904323,1941822,288824930554⟩,
  ⟨8467,3,904394,1940446,288846312528⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_65 : Allowance.Span plan29 false 8343 8471 27346714 4041059684107 :=
  Allowance.paid (xs:=terms29_65) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_66 : List Term :=
  [⟨8501,3,904794,1932684,288966774355⟩,
  ⟨8513,3,904935,1929959,289009237149⟩,
  ⟨8521,3,905029,1928147,289037545678⟩,
  ⟨8527,3,905100,1926790,289058927652⟩,
  ⟨8537,3,905217,1924533,289094162737⟩,
  ⟨8539,3,905240,1924082,289101089292⟩,
  ⟨8543,3,905287,1923181,289115243556⟩,
  ⟨8563,3,905521,1918689,289185713725⟩,
  ⟨8573,3,905638,1916450,289220948809⟩,
  ⟨8581,3,905731,1914663,289248956184⟩,
  ⟨8597,3,905917,1911100,289304970934⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_66 : Allowance.Span plan29 false 8471 8599 21150278 3180343570071 :=
  Allowance.paid (xs:=terms29_66) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_67 : List Term :=
  [⟨8599,3,905941,1910655,289312198643⟩,
  ⟨8609,3,906057,1908435,289347132573⟩,
  ⟨8623,3,906219,1905337,289395919613⟩,
  ⟨8627,3,906266,1904453,289410073877⟩,
  ⟨8629,3,906289,1904012,289417000432⟩,
  ⟨8641,3,906428,1901367,289458860917⟩,
  ⟨8647,3,906497,1900048,289479640582⟩,
  ⟨8663,3,906682,1896538,289535354177⟩,
  ⟨8669,3,906751,1895225,289556133842⟩,
  ⟨8677,3,906844,1893478,289584141217⟩,
  ⟨8681,3,906890,1892605,289597994327⟩,
  ⟨8689,3,906982,1890862,289625700547⟩,
  ⟨8693,3,907028,1889992,289639553657⟩,
  ⟨8699,3,907097,1888688,289660333323⟩,
  ⟨8707,3,907189,1886953,289688039543⟩,
  ⟨8713,3,907258,1885653,289708819208⟩,
  ⟨8719,3,907326,1884356,289729297718⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_67 : Allowance.Span plan29 false 8599 8727 32238657 4922146194196 :=
  Allowance.paid (xs:=terms29_67) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_68 : List Term :=
  [⟨8731,3,907464,1881765,289770857049⟩,
  ⟨8737,3,907533,1880473,289791636714⟩,
  ⟨8741,3,907578,1879612,289805188669⟩,
  ⟨8747,3,907647,1878323,289825968334⟩,
  ⟨8753,3,907716,1877035,289846747999⟩,
  ⟨8761,3,907807,1875321,289874153065⟩,
  ⟨8779,3,908012,1871475,289935889751⟩,
  ⟨8783,3,908058,1870623,289949742861⟩,
  ⟨8803,3,908285,1866373,290018104948⟩,
  ⟨8807,3,908331,1865525,290031958058⟩,
  ⟨8819,3,908467,1862986,290072915079⟩,
  ⟨8821,3,908490,1862564,290079841634⟩,
  ⟨8831,3,908603,1860454,290113872100⟩,
  ⟨8837,3,908671,1859191,290134350611⟩,
  ⟨8839,3,908693,1858770,290140976011⟩,
  ⟨8849,3,908806,1856670,290175006477⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_68 : Allowance.Span plan29 false 8727 8855 29907160 4639567209360 :=
  Allowance.paid (xs:=terms29_68) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_69 : List Term :=
  [⟨8861,3,908942,1854155,290215963498⟩,
  ⟨8863,3,908965,1853736,290222890053⟩,
  ⟨8867,3,909010,1852900,290236442009⟩,
  ⟨8887,3,909235,1848730,290304201786⟩,
  ⟨8893,3,909302,1847482,290324379142⟩,
  ⟨8923,3,909639,1841270,290425868231⟩,
  ⟨8929,3,909706,1840033,290446045587⟩,
  ⟨8933,3,909751,1839209,290459597543⟩,
  ⟨8941,3,909841,1837563,290486701454⟩,
  ⟨8951,3,909953,1835510,290520430765⟩,
  ⟨8963,3,910087,1833052,290560785477⟩,
  ⟨8969,3,910153,1831826,290580661679⟩,
  ⟨8971,3,910176,1831417,290587588234⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_69 : Allowance.Span plan29 false 8855 8983 23946883 3775371555458 :=
  Allowance.paid (xs:=terms29_69) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_70 : List Term :=
  [⟨8999,3,910487,1825718,290681247304⟩,
  ⟨9001,3,910510,1825312,290688173859⟩,
  ⟨9007,3,910576,1824096,290708050061⟩,
  ⟨9011,3,910621,1823287,290721602016⟩,
  ⟨9013,3,910643,1822882,290728227417⟩,
  ⟨9029,3,910820,1819651,290781531775⟩,
  ⟨9041,3,910953,1817236,290821585332⟩,
  ⟨9043,3,910975,1816834,290828210733⟩,
  ⟨9049,3,911041,1815629,290848086934⟩,
  ⟨9059,3,911152,1813625,290881515091⟩,
  ⟨9067,3,911240,1812024,290908016693⟩,
  ⟨9091,3,911505,1807240,290987822653⟩,
  ⟨9103,3,911636,1804857,291027273901⟩,
  ⟨9109,3,911702,1803668,291047150103⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_70 : Allowance.Span plan29 false 8983 9111 25432059 4071658493872 :=
  Allowance.paid (xs:=terms29_70) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_71 : List Term :=
  [⟨9127,3,911900,1800111,291106778707⟩,
  ⟨9133,3,911965,1798928,291126353754⟩,
  ⟨9137,3,912009,1798141,291139604555⟩,
  ⟨9151,3,912162,1795389,291185681204⟩,
  ⟨9157,3,912228,1794213,291205557405⟩,
  ⟨9161,3,912272,1793429,291218808206⟩,
  ⟨9173,3,912402,1791083,291257958300⟩,
  ⟨9181,3,912490,1789522,291284459902⟩,
  ⟨9187,3,912555,1788353,291304034948⟩,
  ⟨9199,3,912686,1786020,291343486197⟩,
  ⟨9203,3,912729,1785244,291356435843⟩,
  ⟨9209,3,912794,1784080,291376010890⟩,
  ⟨9221,3,912924,1781758,291415160984⟩,
  ⟨9227,3,912989,1780600,291434736030⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_71 : Allowance.Span plan29 false 9111 9239 25066871 4077755066925 :=
  Allowance.paid (xs:=terms29_71) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_72 : List Term :=
  [⟨9239,3,913119,1778287,291473886124⟩,
  ⟨9241,3,913141,1777902,291480511525⟩,
  ⟨9257,3,913314,1774828,291532611265⟩,
  ⟨9277,3,913530,1771002,291597660651⟩,
  ⟨9281,3,913573,1770238,291610610297⟩,
  ⟨9283,3,913595,1769857,291617235698⟩,
  ⟨9293,3,913702,1767952,291649459237⟩,
  ⟨9311,3,913896,1764534,291707883223⟩,
  ⟨9319,3,913982,1763019,291733782515⟩,
  ⟨9323,3,914024,1762263,291746431007⟩,
  ⟨9337,3,914175,1759620,291791905347⟩,
  ⟨9341,3,914217,1758866,291804553839⟩,
  ⟨9343,3,914239,1758490,291811179239⟩,
  ⟨9349,3,914303,1757361,291830453131⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_72 : Allowance.Span plan29 false 9239 9367 24734219 4083388163098 :=
  Allowance.paid (xs:=terms29_72) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_73 : List Term :=
  [⟨9371,3,914538,1753235,291901224455⟩,
  ⟨9377,3,914602,1752113,291920498347⟩,
  ⟨9391,3,914751,1749501,291965370377⟩,
  ⟨9397,3,914815,1748384,291984644270⟩,
  ⟨9403,3,914879,1747268,292003918162⟩,
  ⟨9413,3,914985,1745411,292035840546⟩,
  ⟨9419,3,915049,1744299,292055114438⟩,
  ⟨9421,3,915070,1743929,292061438684⟩,
  ⟨9431,3,915176,1742080,292093361068⟩,
  ⟨9433,3,915197,1741710,292099685314⟩,
  ⟨9437,3,915240,1740972,292112634960⟩,
  ⟨9439,3,915261,1740603,292118959206⟩,
  ⟨9461,3,915494,1736555,292189128220⟩,
  ⟨9463,3,915515,1736188,292195452466⟩,
  ⟨9467,3,915557,1735454,292208100958⟩,
  ⟨9473,3,915621,1734355,292227374850⟩,
  ⟨9479,3,915684,1733257,292246347588⟩,
  ⟨9491,3,915810,1731066,292284293064⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_73 : Allowance.Span plan29 false 9367 9495 31356380 5257703386973 :=
  Allowance.paid (xs:=terms29_73) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_74 : List Term :=
  [⟨9497,3,915874,1729972,292303566956⟩,
  ⟨9511,3,916021,1727425,292347836677⟩,
  ⟨9521,3,916126,1725611,292379457907⟩,
  ⟨9533,3,916252,1723438,292417403382⟩,
  ⟨9539,3,916315,1722354,292436376120⟩,
  ⟨9547,3,916399,1720911,292461673103⟩,
  ⟨9551,3,916441,1720190,292474321595⟩,
  ⟨9587,3,916817,1713730,292587555712⟩,
  ⟨9601,3,916963,1711230,292631524279⟩,
  ⟨9613,3,917088,1709094,292669168600⟩,
  ⟨9619,3,917150,1708028,292687840183⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_74 : Allowance.Span plan29 false 9495 9623 18911983 3217396724514 :=
  Allowance.paid (xs:=terms29_74) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_75 : List Term :=
  [⟨9623,3,917192,1707318,292700488675⟩,
  ⟨9629,3,917254,1706254,292719160258⟩,
  ⟨9631,3,917275,1705900,292725484504⟩,
  ⟨9643,3,917399,1703776,292762827670⟩,
  ⟨9649,3,917461,1702717,292781499253⟩,
  ⟨9661,3,917586,1700602,292819143574⟩,
  ⟨9677,3,917751,1697790,292868834078⟩,
  ⟨9679,3,917772,1697439,292875158324⟩,
  ⟨9689,3,917875,1695687,292906177244⟩,
  ⟨9697,3,917958,1694288,292931173073⟩,
  ⟨9719,3,918184,1690452,292999234005⟩,
  ⟨9721,3,918205,1690104,293005558251⟩,
  ⟨9733,3,918328,1688020,293042600263⟩,
  ⟨9739,3,918390,1686980,293061271846⟩,
  ⟨9743,3,918431,1686287,293073619183⟩,
  ⟨9749,3,918492,1685250,293091989612⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_75 : Allowance.Span plan29 false 9623 9751 27138864 4686364219813 :=
  Allowance.paid (xs:=terms29_75) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_76 : List Term :=
  [⟨9767,3,918677,1682143,293147703207⟩,
  ⟨9769,3,918697,1681799,293153726298⟩,
  ⟨9781,3,918820,1679735,293190768310⟩,
  ⟨9787,3,918882,1678706,293209439893⟩,
  ⟨9791,3,918922,1678020,293221486076⟩,
  ⟨9803,3,919045,1675965,293258528087⟩,
  ⟨9811,3,919126,1674599,293282921607⟩,
  ⟨9817,3,919188,1673575,293301593190⟩,
  ⟨9829,3,919310,1671532,293338334048⟩,
  ⟨9833,3,919350,1670852,293350380230⟩,
  ⟨9839,3,919411,1669833,293368750659⟩,
  ⟨9851,3,919533,1667798,293405491516⟩,
  ⟨9857,3,919594,1666783,293423861945⟩,
  ⟨9859,3,919615,1666445,293430186190⟩,
  ⟨9871,3,919736,1664419,293466625893⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_76 : Allowance.Span plan29 false 9751 9879 25102204 4399549797149 :=
  Allowance.paid (xs:=terms29_76) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_77 : List Term :=
  [⟨9883,3,919858,1662398,293503366750⟩,
  ⟨9887,3,919898,1661725,293515412933⟩,
  ⟨9901,3,920040,1659375,293558176881⟩,
  ⟨9907,3,920100,1658370,293576246155⟩,
  ⟨9923,3,920262,1655696,293625033195⟩,
  ⟨9929,3,920322,1654695,293643102469⟩,
  ⟨9931,3,920342,1654362,293649125561⟩,
  ⟨9941,3,920443,1652697,293679542172⟩,
  ⟨9949,3,920523,1651368,293703634537⟩,
  ⟨9967,3,920704,1648386,293758143514⟩,
  ⟨9973,3,920764,1647394,293776212788⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_77 : Allowance.Span plan29 false 9879 10007 18206466 3229987996955 :=
  Allowance.paid (xs:=terms29_77) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_78 : List Term :=
  [⟨10007,3,921105,1641796,293878906495⟩,
  ⟨10009,3,921124,1641468,293884628432⟩,
  ⟨10037,3,921404,1636888,293968951711⟩,
  ⟨10039,3,921424,1636562,293974974802⟩,
  ⟨10061,3,921643,1632983,294040927652⟩,
  ⟨10067,3,921702,1632010,294058695771⟩,
  ⟨10069,3,921722,1631686,294064718863⟩,
  ⟨10079,3,921821,1630067,294094533165⟩,
  ⟨10091,3,921940,1628128,294130370558⟩,
  ⟨10093,3,921960,1627805,294136393650⟩,
  ⟨10099,3,922020,1626838,294154462924⟩,
  ⟨10103,3,922059,1626194,294166207952⟩,
  ⟨10111,3,922138,1624907,294189999163⟩,
  ⟨10133,3,922356,1621379,294255650858⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_78 : Allowance.Span plan29 false 10007 10135 22838711 4116999421996 :=
  Allowance.paid (xs:=terms29_78) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_79 : List Term :=
  [⟨10139,3,922415,1620419,294273418978⟩,
  ⟨10141,3,922435,1620100,294279442069⟩,
  ⟨10151,3,922533,1618504,294308955217⟩,
  ⟨10159,3,922612,1617229,294332746427⟩,
  ⟨10163,3,922651,1616592,294344491455⟩,
  ⟨10169,3,922710,1615639,294362259575⟩,
  ⟨10177,3,922789,1614368,294386050786⟩,
  ⟨10181,3,922828,1613734,294397795814⟩,
  ⟨10193,3,922946,1611834,294433332053⟩,
  ⟨10211,3,923123,1608992,294486636411⟩,
  ⟨10223,3,923240,1607104,294521871495⟩,
  ⟨10243,3,923435,1603965,294580596636⟩,
  ⟨10247,3,923475,1603339,294592642819⟩,
  ⟨10253,3,923533,1602401,294610109783⟩,
  ⟨10259,3,923592,1601464,294627877903⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_79 : Allowance.Span plan29 false 10135 10263 24175684 4416538227421 :=
  Allowance.paid (xs:=terms29_79) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_80 : List Term :=
  [⟨10267,3,923670,1600216,294651367959⟩,
  ⟨10271,3,923708,1599592,294662811833⟩,
  ⟨10273,3,923728,1599281,294668834924⟩,
  ⟨10289,3,923884,1596794,294715815036⟩,
  ⟨10301,3,924000,1594933,294750748966⟩,
  ⟨10303,3,924020,1594624,294756772057⟩,
  ⟨10313,3,924117,1593077,294785984050⟩,
  ⟨10321,3,924194,1591842,294809172952⟩,
  ⟨10331,3,924291,1590301,294838384945⟩,
  ⟨10333,3,924310,1589993,294844106882⟩,
  ⟨10337,3,924349,1589378,294855851910⟩,
  ⟨10343,3,924407,1588456,294873318875⟩,
  ⟨10357,3,924542,1586309,294913974741⟩,
  ⟨10369,3,924658,1584473,294948908671⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_80 : Allowance.Span plan29 false 10263 10391 22299269 4127076053801 :=
  Allowance.paid (xs:=terms29_80) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_81 : List Term :=
  [⟨10391,3,924870,1581118,295012753439⟩,
  ⟨10399,3,924947,1579901,295035942341⟩,
  ⟨10427,3,925216,1575658,295116952919⟩,
  ⟨10429,3,925235,1575356,295122674856⟩,
  ⟨10433,3,925273,1574752,295134118730⟩,
  ⟨10453,3,925465,1571739,295191940407⟩,
  ⟨10457,3,925503,1571137,295203384280⟩,
  ⟨10459,3,925522,1570837,295209106217⟩,
  ⟨10463,3,925561,1570236,295220851245⟩,
  ⟨10477,3,925694,1568138,295260904802⟩,
  ⟨10487,3,925790,1566642,295289815641⟩,
  ⟨10499,3,925904,1564852,295324147261⟩,
  ⟨10501,3,925923,1564554,295329869198⟩,
  ⟨10513,3,926037,1562768,295364200819⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_81 : Allowance.Span plan29 false 10391 10519 21997688 4132816662155 :=
  Allowance.paid (xs:=terms29_81) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_82 : List Term :=
  [⟨10529,3,926189,1560393,295409976313⟩,
  ⟨10531,3,926208,1560096,295415698250⟩,
  ⟨10559,3,926474,1555959,295495805365⟩,
  ⟨10567,3,926550,1554781,295518693112⟩,
  ⟨10589,3,926758,1551550,295581333262⟩,
  ⟨10597,3,926833,1550379,295603919854⟩,
  ⟨10601,3,926871,1549794,295615363728⟩,
  ⟨10607,3,926927,1548917,295632228383⟩,
  ⟨10613,3,926984,1548041,295649394194⟩,
  ⟨10627,3,927116,1546002,295689146596⟩,
  ⟨10631,3,927153,1545420,295700289315⟩,
  ⟨10639,3,927229,1544258,295723177063⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_82 : Allowance.Span plan29 false 10519 10647 18615590 3547035025435 :=
  Allowance.paid (xs:=terms29_82) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_83 : List Term :=
  [⟨10651,3,927341,1542518,295756906374⟩,
  ⟨10657,3,927398,1541649,295774072184⟩,
  ⟨10663,3,927454,1540782,295790936840⟩,
  ⟨10667,3,927492,1540204,295802380714⟩,
  ⟨10687,3,927679,1537321,295858696618⟩,
  ⟨10691,3,927716,1536746,295869839337⟩,
  ⟨10709,3,927884,1534163,295920433304⟩,
  ⟨10711,3,927903,1533876,295926155241⟩,
  ⟨10723,3,928015,1532159,295959884552⟩,
  ⟨10729,3,928071,1531302,295976749208⟩,
  ⟨10733,3,928108,1530732,295987891927⟩,
  ⟨10739,3,928164,1529876,296004756583⟩,
  ⟨10753,3,928295,1527884,296044207831⟩,
  ⟨10771,3,928462,1525331,296094500643⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_83 : Allowance.Span plan29 false 10647 10775 21484543 4142767411356 :=
  Allowance.paid (xs:=terms29_83) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_84 : List Term :=
  [⟨10781,3,928555,1523916,296122508018⟩,
  ⟨10789,3,928629,1522786,296144793456⟩,
  ⟨10799,3,928721,1521376,296172499676⟩,
  ⟨10831,3,929017,1516880,296261641428⟩,
  ⟨10837,3,929073,1516040,296278506084⟩,
  ⟨10847,3,929165,1514643,296306212304⟩,
  ⟨10853,3,929220,1513805,296322775805⟩,
  ⟨10859,3,929275,1512969,296339339306⟩,
  ⟨10861,3,929294,1512690,296345061243⟩,
  ⟨10867,3,929349,1511855,296361624744⟩,
  ⟨10883,3,929496,1509632,296405894466⟩,
  ⟨10889,3,929551,1508800,296422457967⟩,
  ⟨10891,3,929570,1508523,296428179904⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_84 : Allowance.Span plan29 false 10775 10903 19693915 3851911494401 :=
  Allowance.paid (xs:=terms29_84) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_85 : List Term :=
  [⟨10903,3,929680,1506862,296461306906⟩,
  ⟨10909,3,929735,1506033,296477870407⟩,
  ⟨10937,3,929991,1502177,296554965976⟩,
  ⟨10939,3,930009,1501903,296560386758⟩,
  ⟨10949,3,930101,1500531,296588092979⟩,
  ⟨10957,3,930174,1499435,296610077262⟩,
  ⟨10973,3,930320,1497249,296654045829⟩,
  ⟨10979,3,930374,1496430,296670308175⟩,
  ⟨10987,3,930447,1495341,296692292459⟩,
  ⟨10993,3,930502,1494524,296708855960⟩,
  ⟨11003,3,930593,1493166,296736261025⟩,
  ⟨11027,3,930811,1489916,296801912721⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_85 : Allowance.Span plan29 false 10903 11031 17983567 3559516376457 :=
  Allowance.paid (xs:=terms29_85) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_86 : List Term :=
  [⟨11047,3,930992,1487218,296856421698⟩,
  ⟨11057,3,931082,1485873,296883525609⟩,
  ⟨11059,3,931100,1485604,296888946391⟩,
  ⟨11069,3,931191,1484262,296916351456⟩,
  ⟨11071,3,931209,1483994,296921772239⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_86 : Allowance.Span plan29 false 11031 11083 7426951 1484467017393 :=
  Allowance.paid (xs:=terms29_86) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem primes29 : Allowance.Span plan29 false 23 11083 12628928572 579496680168853 :=
  (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_0 cost29_1) (Allowance.Span.join cost29_2 (Allowance.Span.join cost29_3 cost29_4))) (Allowance.Span.join (Allowance.Span.join cost29_5 cost29_6) (Allowance.Span.join cost29_7 (Allowance.Span.join cost29_8 cost29_9)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_10 cost29_11) (Allowance.Span.join cost29_12 (Allowance.Span.join cost29_13 cost29_14))) (Allowance.Span.join (Allowance.Span.join cost29_15 (Allowance.Span.join cost29_16 cost29_17)) (Allowance.Span.join cost29_18 (Allowance.Span.join cost29_19 cost29_20))))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_21 cost29_22) (Allowance.Span.join cost29_23 (Allowance.Span.join cost29_24 cost29_25))) (Allowance.Span.join (Allowance.Span.join cost29_26 (Allowance.Span.join cost29_27 cost29_28)) (Allowance.Span.join cost29_29 (Allowance.Span.join cost29_30 cost29_31)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_32 cost29_33) (Allowance.Span.join cost29_34 (Allowance.Span.join cost29_35 cost29_36))) (Allowance.Span.join (Allowance.Span.join cost29_37 (Allowance.Span.join cost29_38 cost29_39)) (Allowance.Span.join cost29_40 (Allowance.Span.join cost29_41 cost29_42)))))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_43 cost29_44) (Allowance.Span.join cost29_45 (Allowance.Span.join cost29_46 cost29_47))) (Allowance.Span.join (Allowance.Span.join cost29_48 (Allowance.Span.join cost29_49 cost29_50)) (Allowance.Span.join cost29_51 (Allowance.Span.join cost29_52 cost29_53)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_54 cost29_55) (Allowance.Span.join cost29_56 (Allowance.Span.join cost29_57 cost29_58))) (Allowance.Span.join (Allowance.Span.join cost29_59 (Allowance.Span.join cost29_60 cost29_61)) (Allowance.Span.join cost29_62 (Allowance.Span.join cost29_63 cost29_64))))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_65 cost29_66) (Allowance.Span.join cost29_67 (Allowance.Span.join cost29_68 cost29_69))) (Allowance.Span.join (Allowance.Span.join cost29_70 (Allowance.Span.join cost29_71 cost29_72)) (Allowance.Span.join cost29_73 (Allowance.Span.join cost29_74 cost29_75)))) (Allowance.Span.join (Allowance.Span.join (Allowance.Span.join cost29_76 cost29_77) (Allowance.Span.join cost29_78 (Allowance.Span.join cost29_79 cost29_80))) (Allowance.Span.join (Allowance.Span.join cost29_81 (Allowance.Span.join cost29_82 cost29_83)) (Allowance.Span.join cost29_84 (Allowance.Span.join cost29_85 cost29_86)))))))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private def terms29_sq : List Term :=
  [⟨23,0,627099,24529884,739613473504⟩,
  ⟨29,0,673460,15285864,779016851569⟩,
  ⟨31,7,686798,14720258,421015449659⟩,
  ⟨37,7,722184,10277658,438776542164⟩,
  ⟨41,7,742715,8347464,449081549517⟩,
  ⟨43,7,752241,7580200,453862880190⟩,
  ⟨47,7,770030,6332026,462791611173⟩,
  ⟨53,7,794059,4967286,474852349651⟩,
  ⟨59,3,815508,4800646,262077887698⟩,
  ⟨61,3,822175,4488472,264085685196⟩,
  ⟨67,3,840939,3715018,269736549488⟩,
  ⟨71,3,852536,3305394,273229039000⟩,
  ⟨73,3,858092,3125535,274902253774⟩,
  ⟨79,3,873890,2665987,279659893621⟩,
  ⟨83,3,883769,2413725,282634999587⟩,
  ⟨89,3,897728,2097524,286838816186⟩]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem cost29_sq : Allowance.Span plan29 true 23 97 118652941 6412175831977 :=
  Allowance.paid (xs:=terms29_sq) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem squares29 : Allowance.Span plan29 true 23 97 118652941 6412175831977 := cost29_sq
end Wide
end ChenLoghat
end
end

/- LoghatProfile29Part2 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
lemma logPrice19 : log (19:ℝ) ≤ 294444/100000 := by
  have h := Finite.log_bound (a:=294444) (b:=100000) (x:=19) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  linarith only [h]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_6 : Fits (plan29.menu 6) wheel50.primes [5, 3] [19, 17, 13, 11, 7] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15,logPrice19,logPrice17,logPrice13,logPrice11,logPrice7]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_7 : Fits (plan29.menu 7) wheel50.primes [7, 5, 3] [] 0 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice105]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatProfile29Part0 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_0 : Fits (plan29.menu 0) wheel50.primes [3] [11, 7, 5] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice11,logPrice7,logPrice5]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_1 : Fits (plan29.menu 1) wheel50.primes [3] [13, 11, 7, 5] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice13,logPrice11,logPrice7,logPrice5]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_2 : Fits (plan29.menu 2) wheel50.primes [3] [17, 13, 11, 7, 5] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice3,logPrice17,logPrice13,logPrice11,logPrice7,logPrice5]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatProfile29Part1 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
open Mixed (main alpha beta poly disc)
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_3 : Fits (plan29.menu 3) wheel50.primes [5, 3] [] 0 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_4 : Fits (plan29.menu 4) wheel50.primes [5, 3] [13, 11, 7] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15,logPrice13,logPrice11,logPrice7]
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem fits29_5 : Fits (plan29.menu 5) wheel50.primes [5, 3] [17, 13, 11, 7] 2 := by
  constructor
  · norm_num [plan29,wheel50,v,g,Mixed.main,poly]
  · intro m
    norm_num [plan29,wheel50,v,g,Mixed.rate,alpha,beta,poly,disc]
    linarith only [log_natCast_nonneg m,logPrice15,logPrice17,logPrice13,logPrice11,logPrice7]
end Allowance
end Wide
end ChenLoghat
end
end

/- LoghatPlan29 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
open Prices (Term modulus phi totient_modulus)
namespace Allowance
set_option maxHeartbeats 1200000 in
theorem good29 : Good plan29 z50 := by
  refine ⟨by decide,z50_range.2,?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_0.pays (K:=[19, 17, 13]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_1.pays (K:=[19, 17]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_2.pays (K:=[19]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_3.pays (K:=[19, 17, 13, 11, 7]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_4.pays (K:=[19, 17]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_5.pays (K:=[19]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_6.pays (K:=[]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
  | j+7 =>
    intro N q m hL hz hp hq hzq ha he
    exact fits29_7.pays (K:=[19, 17, 13, 11]) (by decide) good50.frame rfl (by norm_num [g]) hL hz hp hq hzq ha he
end Allowance
end Wide
end ChenLoghat
end
end
