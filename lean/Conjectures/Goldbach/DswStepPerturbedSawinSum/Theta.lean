import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.TgfqtShort.ToricTrace
import Conjectures.Goldbach.TgfqtShort.TraceSeries
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Witt

/- ThetaBound -/
section
open Finset Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.LinearTheta

variable {p : ℕ} [Fact p.Prime] {F G : PS ℂ_[p]} {c : ℂ_[p]} {d : ℕ}

def loss (p n : ℕ) : ℝ := (p:ℝ) ^ (((n / p : ℕ):ℝ) * (9/20))
def cost (p n : ℕ) [Fact p.Prime] := ‖dworkGamma p‖^n * loss p n

lemma prime_gt (p : ℕ) [Fact p.Prime] : (1:ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma loss_one (p n : ℕ) [Fact p.Prime] : 1 ≤ loss p n :=
  Real.one_le_rpow (prime_gt p).le (by positivity)

lemma cost_pos (p n : ℕ) [Fact p.Prime] : 0 < cost p n := by
  have h : 0 < ‖dworkGamma p‖ := by
    rw [norm_dworkGamma]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt _)) _
  exact mul_pos (pow_pos h _) (zero_lt_one.trans_le (loss_one _ _))

lemma cost_mul (p i j : ℕ) [Fact p.Prime] : cost p i * cost p j ≤ cost p (i+j) := by
  have h := prime_gt p
  rw [cost,cost,cost,mul_mul_mul_comm,← pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [loss,loss,loss,← Real.rpow_add (by linarith),← add_mul]
  apply Real.rpow_le_rpow_of_exponent_le h.le
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have he : i/p+j/p ≤ (i+j)/p := by
    apply (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr
    rw [add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  exact_mod_cast he

lemma cost_pow (p d k : ℕ) [Fact p.Prime] : cost p d ^ k ≤ cost p (d*k) := by
  induction k with
  | zero => simp [cost,loss]
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (cost_pos p d).le).trans (cost_mul p _ _)

def ratio (p : ℕ) := (p:ℝ) ^ (-(1:ℝ)/(2*p))

lemma ratio_range (p : ℕ) [Fact p.Prime] : 0 < ratio p ∧ ratio p < 1 := by
  have h := prime_gt p
  have hp := zero_lt_one.trans h
  exact ⟨Real.rpow_pos_of_pos hp _,Real.rpow_lt_one_of_one_lt_of_neg h
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

lemma decay (p n : ℕ) [Fact p.Prime] : cost p n ≤ ratio p ^ n := by
  have h := prime_gt p
  have hp := zero_lt_one.trans h
  rw [cost,loss,norm_dworkGamma,ratio,← Real.rpow_natCast,← Real.rpow_mul hp.le,
    ← Real.rpow_add hp,← Real.rpow_natCast,← Real.rpow_mul hp.le]
  apply Real.rpow_le_rpow_of_exponent_le h.le
  have hn : (((n/p:ℕ):ℝ)) ≤ (n:ℝ)/p := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self n p
  have hle := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n)
    (by linarith : (0:ℝ) < p-1) (by linarith : (p:ℝ)-1 ≤ p)
  rw [show -(1:ℝ)/(p-1)*n = -((n:ℝ)/(p-1)) by ring,
    show -(1:ℝ)/(2*p)*n = -((n:ℝ)/p)/2 by ring]
  linarith [Nat.cast_nonneg (α:=ℝ) (n/p)]

def Controlled (F : PS ℂ_[p]) := ∀ n, ‖PowerSeries.coeff n F‖ ≤ cost p n

lemma Controlled.mul (hF : Controlled F) (hG : Controlled G) : Controlled (F * G) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (cost_pos p n).le ?_
  rintro ⟨i,j⟩ h
  rw [norm_mul]
  exact (mul_le_mul (hF i) (hG j) (norm_nonneg _) (cost_pos _ _).le).trans
    ((mem_antidiagonal.mp h) ▸ cost_mul p i j)

lemma Controlled.summable (h : Controlled F) (hy : ‖c‖ ≤ 1) :
    Summable fun n => ‖PowerSeries.coeff n F * c^n‖ := by
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
    (summable_geometric_of_lt_one (ratio_range p).1.le (ratio_range p).2)
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hy)).trans ((h i).trans (decay p i))

def initial (p : ℕ) [Fact p.Prime] : PS ℂ_[p] := PowerSeries.mk (thCoeff p)

theorem initial_bound (p : ℕ) [Fact p.Prime] : Controlled (initial p) := by
  intro k
  rw [initial,PowerSeries.coeff_mk,cost]
  exact (th_norm k).trans (le_mul_of_one_le_right (by positivity) (loss_one _ _))

def spike (d : ℕ) (c : ℂ_[p]) : PS ℂ_[p] :=
  PowerSeries.mk fun n => if d ∣ n then c^(n/d) / ((n/d).factorial:ℂ_[p]) else 0

lemma spike_coeff (hd : 0 < d) (c : ℂ_[p]) (k : ℕ) :
    PowerSeries.coeff (d*k) (spike d c) = c^k / (k.factorial:ℂ_[p]) := by
  rw [spike,PowerSeries.coeff_mk,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]

lemma spike_control (hd : 0 < d) (hc : ‖c‖ * (p:ℝ) ^ ((1:ℝ)/(p-1)) ≤ cost p d) :
    Controlled (spike d c) := by
  intro k
  by_cases h : d ∣ k
  · obtain ⟨n,rfl⟩ := h
    rw [spike_coeff hd]
    exact (norm_div_factorial_le c n).trans
      ((pow_le_pow_left₀ (by positivity) hc n).trans (cost_pow _ _ _))
  rw [spike,PowerSeries.coeff_mk,ite_eq_right h,norm_zero]
  exact (cost_pos _ _).le

lemma room (hp : 5 ≤ p) {i : ℕ} (hi : 1 ≤ i) :
    (i:ℝ)+1+1/((p:ℝ)-1) ≤ (p:ℝ)^i*(9/20) := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h := prime_gt p
  have h₁ : 1/((p:ℝ)-1) ≤ 1/4 := by rw [div_le_div_iff₀] <;> linarith
  have h₂ : (0:ℝ) ≤ 1/((p:ℝ)-1) := by positivity
  induction i,hi using Nat.le_induction with
  | base => rw [pow_one]; linarith
  | succ i hi ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) i,
      mul_le_mul_of_nonneg_right hp' (pow_nonneg (zero_lt_one.trans h).le i)]

lemma tail_control (hp : 5 ≤ p) {i : ℕ} (hi : 1 ≤ i) :
    ‖dworkACoeff p i‖ * (p:ℝ)^((1:ℝ)/(p-1)) ≤ cost p (p^(i+1)) ∧
      ‖-dworkACoeff p i‖ * (p:ℝ)^((1:ℝ)/(p-1)) ≤ cost p (p^i) := by
  have h := prime_gt p
  have hpos := zero_lt_one.trans h
  have hm := room hp hi
  have he := mul_le_mul_of_nonneg_right (norm_dworkACoeff_le (p:=p) i)
    (Real.rpow_nonneg hpos.le ((1:ℝ)/(p-1)))
  rw [← Real.rpow_add hpos,Nat.cast_add,Nat.cast_one] at he
  rw [norm_neg]
  constructor
  · refine he.trans ?_
    rw [cost,loss,norm_dworkGamma,← Real.rpow_natCast _ (p^(i+1)),← Real.rpow_mul hpos.le,
      ← Real.rpow_add hpos,pow_succ p,Nat.mul_div_cancel _ (Fact.out : p.Prime).pos,
      Nat.cast_mul,Nat.cast_pow,pow_succ]
    apply Real.rpow_le_rpow_of_exponent_le h.le
    rw [show -(1:ℝ)/((p:ℝ)-1)*(p^i*p:ℝ) = -((p:ℝ)^i*p/((p:ℝ)-1)) by ring]
    linarith
  · refine he.trans (le_trans ?_ (le_mul_of_one_le_right
      (pow_nonneg (norm_nonneg _) _) (loss_one p (p^i))))
    rw [norm_dworkGamma,← Real.rpow_natCast _ (p^i),← Real.rpow_mul hpos.le,Nat.cast_pow]
    apply Real.rpow_le_rpow_of_exponent_le h.le
    have ha : (p:ℝ)^(i+1)/(p-1) + (-1:ℝ)/(p-1)*(p:ℝ)^i = (p:ℝ)^i := by
      rw [pow_succ]
      field_simp
      ring
    linarith [pow_nonneg hpos.le i]

def patch (p i : ℕ) [Fact p.Prime] : PS ℂ_[p] :=
  spike (p^(i+1)) (dworkACoeff p i) * spike (p^i) (-dworkACoeff p i)

lemma patch_bound (hp : 5 ≤ p) {i : ℕ} (hi : 1 ≤ i) : Controlled (patch p i) := by
  have hp' := (Fact.out : p.Prime).pos
  exact (spike_control (pow_pos hp' _) (tail_control hp hi).1).mul
    (spike_control (pow_pos hp' _) (tail_control hp hi).2)

def stage (p : ℕ) [Fact p.Prime] : ℕ → PS ℂ_[p]
  | 0 => initial p
  | n+1 => stage p n * patch p (n+1)

theorem stage_bound (hp : 5 ≤ p) (n : ℕ) : Controlled (stage p n) := by
  induction n with
  | zero => exact initial_bound p
  | succ n ih => exact ih.mul (patch_bound hp (Nat.succ_pos n))

end Fruit.LinearTheta
end

open Finset Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.LinearTheta

variable {p : ℕ} [Fact p.Prime] {c : ℂ_[p]} {d i k : ℕ}

def impulse (d : ℕ) (c : ℂ_[p]) (k : ℕ) := if k = d then d*c else 0

theorem spike_log (hd : 0 < d) (c : ℂ_[p]) : IsZeta (impulse d c) (spike d c) := by
  apply IsZeta.of_coeff
  · simp [spike]
  intro k
  by_cases h : d ≤ k
  · rw [sum_eq_single_of_mem d (mem_Icc.mpr ⟨hd,h⟩),impulse,ite_eq_left rfl]
    · by_cases he : d ∣ k
      · obtain ⟨n,rfl⟩ := he
        cases n with
        | zero => simp at h; omega
        | succ n =>
          rw [spike_coeff hd,show d*(n+1)-d = d*n by rw [Nat.mul_succ,Nat.add_sub_cancel],
            spike_coeff hd,Nat.factorial_succ,pow_succ]
          push_cast
          have h₁ : (n:ℂ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          have h₂ : (n.factorial:ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          field_simp
      have he' : ¬ d ∣ k-d := fun hh => he ((Nat.sub_add_cancel h) ▸ dvd_add hh (dvd_refl d))
      simp only [spike,PowerSeries.coeff_mk,ite_eq_right he,ite_eq_right he',mul_zero]
    intro j _ hj
    simp [impulse,hj]
  rw [sum_eq_zero]
  · by_cases hk : k = 0
    · simp [hk]
    have he : ¬ d ∣ k := fun hh => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hh)
    simp [spike,he]
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  simp [impulse,show j ≠ d by omega]

theorem initial_log (p : ℕ) [Fact p.Prime] : IsZeta (gaCoeff p) (initial p) := by
  refine ⟨?_,?_⟩
  · simp [initial,thCoeff,artinHasseCoeff_zero]
  have he : logs (gaCoeff p) = PowerSeries.mk (gaCoeff p) := by
    ext k
    rw [logs_coeff,PowerSeries.coeff_mk]
    split
    · subst k
      simp [gaCoeff]
    · rfl
  rw [he]
  ext k
  rw [euler_derivative,PowerSeries.coeff_mul,initial,PowerSeries.coeff_mk,th_cast]
  simp only [PowerSeries.coeff_mk]

def eta (p i k : ℕ) [Fact p.Prime] : ℂ_[p] :=
  if k=p^i then dworkEtaCoeff p i else 0

def pulse (p i k : ℕ) [Fact p.Prime] : ℂ_[p] :=
  if k=p^i then dworkGamma p ^ (p^i) else 0

lemma patch_log (p i : ℕ) [Fact p.Prime] :
    IsZeta (fun k => eta p (i+1) k - pulse p (i+1) k - eta p i k) (patch p i) := by
  have hp := (Fact.out : p.Prime).pos
  have he : (fun k => eta p (i+1) k - pulse p (i+1) k - eta p i k) =
      (fun k => impulse (p^(i+1)) (dworkACoeff p i) k +
        impulse (p^i) (-dworkACoeff p i) k) := by
    funext k
    simp only [impulse,eta,pulse,Nat.cast_pow,← dworkEtaCoeff_sub i]
    unfold dworkEtaCoeff
    rw [pow_succ (p:ℂ_[p]) i]
    split_ifs <;> ring
  rw [he]
  exact (spike_log (pow_pos hp _) _).mul (spike_log (pow_pos hp _) _)

def linear (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ_[p] :=
  (if k=1 then dworkGamma p else 0) - (if k=p then p*dworkGamma p else 0)

def logStage (p : ℕ) [Fact p.Prime] (n k : ℕ) :=
  linear p k + gaCoeff p k + eta p (n+1) k - ∑ i ∈ range (n+2), pulse p i k

lemma stage_log (p n : ℕ) [Fact p.Prime] :
    IsZeta (logStage p n) (stage p n) := by
  induction n with
  | zero =>
    have he : logStage p 0 = gaCoeff p := by
      funext k
      simp only [logStage,linear,eta,pulse,sum_range_succ,sum_range_zero,
        pow_zero,pow_one,zero_add]
      have h := dworkEtaCoeff_sub (p:=p) 0
      rw [dworkEtaCoeff_zero,pow_one] at h
      rw [← h]
      split_ifs <;> ring
    rw [he]
    exact initial_log p
  | succ n ih =>
    have he : logStage p (n+1) = fun k => logStage p n k +
        (eta p (n+1+1) k - pulse p (n+1+1) k - eta p (n+1) k) := by
      funext k
      rw [logStage,logStage,sum_range_succ _ (n+2)]
      ring
    rw [he]
    exact ih.mul (patch_log p (n+1))

lemma log_trunc (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p^(n+1)) :
    logStage p n k = linear p k := by
  have hp := (Fact.out : p.Prime).one_lt
  have he : (∑ i ∈ range (n+2), pulse p i k) = gaCoeff p k := by
    by_cases h : ∃ i, k=p^i
    · obtain ⟨i,rfl⟩ := h
      have hi := (Nat.pow_lt_pow_iff_right hp).mp hk
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),pulse,ite_eq_left rfl,ga_pow]
      intro j _ hj
      exact ite_eq_right (fun he => hj ((Nat.pow_right_injective hp) he.symm))
    rw [sum_eq_zero,gaCoeff,coeff_primePowIndicator,
      ite_eq_right (fun hb => h ⟨_,hb.2.symm⟩),Rat.cast_zero,zero_mul]
    exact fun j _ => ite_eq_right (fun he => h ⟨j,he⟩)
  rw [logStage,he,eta,ite_eq_right hk.ne,add_zero]
  ring

def co (p : ℕ) [Fact p.Prime] (n : ℕ) := PowerSeries.coeff n (stage p n)
def series (p : ℕ) [Fact p.Prime] : PS ℂ_[p] := PowerSeries.mk (co p)

lemma early (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ n) :
    logStage p n k = linear p k :=
  log_trunc p n (hk.trans_lt ((Nat.lt_succ_self n).trans
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)))

lemma agrees (p : ℕ) [Fact p.Prime] (k n : ℕ) (hn : k ≤ n) :
    PowerSeries.coeff k (stage p n) = co p k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rw [co]
    by_cases h : k = 0
    · subst k
      rw [PowerSeries.coeff_zero_eq_constantCoeff,(stage_log p n).1,(stage_log p 0).1]
    have hk : 1 ≤ k := by omega
    rw [(stage_log p n).recursion hk,(stage_log p k).recursion hk]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hik⟩ := mem_Icc.mp hi
    rw [early p n (hik.trans hn),early p k hik,ih (k-i) (by omega) n (by omega),
      ih (k-i) (by omega) k (by omega)]

theorem series_bound (hp : 5 ≤ p) : Controlled (series p) := by
  intro n
  rw [series,PowerSeries.coeff_mk]
  exact stage_bound hp n n

theorem log_linear (p : ℕ) [Fact p.Prime] : IsZeta (linear p) (series p) := by
  apply IsZeta.of_coeff
  · rw [series,PowerSeries.coeff_mk,co,PowerSeries.coeff_zero_eq_constantCoeff,(stage_log p 0).1]
  intro n
  have h := congrArg (PowerSeries.coeff n) (stage_log p n).2
  rw [euler_derivative,logs_mul_coeff] at h
  rw [series,PowerSeries.coeff_mk,co,h]
  refine sum_congr rfl fun i hi => ?_
  rw [early p n (mem_Icc.mp hi).2,PowerSeries.coeff_mk,agrees p _ _ (Nat.sub_le _ _)]

lemma log_formula (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n:ℂ_[p])*co p n =
      (if 1 ≤ n then dworkGamma p * co p (n-1) else 0) -
      (if p ≤ n then (p:ℂ_[p]) * dworkGamma p * co p (n-p) else 0) := by
  have h := congrArg (PowerSeries.coeff n) (log_linear p).2
  rw [euler_derivative,logs_mul_coeff,series,PowerSeries.coeff_mk] at h
  rw [h]
  simp only [linear,PowerSeries.coeff_mk,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_Icc,le_refl,true_and,(Fact.out : p.Prime).one_le]

end Fruit.LinearTheta
end

open Finset Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.LinearTheta

variable {p : ℕ} [Fact p.Prime] {F G : PS ℂ_[p]} {c y : ℂ_[p]} {d i : ℕ}

def value (F : PS ℂ_[p]) (y : ℂ_[p]) := ∑' k, PowerSeries.coeff k F * y^k

lemma value_mul (hF : Controlled F) (hG : Controlled G) (hy : ‖y‖ ≤ 1) :
    value (F*G) y = value F y * value G y := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hF.summable hy) (hG.summable hy)]
  refine tsum_congr fun k => ?_
  rw [PowerSeries.coeff_mul,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [← mem_antidiagonal.mp hij,pow_add]
  ring

lemma initial_value (y : ℂ_[p]) : value (initial p) y = dworkTheta p y := by
  rw [value,dworkTheta_def]
  refine tsum_congr fun k => ?_
  rw [initial,PowerSeries.coeff_mk,thCoeff,mul_pow,mul_assoc]

lemma spike_value (hd : 0 < d) (c y : ℂ_[p]) :
    value (spike d c) y = padicExp (c*y^d) := by
  have he (r : ℕ) : PowerSeries.coeff (d*r) (spike d c) * y^(d*r) =
      (c*y^d)^r / (r.factorial:ℂ_[p]) := by
    rw [spike_coeff hd,pow_mul,mul_pow,div_mul_eq_mul_div]
  rw [value,padicExp_def]
  refine tsum_eq_tsum_of_ne_zero_bij (fun r => d * r.val) ?_ ?_ ?_
  · intro a b h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hd h)
  · intro k hk
    rw [Function.mem_support] at hk
    by_cases h : d ∣ k
    · obtain ⟨r,rfl⟩ := h
      exact ⟨⟨r,by rw [Function.mem_support,← he]; exact hk⟩,rfl⟩
    exact (hk (by simp [spike,h])).elim
  exact fun r => he r.val

lemma patch_value (hp : 5 ≤ p) (hi : 1 ≤ i) (hy : ‖y‖ ≤ 1) :
    value (patch p i) y = padicExp (dworkACoeff p i * (y^p)^(p^i)) *
      padicExp (-(dworkACoeff p i * y^(p^i))) := by
  have h := (Fact.out : p.Prime).pos
  rw [patch,value_mul (spike_control (pow_pos h _) (tail_control hp hi).1)
    (spike_control (pow_pos h _) (tail_control hp hi).2) hy,
    spike_value (pow_pos h _),spike_value (pow_pos h _),pow_succ' p i,pow_mul,neg_mul]

lemma small_tail (hp : 5 ≤ p) (hi : 1 ≤ i) (hy : ‖y‖ ≤ 1) :
    ‖dworkACoeff p i * y^(p^i)‖ < ‖dworkGamma p‖ := by
  have h := prime_gt p
  have hpos := zero_lt_one.trans h
  have hm := room hp hi
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hy)).trans_lt ((norm_dworkACoeff_le _).trans_lt ?_)
  rw [norm_dworkGamma]
  apply Real.rpow_lt_rpow_of_exponent_lt h
  have e : (p:ℝ)^(i+1)/(p-1) = (p:ℝ)^i + (p:ℝ)^i/(p-1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [e,Nat.cast_add,Nat.cast_one,neg_div]
  linarith [pow_pos hpos i,div_pos (pow_pos hpos i) (by linarith : 0 < (p:ℝ)-1)]

section
variable {I : Type} [Fintype I] (π : Equiv.Perm I) (x : I → ℂ_[p])
    (hx : ∀ t, ‖x t‖ ≤ 1) (ht : ∀ t, x (π t) = x t ^ p)

include hx ht in
lemma patch_product (hp : 5 ≤ p) (hi : 1 ≤ i) :
    ∏ t, value (patch p i) (x t) = 1 := by
  let a (t : I) := dworkACoeff p i * x t^(p^i)
  have he (t : I) : value (patch p i) (x t) =
      padicExp (a (π t)) * padicExp (-(a t)) := by
    rw [patch_value hp hi (hx t)]
    simp only [a,ht]
  simp_rw [he]
  rw [prod_mul_distrib,Equiv.prod_comp π (fun t => padicExp (a t)),← prod_mul_distrib]
  refine prod_eq_one fun t _ => ?_
  have h : ‖a t‖ < ‖dworkGamma p‖ := small_tail hp hi (hx t)
  rw [← padicExp_add h (by rwa [norm_neg]),add_neg_cancel,padicExp_zero]

include hx ht in
lemma stage_product (hp : 5 ≤ p) (n : ℕ) :
    ∏ t, value (stage p n) (x t) = ∏ t, dworkTheta p (x t) := by
  induction n with
  | zero => simp only [stage,initial_value]
  | succ n ih =>
    have h (t : I) := value_mul (stage_bound hp n) (patch_bound hp (Nat.succ_pos n)) (hx t)
    simp only [stage,h,prod_mul_distrib,ih,patch_product π x hx ht hp (Nat.succ_pos n),mul_one]

lemma stage_limit (hp : 5 ≤ p) (hy : ‖y‖ ≤ 1) :
    Tendsto (fun n => value (stage p n) y) atTop (𝓝 (value (series p) y)) := by
  apply tendsto_tsum_of_dominated_convergence
    (f:=fun n k => PowerSeries.coeff k (stage p n) * y^k)
    (g:=fun k => PowerSeries.coeff k (series p) * y^k)
    (summable_geometric_of_lt_one (ratio_range p).1.le (ratio_range p).2)
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [agrees p k n hn,series,PowerSeries.coeff_mk]
  exact Eventually.of_forall fun n k => by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hy)).trans ((stage_bound hp n k).trans (decay p k))

include hx ht in
theorem product (hp : 5 ≤ p) :
    ∏ t, value (series p) (x t) = ∏ t, dworkTheta p (x t) := by
  have hl : Tendsto (fun n => ∏ t, value (stage p n) (x t)) atTop
      (𝓝 (∏ t, value (series p) (x t))) :=
    tendsto_finsetProd _ fun t _ => stage_limit hp (hx t)
  apply tendsto_nhds_unique hl
  simp only [stage_product π x hx ht hp]
  exact tendsto_const_nhds

end
end Fruit.LinearTheta
end
end

/- ThetaTrace -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Marked
open Descent Table Fibre Spin

variable {K : Type} [Field K] [Fintype K] {p b m r d j : ℕ} [Fact p.Prime]

def placement (e : K ≃+* FExt p b 1) : K →+* Bar p :=
  (FqSubfield p b 1).subtype.comp e.toRingHom

omit [Fintype K] in
lemma extension_map (e : K ≃+* FExt p b 1) (j : ℕ) (g : K[X]) :
    (g.map ((fqSubfieldIncl p b j).comp e.toRingHom)).map (FqSubfield p b j).subtype =
      g.map (placement e) := by
  rw [Polynomial.map_map]
  rfl

def Based (τ : Perm (Fin m)) (α β : Fin m → Bar p) (b : ℕ) :=
  Function.Injective α ∧ invariant τ (p^b) α ∧ invariant τ (p^b) β ∧ ∀ i, β i ≠ 0

def multiple (r d : ℕ) := (d.factorial:ℤ) * (r-d).factorial

def wordSum (r d l : ℕ) [NeZero l] (α β : Fin m → Bar p) : ℤ :=
  ∑ σ : Perm (Fin d), ∑ ρ : Perm (Fin (r-d)), (-1:ℤ)^(r-d) * (Perm.sign ρ:ℤ) *
    ((words (Equiv.sumCongr σ ρ) l α β).card:ℤ)

def tracks (b r d : ℕ) [NeZero b] (α β : Fin m → Bar p) (T : ℕ → ℤ) :=
  ∀ j : ℕ, ∀ [NeZero j], multiple r d * T j = wordSum r d (b*j) α β

theorem represent [NeZero b] (e : K ≃+* FExt p b 1) (hd : d ≤ r)
    {g a : K[X]} (hg : g ∈ monics K m) (hs : Squarefree g) (ha : IsCoprime a g) :
    ∃ (τ : Perm (Fin m)) (α β : Fin m → Bar p),
      Based τ α β b ∧ tracks b r d α β (Orbit.sequence e r d g a) := by
  have hc : Fintype.card K = p^b := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p b 1 (NeZero.pos b) le_rfl)
  have hdeg := (mem_monics.mp hg).2
  subst m
  obtain ⟨α,hi,hα⟩ := Word.root_list (placement e) hs
  let _ : Algebra K (Bar p) := (placement e).toAlgebra
  have hroots (z : Bar p) : z ∈ splitRoots (Bar p) g ↔ ∃ i, α i = z := by
    rw [splitRoots,Multiset.mem_toFinset]
    exact hα z
  have htag (i) := (hroots _).mpr ⟨i,rfl⟩
  obtain ⟨τ,ht⟩ := Count.roots_turn hc htag (fun z => (hroots z).mp) hi
  let β := Count.valAt r a ∘ α
  refine ⟨τ,α,β,⟨hi,ht,Count.values_turn hc ht r a,fun i => Count.val_ne r ha (htag i)⟩,?_⟩
  intro j hj
  let f := (fqSubfieldIncl p b j).comp e.toRingHom
  have hsg : Squarefree (g.map f) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hs).map
  rw [Orbit.value]
  refine Word.signedClass_words (FqSubfield p b j).subtype
    (card_fqSubfield p b j (NeZero.pos b) (NeZero.pos j)) hd hsg (a.map f) α β ?_ ?_
  · unfold f
    rw [extension_map]
    exact hα
  intro i
  unfold f
  rw [extension_map,eval_map]
  rfl

lemma orbit_power {J : Type} {τ : Perm J} {α : J → Bar p} (h : invariant τ (p^b) α)
    (n : ℕ) : invariant (τ^n) (p^(b*n)) α := by
  intro i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' τ,Perm.mul_apply,h,ih,← pow_mul,← pow_add,Nat.mul_succ]

section MatrixChoice

variable {a : ℕ} {α : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}

def dual (α : Fin (a+1) → Bar p) := (Matrix.vandermonde α)⁻¹

lemma dual_apply (hi : Function.Injective α) (i k : Fin (a+1)) :
    ∑ j, dual α i j * α j ^ k.val = if i=k then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul (Matrix.vandermonde α)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  exact (congrFun (congrFun h i) k).trans Matrix.one_apply

lemma dual_turn (hi : Function.Injective α) (ht : invariant τ (p^b) α)
    (i : Fin (a+1)) : invariant τ (p^b) (dual α i) := by
  have hj : Function.Injective (α ∘ τ) := hi.comp τ.injective
  let w (j : Fin (a+1)) := dual α i (τ j) - dual α i j ^ (p^b)
  have he : w = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hj
    intro k
    simp only [w,sub_mul,sum_sub_distrib,Function.comp_apply]
    rw [Equiv.sum_comp τ (fun j => dual α i j * α j ^ k.val),dual_apply hi]
    have h := congrArg (fun u : Bar p => u^(p^b)) (dual_apply hi i k)
    simp only [sum_pow_char_pow,mul_pow] at h
    have hm (j) : α (τ j)^k.val = (α j ^ k.val)^(p^b) := by
      rw [ht,← pow_mul,Nat.mul_comm,pow_mul]
    simp only [hm]
    rw [h]
    split <;> simp [(Fact.out : p.Prime).ne_zero]
  intro j
  exact sub_eq_zero.mp (congrFun he j)

def matrix (α : Fin (a+1) → Bar p) (i : Fin a) : Option (Fin (a+1)) → Bar p
  | none => ∑ j, α j * dual α i.succ j
  | some j => dual α i.succ j

lemma lines (hi : Function.Injective α) (i : Fin a) : Line α (matrix α i) := by
  refine ⟨?_,rfl⟩
  simpa [matrix] using dual_apply hi i.succ 0

lemma matrix_turn (hi : Function.Injective α) (ht : invariant τ (p^b) α) (i : Fin a)
    (j : Option (Fin (a+1))) : matrix α i (Option.map τ j) = matrix α i j ^ (p^b) := by
  cases j with
  | some j => exact dual_turn hi ht i.succ j
  | none =>
    simp only [Option.map_none,matrix,sum_pow_char_pow,mul_pow]
    rw [← Equiv.sum_comp τ (fun j => α j * dual α i.succ j)]
    exact sum_congr rfl fun j _ => by rw [ht,dual_turn hi ht]

lemma dual_sum (hi : Function.Injective α) (x : Fin (a+1) → Bar p)
    (hx : ∀ i, matrix α i none + ∑ j, matrix α i (some j)*x j = 0) :
    ∀ j, x j + α j = x 0 + α 0 := by
  let v (j) := x j + α j
  have hv (i : Fin a) : (dual α).mulVec v i.succ = 0 := by
    change ∑ j, dual α i.succ j * (x j + α j) = 0
    simp only [mul_add,sum_add_distrib]
    rw [add_comm]
    simpa only [matrix,mul_comm] using hx i
  have h (j : Fin (a+1)) : v j = (dual α).mulVec v 0 := by
    have he : (Matrix.vandermonde α).mulVec ((dual α).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec,dual,Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi)),Matrix.one_mulVec]
    rw [← congrFun he j]
    change (∑ k, α j ^ k.val * (dual α).mulVec v k) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,hv,mul_zero,sum_const_zero,add_zero]
  exact fun j => (h j).trans (h 0).symm

variable {A : Type} [Fintype A] (σ : Perm A)
variable {β : Fin (a+1) → Bar p} [NeZero b]

lemma word_in {J : Type} [Fintype J] {α β : J → Bar p} {u : V σ p b}
    (h : ∀ j, ∏ i, (u.val i-α j) = β j) : u ∈ words σ b α β :=
  mem_filter.mpr ⟨mem_univ _,h⟩

theorem sum_table {J B : Type} [Fintype J] [Fintype B] (τ : Perm J)
    {c : A → B → Option J → Bar p} (h : follows σ τ (p^b) c)
    (β : J → Bar p) (ι : ℂ_[p] ≃+* ℂ) :
    (∑ x : Pts σ τ b β, ∑ y : B → V σ p b, charAt ι b (pairing σ c x.val y)) =
      (satisfying σ τ b β c).card * (scale A B (p^b) : ℂ) := by
  have he (x : Pts σ τ b β) := per_point σ τ c h x ι
  refine (sum_congr rfl (fun x _ => he x)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem identify (hi : Function.Injective α) (ht : invariant τ (p^b) α)
    (β : Fin (a+1) → Bar p) :
    (words σ b α β).card = (satisfying σ τ b β (fun _ => matrix α)).card := by
  apply card_bij (fun u hu => matrixOf σ τ u hu ht)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,fun l i => affine_on (lines hi) (u.val i) l⟩
  · intro u hu v hv h
    apply Subtype.ext
    funext i
    exact sub_left_injective (show u.val i - α 0 = v.val i - α 0 from
      congrFun (congrFun (congrArg Subtype.val h) i) 0)
  intro x hx
  have hz := (mem_filter.mp hx).2
  have he (i j) : x.val i j + α j = x.val i 0 + α 0 :=
    dual_sum hi (x.val i) (fun l => hz l i) j
  let u : V σ p b := ⟨fun i => x.val i 0 + α 0, fun i => by
    change x.val (σ i) 0 + α 0 = (x.val i 0 + α 0)^(p^b)
    rw [← he (σ i) (τ 0),x.property.move,ht,add_pow_char_pow]⟩
  have hu (i j) : u.val i - α j = x.val i j := sub_eq_of_eq_add (he i j).symm
  have hw : u ∈ words σ b α β :=
    word_in σ (fun j => by simp only [hu,x.property.prod])
  exact ⟨u,hw,Subtype.ext (funext fun i => funext (hu i))⟩

theorem character_sum (hi : Function.Injective α) (ht : invariant τ (p^b) α)
    (β : Fin (a+1) → Bar p) (ι : ℂ_[p] ≃+* ℂ) :
    (∑ x : Pts σ τ b β, ∑ y : Fin a → V σ p b,
      charAt ι b (pairing σ (fun _ => matrix α) x.val y)) =
        (words σ b α β).card * (scale A (Fin a) (p^b) : ℂ) := by
  have h : follows σ τ (p^b) (fun _ => matrix α) := fun _ => matrix_turn hi ht
  rw [identify σ hi ht]
  refine Eq.trans ?_ (sum_table σ τ h β ι)
  refine sum_congr rfl fun x _ => sum_congr ?_ (fun _ _ => rfl)
  ext
  simp

end MatrixChoice

end Fruit.Marked
end

open Finset Dwork Equiv Filter TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.LinearTheta
open Descent Table Fibre

variable {p b : ℕ} [Fact p.Prime] [NeZero b] {I J A B : Type}
variable [Fintype A] [Fintype B] [Fintype J] [Fintype I]

def step (b : ℕ) [NeZero b] (π : Perm I) (v : Fin b × I) : Fin b × I :=
  if h : v.1.val+1 < b then (⟨v.1.val+1,h⟩,v.2) else (0,π v.2)

def turns (b : ℕ) [NeZero b] (π : Perm I) : Perm (Fin b × I) := by
  refine Equiv.ofBijective (step b π) (Finite.injective_iff_bijective.mp ?_)
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [step] at h
  split_ifs at h <;> simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero,π.injective.eq_iff] at h
  all_goals
    obtain ⟨h₁,h₂⟩ := h
    first | contradiction | (exfalso; omega) | exact Prod.ext (Fin.ext (by dsimp; omega)) h₂

def cycleInput (b : ℕ) (u : I → Bar p) (t : Fin b × I) :=
  teichLift p (u t.2) ^ (p^t.1.val)

lemma cycle_shift (π : Perm I) (u : I → Bar p) (ht : invariant π (p^b) u)
    (t : Fin b × I) : cycleInput b u (turns b π t) = cycleInput b u t ^ p := by
  change cycleInput b u (step b π t) = _
  rw [step]
  split
  · simp only [cycleInput,pow_succ,pow_mul]
  · rename_i h
    have he : t.1.val+1=b := by omega
    simp only [cycleInput,Fin.val_zero,pow_zero,pow_one,ht _,teichLift_pow,
      ← pow_mul,← pow_succ,he]

theorem split_value (hp : 5 ≤ p) (π : Perm I) (u : I → Bar p) (ht : invariant π (p^b) u)
    (w : Ext p b 1) (hw : w.val = ∑ i, u i) :
    (∏ t : Fin b, ∏ i, value (series p) (teichLift p (u i) ^ (p^t.val))) =
      phaseChar p b 1 w := by
  have hn (t : Fin b × I) : ‖cycleInput b u t‖ ≤ 1 := by
    rw [cycleInput,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)
  have he := product (turns b π) (cycleInput b u) hn (cycle_shift π u ht) hp
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type] at he
  refine he.trans ?_
  have ho := orbit_sum π u (d:=b) (s:=1) (by simpa only [mul_one] using (show ∀ i, u (π i) = u i ^ (p^b) from ht))
    (NeZero.pos b) le_rfl w hw
  rw [mul_one] at ho
  rw [← ho]
  exact Fin.prod_univ_eq_prod_range
    (fun t => ∏ i, dworkTheta p (teichLift p (u i) ^ (p^t))) b

abbrev Site (A B J : Type) := B × A × Option J

def permute (σ : Perm A) (τ : Perm J) : Perm (Site A B J) :=
  Equiv.prodCongr (Equiv.refl B) (Equiv.prodCongr σ τ.optionCongr)

def monomial (σ : Perm A) (c : A → B → Option J → Bar p)
    (x : A → J → Bar p) (y : B → V σ p b) (t : Site A B J) :=
  let i := t.2.1
  (y t.1).val i * (c i t.1 t.2.2 * t.2.2.elim 1 (x i))

variable (σ : Perm A) (τ : Perm J) {β : J → Bar p} {c : A → B → Option J → Bar p}

lemma monomial_sum (c : A → B → Option J → Bar p) (x : A → J → Bar p) (y : B → V σ p b) :
    pairing σ c x y = ∑ t, monomial σ c x y t := by
  simp only [Table.pairing,evalLine,Fintype.sum_prod_type,Fintype.sum_option,monomial,
    Option.elim_none,Option.elim_some,mul_one,mul_add,mul_sum]

lemma monomial_turn (h : follows σ τ (p^b) c) (x : Pts σ τ b β) (y : B → V σ p b) :
    invariant (permute (B:=B) σ τ) (p^b) (monomial σ c x.val y) := by
  rintro ⟨l,i,_|j⟩
  · change (y l).val (σ i) * (c (σ i) l none * 1) =
      ((y l).val i * (c i l none * 1))^(p^b)
    rw [move,show c (σ i) l none = _ from h i l none,mul_pow,mul_one,mul_one]
  change (y l).val (σ i) * (c (σ i) l (some (τ j)) * x.val (σ i) (τ j)) =
    ((y l).val i * (c i l (some j) * x.val i j))^(p^b)
  rw [move,show c (σ i) l (some (τ j)) = _ from h i l (some j),
    x.property.move,mul_pow,mul_pow]

def block (σ : Perm A) (b : ℕ) [NeZero b] (c : A → B → Option J → Bar p)
    (x : A → J → Bar p) (y : B → V σ p b) :=
  ∏ t : Fin b, ∏ i, value (series p) (teichLift p (monomial σ c x y i) ^ (p^t.val))

lemma block_eq (hp : 5 ≤ p) (h : follows σ τ (p^b) c) (x : Pts σ τ b β)
    (y : B → V σ p b) (ι : ℂ_[p] ≃+* ℂ) :
    ι (block σ b c x.val y) = charAt ι b (pairing σ c x.val y) := by
  let w : Ext p b 1 := ⟨_,pair_fixed σ τ c h x (NeZero.pos b) y⟩
  have hw : w.val = ∑ i, monomial σ c x.val y i := monomial_sum _ _ _ _
  rw [block,split_value hp (permute (B:=B) σ τ) _ (monomial_turn σ τ h x y) w hw]
  exact (charAt_val ι w).symm

theorem block_sum {a : ℕ} (hp : 5 ≤ p) {α : Fin (a+1) → Bar p}
    {τ : Perm (Fin (a+1))} (hi : Function.Injective α) (ht : invariant τ (p^b) α)
    (β : Fin (a+1) → Bar p) :
    (∑ x : Pts σ τ b β, ∑ y : Fin a → V σ p b,
      block σ b (fun _ => Marked.matrix α) x.val y) =
        (words σ b α β).card * (scale A (Fin a) (p^b) : ℂ_[p]) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have h : follows σ τ (p^b) (fun _ => Marked.matrix α) := fun _ => Marked.matrix_turn hi ht
  apply ι.injective
  simp only [map_sum,block_eq σ τ hp h,map_mul,map_natCast]
  exact Marked.character_sum σ hi ht β ι

end Fruit.LinearTheta
end

open Finset Dwork Equiv Filter TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.Grid
open Descent Fibre Table LinearTheta

variable {p b : ℕ} [Fact p.Prime] {I A B J : Type}
variable [Fintype A] [Fintype B] [Fintype J] [Fintype I]

def cube (I : Type) [Fintype I] (n : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun _ => range n)

lemma fills (I : Type) [Fintype I] : Tendsto (cube I) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  have h : ∀ᶠ n : ℕ in atTop, ∀ k : s, ∀ i, k.val i < n :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [h] with n hn
  intro k hk
  exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (hn ⟨k,hk⟩ i)

theorem finite_expansion (f : I → ℕ → ℂ_[p])
    (hf : ∀ i, Summable fun n => ‖f i n‖) :
    HasSum (fun k : I → ℕ => ∏ i, f i (k i)) (∏ i, ∑' n, f i n) := by
  have hs : Summable (fun k : I → ℕ => ‖∏ i, f i (k i)‖) := by
    apply summable_of_sum_le (fun k => norm_nonneg _) (c:=∏ i, ∑' n, ‖f i n‖)
    intro s
    obtain ⟨n,hn⟩ := ((fills I).eventually (eventually_ge_atTop s)).exists
    refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => norm_nonneg _)).trans ?_
    simp only [norm_prod,cube,Finset.sum_prod_piFinset (range n) (fun i j => ‖f i j‖)]
    exact Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (fun i _ => (hf i).sum_le_tsum _ (fun _ _ => norm_nonneg _))
  apply hasSum_of_subseq_of_summable hs (fills I)
  simp only [cube,Finset.sum_prod_piFinset]
  exact tendsto_finsetProd _ fun i _ => (hf i).of_norm.hasSum.tendsto_sum_nat

abbrev Index (b : ℕ) (A B J : Type) := Fin b × Site A B J
abbrev Terms (b : ℕ) (A B J : Type) := Index b A B J → ℕ

def colW (p : ℕ) (k : Terms b A B J) (i : A) (j : J) :=
  ∑ t : Fin b, ∑ l, p^t.val * k (t,l,i,some j)

def affW (p : ℕ) (k : Terms b A B J) (i : A) (l : B) :=
  ∑ t : Fin b, ∑ j, p^t.val * k (t,l,i,j)

def coeff (c : A → B → Option J → Bar p) (k : Terms b A B J) : ℂ_[p] :=
  ∏ a : Index b A B J,
    LinearTheta.co p (k a) *
      teichLift p (c a.2.2.1 a.2.1 a.2.2.2) ^ (p^a.1.val * k a)

def xt (x : A → J → Bar p) (e : A → J → ℕ) : ℂ_[p] :=
  ∏ i, ∏ j, teichLift p (x i j)^e i j

def yt (σ : Perm A) (y : B → V σ p b) (e : A → B → ℕ) : ℂ_[p] :=
  ∏ l, ∏ i, teichLift p ((y l).val i)^e i l

lemma collect_x (x : A → J → Bar p) (k : Terms b A B J) :
    (∏ a : Index b A B J, teichLift p (a.2.2.2.elim 1 (x a.2.2.1))^(p^a.1.val * k a)) =
      xt x (colW p k) := by
  simp only [Fintype.prod_prod_type,Fintype.prod_option,Option.elim_none,Option.elim_some,
    teichLift_one,one_pow,one_mul,xt,colW,← Finset.prod_pow_eq_pow_sum]
  have h := Finset.prod_comm (s:=univ) (t:=univ)
    (f:=fun z : Fin b × B => fun a : A × J =>
      teichLift p (x a.1 a.2) ^ (p^z.1.val * k (z.1,z.2,a.1,some a.2)))
  simpa only [Fintype.prod_prod_type] using h

lemma collect_y (σ : Perm A) (y : B → V σ p b) (k : Terms b A B J) :
    (∏ a : Index b A B J, teichLift p ((y a.2.1).val a.2.2.1)^(p^a.1.val * k a)) =
      yt σ y (affW p k) := by
  simp only [Fintype.prod_prod_type,yt,affW,← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun _ _ => Finset.prod_comm

variable [NeZero b]
variable (σ : Perm A) (τ : Perm J) {β : J → Bar p}
    (c : A → B → Option J → Bar p)

def atSite (x : A → J → Bar p) (y : B → V σ p b) (a : Index b A B J) :=
  teichLift p (monomial σ c x y a.2) ^ (p^a.1.val)

lemma expansion_at (hp : 5 ≤ p) (x : A → J → Bar p) (y : B → V σ p b) :
    HasSum (fun k : Terms b A B J => coeff c k * xt x (colW p k) * yt σ y (affW p k))
      (block σ b c x y) := by
  have h (a : Index b A B J) : ‖atSite σ c x y a‖ ≤ 1 := by
    rw [atSite,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)
  let f (a : Index b A B J) (n : ℕ) :=
    PowerSeries.coeff n (series p) * (atSite σ c x y a)^n
  have hx := finite_expansion f (fun a => (series_bound hp).summable (h a))
  have he : block σ b c x y = ∏ a, ∑' n, f a n := by
    rw [Fintype.prod_prod_type]
    rfl
  rw [he]
  refine hx.congr_fun fun k => ?_
  rw [← collect_x,← collect_y,coeff,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  simp only [f,atSite,series,PowerSeries.coeff_mk,LinearTheta.monomial,teichLift_mul,← pow_mul,mul_pow]
  ring

def torusSum (b : ℕ) [NeZero b] (β : J → Bar p) (w : A → J → ℕ) :=
  ∑ x : Pts σ τ b β, xt x.val w

def affineSum (b : ℕ) [NeZero b] (w : A → B → ℕ) :=
  ∏ l, ∑ y : V σ p b, ∏ i, teichLift p (y.val i)^w i l

lemma affineSum_eq (w : A → B → ℕ) :
    affineSum (p:=p) σ b w = ∑ y : B → V σ p b, yt σ y w := by
  rw [affineSum,Fintype.prod_sum]
  rfl

lemma block_expansion (hp : 5 ≤ p) (β : J → Bar p) :
    HasSum (fun k : Terms b A B J =>
      coeff c k * torusSum σ τ b β (colW p k) * affineSum (p:=p) σ b (affW p k))
      (∑ x : Pts σ τ b β, ∑ y : B → V σ p b, block σ b c x.val y) := by
  refine (hasSum_sum fun x _ => hasSum_sum fun y _ => expansion_at σ c hp x.val y).congr_fun
    fun k => ?_
  rw [affineSum_eq,torusSum]
  conv_lhs =>
    lhs
    rw [mul_sum]
  rw [Finset.sum_mul]
  simp only [mul_sum]

set_option maxHeartbeats 1500000 in
theorem expansion {a : ℕ} (hp : 5 ≤ p) {α : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}
    (hi : Function.Injective α) (ht : invariant τ (p^b) α) (β : Fin (a+1) → Bar p) :
    HasSum (fun k : Terms b A (Fin a) (Fin (a+1)) =>
      coeff (fun _ => Marked.matrix α) k * torusSum σ τ b β (colW p k) *
        affineSum (p:=p) σ b (affW p k))
      ((words σ b α β).card * (scale A (Fin a) (p^b) : ℂ_[p])) := by
  refine Eq.mp ?_ (block_expansion (b:=b) σ τ (fun _ => Marked.matrix α) hp β)
  refine congrArg (HasSum (fun k : Terms b A (Fin a) (Fin (a+1)) =>
    coeff (fun _ => Marked.matrix α) k * torusSum σ τ b β (colW p k) *
      affineSum (p:=p) σ b (affW p k))) ?_
  refine Eq.trans ?_ (block_sum σ hp hi ht β)
  refine sum_congr rfl fun x _ => sum_congr ?_ (fun _ _ => rfl)
  ext
  simp

end Fruit.Grid
end
end

/- Pivot -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Pivot
open Marked

variable {p n : ℕ} [Fact p.Prime] {α : Fin (n+1) → Bar p}

abbrev O (p : ℕ) [Fact p.Prime] := padicValSubring p

def tc (z : Bar p) : O p := ⟨teichLift p z,norm_teichLift_le_one z⟩

def minor (α : Fin (n+1) → Bar p) : Matrix (Fin n) (Fin n) (Bar p) :=
  Matrix.of fun i j => dual α i.succ j.succ

def back (α : Fin (n+1) → Bar p) : Matrix (Fin n) (Fin n) (Bar p) :=
  Matrix.of fun i j => α i.succ ^ j.succ.val - α 0 ^ j.succ.val

lemma pivot_sum (h : Function.Injective α) (i : Fin n) :
    (∑ j, minor α i j) = -(dual α i.succ 0) := by
  have he := dual_apply h i.succ 0
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.succ_ne_zero,ite_false,Fin.sum_univ_succ] at he
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)

lemma minor_back (h : Function.Injective α) : minor α * back α = 1 := by
  ext i j
  have he := dual_apply h i.succ j.succ
  simp only [Fin.sum_univ_succ,Fin.succ_inj] at he
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [back,Matrix.of_apply,mul_sub,sum_sub_distrib,← sum_mul,pivot_sum h,
    neg_mul,sub_neg_eq_add]
  exact (add_comm _ _).trans he

lemma offset_sum (h : Function.Injective α) (i : Fin n) :
    (∑ j, minor α i j * (α j.succ - α 0)) = matrix α i none := by
  rw [matrix,Fin.sum_univ_succ]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,pivot_sum h,neg_mul,sub_neg_eq_add]
  rw [add_comm,mul_comm (dual α i.succ 0)]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

def path (α : Fin (n+1) → Bar p) (k : ℕ) (i : Fin n) (j : Option (Fin (n+1))) :=
  tc (matrix α i j ^ (p^k))

def red (p k : ℕ) [Fact p.Prime] : Bar p →+* PadicResidueField p :=
  (padicResidueLift p).comp (iterateFrobenius (Bar p) p k)

lemma path_red (α : Fin (n+1) → Bar p) (k : ℕ) (i : Fin n) (j : Option (Fin (n+1))) :
    padicRed p (path α k i j) = red p k (matrix α i j) := by
  rw [path,tc,padicRed_teichLift,red,RingHom.comp_apply,iterateFrobenius_def]

def lifted (α : Fin (n+1) → Bar p) (k : ℕ) : Matrix (Fin n) (Fin n) (O p) :=
  Matrix.of fun i j => path α k i (some j.succ)

def star (α : Fin (n+1) → Bar p) (k : ℕ) (i : Fin n) := path α k i (some 0)

def extra (α : Fin (n+1) → Bar p) (k : ℕ) (i : Fin n) := path α k i none

lemma lifted_red (α : Fin (n+1) → Bar p) (k : ℕ) (i j : Fin n) :
    padicRed p (lifted α k i j) = red p k (minor α i j) :=
  path_red α k i (some j.succ)

lemma minor_unit (h : Function.Injective α) (k : ℕ) : IsUnit (lifted α k).det := by
  have he : (padicRed p).mapMatrix (lifted α k) = (red p k).mapMatrix (minor α) :=
    Matrix.ext fun i j => lifted_red α k i j
  have h₁ := congrArg Matrix.det (minor_back h)
  rw [Matrix.det_mul,Matrix.det_one] at h₁
  have hu : IsUnit (minor α).det :=
    isUnit_of_mul_isUnit_left (h₁.symm ▸ isUnit_one)
  apply unit_lift
  rw [RingHom.map_det,he,← RingHom.map_det]
  exact (hu.map (red p k)).ne_zero

lemma left_inv (h : Function.Injective α) (k : ℕ) (i j : Fin n) :
    (∑ v, (lifted α k)⁻¹ i v * lifted α k v j) = if i=j then 1 else 0 :=
  (congrFun (congrFun (Matrix.nonsing_inv_mul (lifted α k) (minor_unit h k)) i) j).trans
    Matrix.one_apply

lemma right_inv (h : Function.Injective α) (k : ℕ) (i j : Fin n) :
    (∑ v, lifted α k i v * (lifted α k)⁻¹ v j) = if i=j then 1 else 0 :=
  (congrFun (congrFun (Matrix.mul_nonsing_inv (lifted α k) (minor_unit h k)) i) j).trans
    Matrix.one_apply

theorem recover_red (h : Function.Injective α) (k : ℕ)
    (d : Fin n → O p) (x : Fin n → Bar p)
    (hd : ∀ i, padicRed p (d i) = red p k (∑ j, minor α i j * x j)) (i : Fin n) :
    padicRed p (∑ v, (lifted α k)⁻¹ i v * d v) = red p k (x i) := by
  have he (j : Fin n) :
      (∑ v, padicRed p ((lifted α k)⁻¹ i v) * red p k (minor α v j)) =
        if i=j then 1 else 0 := by
    have ht := congrArg (padicRed p) (left_inv h k i j)
    simpa only [map_sum,map_mul,lifted_red,apply_ite,map_one,map_zero] using ht
  rw [map_sum]
  simp_rw [map_mul,hd,map_sum,map_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,he]
  simp [ite_mul]

def slope (α : Fin (n+1) → Bar p) (k : ℕ) (i : Fin n) :=
  -(∑ v, (lifted α k)⁻¹ i v * star α k v)

lemma slope_red (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    padicRed p (slope α k i) = 1 := by
  have hh (v : Fin n) : padicRed p (star α k v) =
      red p k (∑ j, minor α v j * (-1)) := by
    rw [star,path_red]
    simp only [mul_neg,mul_one,sum_neg_distrib,pivot_sum h,neg_neg,matrix]
  rw [slope,map_neg,recover_red h k _ (fun _ => -1) hh,map_neg,map_one,neg_neg]

def unitSlope (h : Function.Injective α) (k : ℕ) (i : Fin n) : (O p)ˣ :=
  (unit_lift (slope α k i) (by rw [slope_red h]; exact one_ne_zero)).unit

lemma unit_slope_red (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    padicRed p (↑((unitSlope h k i)⁻¹)) = 1 := by
  have he := congrArg (padicRed p) (Units.mul_inv (unitSlope h k i))
  rw [map_mul,map_one,show padicRed p ↑(unitSlope h k i) = 1 from slope_red h k i,one_mul] at he
  exact he

def node (h : Function.Injective α) (k : ℕ) (i : Fin n) :=
  (↑((unitSlope h k i)⁻¹): O p) * ∑ v, (lifted α k)⁻¹ i v * extra α k v

lemma node_red (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    padicRed p (node h k i) = red p k (α i.succ - α 0) := by
  rw [node,map_mul,unit_slope_red,one_mul]
  apply recover_red h k _ (fun j => α j.succ - α 0)
  intro v
  rw [extra,path_red,offset_sum h]

lemma node_unit (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    IsUnit (node h k i) := by
  apply unit_lift
  rw [node_red]
  exact fun he => Fin.succ_ne_zero i (h (sub_eq_zero.mp
    ((red p k).injective (he.trans (map_zero _).symm))))

lemma node_diff_unit (h : Function.Injective α) (k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    IsUnit (node h k i - node h k j) := by
  apply unit_lift
  rw [map_sub,node_red,node_red,← map_sub,sub_sub_sub_cancel_right]
  exact fun he => hij (Fin.succ_injective _ (h (sub_eq_zero.mp
    ((red p k).injective (he.trans (map_zero _).symm)))))

lemma recover (h : Function.Injective α) (k : ℕ) (d : Fin n → O p) (i : Fin n) :
    (∑ v, lifted α k i v * ∑ j, (lifted α k)⁻¹ v j * d j) = d i := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, right_inv h]
  simp [ite_mul]

lemma rescale (h : Function.Injective α) (k : ℕ) (i j : Fin n) :
    lifted α k i j * ↑(unitSlope h k j) * ↑((unitSlope h k j)⁻¹) =
      path α k i (some j.succ) := by
  rw [mul_assoc,Units.mul_inv,mul_one]
  rfl

lemma star_eq (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    -(∑ j, lifted α k i j * ↑(unitSlope h k j)) = path α k i (some 0) := by
  have hs (j : Fin n) : (↑(unitSlope h k j):O p) = slope α k j := rfl
  simp_rw [hs,slope,mul_neg,sum_neg_distrib,neg_neg]
  exact recover h k _ _

lemma extra_eq (h : Function.Injective α) (k : ℕ) (i : Fin n) :
    (∑ j, lifted α k i j * ↑(unitSlope h k j) * node h k j) = path α k i none := by
  have he (j : Fin n) : lifted α k i j * ↑(unitSlope h k j) * node h k j =
      lifted α k i j * ∑ v, (lifted α k)⁻¹ j v * extra α k v := by
    rw [node,← mul_assoc, mul_assoc (lifted α k i j) _ (↑((unitSlope h k j)⁻¹) : O p),
      Units.mul_inv,mul_one]
  simp_rw [he]
  exact recover h k _ _

end Fruit.Pivot
end
end

/- Raw -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

abbrev Index (B J : Type) := (B → ℕ) × (J → ℕ)
abbrev Digit (B J : Type) := B × Option J → ℕ
abbrev Space (p : ℕ) [Fact p.Prime] (I : Type) := WeightedC0 p I (fun _ => PosReal.one)

variable {p : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]

def mass (x : Index B J) := ∑ l, x.1 l
def degX (x : Index B J) := ∑ j, x.2 j

def valid (t : ℕ) (M : Finset B) (x : Index B J) : Prop :=
  (∀ l, l ∉ M → 0 < x.1 l) ∧ degX x + t ≤ mass x

def height (M : Finset B) (x : Index B J) := mass x + M.card - Fintype.card B

def advances (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J) : Prop :=
  (∀ l, (∑ j, k (l,j)) + x.1 l = p * y.1 l) ∧
    ∀ j, (∑ l, k (l,some j)) + x.2 j = p * y.2 j + a j

def term (c : B → Option J → Bar p) (k : Digit B J) : ℂ_[p] :=
  ∏ l, ∏ j, LinearTheta.co p (k (l,j)) * teichLift p (c l j) ^ k (l,j)

def slice (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J) (k : Digit B J) :=
  if advances p a x y k then term c k else 0

def raw (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J) :=
  ∑' k, slice c a y x k

def normFac (p : ℕ) [Fact p.Prime] (M : Finset B) (y x : Index B J) : ℂ_[p] :=
  (p:ℂ_[p]) ^ M.card / (p:ℂ_[p]) ^ Fintype.card B *
    (dworkGamma p ^ mass x / dworkGamma p ^ mass y)

def entry (c : B → Option J → Bar p) (t : ℕ) (M : Finset B) (a : J → ℕ)
    (y x : Index B J) : ℂ_[p] :=
  if valid t M y ∧ valid t M x then normFac p M y x * raw c a y x else 0

def shift (l : B) (j : Option J) (x : Index B J) : Index B J :=
  (fun i => x.1 i + if i = l then 1 else 0, fun k => x.2 k + if some k = j then 1 else 0)

def raiseX (j : Option J) (x : Index B J) : Index B J :=
  (x.1, fun k => x.2 k + if some k = j then 1 else 0)

def derivY (c : B → Option J → Bar p) (l : B) (x : Index B J) :
    Space p (Index B J) :=
  (x.1 l:ℂ_[p]) • WeightedC0.single x 1 +
  ∑ j, teichLift p (c l j) • WeightedC0.single (shift l j x) 1

def derivX (c : B → Option J → Bar p) (j : J) (x : Index B J) :
    Space p (Index B J) :=
  (x.2 j:ℂ_[p]) • WeightedC0.single x 1 +
  ∑ l, teichLift p (c l (some j)) • WeightedC0.single (shift l (some j) x) 1

def lives (t : ℕ) (M : Finset B) (v : Space p (Index B J)) :=
  ∀ x, ¬ valid t M x → v x = 0

lemma advances.mass_eq {p : ℕ} {a : J → ℕ} {y x : Index B J} {k : Digit B J}
    (h : advances p a x y k) :
    (∑ l, ∑ j, k (l,j)) + mass x = p * mass y := by
  simp only [mass,← sum_add_distrib,h.1,mul_sum]

lemma advances.le {p : ℕ} {a : J → ℕ} {y x : Index B J} {k : Digit B J}
    (h : advances p a x y k) (i : B × Option J) : k i ≤ p * mass y := by
  rw [← h.mass_eq]
  exact le_trans (single_le_sum (f:=fun j => k (i.1,j)) (fun _ _ => Nat.zero_le _) (mem_univ i.2))
    ((single_le_sum (f:=fun l => ∑ j, k (l,j)) (fun _ _ => Nat.zero_le _) (mem_univ i.1)).trans
      (Nat.le_add_right _ _))

lemma support_slice (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J) :
    (Function.support (slice c a y x)).Finite := by
  refine (Fintype.piFinset (fun _ : B × Option J => range (p * mass y + 1))).finite_toSet.subset ?_
  intro k hk
  have h : advances p a x y k := by
    by_contra h
    exact hk (if_neg h)
  exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (h.le i))

lemma summable_slice (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J) :
    Summable (slice c a y x) := summable_of_ne_finset_zero
      (s:=(support_slice c a y x).toFinset) (by simp [Function.mem_support])

end Fruit.Raw
end
end

/- RawBound -/
section
open Finset Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.Raw
open LinearTheta

variable {p : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {M : Finset B} {t : ℕ} {k : Digit B J}

def rate (p : ℕ) := (p:ℝ) ^ (-(11:ℝ)/20)

theorem rate_pos (p : ℕ) [Fact p.Prime] : 0 < rate p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt p)) _

theorem rate_lt_one (p : ℕ) [Fact p.Prime] : rate p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (prime_gt p) (by norm_num)

lemma count_missing (M : Finset B) :
    (∑ l : B, if l ∈ M then (1:ℕ) else 0) = M.card := by
  rw [← sum_filter]
  simp

lemma valid.mass (h : valid t M x) : Fintype.card B ≤ mass x + M.card := by
  rw [Raw.mass,← count_missing,← sum_add_distrib]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
    (sum_le_sum (s:=univ) (f:=fun _ : B => (1:ℕ))
      (g:=fun l => x.1 l + if l ∈ M then 1 else 0) (fun l _ => by
        split
        · omega
        exact h.1 l ‹_›))

def lossSum (p : ℕ) (k : Digit B J) := ∑ l, ∑ j, k (l,j) / p

lemma advances.loss_le (h : advances p a x y k) (hx : valid t M x) :
    lossSum p k ≤ height M y := by
  have ht (l : B) : (∑ j, k (l,j) / p) + 1 ≤ y.1 l + (if l ∈ M then 1 else 0) := by
    have hh : (∑ j, k (l,j) / p) * p + x.1 l ≤ y.1 l * p := by
      rw [mul_comm (y.1 l),← h.1,sum_mul]
      exact Nat.add_le_add_right (sum_le_sum fun j _ => Nat.div_mul_le_self _ _) _
    have hp := (Fact.out : p.Prime).pos
    by_cases hM : l ∈ M
    · rw [if_pos hM]
      exact Nat.add_le_add_right
        (Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hh) hp) _
    rw [if_neg hM,add_zero]
    exact lt_of_mul_lt_mul_right ((Nat.lt_add_of_pos_right (hx.1 _ hM)).trans_le hh)
      (Nat.zero_le _)
  have hh := sum_le_sum (s:=univ) (fun l _ => ht l)
  rw [sum_add_distrib,sum_add_distrib,count_missing,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  exact Nat.le_sub_of_add_le hh

lemma loss_eq (p n : ℕ) [Fact p.Prime] : loss p n = ((p:ℝ) ^ ((9:ℝ)/20))^(n/p) := by
  have hp := (prime_gt p).le
  rw [loss,mul_comm,Real.rpow_mul (by linarith : (0:ℝ) ≤ p),Real.rpow_natCast]

lemma bound_term (hp : 5 ≤ p) (c : B → Option J → Bar p) (k : Digit B J) :
    ‖term c k‖ ≤ ‖dworkGamma p‖^(∑ l, ∑ j, k (l,j)) *
      ((p:ℝ)^((9:ℝ)/20)) ^ lossSum p k := by
  have hs (n : ℕ) : ‖co p n‖ ≤ cost p n := by
    simpa only [series,PowerSeries.coeff_mk] using series_bound hp n
  simp only [term,norm_prod,lossSum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    fun l _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _))).trans ?_
  simpa only [Fruit.LinearTheta.cost,loss_eq] using hs (k (l,j))

lemma gamma_ne (p : ℕ) [Fact p.Prime] : dworkGamma p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_dworkGamma]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans (prime_gt _)) _

lemma normFac_cancel (h : advances p a x y k) (hy : valid t M y) :
    ‖normFac p M y x‖ * ‖dworkGamma p‖^(∑ l, ∑ j, k (l,j)) = ((p:ℝ)⁻¹) ^ height M y := by
  have hn := (Fact.out : p.Prime).pos
  have hg := norm_ne_zero_iff.mpr (gamma_ne p)
  have hu : p * mass y = (p-1) * mass y + mass y := by
    rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  have hv : ‖dworkGamma p‖ ^ mass x / ‖dworkGamma p‖ ^ mass y *
      ‖dworkGamma p‖ ^ (∑ l, ∑ j, k (l,j)) = ((p:ℝ)⁻¹)^mass y := by
    rw [div_mul_eq_mul_div,← pow_add,add_comm,h.mass_eq,hu,pow_add,mul_div_cancel_right₀ _
      (pow_ne_zero _ hg),pow_mul,norm_dworkGamma_pow]
  have h0 : (p:ℝ) ≠ 0 := (zero_lt_one.trans (prime_gt p)).ne'
  simp only [normFac,norm_mul,norm_div,norm_pow,teich_norm_p]
  rw [mul_assoc,hv,div_mul_eq_mul_div,← pow_add,add_comm]
  exact (pow_sub₀ _ (inv_ne_zero h0) hy.mass).symm

lemma rate_eq (p : ℕ) [Fact p.Prime] :
    (p:ℝ)⁻¹ * (p:ℝ)^((9:ℝ)/20) = rate p := by
  have h := zero_lt_one.trans (prime_gt p)
  rw [← Real.rpow_neg_one,← Real.rpow_add h,rate]
  norm_num

theorem slice_bound (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (hx : valid t M x) (hy : valid t M y) (a : J → ℕ) (k : Digit B J) :
    ‖normFac p M y x * slice c a y x k‖ ≤ rate p ^ height M y := by
  rw [slice]
  split
  · rename_i h
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (bound_term hp c k) (norm_nonneg _)).trans ?_
    rw [← mul_assoc,normFac_cancel h hy,← rate_eq p,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (Real.one_le_rpow (prime_gt p).le (by norm_num)) (h.loss_le hx)) (by positivity)
  rw [mul_zero,norm_zero]
  exact pow_nonneg (rate_pos p).le _

theorem entry_bound (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (t : ℕ) (M : Finset B) (a : J → ℕ) (y x : Index B J) :
    ‖entry c t M a y x‖ ≤ rate p ^ height M y := by
  rw [entry]
  split
  · rename_i h
    rw [raw,← tsum_mul_left]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (pow_nonneg (rate_pos p).le _) (slice_bound hp c h.2 h.1 a)
  rw [norm_zero]
  exact pow_nonneg (rate_pos p).le _

theorem entry_le_one (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (t : ℕ) (M : Finset B) (a : J → ℕ) (y x : Index B J) : ‖entry c t M a y x‖ ≤ 1 :=
  (entry_bound hp c t M a y x).trans (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)

theorem valid_finite (t : ℕ) (M : Finset B) (n : ℕ) :
    {x : Index B J | valid t M x ∧ height M x < n}.Finite := by
  let S (I : Type) [Fintype I] := Fintype.piFinset
    (fun _ : I => range (n + Fintype.card B))
  refine ((S B) ×ˢ (S J)).finite_toSet.subset ?_
  rintro x ⟨hx,hy⟩
  have he : mass x < n + Fintype.card B := by unfold height at hy; omega
  have hd := (Nat.le_add_right _ _).trans hx.2
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_,
    Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_⟩
  · exact lt_of_le_of_lt (single_le_sum (f:=x.1) (fun _ _ => Nat.zero_le _) (mem_univ i)) he
  exact lt_of_le_of_lt (single_le_sum (f:=x.2) (fun _ _ => Nat.zero_le _) (mem_univ j))
    (hd.trans_lt he)

def bound (p t : ℕ) (M : Finset B) (y : Index B J) :=
  if valid t M y then rate p ^ height M y else 0

theorem bound_nonneg (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) (y : Index B J) :
    0 ≤ bound p t M y := by
  unfold bound
  split
  · exact pow_nonneg (rate_pos p).le _
  exact le_rfl

theorem bound_zero (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) :
    Tendsto (bound p t M : Index B J → ℝ) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos p).le
    (rate_lt_one p)).eventually (gt_mem_nhds hε)).exists
  change rate p ^ n < ε at hn
  filter_upwards [(valid_finite (J:=J) t M n).compl_mem_cofinite] with y hy
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (bound_nonneg _ _ _ _),bound]
  split
  · rename_i h
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le
      (le_of_not_gt fun hc => hy ⟨h,hc⟩)) hn
  exact hε

theorem bound_entry (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (t : ℕ) (M : Finset B) (a : J → ℕ) (y x : Index B J) :
    ‖entry c t M a y x‖ ≤ bound p t M y := by
  by_cases h : valid t M y
  · rw [bound,if_pos h]
    exact entry_bound hp c t M a y x
  simp [entry,bound,h]

section Materialize
variable {I K : Type} (D : K → I → ℂ_[p]) (W : K → ℝ)

theorem realize (h0 : ∀ y, 0 ≤ W y) (hl : Tendsto W cofinite (𝓝 0))
    (hD : ∀ y x, ‖D y x‖ ≤ W y) (h1 : ∀ y x, ‖D y x‖ ≤ 1) :
    ∃ A : Space p I →L[ℂ_[p]] Space p K,
      IsNuclear A ∧ ‖A‖ ≤ 1 ∧ ∀ y x, matrixEntry A y x = D y x := by
  let T (x : I) : Space p K := ⟨fun y => D y x,by
    simp only [PosReal.one_val,mul_one]
    exact squeeze_zero (fun y => norm_nonneg _) (fun y => hD y x) hl⟩
  have ht (x : I) : ‖T x‖ ≤ 1 * PosReal.one.val := by
    apply (WeightedC0.norm_le_iff (by simp)).mpr
    intro y
    simpa only [T,WeightedC0.coe_mk,PosReal.one_val,mul_one] using h1 y x
  let A : Space p I →L[ℂ_[p]] Space p K :=
    WeightedC0.mkCLM T 1 zero_le_one ht
  have he (y x) : matrixEntry A y x = D y x := by
    simp only [matrixEntry,A,WeightedC0.mkCLM_single,one_smul]
    rfl
  refine ⟨A,?_,WeightedC0.norm_mkCLM_le T _ _ ht,he⟩
  apply squeeze_zero (rowSup_nonneg _) _ hl
  intro y
  apply (rowSup_le_iff (h0 y)).mpr
  intro x
  simpa only [he,PosReal.one_val,div_one,mul_one] using hD y x

end Materialize

theorem transfer (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ)
    (M : Finset B) (a : J → ℕ) :
    ∃ A : Space p (Index B J) →L[ℂ_[p]] Space p (Index B J),
      IsNuclear A ∧ ‖A‖ ≤ 1 ∧ ∀ y x, matrixEntry A y x = entry c t M a y x :=
  realize _ _ (bound_nonneg p t M) (bound_zero p t M)
    (bound_entry hp c t M a) (entry_le_one hp c t M a)

end Fruit.Raw
end
end

/- RowEuler -/
section
open Finset Dwork
open scoped Classical
noncomputable section
namespace Fruit.RowEuler

abbrev Op (p : ℕ) [Fact p.Prime] (I : Type) := Raw.Space p I →L[ℂ_[p]] Raw.Space p I

variable {p n : ℕ} [Fact p.Prime] {I J B : Type} [Fintype B] [DecidableEq B]

lemma erase_swap {R : Type} [CommRing R] (T : Finset B → B → R) (i : B) :
    (∑ M : Finset B, if i ∈ M then (-1:R)^M.card * T (M.erase i) i else 0) =
    -(∑ M : Finset B, if i ∉ M then (-1:R)^M.card * T M i else 0) := by
  rw [← sum_filter,← sum_filter,← sum_neg_distrib]
  apply sum_bij (fun M _ => M.erase i)
  · exact fun M _ => mem_filter.mpr ⟨mem_univ _,notMem_erase _ _⟩
  · intro M hM N hN he
    rw [← insert_erase (mem_filter.mp hM).2,← insert_erase (mem_filter.mp hN).2,he]
  · intro M hM
    exact ⟨insert i M,mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩,
      erase_insert (mem_filter.mp hM).2⟩
  intro M hM
  have he := card_erase_add_one (mem_filter.mp hM).2
  conv_lhs => rw [← he,pow_succ]
  ring

lemma alternate {R : Type} [CommRing R] (T : Finset B → B → R) :
    (∑ M : Finset B, (-1:R)^M.card *
      ((∑ i ∈ M, T (M.erase i) i) + ∑ i ∈ Mᶜ, T M i)) = 0 := by
  have h₁ (M : Finset B) : (∑ i ∈ M, T (M.erase i) i) =
      ∑ i, if i ∈ M then T (M.erase i) i else 0 := by rw [← sum_filter]; simp
  have h₂ (M : Finset B) : (∑ i ∈ Mᶜ, T M i) =
      ∑ i, if i ∉ M then T M i else 0 := by
    rw [← sum_filter,show univ.filter (fun i => i ∉ M) = Mᶜ by ext; simp]
  simp only [h₁,h₂,mul_add,mul_sum,sum_add_distrib,mul_ite,mul_zero]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun M : Finset B => fun i =>
    if i ∉ M then (-1:R)^M.card * T M i else 0)]
  simp_rw [erase_swap T]
  rw [sum_neg_distrib,neg_add_cancel]

lemma nuclear_mul (U : Op p I) (h : IsNuclear U) (A : Op p I) :
    IsNuclear (A * U) := h.comp_left A

lemma trace_right_sum {A : Type} (s : Finset A) (U : Op p I) (h : IsNuclear U)
    (f : A → Op p I) :
    nuclearTrace ((∑ i ∈ s, f i) * U) = ∑ i ∈ s, nuclearTrace (f i * U) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,add_mul,
      nuclearTrace_add (nuclear_mul U h (f a)) (nuclear_mul U h (∑ i ∈ s, f i)),ih]

structure Retraction (p : ℕ) [Fact p.Prime] (B I J : Type) [Fintype B] [DecidableEq B] where
  R : Finset B → Op p I
  D : Finset B → B → Op p I
  H : Finset B → B → Op p I
  project : Raw.Space p I →L[ℂ_[p]] Raw.Space p J
  lift : Raw.Space p J →L[ℂ_[p]] Raw.Space p I
  kill : ∀ i, project.comp (D ∅ i) = 0
  split : ∀ M : Finset B, R M =
    (if M = ∅ then lift.comp project else 0) +
      ((∑ i ∈ M, H (M.erase i) i * D (M.erase i) i) +
        ∑ i ∈ Mᶜ, D M i * H M i)

namespace Retraction

variable {C : Retraction p B I J} {U : Finset B → Op p I}

structure Acts (C : Retraction p B I J) (U : Finset B → Op p I) : Prop where
  left : ∀ M, C.R M * U M = U M
  right : ∀ M, U M * C.R M = U M
  chain : ∀ M i, i ∉ M → C.D M i * U (insert i M) = U M * C.D M i

theorem Acts.powers (hu : C.Acts U) (hn : 1 ≤ n) : C.Acts (fun M => U M ^ n) := by
  refine ⟨fun M => ?_,fun M => ?_,fun M i hi => ?_⟩
  · change C.R M * U M ^ n = U M ^ n
    cases n with
    | zero => omega
    | succ m => rw [pow_succ',← mul_assoc,hu.left]
  · change U M ^ n * C.R M = U M ^ n
    cases n with
    | zero => omega
    | succ m => rw [pow_succ,mul_assoc,hu.right]
  exact (show SemiconjBy (C.D M i) (U (insert i M)) (U M) from hu.chain M i hi).pow_right n

def reduced (C : Retraction p B I J) (U : Finset B → Op p I) : Op p J :=
  (C.project.comp (U ∅)).comp C.lift

theorem reduced_nuclear (C : Retraction p B I J) (hu : IsNuclear (U ∅)) :
    IsNuclear (C.reduced U) := (hu.comp_left C.project).comp_right C.lift

lemma Acts.pass (hu : C.Acts U) (x : Raw.Space p I) :
    C.reduced U (C.project x) = C.project (U ∅ x) := by
  have hd (i : B) (v : Raw.Space p I) : C.project (U ∅ (C.D ∅ i v)) = 0 := by
    change C.project ((U ∅ * C.D ∅ i) v) = 0
    rw [← hu.chain ∅ i (notMem_empty _)]
    exact DFunLike.congr_fun (C.kill i) (U (insert i ∅) v)
  have he : C.R ∅ x = C.lift (C.project x) + ∑ i, C.D ∅ i (C.H ∅ i x) := by
    rw [C.split]
    simp only [ite_true,sum_empty,compl_empty,zero_add,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
  have hr : U ∅ (C.R ∅ x) = U ∅ x := DFunLike.congr_fun (hu.right ∅) x
  conv_rhs => rw [← hr,he,map_add,map_add,map_sum,map_sum]
  simp only [hd,sum_const_zero,add_zero]
  rfl

lemma Acts.pass_power (hu : C.Acts U) (hn : 1 ≤ n) :
    C.reduced U ^ n = C.reduced (fun M => U M ^ n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      simp
    rw [pow_succ',ih (by omega)]
    apply ContinuousLinearMap.ext
    intro x
    exact hu.pass ((U ∅ ^ m) (C.lift x)) |>.trans (by rw [reduced,pow_succ']; rfl)

def term (C : Retraction p B I J) (U : Finset B → Op p I) (M : Finset B) (i : B) :=
  nuclearTrace (C.D M i * C.H M i * U M)

lemma Acts.switch (hu : C.Acts U) (hn : ∀ M, IsNuclear (U M))
    (M : Finset B) (i : B) (hi : i ∈ M) :
    nuclearTrace (C.H (M.erase i) i * C.D (M.erase i) i * U M) = C.term U (M.erase i) i := by
  let L := M.erase i
  have he : C.D L i * U M = U L * C.D L i := by
    have h := hu.chain L i (notMem_erase _ _)
    rwa [show insert i L = M from insert_erase hi] at h
  rw [mul_assoc,he,← mul_assoc,term,mul_assoc (C.D L i)]
  exact nuclearTrace_comp_comm ((hn L).comp_left (C.H L i)) (C.D L i)

theorem Acts.decompose (hu : C.Acts U) (hn : ∀ M, IsNuclear (U M)) (M : Finset B) :
    nuclearTrace (U M) =
      (if M = ∅ then nuclearTrace (C.reduced U) else 0) +
        ((∑ i ∈ M, C.term U (M.erase i) i) + ∑ i ∈ Mᶜ, C.term U M i) := by
  let S := if M = ∅ then C.lift.comp C.project else 0
  let T := ∑ i ∈ M, C.H (M.erase i) i * C.D (M.erase i) i
  let V := ∑ i ∈ Mᶜ, C.D M i * C.H M i
  have he : U M = S * U M + (T * U M + V * U M) := by
    rw [← add_mul,← add_mul]
    exact (hu.left M).symm.trans (congrArg (fun X => X * U M) (C.split M))
  have hs : nuclearTrace (S * U M) = if M = ∅ then nuclearTrace (C.reduced U) else 0 := by
    unfold S
    split
    · subst M
      exact (nuclearTrace_comp_comm ((hn ∅).comp_left C.project) C.lift).symm
    simp
  conv_lhs => rw [he]
  rw [nuclearTrace_add (nuclear_mul _ (hn M) S) ((nuclear_mul _ (hn M) T).add (nuclear_mul _ (hn M) V)),
    nuclearTrace_add (nuclear_mul _ (hn M) T) (nuclear_mul _ (hn M) V),hs]
  unfold T V
  rw [trace_right_sum _ _ (hn M),trace_right_sum _ _ (hn M)]
  rw [show (∑ i ∈ M, nuclearTrace (C.H (M.erase i) i * C.D (M.erase i) i * U M)) =
      (∑ i ∈ M, C.term U (M.erase i) i) from sum_congr rfl (fun i hi => hu.switch hn M i hi)]
  rfl

theorem Acts.trace (hu : C.Acts U) (hn : ∀ M, IsNuclear (U M)) :
    (∑ M, (-1:ℂ_[p])^M.card * nuclearTrace (U M)) = nuclearTrace (C.reduced U) := by
  simp_rw [hu.decompose hn]
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero]
  have h := alternate (C.term U)
  simp only [mul_add,sum_add_distrib] at h
  rw [h,add_zero]
  simp

theorem Acts.trace_power (hu : C.Acts U) (hn : ∀ M, IsNuclear (U M)) (hk : 1 ≤ n) :
    (∑ M, (-1:ℂ_[p])^M.card * nuclearTrace (U M ^ n)) = nuclearTrace (C.reduced U ^ n) := by
  rw [hu.pass_power hk]
  exact (hu.powers hk).trace fun M => (hn M).pow hk

end Retraction
end Fruit.RowEuler
end
end
