import Conjectures.Goldbach.ZwsAll.GlobalOrderedAnchorData
import Conjectures.Goldbach.ZwsAll.Batch17
import Conjectures.Goldbach.ZwsAll.Batch18
import Conjectures.Goldbach.ZwsAll.Batch07
import Conjectures.Goldbach.ZwsAll.Batch26
import Conjectures.Goldbach.ZwsAll.Batch22
import Mathlib

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedAnchor -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal.Clock
variable {n m a r p w k : ℕ}

def Upper (n r : ℕ) := 32 ≤ n ∧ ∀ s : Finset ℕ,
  (∀ q ∈ s, 3 ≤ q) → (∀ q, q.Prime → 3 ≤ q → q ≤ n → q ∈ s) →
    W s * scale ≤ (r:ℝ)

theorem prime {h : ℕ} (hp : 2 ≤ p) (hb : p ≤ threshold p*threshold p)
    (he : (Nat.factorial (threshold p)*h) % p = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
  intro d hd h₁ h₂
  have h₃ : d ≤ threshold p := by nlinarith [Nat.sqrt_le p]
  have h₄ := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega : 0<d) h₃) h
  have h₅ := Nat.mod_add_div (Nat.factorial (threshold p)*h) p
  rw [he] at h₅
  rw [← h₅] at h₄
  have h₆ := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h₂ _)).mpr h₄
  have := Nat.eq_one_of_dvd_one h₆
  omega

theorem start : Upper 32 203109741210938 := by
  refine ⟨le_rfl,?_⟩
  intro s hs hp
  let base : Finset ℕ := {3,5,7,11,13,17,19,23,29,31}
  have he : base ⊆ s := by
    intro q h
    simp only [base,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply hp <;> norm_num
  have hu : W s ≤ W base := by
    refine prod_le_prod_of_subset_of_le_one₀ he ?_ ?_
    · intro q h
      have : (3:ℝ) ≤ q := by exact_mod_cast hs q h
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    intro q h _
    have : (3:ℝ) ≤ q := by exact_mod_cast hs q h
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans ?_
  norm_num [W,base,scale,prod_insert]

theorem Upper.next (h : Upper n r) (hn : n < p) (hp : p.Prime) : Upper p (step p r) := by
  refine ⟨h.1.trans hn.le,?_⟩
  intro s hs hall
  have hn' := h.1
  have h₁ := h.2 (s.erase p) (fun q hq => hs q (mem_erase.mp hq).2)
    (fun q hq h₁ h₂ => mem_erase.mpr ⟨by omega,hall q hq h₁ (by omega)⟩)
  have h₂ : W s = (1-1/((p:ℝ)-1))*W (s.erase p) :=
    (mul_prod_erase s _ (hall p hp (by omega) le_rfl)).symm
  have h₃ : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hf : 0 ≤ 1-1/((p:ℝ)-1) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  rw [h₂,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ hf).trans ?_
  have he : r*(p-2) ≤ (p-1)*step p r := by
    have := Nat.div_add_mod (r*(p-2)+(p-2)) (p-1)
    have := Nat.mod_lt (r*(p-2)+(p-2)) (by omega : 0 < p-1)
    unfold step
    omega
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at he'
  push_cast at he'
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp
  linarith only [he']

theorem run_sound (hc : run m a n r w k = true) (h : Upper n r) : Upper m a := by
  induction k generalizing n r w with
  | zero =>
    simp only [run,decide_eq_true_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact h
  | succ k ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := hc
    have := h.1
    exact ih h₄ (h.next h₁ (prime (by omega) h₂ h₃))

theorem Cert.sound (hc : Cert n r m a) (h : Upper n r) : Upper m a := by
  induction hc with
  | part _ _ he => exact run_sound he h
  | join _ _ h₁ h₂ => exact h₂ (h₁ h)

def U := log 1048576

theorem bounds : 13.8629 ≤ U ∧ U ≤ 13.863 :=
  by
    rw [U,show (1048576:ℝ)=2^20 by norm_num,log_pow]
    push_cast
    constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

theorem upper (s : Finset ℕ) (hs : ∀ q ∈ s, 3 ≤ q)
    (hp : ∀ q, q.Prime → 3 ≤ q → q ≤ 1048576 → q ∈ s) :
    U*W s ≤ 0.7413 := by
  have h := (data.sound start).2 s hs (fun q hq h₁ h₂ => hp q hq h₁ (by omega))
  unfold scale at h
  push_cast at h
  refine (mul_le_mul_of_nonneg_right bounds.2 (W_pos hs).le).trans ?_
  linarith only [h]

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
end

/- SpectralChen.Reflection.GlobalOrderedAnchorAbel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a b x v : ℝ}

set_option maxHeartbeats 900000 in
def low (t : ℝ) := R t - 2*(M t-G t*(t^2/2))
set_option maxHeartbeats 900000 in
def slope (t : ℝ) := D t - H t*t^2

set_option maxHeartbeats 900000 in
theorem low_deriv (hx : 1 < x) : HasDerivAt low (slope x) x := by
  convert (derivR hx).sub (((derivM hx).sub
    ((derivG hx).mul (((hasDerivAt_id' x).pow 2).div_const 2))).const_mul 2) using 1
  · rfl
  dsimp [slope]
  ring

set_option maxHeartbeats 900000 in
theorem integral_lower (g : GRH) (ha : 1 < a) (hl : 9.7 ≤ log a) (hab : a ≤ b) :
    M b - M a - 0.12 / √a ≤ J a b := by
  have ht : ∀ t ∈ Set.Icc a b, 9.7 ≤ log t :=
    fun _ hx => hl.trans (log_le_log (by linarith) hx.1)
  have hi : (∫ t in Set.Ioc a b, -(H t * first t)) ≤ low b-low a := by
    refine integral_le_diff (V:=slope) hab (intH ha).neg
      ((contD ha).sub ((contH ha).mul ((continuousOn_id' _).pow 2)))
      (fun _ hx => low_deriv (ha.trans_le hx.1)) ?_
    intro t hx
    have h₀ : 0 < t := by linarith [hx.1]
    have h₁ := ht t hx
    have hH : 0 ≤ H t := by
      have : 0 < log t := by linarith
      unfold H
      positivity
    have h₂ := (abs_le.mp (first_error g h₀ h₁)).1
    unfold slope
    linarith only [mul_le_mul_of_nonneg_left h₂ hH,H_cap h₀ (by linarith)]
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hb := hl.trans (log_le_log hx hab)
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hx hl)).2 (posG ha).le
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hy hb)).1 (posG (ha.trans_le hab)).le
  rw [abel_two ha hab]
  rw [integral_neg] at hi
  unfold low R at hi
  have c₁ := G_cap hx (by linarith)
  have c₂ := G_cap hy (by linarith)
  simp only [div_eq_mul_inv] at hi c₁ c₂ ⊢
  linarith only [hi,e₁,e₂,c₁,c₂,show 0 ≤ (√b)⁻¹ by positivity]

set_option maxHeartbeats 900000 in
theorem upper_decay (hv : 19 ≤ v) : v*exp (-v/2) ≤ 0.002 := by
  have ha : 10000 ≤ exp (19/2) := by
    rw [← sqrt_exp,le_sqrt (by norm_num) (by positivity)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 19
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  have h := mul_le_mul ha (add_one_le_exp ((v-19)/2)) (by linarith) (exp_pos _).le
  rw [← exp_add,show (19:ℝ)/2+(v-19)/2=v/2 by ring] at h
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h,hv]

set_option maxHeartbeats 900000 in
theorem weighted_lower (g : GRH) (hv : 19 ≤ v) :
    log (v/U) - 0.0008 ≤ ∑ n ∈ Ioc 1048576 ⌊exp v⌋₊, F n * Λ n := by
  have hu := bounds
  have hx : exp U = 1048576 := exp_log (by norm_num)
  have ha : 1 < exp U := by rw [hx]; norm_num
  have hab := exp_le_exp.mpr (show U ≤ v by linarith)
  have hi := integral_lower g ha (by rw [log_exp]; linarith) hab
  have hs : exp (U/2) = 1024 := by
    rw [← sqrt_exp,hx]
    norm_num
  have h₁ := (abs_le.mp (point_error g (show 9.7 ≤ U by linarith))).2
  rw [neg_div,exp_neg,hs] at h₁
  have h₂ := (abs_le.mp (point_error g (show 9.7 ≤ v by linarith))).1
  rw [M,M,log_exp,log_exp,sqrt_exp,hs] at hi
  rw [log_div (by linarith) (by linarith)]
  rw [← show ⌊exp U⌋₊ = 1048576 by rw [hx]; norm_num,abel_one ha hab]
  linarith only [hi,h₁,h₂,upper_decay hv,hu.2]

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
end

/- SpectralChen.Reflection.GlobalOrderedAnchorPowers -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal
open scoped ArithmeticFunction Classical

variable {p m a n : ℕ}

theorem geom (hp : 2 ≤ p) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ n ∈ s, a ≤ n ∧ ∃ k : ℕ, 2 ≤ k ∧ n = p^k) :
    (∑ n ∈ s, 1/(2*(n:ℝ))) ≤ (p:ℝ) / (2*(p-1)*a) := by
  have hp₁ : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hp₂ : 0 < (p:ℝ)-1 := by linarith
  induction s using Finset.induction_on_min generalizing a with
  | empty => rw [sum_empty]; positivity
  | insert n s hmin ih =>
    have hn := hs n (mem_insert_self _ _)
    have hn₀ : 0 < n := ha.trans_le hn.1
    have hprev (i : ℕ) (hi : i ∈ s) : n*p ≤ i ∧ ∃ k : ℕ, 2 ≤ k ∧ i = p^k := by
      have he := (hs i (mem_insert_of_mem hi)).2
      refine ⟨?_,he⟩
      obtain ⟨j,hj,hj'⟩ := hn.2
      obtain ⟨k,hk,hk'⟩ := he
      have hlt := hmin i hi
      rw [hj',hk'] at hlt ⊢
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by omega : 1 ≤ p)
        (Nat.succ_le_of_lt (lt_of_not_ge fun h => hlt.not_ge (pow_le_pow_right₀ (by omega) h)))
    rw [sum_insert (fun h => (hmin n h).false)]
    have hpₙ : 0 < p := by omega
    refine (add_le_add le_rfl (ih (by positivity : 0<n*p) hprev)).trans ?_
    have hp₀ : 0 < (p:ℝ) := by linarith
    have he : (a:ℝ) ≤ n := Nat.cast_le.mpr hn.1
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right he hp₀.le]

def powers (m p : ℕ) := (Ioc 1048576 m).filter (fun n => ∃ k : ℕ, 2 ≤ k ∧ n = p^k)

def fee (m p : ℕ) := ∑ n ∈ powers m p, 1/(2*(n:ℝ))

theorem fee_pos (m p : ℕ) : 0 ≤ fee m p := sum_nonneg (fun _ _ => by positivity)

theorem fee_small (hp : 2 ≤ p) :
    fee m p ≤ (p:ℝ)/(2*(p-1)*1048576) := by
  have he := geom hp (by decide : 0<1048576) (powers m p) (fun n hn =>
    ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1.le,(mem_filter.mp hn).2⟩)
  push_cast at he
  exact he

theorem fee_large (hp : 1024 < p) :
    fee m p ≤ 1/(2*((p:ℝ)-1)) - 1/(2*(p:ℝ)) := by
  have hp₀ : 0 < p := by omega
  have he := geom (by omega : 2 ≤ p) (by positivity : 0 < p^2) (powers m p) (by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hn).2
    exact ⟨pow_le_pow_right₀ (by omega) hk, k,hk,rfl⟩)
  have hp₁ : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hp₂ : 0 < (p:ℝ)-1 := by linarith
  refine he.trans_eq ?_
  rw [Nat.cast_pow]
  field_simp
  <;> ring

theorem fee_tail (hm : 1024 ≤ m) :
    (∑ p ∈ Ioc 1024 m, fee m p) ≤ 1/2048 := by
  refine (sum_le_sum (fun p hp => fee_large (m:=m) (mem_Ioc.mp hp).1)).trans ?_
  have he (r : ℕ) (hr : 1024 ≤ r) :
      (∑ p ∈ Ioc 1024 r, (1/(2*((p:ℝ)-1)) - 1/(2*(p:ℝ)))) =
      1/2048 - 1/(2*(r:ℝ)) := by
    induction r,hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [sum_Ioc_succ_top hr,ih,Nat.cast_succ,add_sub_cancel_right]
      ring
  rw [he m hm]
  exact sub_le_self _ (by positivity)

theorem fee_total (hm : 1048576 ≤ m) :
    (∑ p ∈ Ioc 1 m, fee m p) ≤ 0.0013 := by
  have hf (p : ℕ) (hp : p ∈ Ioc 2 1024) : fee m p ≤ 0.75/1048576 := by
    have h := (mem_Ioc.mp hp).1
    have h₁ : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    refine (fee_small (by omega : 2 ≤ p)).trans ?_
    have : 0 < (p:ℝ)-1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := sum_le_sum hf
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul] at h
  have h₂ := fee_small (m:=m) (by decide : 2 ≤ 2)
  norm_num at h h₂
  rw [← sum_Ioc_consecutive _ (by decide : 1 ≤ 2) (by omega),
    ← sum_Ioc_consecutive _ (by decide : 2 ≤ 1024) (by omega),
    show Ioc 1 2 = ({2}:Finset ℕ) by decide,sum_singleton]
  linarith only [h,h₂,fee_tail (by omega : 1024 ≤ m)]

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
end

/- SpectralChen.Reflection.GlobalOrderedAnchorSum -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset SignedReflection.Reciprocal SignedReflection.Targets
open scoped ArithmeticFunction Classical

variable {m n p k : ℕ} {v : ℝ}

def bill (p n : ℕ) := if ∃ k : ℕ, 2 ≤ k ∧ n = p^k then (1:ℝ)/(2*(n:ℝ)) else 0

theorem bill_nonneg (p n : ℕ) : 0 ≤ bill p n := by unfold bill; split <;> positivity

theorem one_power (hn : n ∈ Ioc 1048576 m) :
    F n * Λ n ≤ (if n.Prime then 1/(n:ℝ) else 0) + ∑ p ∈ Ioc 1 m, bill p n := by
  have hn₁ := mem_Ioc.mp hn
  have hn₂ : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ := log_pos hn₂
  have hs : 0 ≤ ∑ p ∈ Ioc 1 m, bill p n := sum_nonneg fun p _ => bill_nonneg p n
  by_cases hp : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp,ite_eq_left hp,F]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) hs
    field_simp
  rw [ite_eq_right hp,zero_add]
  by_cases h : Λ n = 0
  · rw [h,mul_zero]; exact hs
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  have hk₂ : 2 ≤ k := by
    by_contra! hlt
    have he : k=1 := by omega
    exact hp (by simpa [he] using hp')
  have hpm : p ∈ Ioc 1 m := mem_Ioc.mpr ⟨hp'.one_lt,
    (Nat.le_self_pow (by omega : k≠0) p).trans hn₁.2⟩
  refine le_trans ?_ (single_le_sum (f:=fun p' => bill p' (p^k))
    (fun p' _ => bill_nonneg _ _) hpm)
  have he : ∃ k' : ℕ, 2 ≤ k' ∧ p^k = p^k' := ⟨k,hk₂,rfl⟩
  rw [bill,ite_eq_left he,ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp',F]
  field_simp
  rw [Nat.cast_pow,log_pow]
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk₂
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg p)]

theorem prime_lower (g : GRH) (hv : 19 ≤ v) :
    log (v/U)-0.0021 ≤ ∑ p ∈ (Ioc 1048576 ⌊exp v⌋₊).filter Nat.Prime, 1/(p:ℝ) := by
  let m := ⌊exp v⌋₊
  have hm : 1048576 ≤ m := Nat.le_floor (by
    push_cast
    exact (log_le_iff_le_exp (by norm_num)).mp (by change U ≤ v; linarith [bounds.2]))
  have h := sum_le_sum (fun n hn => one_power (m:=m) (n:=n) hn)
  rw [sum_add_distrib, sum_comm (s:=Ioc 1048576 m) (t:=Ioc 1 m)] at h
  have he (p : ℕ) : (∑ n ∈ Ioc 1048576 m, bill p n) = fee m p := by
    simp only [fee,powers,sum_filter,bill]
  simp_rw [he] at h
  rw [sum_filter]
  unfold m at *
  linarith only [h,weighted_lower g hv,fee_total hm]

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
end

/- SpectralChen.Reflection.GlobalOrderedGridUpper -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
  SignedReflection.Reciprocal.Clock SpectralChen.Resolvent

theorem v_upper (g : GRH) {r : ℝ} (hr : 19 ≤ r) :
    v (P r ++ seven) ≤ 0.743/r := by
  let s := (P r ++ seven).toFinset
  let a := s.filter (fun p => p ≤ 1048576)
  let b := s.filter (fun p => ¬p ≤ 1048576)
  have hs (p : ℕ) : p ∈ s ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp r := by
    exact List.mem_toFinset.trans (mem_P_seven (by linarith))
  have h₁ : Anchor.U*W a ≤ 0.7413 := by
    refine Anchor.upper a (fun p hp => ((hs _).mp (mem_filter.mp hp).1).2.1) ?_
    intro p hp hp' hp''
    have he : (1048576:ℝ) ≤ exp r := (log_le_iff_le_exp (by norm_num)).mp
      (by change Anchor.U ≤ r; linarith [Anchor.bounds.2])
    exact mem_filter.mpr ⟨(hs _).mpr ⟨hp,hp',(Nat.cast_le.mpr hp'').trans he⟩,hp''⟩
  have h₂ : ∀ p ∈ b, 3 ≤ p := fun p hp => ((hs _).mp (mem_filter.mp hp).1).2.1
  have h₃ : b = (Ioc 1048576 ⌊exp r⌋₊).filter Nat.Prime := by
    ext p
    unfold b
    rw [mem_filter,hs,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
    constructor
    · rintro ⟨⟨hp,-,he⟩,hh⟩
      exact ⟨⟨not_le.mp hh,he⟩,hp⟩
    rintro ⟨⟨hh,he⟩,hp⟩
    exact ⟨⟨hp,by omega,he⟩,not_le.mpr hh⟩
  have hu : 0 < Anchor.U := by linarith [Anchor.bounds.1]
  have hr₀ : 0 < r := by linarith
  have h₄ : log (W b * (r/Anchor.U)) ≤ 0.0021 := by
    rw [log_mul (W_pos h₂).ne' (by positivity)]
    have hl := log_W_upper b h₂
    have ht := Anchor.prime_lower g hr
    rw [← h₃] at ht
    linarith only [hl,ht]
  have h₅ := (log_le_iff_le_exp (mul_pos (W_pos h₂) (by positivity))).mp h₄
  have h₆ : exp 0.0021 ≤ 1.0022 := by
    have he := add_one_le_exp (-0.0021)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    linarith only [he,exp_pos 0.0021]
  have h₇ := mul_le_mul h₁ (h₅.trans h₆) (mul_pos (W_pos h₂) (by positivity)).le (by norm_num)
  have hp : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [v_eq_W,le_div_iff₀ hr₀]
  change W s * r ≤ 0.743
  rw [← hp,show W a * W b * r = Anchor.U*W a*(W b*(r/Anchor.U)) by field_simp]
  exact h₇.trans (by norm_num)

end SpectralChen.Intervals.Rows.Ordered.Grid
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroKernel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SmoothingLimit
open Shift (K)

variable {r M A B h w L c R : ℝ}

set_option maxHeartbeats 1500000 in
def Shape (L R h A c B : ℝ) : Prop :=
  (L=20.7 ∧ R=2.8 ∧ c=1.08*A ∧ 2.8*h ≤ c ∧ 32.36*h ≤ c+14.59*B) ∨
  (L=23.7 ∧ R=3.5 ∧ c=1.13*A ∧ 3.5*h ≤ c ∧ 32.36*h ≤ c+15.3*B) ∨
  (L=27.5 ∧ R=4.4 ∧ c=1.16*A ∧ 4.4*h ≤ c ∧ 32.36*h ≤ c+15.81*B) ∨
  (L=29.9 ∧ R=5 ∧ c=1.18*A ∧ 5*h ≤ c ∧ 32.36*h ≤ c+15.96*B) ∨
  (L=32 ∧ R=5.5 ∧ c=1.19*A ∧ 5.5*h ≤ c ∧ 32.36*h ≤ c+16*B)

set_option maxHeartbeats 1500000 in
theorem Shape.bounds (sh : Shape L R h A c B) (hh : 0 ≤ h) (hb : 0 ≤ B) :
    20.7 ≤ L ∧ L ≤ 32 ∧ 2.8 ≤ R ∧
    (32.36*h-c)*(L^2+32^2) ≤ B*L*32^2 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1500000 in
theorem Shape.nearby (sh : Shape L R h A c B) (hh : 0 ≤ h) :
    (R+0.614)*h ≤ 1.33*A ∧ c ≤ 1.33*A ∧ c*(1.33^2+R^2) ≤ 1.33*A*R^2 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1500000 in
theorem Shape.slope (sh : Shape L R h A c B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*r^2 + (c-32*h)*L^2*r/32^2 + c*L^2/32 := by
  rcases sh with ⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩|⟨rfl,rfl,hc,h₁,h₂⟩
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-2.8)*20.7^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-3.5)*23.7^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-4.4)*27.5^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-5)*29.9^2/2048))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-(32-5.5)*32^2/2048))]

set_option maxHeartbeats 1500000 in
theorem Shape.middle (sh : Shape L R h A c B) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 32.36*h) :
    r^2*w ≤ c + r^2 * (B*L/(L^2+r^2)) := by
  obtain ⟨hl,_,_,he⟩ := sh.bounds hh hb
  have hl₀ : 0 < L := by linarith
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total r 32 with h|hr₁
  · have h₃ := mul_nonneg (sub_nonneg.mpr h) (sh.slope hh hr)
    have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*(L^2+r^2) by positivity)
    linarith only [h₃,h₄,h₅,mul_nonneg hh (mul_nonneg (sq_nonneg r)
      (show 0 ≤ L^2+32^2 by positivity))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2+r^2 by positivity)
  rcases le_total (32.36*h-c) 0 with ha|ha
  · linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ L^2+r^2),
      show 0 ≤ r^2*(B*L) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr₁ 2)
    (mul_nonneg ha (sq_nonneg L))
  linarith only [h₃,h₄,h₅]

set_option maxHeartbeats 1500000 in
theorem near (hr : 0 ≤ r) (hr' : r ≤ R) (hM : 0.455 ≤ M) (hh : 0 < h)
    (hh' : h ≤ 0.279) (ha : 1.33*M+1.66*h^2 ≤ A) (hc : (R+0.614)*h ≤ 1.33*A)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) :
    w ≤ A*1.33/(1.33^2+r^2) := by
  have hm : 0 < M := by linarith
  let t := h/M
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 0.614 := (div_le_iff₀ hm).mpr (by linarith)
  have he : t*M = h := div_mul_cancel₀ h hm.ne'
  have he' : M*(1.33^2+t^2) ≤ A*1.33 := by
    have hi := (mul_le_mul_of_nonneg_right hM (show 0 ≤ M*t^2 by positivity))
    rw [← he] at ha
    nlinarith only [ha,hi,show 0 ≤ M*t^2 by positivity]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total r t with h|ht₁
  · exact (mul_le_mul h₀ (by nlinarith) (by positivity) hm.le).trans he'
  apply le_of_mul_le_mul_left _ (ht.trans_le ht₁)
  have hp : 0 ≤ A*1.33-h*(r+t) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (add_le_add hr' ht') hh.le,hh]
  have hq := mul_le_mul_of_nonneg_left he' ht.le
  rw [← mul_assoc,he] at hq
  linarith only [hq,mul_nonneg (sub_nonneg.mpr ht₁) hp,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1.33^2+r^2 by positivity)]

set_option maxHeartbeats 1500000 in
theorem domination (hr : 0 ≤ r) (hM : 0.455 ≤ M) (hh : 0 < h) (hh' : h ≤ 0.279)
    (ha : 1.33*M+1.66*h^2 ≤ A) (hb : 0 ≤ B) (sh : Shape L R h A c B)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 32.36*h) :
    w ≤ A*(1.33/(1.33^2+r^2)) + B*(L/(L^2+r^2)) := by
  obtain ⟨hl,_,hc,_⟩ := sh.bounds hh.le hb
  have he : 0 < L := by linarith
  rw [← mul_div_assoc,← mul_div_assoc B]
  rcases le_total r R with hr'|hr'
  · exact le_add_of_le_of_nonneg (near hr hr' hM hh hh' ha (sh.nearby hh.le).1 h₀ h₁) (by positivity)
  have hr₀ : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  refine (sh.middle hh.le hb hr h₁ h₂).trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' := sh.nearby hh.le
  linarith only [he'.2.2,mul_nonneg (sub_nonneg.mpr he'.2.1)
    (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr' 2))]

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroWindow -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SmoothingLimit
open Shift (density density_sum K)

structure Price (u v M α β L : ℝ) : Prop where
  ratio : log (v/u) ≤ M
  low : 0.455 ≤ M
  alpha : 1.33*M+1.66*(2/u)^2 ≤ α
  beta : 0 ≤ β
  shape : ∃ R c, Shape L R (2/u) α c β

variable {M α β L : ℝ}

theorem Price.nonneg {u v : ℝ} (h : Price u v M α β L) : 0 ≤ α := by
  linarith only [h.low,h.alpha,sq_nonneg (2/u)]

theorem window_domination {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (h : Price u v M α β L) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      α*K 1.33 τ ρ + β*K L τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have hb : 2/u ≤ 0.279 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/16)+2/(1/16))/u+5/u^2 ≤ 32.36*(2/u) := by
    field_simp
    linarith
  obtain ⟨R,c,sh⟩ := h.shape
  simpa only [K,sq_abs] using domination (abs_nonneg _) h.low (by positivity)
    hb h.alpha h.beta sh (h₀.trans h.ratio) h₁ (h₂.trans hc)

theorem critical {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.606*α+0.21*β := by
  classical
  have hα := h.nonneg
  obtain ⟨R,c,sh⟩ := h.shape
  obtain ⟨hl,hl',_,_⟩ := sh.bounds (by exact div_nonneg (by norm_num) (by linarith)) h.beta
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<1.33) τ).mul_left α
  have h₂ := (density_sum hp (by linarith : 0<L) τ).mul_left β
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      α*density χ 1.33 τ z + β*density χ L τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm α,
      mul_left_comm β,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB h τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ hα h.beta hl hl'

theorem window {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.606*α+0.21*β+0.0625 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Micro.trivial_bound (by linarith : 7 ≤ u) huA hAB hBv (by linarith) τ χ)
    (critical hu hA hAB hB hv h τ hq grh hp)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroPower -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
open Lower (cube cube_pos cube_le)
open scoped ArithmeticFunction
variable {u v : ℝ} {i j : ℕ}

set_option maxHeartbeats 1200000 in
private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

set_option maxHeartbeats 1200000 in
lemma power_cost_fine (g : GRH) (hu : 7 ≤ u) (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ u) (hj' : v ≤ (j:ℝ)/16) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n / log n else 0) ≤
      (Shell.M i j:ℝ)/10^9/2 + 0.182 := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := (Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊).filter Nat.Prime
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then 1 / (d:ℝ) / 2 else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then cube u p k / 3 else 0
  have hsq (d : ℕ) : 0 ≤ 1 / (d:ℝ) / 2 :=
    by positivity
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (div_nonneg (cube_pos u p k) (by norm_num)) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n / log n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h,zero_div]
    have hnp : ¬ n.Prime := fun hp => h (ite_eq_left hp)
    have hvn : Λ n ≠ 0 := fun he => h (by simp [Powers.error,he])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn)
    have hk₂ : 2 ≤ k := by
      by_contra! hlt
      have he : k = 1 := by omega
      exact hnp (by simpa [he] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp₀ := hp.pos
    have hupper := (log_le_iff_le_exp (by positivity : 0 < (↑(p^k:ℕ):ℝ))).mpr
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (exp_pos v).le))
    rw [Nat.cast_pow,log_pow] at hupper
    by_cases e : k = 2
    · subst k
      have hlog' := hlog
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩,hp⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then 1 / (d:ℝ) / 2 else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp,log_pow]
      have hl : 0 < log p := by linarith
      push_cast
      field_simp
      exact le_rfl
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then cube u q j / 3 else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (div_nonneg (cube_pos u q j) (by norm_num)) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := cube_le (by linarith : 0 < u) hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ (Shell.M i j:ℝ)/10^9/2 := by
    apply le_trans (sum_delta I (fun d => 1/(d:ℝ)/2) (fun d => d^2) hsq)
    rw [← sum_div]
    refine div_le_div_of_nonneg_right (Shell.mass g hi hj ?_) (by norm_num)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    rw [← not_le,shift_le (by decide) hp'.pos,shift_le (by decide) hp'.pos,not_le]
    norm_num only [Nat.cast_ofNat]
    exact ⟨hp',(exp_le_exp.mpr (by linarith only [hi'] : (i:ℝ)/32 ≤ u/2)).trans_lt
      ((Nat.floor_lt (exp_pos _).le).mp hl),((Nat.cast_le.mpr hr).trans
        (Nat.floor_le (exp_pos _).le)).trans (exp_le_exp.mpr (by linarith only [hj']))⟩
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.182 := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (hp : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then cube u p k /3 else 0)
          ≤ (∑ k ∈ range m, cube u p k) /3 := by
      apply le_trans (sum_delta _ (fun k => cube u p k /3) (fun k => p^(k+3))
        (fun k => div_nonneg (cube_pos _ _ _) (by norm_num)))
      rw [← sum_div]

    apply le_trans (sum_le_sum hj)
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    linarith only [average hu M m]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicro -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d i j : ℕ} {D M α β L J B₁ : ℝ}

theorem weighted_micro_error (g : GRH) (hu : 7.18 ≤ c.lo) (h : c.Y ≤ c.U) (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16)
    (hv : c.hi ≤ 1.7*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ (Shell.M i j:ℝ)/10^9/2 + 0.182 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo Cell.hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,Cell.hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported_fine hl h χ τ n)).trans ?_)
  exact Micro.power_cost_fine g (by linarith) hi hj hi' hj'

theorem micro_T5 (g : GRH) (hh : c.h = 1/16) (hu : 7.18 ≤ c.lo) (h : c.Y ≤ c.U)
    (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16) (hv : c.hi ≤ 1.7*c.lo) (hp : Micro.Price c.lo c.hi M α β L)
    (hj₀ : (α+β)/2 ≤ J) (hb : 0.606*α + 0.21*β + 0.2445 + (Shell.M i j:ℝ)/10^9/2 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Micro.window hu (show c.Y-c.lo = 1/16 by unfold lo; linarith) h
    (show c.hi-c.U = 1/16 by unfold Cell.hi; linarith) (by linarith) hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_micro_error g hu h hi hj hi' hj' hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj₀ hlog]))

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroPrice -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Lower (Row Quote up J)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def left (p : Row) := p.iy-1
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def right (p : Row) := p.hi/25-p.iz-left p

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def quote (p : Row) : Quote :=
  let h := up 32000000 (left p)
  let r := up (1000000*right p) (left p)
  let m := max 455000 (up (r^3+1545177448000000000) 12000000000000)
  let a := up (133000000*m+166*h^2) 100000000
  let dp := if 550*h ≤ 119*a then (1600,119) else
    if 500*h ≤ 118*a then (1596,118) else
    if 440*h ≤ 116*a then (1581,116) else
    if 350*h ≤ 113*a then (1530,113) else (1459,108)
  ⟨h,r,m,a,up (3236*h-dp.2*a) dp.1⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def broad (h a b : ℕ) : Prop :=
    (280*h ≤ 108*a ∧ 3236*h ≤ 108*a+1459*b) ∨
    (350*h ≤ 113*a ∧ 3236*h ≤ 113*a+1530*b) ∨
    (440*h ≤ 116*a ∧ 3236*h ≤ 116*a+1581*b) ∨
    (500*h ≤ 118*a ∧ 3236*h ≤ 118*a+1596*b) ∨
    (550*h ≤ 119*a ∧ 3236*h ≤ 119*a+1600*b)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
instance (h a b : ℕ) : Decidable (broad h a b) := by unfold broad; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def good (p : Row) (w : Quote) : Prop :=
  115 ≤ left p ∧ left p + 1 = p.iy ∧ 25*(right p+p.iz+left p) = p.hi ∧
  25*p.iz + 50*p.iy ≤ p.hi ∧
  32000000 ≤ left p*w.h ∧ 1000000*right p ≤ left p*w.r ∧
  w.r ≤ 1700000 ∧ w.r^3+1545177448000000000 ≤ 12000000000000*w.m ∧
  455000 ≤ w.m ∧ 133000000*w.m+166*w.h^2 ≤ 100000000*w.a ∧ broad w.h w.a w.b

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
instance (p : Row) (w : Quote) : Decidable (good p w) := by unfold good; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def rows := SignedReflection.Packets.Short.table

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem checked : rows.length = 195 ∧
    rows.all (fun p => decide (good p (quote p))) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
def Matches (c : Cell) (p : Row) :=
  c.h = 1/16 ∧ c.b = (p.hi:ℝ)/400 ∧ c.Y = (p.iy:ℝ)/16 ∧ c.Z = (p.iz:ℝ)/16

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem choose {h a b : ℕ} {x : ℝ} (hh : broad h a b) (hx : x ≤ (h:ℝ)/1000000) :
    ∃ L R c, Shape L R x ((a:ℝ)/1000000) c ((b:ℝ)/1000000) := by
  rcases hh with hh|hh|hh|hh|hh
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨20.7,2.8,1.08*((a:ℝ)/1000000),?_⟩
    exact Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨23.7,3.5,1.13*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩)
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨27.5,4.4,1.16*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩))
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨29.9,5,1.18*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩)))
  · obtain ⟨h₁,h₂⟩ := hh
    replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
    replace h₂ := (Nat.cast_le (α:=ℝ)).mpr h₂
    push_cast at h₁ h₂
    refine ⟨32,5.5,1.19*((a:ℝ)/1000000),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,by linarith,by linarith⟩))))

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroTable -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Lower (Row Quote J)
open Real SignedReflection.Targets
variable {c : Cell} {p : Row}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem verified_price {w : Quote} (hm : Matches c p) (hg : good p w) :
    7.18 ≤ c.lo ∧ c.Y ≤ c.U ∧ c.hi ≤ 1.7*c.lo ∧
    80 ≤ left p ∧ left p ≤ right p ∧
    (left p:ℝ)/16 = c.lo ∧ c.hi = (right p:ℝ)/16 ∧
    ∃ L, Price c.lo c.hi ((w.m:ℝ)/1000000) ((w.a:ℝ)/1000000) ((w.b:ℝ)/1000000) L := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hshape⟩ := hg
  have hl : 80 ≤ left p := by omega
  have hr : left p ≤ right p := by omega
  replace h₁ := (Nat.cast_le (α:=ℝ)).mpr h₁
  replace h₂ := congrArg (fun n : ℕ => (n:ℝ)) h₂
  replace h₃ := congrArg (fun n : ℕ => (n:ℝ)) h₃
  replace h₄ := (Nat.cast_le (α:=ℝ)).mpr h₄
  replace h₅ := (Nat.cast_le (α:=ℝ)).mpr h₅
  replace h₆ := (Nat.cast_le (α:=ℝ)).mpr h₆
  replace h₇ := (Nat.cast_le (α:=ℝ)).mpr h₇
  replace h₈ := (Nat.cast_le (α:=ℝ)).mpr h₈
  replace h₉ := (Nat.cast_le (α:=ℝ)).mpr h₉
  replace h₁₀ := (Nat.cast_le (α:=ℝ)).mpr h₁₀
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  obtain ⟨hh,hb₀,hy,hz⟩ := hm
  have hu' : (left p:ℝ)/16 = c.lo := by rw [Cell.lo,hy,hh]; linarith only [h₂]
  have hv' : c.hi = (right p:ℝ)/16 := by
    rw [Cell.hi,Cell.U,hb₀,hz,hy,hh]
    linarith only [h₂,h₃]
  have hu : 7.18 ≤ c.lo := by linarith only [hu',h₁]
  have hu₀ : 0 < c.lo := by linarith only [hu]
  have hU : c.Y ≤ c.U := by rw [Cell.U,hb₀,hz,hy]; linarith only [h₄]
  have hv : 0 < c.hi := by
    rw [hv']; exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hh' : 2/c.lo ≤ (w.h:ℝ)/1000000 := by
    rw [div_le_iff₀ hu₀,← hu']
    linarith only [h₅]
  have hratio : c.hi ≤ (w.r:ℝ)/1000000*c.lo := by
    rw [hv',← hu']
    linarith only [h₆]
  obtain ⟨L,hL⟩ := choose hshape hh'
  refine ⟨hu,hU,?_,hl,hr,hu',hv',L,Middle.ratio_le hu₀ hv hratio ?_,?_,?_,by positivity,hL⟩
  · exact hratio.trans (mul_le_mul_of_nonneg_right (by linarith only [h₇]) hu₀.le)
  · linarith only [h₈]
  · linarith only [h₉]
  linarith only [h₁₀,pow_le_pow_left₀ (by positivity) hh' 2]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
def intercept (p : Row) :=
    606*(quote p).a+210*(quote p).b+244500000+Lower.up (Shell.M (left p) (right p)) 2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma intercept_le (p : Row) :
    0.606*((quote p).a:ℝ)/1000000 + 0.21*((quote p).b:ℝ)/1000000 + 0.2445 +
    (Shell.M (left p) (right p):ℝ)/10^9/2 ≤ (intercept p:ℝ)/10^9 := by
  have h := Grid.up_le (Shell.M (left p) (right p)) 2 (by decide)
  have he (n : ℕ) : Lower.up n 2 = Grid.up n 2 := by
    unfold Lower.up Grid.up
    rw [show n+2-1=n+(2-1) by omega]
  rw [intercept,he]
  push_cast at h ⊢
  linarith only [h]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem T5 (g : GRH) (hp : p ∈ rows) (hm : Matches c p) (d : ℕ) :
    c.T5 d (J (quote p)) ((intercept p:ℝ)/10^9) := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked.2 p hp)
  obtain ⟨hu,hU,hr,hi,hj,hi',hj',L,hL⟩ := verified_price hm h
  exact c.micro_T5 g hm.1 hu hU hi hj hi'.le hj'.le hr hL
    (by unfold J; linarith only) (by linarith only [intercept_le p]) d

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroRows -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SignedReflection.Targets SpectralChen.Intervals.Fourier
open Lower (Row J)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
def current : List Row := [
  ⟨11650,11700,47,165,1015787914,291594343,515839500,943532718⟩,
  ⟨11700,11750,47,166,1015787914,291594343,514236000,941267644⟩,
  ⟨11750,11800,47,166,1030111373,289783496,514236000,945382854⟩,
  ⟨11800,11850,47,167,1030111373,289783496,512653500,943228438⟩,
  ⟨11850,11900,47,168,1030111373,289783496,511091000,941775784⟩,
  ⟨11900,11950,47,169,1030111373,289783496,509550500,942893742⟩,
  ⟨11950,12000,47,169,1044113443,287832877,510059000,947447955⟩,
  ⟨12000,12050,47,170,1044113443,287832877,508029500,942285815⟩,
  ⟨12050,12100,50,170,1004956184,280826691,508029500,940669332⟩,
  ⟨12100,12150,50,170,1018730804,278926075,509498000,945852526⟩,
  ⟨12150,12200,50,172,1004956184,280826691,505046500,937126964⟩,
  ⟨12200,12250,50,172,1018730804,278926075,505046500,940824464⟩,
  ⟨12250,12300,50,173,1018730804,278926075,503583500,939335212⟩,
  ⟨12300,12350,50,174,1018730804,278926075,502140000,940388165⟩,
  ⟨12350,12400,50,175,1018730804,278926075,500714500,934453620⟩,
  ⟨12400,12450,50,175,1032646731,276980008,500714500,938308908⟩,
  ⟨12450,12500,50,176,1032646731,276980008,499307000,936824239⟩,
  ⟨12500,12550,50,177,1032646731,276980008,497917000,934014819⟩,
  ⟨12550,12600,50,178,1032646731,276980008,496543000,933053560⟩,
  ⟨12600,12650,50,178,1045196240,274894899,496627500,936619459⟩,
  ⟨12650,12700,50,179,1045196240,274894899,495188500,935607165⟩,
  ⟨12700,12750,50,180,1045196240,274894899,493849000,934627588⟩,
  ⟨12750,12800,50,181,1045196240,274894899,492526500,930142920⟩,
  ⟨12800,12850,50,182,1045196240,274894899,491220500,927577411⟩,
  ⟨12850,12900,50,182,1058906375,272741545,491220500,930938977⟩,
  ⟨12900,12950,50,183,1058906375,272741545,489930000,930394538⟩,
  ⟨12950,13000,50,184,1058906375,272741545,488655000,931254653⟩,
  ⟨13000,13050,50,184,1071757176,270508016,489875000,936142570⟩,
  ⟨13050,13100,50,185,1071757176,270508016,487409000,930613026⟩,
  ⟨13100,13150,54,185,1006401727,262388912,487395500,927365413⟩,
  ⟨13150,13200,54,187,993538481,264300925,479210000,920413982⟩,
  ⟨13200,13250,54,187,1006401727,262388912,479210000,923644441⟩,
  ⟨13250,13300,54,187,1018898787,260386600,479210000,927301292⟩,
  ⟨13300,13350,54,188,1018898787,260386600,478024500,927038967⟩,
  ⟨13350,13400,54,189,1018898787,260386600,476854500,923662377⟩,
  ⟨13400,13450,54,189,1031607624,258304278,476854500,927083668⟩,
  ⟨13450,13500,54,190,1031607624,258304278,475698500,925296178⟩,
  ⟨13500,13550,54,191,1031607624,258304278,474555000,924789457⟩,
  ⟨13550,13600,54,192,1031607624,258304278,473424500,921809846⟩,
  ⟨13600,13650,54,192,1044034212,256199445,473424500,925154223⟩,
  ⟨13650,13700,54,193,1044034212,256199445,472307000,923683343⟩,
  ⟨13700,13750,54,194,1044034212,256199445,471203000,923456396⟩,
  ⟨13750,13800,54,195,1044034212,256199445,470110500,922104287⟩,
  ⟨13800,13850,56,195,1023827403,251946525,470110500,922104287⟩,
  ⟨13850,13900,56,196,1023827403,251946525,469030500,918541275⟩,
  ⟨13900,13950,56,196,1035699079,249835113,469030500,921632037⟩,
  ⟨13950,14000,56,197,1035699079,249835113,467963000,920474010⟩,
  ⟨14000,14050,56,198,1035699079,249835113,466907000,918341631⟩,
  ⟨14050,14100,56,198,1047967930,247703636,467914500,922763738⟩,
  ⟨14100,14150,56,199,1047967930,247703636,465863500,921392424⟩,
  ⟨14150,14200,56,200,1047967930,247703636,464831000,919375042⟩,
  ⟨14200,14250,56,201,1047967930,247703636,463808500,918494251⟩,
  ⟨14250,14300,56,202,1047967930,247703636,462798500,917444332⟩,
  ⟨14300,14350,59,202,1032593062,243945323,462798500,915987427⟩,
  ⟨14350,14400,59,202,1044271161,241844838,462798500,918905040⟩,
  ⟨14400,14450,59,203,1044271161,241844838,461799500,918128308⟩,
  ⟨14450,14500,59,204,1044271161,241844838,460812000,917264440⟩,
  ⟨14500,14550,59,205,1044271161,241844838,459833500,915690329⟩,
  ⟨14550,14600,59,206,1044271161,241844838,458866500,913356798⟩,
  ⟨14600,14650,59,206,1055850809,239697478,458866500,916527664⟩,
  ⟨14650,14700,59,207,1055850809,239697478,457909500,914433072⟩,
  ⟨14700,14750,59,208,1055850809,239697478,456963000,912854700⟩,
  ⟨14750,14800,61,207,1030923285,233037849,458529000,918083287⟩,
  ⟨14800,14850,61,208,1030923285,233037849,456963000,915922154⟩,
  ⟨14850,14900,61,209,1030923285,233037849,456026500,913826596⟩,
  ⟨14900,14950,61,210,1030923285,233037849,455099500,912565962⟩,
  ⟨14950,15000,61,211,1030923285,233037849,454181000,912215793⟩,
  ⟨15000,15050,61,212,1030923285,233037849,451633000,910313366⟩,
  ⟨15050,15100,61,212,1041989203,230967859,451633000,913229381⟩,
  ⟨15100,15150,61,213,1041989203,230967859,450742000,911675046⟩,
  ⟨15150,15200,61,214,1041989203,230967859,449859000,910039171⟩,
  ⟨15200,15250,61,214,1052999091,228883760,450399500,913713262⟩,
  ⟨15250,15300,61,215,1052999091,228883760,448985500,912760680⟩,
  ⟨15300,15350,65,215,1023754711,225000657,448985500,909815885⟩,
  ⟨15350,15400,65,215,1034524276,222999362,448985500,912760680⟩,
  ⟨15400,15450,65,216,1034524276,222999362,448121500,910612394⟩,
  ⟨15450,15500,65,217,1034524276,222999362,447265500,909886401⟩,
  ⟨15500,15550,65,218,1034524276,222999362,446418000,907896654⟩,
  ⟨15550,15600,65,218,1045239220,220980410,446418000,910936856⟩,
  ⟨15600,15650,65,219,1045239220,220980410,445579000,910199224⟩,
  ⟨15650,15700,65,220,1045239220,220980410,444749000,908928822⟩,
  ⟨15700,15750,65,221,1045239220,220980410,443926500,907800999⟩,
  ⟨15750,15800,65,222,1045239220,220980410,443113000,906265272⟩,
  ⟨15800,15850,65,222,1055823386,218957214,443113000,909135864⟩,
  ⟨15850,15900,67,222,1032898802,215664095,443113000,909135864⟩,
  ⟨15900,15950,67,223,1032898802,215664095,442307500,908139149⟩,
  ⟨15950,16000,67,224,1032898802,215664095,441508500,906242716⟩,
  ⟨16000,16050,67,225,1032898802,215664095,440718500,904973073⟩,
  ⟨16050,16100,67,225,1043191862,213699064,440718500,907796341⟩,
  ⟨16100,16150,67,226,1043191862,213699064,439935500,906062126⟩,
  ⟨16150,16200,67,227,1043191862,213699064,439159500,905694238⟩,
  ⟨16200,16250,68,227,1038533872,211206254,439159500,907108100⟩,
  ⟨16250,16300,68,228,1038533872,211206254,438392500,905847675⟩,
  ⟨16300,16350,68,229,1038533872,211206254,437631000,904455216⟩,
  ⟨16350,16400,68,230,1038533872,211206254,436878000,903822756⟩,
  ⟨16400,16450,68,230,1048650684,209272444,437018500,906760026⟩,
  ⟨16450,16500,68,231,1048650684,209272444,436132500,904112575⟩,
  ⟨16500,16550,68,232,1048650684,209272444,435393500,904319822⟩,
  ⟨16550,16600,69,232,1030931471,206432340,435393500,905660907⟩,
  ⟨16600,16650,69,233,1030931471,206432340,434661000,905162679⟩,
  ⟨16650,16700,69,234,1030931471,206432340,433448000,903160593⟩,
  ⟨16700,16750,69,234,1040788637,204549684,434731000,907505246⟩,
  ⟨16750,16800,69,235,1040788637,204549684,433064500,904555181⟩,
  ⟨16800,16850,69,236,1040788637,204549684,432020000,903421834⟩,
  ⟨16850,16900,69,237,1040788637,204549684,431316000,902113504⟩,
  ⟨16900,16950,69,238,1040788637,204549684,430619000,900275597⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
def j (p : Row) := 2*p.hi/25-4*p.iy
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
def verified (p : Row) :=
  decide (good p (quote p)) &&
  decide (80 ≤ 2*p.iz ∧ 2*p.iz ≤ j p ∧ 25*j p+100*p.iy = 2*p.hi ∧
    Shell.M (2*p.iz) (j p) = p.s ∧ Shell.D (2*p.iz) (j p) = p.o ∧
    500*((quote p).a+(quote p).b) = p.t ∧ intercept p = p.deficit)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
theorem full : current.length = 106 ∧ current.all verified = true := by decide +kernel

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroBand -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SignedReflection.Targets SpectralChen.Intervals.Fourier
open Lower (Row J)
variable {c : Cell} {p : Row}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem ticket (hp : p ∈ current) : good p (quote p) ∧
    80 ≤ 2*p.iz ∧ 2*p.iz ≤ j p ∧ 25*j p+100*p.iy = 2*p.hi ∧
    Shell.M (2*p.iz) (j p) = p.s ∧ Shell.D (2*p.iz) (j p) = p.o ∧
    500*((quote p).a+(quote p).b) = p.t ∧ intercept p = p.deficit := by
  simpa only [verified,Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp full.2 p hp

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem T5' (g : GRH) (hp : p ∈ current) (hm : Matches c p) (d : ℕ) :
    c.T5 d ((p.t:ℝ)/10^9) ((p.deficit:ℝ)/10^9) := by
  obtain ⟨h,-,-,-,-,-,ht,hb⟩ := ticket hp
  obtain ⟨hu,hU,hr,hi,hj,hi',hj',L,hL⟩ := verified_price hm h
  rw [← ht,← hb]
  refine c.micro_T5 g hm.1 hu hU hi hj hi'.le hj'.le hr hL ?_
    (by linarith only [intercept_le p]) d
  push_cast
  linarith only

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem T9 (g : GRH) (hp : p ∈ current) (hm : Matches c p) (N : ℕ) :
    Fourier.mass (c.short N) ≤ (p.s:ℝ)/10^9 ∧
    spacing (c.short N) c.Q ≤ (p.o:ℝ)/10^9*exp (c.b-2*c.Y) := by
  obtain ⟨-,hi,hj,he,hs,hd,-⟩ := ticket hp
  have hz : ((2*p.iz:ℕ):ℝ)/32 ≤ c.Z := by
    rw [hm.2.2.2]
    push_cast
    linarith only
  have hy : c.b-2*c.Y = (j p:ℝ)/32 := by
    replace he := congrArg (fun n : ℕ => (n:ℝ)) he
    rw [hm.2.1,hm.2.2.1]
    push_cast at he
    linarith only [he]
  rw [← hs,← hd,hy]
  exact Shell.bounds g hi hj hz hy.le N

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem F1 (g : GRH) (hp : p ∈ current) (hm : Matches c p)
    {N d : ℕ} {X : ℝ} (hn : 4 ≤ N) (hX : 2 ≤ X) (hY : X ≤ exp c.lo)
    (hd : d ∣ Cell.P X) (hc : N.Coprime d) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) *
        √((p.s:ℝ)/10^9 + (p.o:ℝ)/10^9*exp (c.b-2*c.Y)/d) *
        Moment.price ((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log d) ((p.t:ℝ)/10^9) := by
  have hz : 2 ≤ c.z := by
    have he : (80:ℝ) ≤ 2*p.iz := by exact_mod_cast (ticket hp).2.1
    unfold Cell.z
    linarith only [he,hm.2.2.2,add_one_le_exp c.Z]
  have hb := c.bpos
  have hv := V_pos N c.z
  have hl := log_natCast_nonneg d
  have hpr : 0 ≤ Moment.price ((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log d)
      ((p.t:ℝ)/10^9) := by
    unfold Moment.price
    positivity
  obtain ⟨h₁,h₂⟩ := T9 g hp hm N
  refine (c.F1_modulus hn hz hX hY hd hc (by positivity : 0 ≤ (p.t:ℝ)/10^9)
    (by positivity : 0 ≤ (p.deficit:ℝ)/10^9) (T5' g hp hm d)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _))))
    (by positivity)) hpr

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroDigit -/
section
namespace SignedReflection.Reciprocal.Micro
open Finset

set_option maxHeartbeats 1200000 in
def radix : ℕ := 2^144
set_option maxHeartbeats 1200000 in
def digit (x k : ℕ) := x / radix^k  %  radix
set_option maxHeartbeats 1200000 in
theorem radix_pos : 0 < radix := by unfold radix; positivity

variable {α : Type*} {s : Finset α}

set_option maxHeartbeats 1200000 in
theorem read_any {radix : ℕ} (hr : 0 < radix) (m d : α → ℕ) (k : ℕ) (h : ∑ i ∈ s, m i < radix) :
    (∑ i ∈ s, m i * radix ^ d i) / radix^k  %  radix = ∑ i ∈ s, if d i = k then m i else 0 := by
  let u := fun i => if d i ≤ k then m i * radix ^ d i else 0
  let v := fun i => if d i < k then m i * radix ^ d i else 0
  have hu : ∑ i ∈ s, u i < radix^(k+1) := by
    rw [pow_succ,mul_comm]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (pow_pos hr k))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold u
    split
    · gcongr
    · exact Nat.zero_le _
  have hv : ∑ i ∈ s, v i < radix^k := by
    cases k with
    | zero => simp [v]
    | succ k =>
      rw [pow_succ,mul_comm]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (pow_pos hr k))
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      unfold v
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
      · exact Nat.zero_le _
  have he : ∑ i ∈ s, m i * radix ^ d i =
      ∑ i ∈ s, u i + (∑ i ∈ s, if d i ≤ k then 0 else m i * radix^(d i-(k+1))) * radix^(k+1) := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold u
    split
    · simp
    · rw [zero_add,mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
  have he' : ∑ i ∈ s, u i =
      ∑ i ∈ s, v i + (∑ i ∈ s, if d i = k then m i else 0)*radix^k := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold u v
    rcases lt_trichotomy (d i) k with h|h|h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne']
  rw [←Nat.mod_mul_right_div_self,←pow_succ,he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu,
    he',Nat.add_mul_div_right _ _ (pow_pos hr _),Nat.div_eq_of_lt hv,zero_add]

set_option maxHeartbeats 1200000 in
theorem read_digit (m d : α → ℕ) (k : ℕ) (h : ∑ i ∈ s, m i < radix) :
    digit (∑ i ∈ s, m i * radix ^ d i) k = ∑ i ∈ s, if d i = k then m i else 0 :=
  read_any radix_pos m d k h

end SignedReflection.Reciprocal.Micro
end
