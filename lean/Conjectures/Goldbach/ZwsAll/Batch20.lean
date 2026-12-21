import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksData
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch18
import Conjectures.Goldbach.ZwsAll.Batch13

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedTicks -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Ticks
open Finset Real
variable {k n m w b : ℕ}

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem charge_bound (hm : 3 ≤ m) :
    1/((m:ℝ)-2) ≤ (charge m:ℝ)/scale := by
  have he : scale ≤ (m-2)*charge m := by
    have := Nat.div_add_mod (scale+(m-3)) (m-2)
    have := Nat.mod_lt (scale+(m-3)) (by omega : 0 < m-2)
    unfold charge
    omega
  have hm' : (2:ℝ)< m := by exact_mod_cast (by omega : 2< m)
  rw [div_le_div_iff₀ (by linarith) scale_pos,one_mul,mul_comm]
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat] at he'
  exact he'

theorem test_sound (hn : 3 ≤ n) (ho : m % 2=1) (hm : m = n+2*k) (he : test n m b w k = true)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ n < p ∧ p ≤ m) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (b:ℝ)/scale := by
  induction k generalizing m b w s with
  | zero =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := hs p hp; omega
    rw [h,sum_empty]
    positivity
  | succ k ih =>
    have hprev : ∀ p ∈ s.erase m, p.Prime ∧ n < p ∧ p ≤ m-2 := by
      intro p hp
      obtain ⟨hh,hp⟩ := mem_erase.mp hp
      obtain ⟨hp,h₁,h₂⟩ := hs p hp
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      exact ⟨hp,h₁,by omega⟩
    have hm' : m-2 = n+2*k := by omega
    have ho' : (m-2) % 2=1 := by omega
    simp only [test] at he
    split at he
    · rw [Bool.and_eq_true,decide_eq_true_eq] at he
      have h := ih ho' hm' he.2 _ hprev
      rw [Nat.cast_sub he.1,sub_div] at h
      by_cases hp : m ∈ s
      · rw [← sum_erase_add _ _ hp]
        linarith only [h,charge_bound (by omega : 3≤ m)]
      rw [erase_eq_of_notMem hp] at h
      linarith only [h,show 0 ≤ (charge m:ℝ)/scale by positivity]
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    have hp : m ∉ s := by
      intro h
      obtain ⟨h₁,h₂,h₃⟩ := he.1
      rcases (Nat.dvd_prime (hs _ h).1).mp (Nat.dvd_of_mod_eq_zero h₃) with h|h <;> omega
    rw [erase_eq_of_notMem hp] at hprev
    exact ih ho' hm' he.2 _ hprev

theorem step_exp :
    10317434074/10000000000 ≤ exp (1/32) ∧ exp (1/32) ≤ 10317434075/10000000000 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(1:ℝ)/32| ≤ 1) (by decide : 0 < 7))
  norm_num [sum_range_succ,Nat.factorial] at h
  constructor <;> linarith only [h.1,h.2]

theorem bound (j : ℕ) (hl : 154 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (table j:ℝ)/10^14 := by
  obtain ⟨n,m,w,k,he⟩ := certificate j hl hh
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hn,-,ho,hm,h₁,h₂⟩,he⟩ := he
  have ha : (n:ℝ) ≤ exp (((j:ℝ)-1)/32) := by
    rw [show ((j:ℝ)-1)/32 = (↑(j-1:ℕ):ℝ)*(1/32) by rw [Nat.cast_sub (by omega)]; push_cast;ring,
      exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) step_exp.1 (j-1))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hb : exp ((j:ℝ)/32) < m+2 := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le step_exp.2 j) ?_
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast h₂
  rw [show (10:ℝ)^14 = (scale:ℝ) by norm_num [scale]]
  refine test_sound hn ho hm he s ?_
  intro p hp
  obtain ⟨hp,h₃,h₄⟩ := hs p hp
  have h₅ : n < p := Nat.cast_lt.mp (ha.trans_lt h₃)
  have h₆ : p < m+2 := by exact_mod_cast h₄.trans_lt hb
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨hp,h₅,by omega⟩

end SpectralChen.Intervals.Rows.Ordered.Ticks
end
end

/- SpectralChen.Reflection.GlobalOrderedBinCost -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset

def up (n d : ℕ) := (n+(d-1))/d
def err (K j : ℕ) := up (2^52*(13*K)^5) (1000*j^5)
def cubic (m : ℕ) := up (2^52*(6*m^2 - 3*m + 2)) (6*m^3)

def finer (K j : ℕ) :=
  ∑ k ∈ Ioc (max 153 ((j-1)*(32/K))) (j*(32/K)), Ticks.table k
def tick (K j : ℕ) :=
  if j ≤ 13*K then up (2^52*finer K j) (10^14)
  else cubic (j-1) + err K (j-1) - err K j
def extra (K j : ℕ) := if j > 13*K then 2*err K j else 0

theorem up_le (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ (up n d:ℝ) := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  have := Nat.div_add_mod (n+(d-1)) d
  have := Nat.mod_lt (n+(d-1)) hd
  exact_mod_cast (show n ≤ d * up n d by unfold up; omega)

theorem epsilon_decay {a : ℝ} (ha : 13 ≤ a) :
    epsilon a ≤ (13/a)^5/1000 := by
  have ha₀ : 0 < a := by linarith
  have hb : 660 ≤ exp (13/2) := by
    rw [← SignedReflection.Reciprocal.sqrt_exp,Real.le_sqrt (by norm_num) (by positivity)]
    have h := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 439999)).mp stop_bounds.2
    linarith
  have h₆ : (a/13)^6 ≤ exp ((a-13)/2) := by
    refine (pow_le_pow_left₀ (by positivity)
      (show a/13 ≤ exp ((a-13)/13) by linarith [add_one_le_exp ((a-13)/13)]) 6).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have h₅ : (a/13)^5 ≤ (a/13)^6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ := mul_le_mul hb h₆ (by positivity) (exp_pos _).le
  rw [← exp_add,show (13:ℝ)/2+(a-13)/2=a/2 by ring] at h₄
  have h₃ : 660 ≤ exp (a/2) := hb.trans (exp_le_exp.mpr (by linarith))
  have h₂ : 660 * exp (a/2) ≤ exp a := by
    nth_rw 2 [show a = a/2+a/2 by ring]
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
  have h₁ : 0 < exp a - 2 := by linarith
  have e₁ : (a/13)^5*((0.04*a+0.12)*exp (-a/2)) ≤ 0.64/660 := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h₄,h₅]
  have e₂ : (a/13)^5*(1/exp a) ≤ 1/435600 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h₄,h₅,h₂]
  have e₃ : (a/13)^5*(2/(exp a-2)) ≤ 2/435598 := by
    rw [← mul_div_assoc,div_le_div_iff₀ h₁ (by norm_num)]
    linarith only [h₄,h₅,h₂,one_le_pow₀ (show 1 ≤ a/13 by linarith) (n:=5)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a/13)^5)
  rw [← mul_div_assoc,← mul_pow,show a/13*(13/a)=1 by field_simp,one_pow,epsilon]
  linarith only [e₁,e₂,e₃]

theorem err_bound {K j : ℕ} (hK : 0 < K) (hj : 13*K ≤ j) :
    epsilon ((j:ℝ)/K) ≤ (err K j:ℝ)/2^52 := by
  have h : 13 ≤ (j:ℝ)/K := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hj)
  have hj' : 0 < j := by omega
  refine (epsilon_decay h).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  refine le_trans ?_ (up_le _ _ (by positivity : 0 < 1000*j^5))
  push_cast
  field_simp
  <;> ring_nf <;> exact le_rfl

theorem log_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f (t : ℝ) := t-t^2/2+t^3/3-log (1+t)
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · unfold f
      fun_prop (disch := intro x hx; have := Set.mem_Ici.mp hx; linarith)
    · intro t ht
      have h := Set.mem_Ici.mp (interior_subset ht)
      unfold f
      fun_prop (disch := linarith)
    intro t ht
    have h := Set.mem_Ici.mp (interior_subset ht)
    have he : HasDerivAt f (1-2*t/2+3*t^2/3-1/(1+t)) t := by
      unfold f
      convert ((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
        (((hasDerivAt_id' t).pow 3).div_const 3)).sub
        (((hasDerivAt_id' t).const_add 1).log (by linarith))) using 1 <;> norm_num
    rw [he.deriv]
    field_simp
    nlinarith [show 0 ≤ t^3 by positivity]
  have he := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  unfold f at he
  norm_num at he
  linarith

theorem cubic_bound {m : ℕ} (hm : 0 < m) :
    log (((m:ℝ)+1)/m) ≤ (cubic m:ℝ)/2^52 := by
  have h₁ : 3*m ≤ 6*m^2 := by nlinarith
  rw [show ((m:ℝ)+1)/m = 1+1/(m:ℝ) by field_simp]
  refine (log_cubic (by positivity)).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  refine le_trans ?_ (up_le _ _ (by positivity : 0 < 6*m^3))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁]
  push_cast
  field_simp
  <;> ring_nf <;> exact le_rfl

end SpectralChen.Intervals.Rows.Ordered.Grid
end
end

/- SpectralChen.Reflection.GlobalOrderedBinFine -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset

def Charge (a b u : ℝ) : Prop := ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp a < (p:ℝ) ∧ (p:ℝ) ≤ exp b) →
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ u

variable {a b c u v : ℝ} {i j K : ℕ}

theorem Charge.add (h : Charge a b u) (h' : Charge b c v) : Charge a c (u+v) := by
  intro s hs
  let A := s.filter (fun p : ℕ => (p:ℝ) ≤ exp b)
  let B := s.filter (fun p : ℕ => ¬(p:ℝ) ≤ exp b)
  have h₀ : (∑ p ∈ A, 1/((p:ℝ)-2)) + (∑ p ∈ B, 1/((p:ℝ)-2)) =
      ∑ p ∈ s, 1/((p:ℝ)-2) := sum_filter_add_sum_filter_not _ _ _
  rw [← h₀]
  refine add_le_add (h _ ?_) (h' _ ?_)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,-⟩ := hs p hp
    exact ⟨h₁,h₂,h₃,hp'⟩
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,-,h₄⟩ := hs p hp
  exact ⟨h₁,h₂,not_le.mp hp',h₄⟩

theorem merge (f : ℕ → ℕ) (R : ℝ) (hij : i ≤ j)
    (h : ∀ k ∈ Ioc i j, Charge ((k-1:ℕ)/ (K:ℝ)) ((k:ℝ)/K) ((f k:ℝ)/R)) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K) ((↑(∑ k ∈ Ioc i j, f k):ℝ)/R) := by
  induction j,hij using Nat.le_induction with
  | base =>
    intro s hs
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).2.2.1.not_ge (hs p hp).2.2.2
    simp [h]
  | succ j hj ih =>
    have h₁ := ih (fun k hk => h k (mem_Ioc.mpr
      ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans (Nat.le_succ _)⟩))
    have h₂ := h (j+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
    rw [Nat.add_sub_cancel] at h₂
    rw [sum_Ioc_succ_top hj,Nat.cast_add (∑ k ∈ Ioc i j, f k),add_div]
    exact h₁.add h₂

theorem fine_interval (hj : j ≤ 416) :
    Charge ((i:ℝ)/32) ((j:ℝ)/32)
      ((↑(∑ k ∈ Ioc (max 153 i) j, Ticks.table k):ℝ)/10^14) := by
  by_cases he : max 153 i ≤ j
  · have ht : Charge ((↑(max 153 i:ℕ):ℝ)/32) ((j:ℝ)/32)
        ((↑(∑ k ∈ Ioc (max 153 i) j, Ticks.table k):ℝ)/10^14) := by
      have hh := merge (K:=32) Ticks.table (10^14) he
      rw [show (↑(32:ℕ):ℝ)=32 by norm_num] at hh
      refine hh ?_
      intro k hk s hs
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hk
      refine Ticks.bound k (by omega) (by omega) s fun p hp => ?_
      obtain ⟨hp,-,hl',hr'⟩ := hs p hp
      rw [Nat.cast_sub (by omega),Nat.cast_one] at hl'
      exact ⟨hp,hl',hr'⟩
    intro s hs
    apply ht s
    intro p hp
    obtain ⟨hp,h₁,h₂,h₃⟩ := hs p hp
    refine ⟨hp,h₁,?_,h₃⟩
    rcases le_total 153 i with h|h
    · rw [max_eq_right h]; exact h₂
    rw [max_eq_left h]
    norm_num at h₁ ⊢
    exact h₁
  intro s hs
  have h : s = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨-,h₁,h₂,h₃⟩ := hs p hp
    have hi := exp_lt_exp.mp (h₂.trans_le h₃)
    have hj' := exp_lt_exp.mp (h₁.trans_le h₃)
    apply he
    exact max_le (by exact_mod_cast (by linarith : (153:ℝ) ≤ j))
      (by exact_mod_cast (by linarith : (i:ℝ) ≤ j))
  rw [h,sum_empty]
  positivity

theorem fine_bin (hK : K ∣ 32) (hK0 : 0 < K) (hj : j ≤ 13*K) :
    Charge (↑(j-1:ℕ)/(K:ℝ)) ((j:ℝ)/K) ((tick K j:ℝ)/2^52) := by
  have he : K*(32/K) = 32 := Nat.mul_div_cancel' hK
  have h₀ : (K:ℝ)*(↑(32/K:ℕ):ℝ) = 32 := by exact_mod_cast he
  have he' (n : ℕ) : (↑(n*(32/K):ℕ):ℝ)/32 = (n:ℝ)/K := by
    rw [Nat.cast_mul,div_eq_div_iff (by norm_num) (by positivity)]
    linear_combination (n:ℝ) * h₀
  have hb : j*(32/K) ≤ 416 :=
    (Nat.mul_le_mul_right _ hj).trans (by rw [Nat.mul_assoc,he])
  have h := fine_interval (i:=(j-1)*(32/K)) hb
  rw [he',he'] at h
  intro s hs
  refine (h s hs).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [tick,ite_eq_left hj]
  refine le_trans ?_ (up_le _ _ (by decide : 0 < 10^14))
  unfold finer
  push_cast
  exact le_of_eq (by ring)

theorem fine (hK : K ∣ 32) (hK0 : 0 < K) (hij : i ≤ j) (hj : j ≤ 13*K) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K) ((↑(∑ k ∈ Ioc i j, tick K k):ℝ)/2^52) :=
  merge _ _ hij (fun _ hk => fine_bin hK hK0 ((mem_Ioc.mp hk).2.trans hj))

end SpectralChen.Intervals.Rows.Ordered.Grid
end
end

/- SpectralChen.Reflection.GlobalOrderedBins -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets
variable {K i j jmax : ℕ}

theorem tick_step (hK0 : 0 < K) (hj : 13*K ≤ j) :
    log ((j:ℝ)+1) - log j + (err K j:ℝ)/2^52 ≤
      (tick K (j+1):ℝ)/2^52 + (err K (j+1):ℝ)/2^52 := by
  have hj₀ : 0 < j := by omega
  have h : cubic j + err K j ≤ tick K (j+1)+err K (j+1) := by
    rw [tick,ite_eq_right (by omega),Nat.add_sub_cancel]
    omega
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  have hb := cubic_bound hj₀
  rw [log_div (by positivity) (by positivity)] at hb
  linarith only [h',hb]

theorem telescope (hK0 : 0 < K) (hi : 13*K ≤ i) (hij : i ≤ j) :
    log j - log i + (err K i:ℝ)/2^52 ≤
      (↑(∑ k ∈ Ioc i j, tick K k):ℝ)/2^52 + (err K j:ℝ)/2^52 := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ioc_succ_top hj,Nat.cast_add (∑ k ∈ Ioc i j, tick K k),Nat.cast_succ]
    linarith only [ih,tick_step hK0 (hi.trans hj)]

theorem far_interval (g : GRH) (hK0 : 0 < K) (hi : 13*K ≤ i)
    (hij : i ≤ j) (hj : 13*K < j) :
    Charge ((i:ℝ)/K) ((j:ℝ)/K)
      ((↑((∑ k ∈ Ioc i j, tick K k)+extra K j:ℕ):ℝ)/2^52) := by
  intro s hs
  have h₁ : 13 ≤ (i:ℝ)/K := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  have h₂ : (i:ℝ)/K ≤ (j:ℝ)/K :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have h := far g h₁ h₂ s (fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.2.1.le,(hs p hp).2.2.2⟩)
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  rw [div_div_div_cancel_right₀ (by positivity),log_div (by positivity) (by positivity)] at h
  rw [extra,ite_eq_left hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,err_bound hK0 hi,err_bound hK0 hj.le,telescope hK0 hi hij]

theorem grid_bound (g : GRH) (hK : K ∣ 32) (hK0 : 0 < K)
    (_hi : K*153/32 ≤ i) (hij : i ≤ jmax) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((jmax:ℝ)/K)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤
      (↑((∑ j ∈ Ioc i jmax, tick K j)+extra K jmax:ℕ):ℝ)/2^52 := by
  rcases le_or_gt jmax (13*K) with hj|hj
  · rw [extra,ite_eq_right (not_lt.mpr hj),add_zero]
    exact fine hK hK0 hij hj s hs
  rcases le_total (13*K) i with hi|hi
  · exact far_interval g hK0 hi hij hj s hs
  rw [← sum_Ioc_consecutive (tick K) hi hj.le,add_assoc,Nat.cast_add,add_div]
  exact ((fine hK hK0 hi le_rfl).add (far_interval g hK0 le_rfl hj.le hj)) s hs

end SpectralChen.Intervals.Rows.Ordered.Grid
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerNear -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real Ticks

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
def datum (j : ℕ) := if j ≤ 153 then
  (0xd1c1e0d02500d99946869500ddbe540f3d00e6867ff16d00eb2eb63eb600f515bb3944000000000000000000000000010b9f1600bd000000000000011f71fb3033000000000000012e60a12c0e0000000000000147ee34336201516f8b0c0f00000000000001663374189e000000000000000000000000018aa0d257de0198798d5f7100000000000000000000000001c887da3d7e000000000000000000000000000000000000020566c4238f0000000000000000000000000237e12eb0640000000000000255006c290700000000000000000000000002993afc2db70000000000000000000000000000000000000000000000000000000000000322dd420235000000000000035e55f190980000000000000000000000000000000000000000000000000000000000000000000000000454b7a44c310000000000000000000000000000000000000000000000000000000000000559978eb8790000000000000000000000000000000000000610344c6aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000844a468345e000000000000000000000000 >>> (48*(j-81))) % 2^48 else Ticks.table j

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
def oddB (j : ℕ) := 2*((10317434075^j/10000000000^j+1)/2)-1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
def check (j : ℕ) : Bool :=
  let n := oddB (j-1)
  let m := oddB j
  let w := (0xc070000500003000000000300c000000000c05000070000001403000000000301c000000300000000000000300000000050000300000000000000300005000000000000003000070000000000000030000000000000000000300000000000000000005000000000300000000000000000000000000000300000000050000000000000000000000000000030000000000000000000000000000000000000000000000000000003000000000000000000000000000000 >>> (20*(j-81))) % 2^20
  let k := (m-n)/2
  (decide (3 ≤ n ∧ n % 2 = 1 ∧ m % 2 = 1 ∧ m = n+2*k ∧
    n * 10000000000^(j-1) ≤ 10317434074^(j-1) ∧
    10317434075^j < (m+2) * 10000000000^j) && test n m (datum j) w k)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem checked : (List.range 154).all (fun j => decide (j < 81) || check j) = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem near (j : ℕ) (hl : 81 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (datum j:ℝ)/10^14 := by
  by_cases hj : j ≤ 153
  swap
  · rw [datum,ite_eq_right hj]
    exact Ticks.bound j (by omega) hh s hs
  have he := List.all_eq_true.mp checked j (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at he
  replace he := he.resolve_left (not_lt.mpr hl)
  simp only [check] at he
  let n := oddB (j-1)
  let m := oddB j
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hn,-,ho,hm,h₁,h₂⟩,he⟩ := he
  have ha : (n:ℝ) ≤ exp (((j:ℝ)-1)/32) := by
    rw [show ((j:ℝ)-1)/32 = (↑(j-1:ℕ):ℝ)*(1/32) by rw [Nat.cast_sub (by omega)]; push_cast;ring,
      exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) step_exp.1 (j-1))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hb : exp ((j:ℝ)/32) < m+2 := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le step_exp.2 j) ?_
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast h₂
  rw [show (10:ℝ)^14 = (Ticks.scale:ℝ) by norm_num [Ticks.scale]]
  refine test_sound hn ho hm he s ?_
  intro p hp
  obtain ⟨hp,h₃,h₄⟩ := hs p hp
  have h₅ : n < p := Nat.cast_lt.mp (ha.trans_lt h₃)
  have h₆ : p < m+2 := by exact_mod_cast h₄.trans_lt hb
  have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨hp,h₅,by omega⟩

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Clocks.GlobalLanePlan -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.Intervals.Rows.Ordered.Grid

def firstBin (K : ℕ) := K*153/32

def lengthTo (K r : ℕ) := r - firstBin K

def planAux (K : ℕ) : ℕ → Charges
  | 0 => []
  | i+1 =>
    let j := firstBin K + (i+1)
    (j,val (tick K j)) :: planAux K i

def plan (K r : ℕ) : Charges :=
  (r,val (extra K r)) :: planAux K (lengthTo K r)

def stream (n c m K : ℕ) (X : Pair) : ℕ → Pair
  | 0 => X
  | i+1 =>
    let j := firstBin K + (i+1)
    cross n c (price (tick K j)) j (stream n c m K X i) m

def validStream (n c m K : ℕ) (X : Pair) : ℕ → Bool
  | 0 => X.check n
  | i+1 =>
    validStream n c m K X i &&
      pays (tick K (firstBin K+(i+1))) && (stream n c m K X (i+1)).check n

def finish (n c m K : ℕ) (X : Pair) (r : ℕ) :=
  cross n c (price (extra K r)) r (stream n c m K X (lengthTo K r)) 1

variable {X : Pair} {cap w H : ℝ} {n c m K i j r : ℕ}

theorem planAux_sorted {a : ℕ × ℝ} (h : a ∈ planAux K i) :
    a.1 ≤ firstBin K + i := by
  induction i with
  | zero => simp [planAux] at h
  | succ i ih =>
    simp only [planAux,List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by omega)

theorem validStream.le (hv : validStream n c m K X i = true) (hj : j ≤ i) :
    validStream n c m K X j = true := by
  induction i with
  | zero => rwa [show j=0 by omega]
  | succ i ih =>
    rcases eq_or_lt_of_le hj with rfl|hj
    · exact hv
    simp only [validStream,Bool.and_eq_true] at hv
    exact ih hv.1.1 (by omega)

theorem stream_guard (hc : c < lim) (hcap : 0 ≤ cap) (hce : cap ≤ val c)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (hv : validStream n c m K X i = true) :
    Guarded cap w H (view n cap X) (planAux K i) (view n cap (stream n c m K X i)) ∧
      (stream n c m K X i).bounded n := by
  induction i with
  | zero => exact ⟨.nil (view_valid _ hcap _),Pair.check_spec hv⟩
  | succ i ih =>
    simp only [validStream,Bool.and_eq_true,pays,decide_eq_true_eq] at hv
    obtain ⟨⟨ht,ha,hpay⟩,hq⟩ := hv
    obtain ⟨hprev,hb⟩ := ih ht
    refine ⟨.cons hprev (val_nonneg _) (fun a ha =>
      (planAux_sorted ha).trans (by omega)) (view_valid _ hcap _) ?_,Pair.check_spec hq⟩
    exact view_cross hb hc ha hcap hce (exp_price hpay) hmax _ _

theorem finish_guard (hc : c < lim) (hcap : 0 ≤ cap) (hce : cap ≤ val c)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (hr : firstBin K ≤ r)
    (hv : validStream n c m K X i = true) (hi : lengthTo K r ≤ i)
    (he : pays (extra K r) = true) :
    Guarded cap w H (view n cap X) (plan K r) (view n cap (finish n c m K X r)) := by
  obtain ⟨hprev,hb⟩ := stream_guard hc hcap hce hmax (validStream.le hv hi)
  rw [pays,decide_eq_true_eq] at he
  refine .cons hprev (val_nonneg _) (fun a ha =>
    (planAux_sorted ha).trans ?_) (view_valid _ hcap _) ?_
  · unfold lengthTo
    omega
  · exact view_cross hb hc he.1 hcap hce (exp_price he.2) hmax _ _

end SpectralChen.Lanes
end
end

/- SpectralChen.Clocks.GlobalLaneSplit -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock
open Real Finset
variable {p q i K j r : ℕ} {Z : ℝ}

theorem log_open : (113:ℝ) ≤ exp (153/32) ∧ exp (153/32) < 127 := by
  have hlo := log_bound (show 0 < (113:ℕ) by decide) (a:=153) (b:=32)
    (by decide) (by decide +kernel)
  constructor
  · norm_num at hlo
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 113)).mp hlo
  have hu : exp (153/32/256) ≤ 8192/8039 := by
    have h := add_one_le_exp (-(153/32/256:ℝ))
    rw [exp_neg] at h
    have h' := exp_pos (153/32/256)
    rw [le_inv_comm₀ (by norm_num) h'] at h
    linarith
  have h := pow_le_pow_left₀ (exp_pos _).le hu 256
  rw [← exp_nat_mul,show (↑(256:ℕ):ℝ)*(153/32/256) = 153/32 by norm_num] at h
  exact h.trans_lt (by norm_num)

set_option maxRecDepth 16384 in
theorem opening_iff : p ∈ opening ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (153/32) := by
  have he : ∀ a ∈ opening, Nat.Prime a ∧ 3 ≤ a ∧ a ≤ 113 := by decide +kernel
  constructor
  · intro h
    have hp := he p h
    exact ⟨hp.1,hp.2.1,(Nat.cast_le.mpr hp.2.2).trans (by push_cast; exact log_open.1)⟩
  · rintro ⟨hp,h₁,h₂⟩
    have h : p < 127 := by exact_mod_cast (h₂.trans_lt log_open.2)
    have ht : ∀ a : Fin 127, Nat.Prime a.val → 3 ≤ a.val → a.val ∈ opening := by decide +kernel
    exact ht ⟨p,h⟩ hp h₁

def outerList (Z : ℝ) : List ℕ :=
  (P Z ++ seven).filter (fun p => decide (exp (153/32) < (p:ℝ)))

theorem mem_outer_base (hz : 4.875 ≤ Z) :
    p ∈ outerList Z ↔ Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp Z := by
  rw [outerList,List.mem_filter,decide_eq_true_eq,Grid.mem_P_base hz]
  constructor
  · exact fun h => ⟨h.1.1,h.2,h.1.2.2⟩
  · rintro ⟨hp,hl,hu⟩
    have h : (3:ℝ) ≤ p := by linarith only [hl,log_open.1]
    exact ⟨⟨hp,by exact_mod_cast h,hu⟩,hl⟩

theorem outer_sorted (Z : ℝ) : (outerList Z).Pairwise (· > ·) :=
  (P_seven_sorted Z).filter _

theorem outer_nodup (Z : ℝ) : (outerList Z).Nodup :=
  (P_seven_nodup Z).filter _

theorem split_base (hz : 4.875 ≤ Z) : P Z ++ seven = outerList Z ++ opening := by
  have hu : exp (153/32) ≤ exp Z := exp_le_exp.mpr (by linarith)
  have hd : (outerList Z ++ opening).Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    refine ⟨outer_sorted _,by decide,?_⟩
    intro a ha b hb
    exact Nat.cast_lt.mp ((opening_iff.mp hb).2.2.trans_lt ((mem_outer_base hz).mp ha).2.1)
  apply List.Perm.eq_of_pairwise' (P_seven_sorted Z) hd
  apply (List.perm_ext_iff_of_nodup (P_seven_nodup _) (hd.imp (by
    intro a b h; exact ne_of_gt h))).mpr
  intro p
  rw [Grid.mem_P_base hz,List.mem_append,opening_iff,mem_outer_base hz]
  by_cases hp : (p:ℝ) ≤ exp (153/32)
  · simp [hp,not_lt.mpr hp,hp.trans hu]
  have hh : (3:ℝ) ≤ p := by linarith only [hp,log_open.1]
  have h₁ : 3 ≤ p := by exact_mod_cast hh
  simp [h₁,hp,lt_of_not_ge hp]

def shift (K p : ℕ) := ⌈log p * K⌉₊

theorem shift_le (hK : 0 < K) (hp : 0 < p) :
    shift K p ≤ r ↔ (p:ℝ) ≤ exp (r/K) := by
  rw [shift,Nat.ceil_le,← log_le_iff_le_exp (by positivity : (0:ℝ) < p),le_div_iff₀ (by positivity)]

theorem shift_time (hK : 0 < K) (p : ℕ) : log p ≤ shift K p * (1/(K:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem shift_sorted_base (hz : 4.875 ≤ Z) (K : ℕ) :
    (outerList Z).Pairwise (fun a b => shift K b ≤ shift K a) := by
  apply (outer_sorted Z).imp_of_mem
  intro a b _ hb h
  have hp := ((mem_outer_base hz).mp hb).1.pos
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_lt h))) (Nat.cast_nonneg _))

theorem first_lt (hK : 0 < K) (hp : Nat.Prime p) (hl : exp (153/32) < (p:ℝ)) :
    firstBin K < shift K p := by
  rw [←not_le,shift_le hK hp.pos,not_le]
  apply lt_of_le_of_lt _ hl
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show firstBin K * 32 ≤ 153*K by
    rw [Nat.mul_comm 153]; exact Nat.div_mul_le_self _ _)

theorem mem_outer (hz : 9.875 ≤ Z) :
    p ∈ outerList Z ↔ Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp Z :=
  mem_outer_base (by linarith)

theorem split (hz : 9.875 ≤ Z) : P Z ++ seven = outerList Z ++ opening :=
  split_base (by linarith)

theorem shift_sorted (hz : 9.875 ≤ Z) (K : ℕ) :
    (outerList Z).Pairwise (fun a b => shift K b ≤ shift K a) :=
  shift_sorted_base (by linarith) _

end SpectralChen.Lanes
end
end

/- SpectralChen.Reflection.GlobalOrderedMarked -/
section
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets Real Finset
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra grid_bound)

variable {K i j l : ℕ}

theorem shift_decompose (W : ℕ → ℝ) (hi : i < l) (hj : l ≤ j) :
    W l = ∑ r ∈ Ioc i j,
      if r ≤ l then W r - (if r = i+1 then 0 else W (r-1)) else 0 := by
  rw [← sum_filter,show (Ioc i j).filter (fun r => r ≤ l) = Ioc i l by
    ext r; simp only [mem_filter,mem_Ioc]; omega]
  have h : i+1 ≤ l := hi
  clear hj hi
  induction l,h using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [sum_Ioc_succ_top (by omega),← ih,ite_eq_right (by omega),Nat.add_sub_cancel]
    ring

theorem shift_abel (s : Finset ℕ) (f : ℕ → ℕ) (a W : ℕ → ℝ)
    (hs : ∀ p ∈ s, i < f p ∧ f p ≤ j) :
    (∑ p ∈ s, a p * W (f p)) = ∑ r ∈ Ioc i j,
      (W r - (if r = i+1 then 0 else W (r-1))) *
      ∑ p ∈ s.filter (fun p => r ≤ f p), a p := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Ioc i j)]
  refine sum_congr rfl fun p hp => ?_
  rw [shift_decompose W (hs p hp).1 (hs p hp).2,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split <;> ring

theorem tick_tail (K : ℕ) (hi : i < l) (hj : l ≤ j) :
    (∑ k ∈ (Ioc i j).filter (fun k => l ≤ k),
      (val (tick K k) + if k = j then val (extra K j) else 0)) =
      val ((∑ k ∈ Ioc (l-1) j, tick K k) + extra K j) := by
  rw [show (Ioc i j).filter (fun k => l ≤ k) = Ioc (l-1) j by
    ext k; simp only [mem_filter,mem_Ioc];omega]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_Ioc.mpr ⟨by omega,le_rfl⟩)]
  unfold val
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div]

theorem marked_bound_base (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hL : 4.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
  have hbase : K*153/32 ≤ i := by
    have hh : (153:ℝ)/32 ≤ (i:ℝ)/K := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hh
    have he : K*153 ≤ i*32 := by rw [Nat.mul_comm K]; exact_mod_cast hh
    exact (Nat.div_le_div_right (c:=32) he).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
  have hshift (p : ℕ) (hp : p ∈ s) : i < shift K p ∧ shift K p ≤ j := by
    obtain ⟨hp,h₁,h₂⟩ := hs p hp
    rw [← not_le,shift_le hk hp.pos,shift_le hk hp.pos]
    exact ⟨h₁.not_ge,h₂⟩
  have hratio (p : ℕ) (hp : p ∈ s) : W (shift K p)/((p:ℝ)-1) ≤
      1/((p:ℝ)-2) * W (shift K p) := by
    have h : 2 < (p:ℝ) := by linarith only [hL,(hs p hp).2.1,add_one_le_exp ((i:ℝ)/K)]
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (hW _) (by linarith) (by linarith)
  let a := fun k => val (tick K k) + if k = j then val (extra K j) else 0
  have he : (∑ k ∈ Ioc i j, a k * W k) =
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j := by
    simp only [a,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      ite_eq_left (mem_Ioc.mpr ⟨hij,le_rfl⟩)]
  refine (sum_le_sum hratio).trans ?_
  rw [← he,shift_abel _ _ _ _ hshift,shift_abel (Ioc i j) (fun x => x) a W
    (fun _ h => mem_Ioc.mp h)]
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ ?_
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
    change _ ≤ ∑ k ∈ (Ioc i j).filter (fun k => r ≤ k), a k
    unfold a
    rw [tick_tail K h₁ h₂]
    have hf := grid_bound G hK hk (show K*153/32 ≤ r-1 by omega)
      (show r-1 ≤ j by omega) (s.filter (fun p => r ≤ shift K p)) (by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        obtain ⟨hp,hl,hu⟩ := hs p hp
        have ht : r-1 < shift K p := by omega
        rw [← not_le,shift_le hk hp.pos,not_le] at ht
        exact ⟨hp,(exp_lt_exp.mpr (by linarith)).trans hl,ht,hu⟩)
    simpa only [val,S,Nat.cast_pow,Nat.cast_ofNat] using hf
  apply sub_nonneg.mpr
  split
  · exact hW _
  exact hm (Nat.sub_le _ _)

theorem marked_bound (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hL : 9.875 ≤ (i:ℝ)/K) (hij : i < j) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/K))
    (W : ℕ → ℝ) (hW : ∀ l, 0 ≤ W l) (hm : Monotone W) :
    (∑ p ∈ s, W (shift K p)/((p:ℝ)-1)) ≤
      (∑ k ∈ Ioc i j, val (tick K k) * W k) + val (extra K j) * W j :=
  marked_bound_base G hK hk (by linarith) hij s hs W hW hm

end SpectralChen.Lanes
end
end

/- SpectralChen.Clocks.GlobalLaneMass -/
section
noncomputable section
namespace SpectralChen.Lanes
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra grid_bound)
open Real Finset

variable {K i j u r : ℕ} {Z : ℝ}

theorem aux_tail (K u i : ℕ) :
    tail u (planAux K i) =
      val (∑ k ∈ Ioc (max (firstBin K) (u-1)) (firstBin K+i), tick K k) := by
  induction i with
  | zero =>
    rw [Ioc_eq_empty_of_le (by omega : firstBin K+0 ≤ max (firstBin K) (u-1))]
    simp [planAux,tail,val]
  | succ i ih =>
    simp only [planAux,tail,ih]
    by_cases hh : u ≤ firstBin K + (i+1)
    · rw [ite_eq_left hh,←Nat.add_assoc,
        sum_Ioc_succ_top (by omega : max (firstBin K) (u-1) ≤ firstBin K+i)]
      unfold val
      rw [Nat.cast_add,add_div,add_comm]
    · rw [ite_eq_right hh,zero_add,Ioc_eq_empty_of_le
        (by omega : firstBin K+i ≤ max (firstBin K) (u-1)),Ioc_eq_empty_of_le
        (by omega : firstBin K+(i+1) ≤ max (firstBin K) (u-1))]

theorem plan_tail (hr : firstBin K ≤ r) (hu : u ≤ r) :
    tail u (plan K r) =
      val ((∑ k ∈ Ioc (max (firstBin K) (u-1)) r, tick K k)+extra K r) := by
  rw [plan,tail,ite_eq_left hu,aux_tail,lengthTo,Nat.add_sub_of_le hr]
  unfold val
  rw [Nat.cast_add,add_div,add_comm]

theorem real_tail {L : List ℕ} (hd : L.Nodup) (K u : ℕ) :
    tail u (charges (shift K) L) =
      ∑ p ∈ L.toFinset.filter (fun p => u ≤ shift K p), 1/((p:ℝ)-2) := by
  rw [sum_filter,List.sum_toFinset _ hd]
  clear hd
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [charges,List.map_cons,tail,List.sum_cons] at *
    exact congrArg ((if u ≤ shift K p then mass p else 0) + ·) ih

theorem transport_mass_base (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hz : 4.875 ≤ Z) (he : Z = (r:ℝ)/K) (hr : firstBin K ≤ r) (u : ℕ) :
    tail u (charges (shift K) (outerList Z)) ≤ tail u (plan K r) := by
  have htop : ∀ p ∈ outerList Z, shift K p ≤ r := by
    intro p hp
    obtain ⟨hp,-,ht⟩ := (mem_outer_base hz).mp hp
    rw [he] at ht
    exact (shift_le hk hp.pos).mpr ht
  rw [real_tail (outer_nodup _)]
  by_cases hu : u ≤ r
  · rw [plan_tail hr hu]
    let i := max (firstBin K) (u-1)
    have hi : firstBin K ≤ i := le_max_left _ _
    have hil : i ≤ r := by unfold i; omega
    have hh : ∀ p ∈ (outerList Z).toFinset.filter (fun p => u ≤ shift K p),
        Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/K) < (p:ℝ) ∧ (p:ℝ) ≤ exp (r/K) := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hp,hl,ht⟩ := (mem_outer_base hz).mp (List.mem_toFinset.mp hp)
      rw [he] at ht
      have h₁ := first_lt hk hp hl
      have h₂ : i < shift K p := by unfold i; omega
      rw [←not_le,shift_le hk hp.pos,not_le] at h₂
      exact ⟨hp,hl,h₂,ht⟩
    have hf := grid_bound G hK hk hi hil _ hh
    simpa only [val,S,Nat.cast_pow,Nat.cast_ofNat] using hf
  have hz' : ((outerList Z).toFinset.filter (fun p => u ≤ shift K p)) = ∅ := by
    apply filter_false_of_mem
    intro p hp
    have h := htop p (List.mem_toFinset.mp hp)
    omega
  rw [hz',sum_empty]
  apply tail_nonnegative
  intro x hx
  rw [plan,List.mem_cons] at hx
  rcases hx with rfl|hx
  · exact val_nonneg _
  suffices hh : ∀ n : ℕ, ∀ y ∈ planAux K n, 0 ≤ y.2 by exact hh _ _ hx
  intro n
  induction n with
  | zero => simp [planAux]
  | succ n ih =>
    intro y hy
    simp only [planAux,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact val_nonneg _
    · exact ih _ hy

theorem transport_mass (G : GRH) (hK : K ∣ 32) (hk : 0 < K)
    (hz : 9.875 ≤ Z) (he : Z = (r:ℝ)/K) (hr : firstBin K ≤ r) (u : ℕ) :
    tail u (charges (shift K) (outerList Z)) ≤ tail u (plan K r) :=
  transport_mass_base G hK hk (by linarith) he hr u

end SpectralChen.Lanes
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerAbel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real
variable {i j : ℕ} {E : ℝ}

def reserve (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if i ≤ k then max 0 (reserve a i k+a (k+1)) else 0

lemma start (a : ℕ → ℝ) (i : ℕ) : reserve a i i = 0 := by
  cases i <;> simp [reserve]

lemma piece (a : ℕ → ℝ) (hi : i ≤ j) :
    0 ≤ reserve a i j ∧ ∃ k, i ≤ k ∧ k ≤ j ∧ reserve a i j = ∑ l ∈ Ioc k j, a l := by
  induction j,hi using Nat.le_induction with
  | base => exact ⟨by rw [start],i,le_rfl,le_rfl,by simp [start]⟩
  | succ j hj ih =>
    obtain ⟨_,k,hk,hk',h⟩ := ih
    rw [reserve,ite_eq_left hj]
    refine ⟨le_max_left _ _,?_⟩
    rcases le_total (reserve a i j+a (j+1)) 0 with ht|ht
    · exact ⟨j+1,by omega,le_rfl,by simp [max_eq_left ht]⟩
    exact ⟨k,hk,by omega,by rw [max_eq_right ht,sum_Ioc_succ_top hk',h]⟩

theorem abel (a w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hi : i ≤ j)
    (hb : ∀ k l, i ≤ k → k ≤ l → l ≤ j → (∑ n ∈ Ioc k l, a n) ≤ E) :
    (∑ k ∈ Ioc i j, a k*w k) ≤
      E * (w j + ∑ k ∈ Ioc i j, max 0 (w (k-1)-w k)) := by
  have hu (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j) : reserve a i k ≤ E := by
    obtain ⟨_,l,hl,hl',h⟩ := piece a hk
    rw [h]
    exact hb _ _ hl hl' hk'
  have h (m : ℕ) (hm : i ≤ m) (hm' : m ≤ j) :
      (∑ k ∈ Ioc i m, a k*w k) ≤ reserve a i m*w m +
        E*(∑ k ∈ Ioc i m, max 0 (w (k-1)-w k)) := by
    induction m,hm using Nat.le_induction with
    | base => simp [start]
    | succ k hk ih =>
      have hk' : k ≤ j := by omega
      have ht' := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (w k-w (k+1))) (piece a hk).1
      have ht'' := mul_le_mul_of_nonneg_right (hu k hk hk') (le_max_left (0:ℝ) (w k-w (k+1)))
      rw [sum_Ioc_succ_top hk,sum_Ioc_succ_top hk,Nat.add_sub_cancel,
        reserve,ite_eq_left hk]
      linarith only [ih hk',ht',ht'',mul_le_mul_of_nonneg_right
        (le_max_right (0:ℝ) (reserve a i k+a (k+1))) (hw (k+1))]
  rw [mul_add]
  exact (h j hi le_rfl).trans (add_le_add_left (mul_le_mul_of_nonneg_right (hu j hi le_rfl)
    (hw j)) _)

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerCharge -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
open Grid (up_le)
variable {i j : ℕ}

set_option maxHeartbeats 1000000 in
def cap (j : ℕ) := Grid.up (103175^j) (100000^j)

set_option maxHeartbeats 1000000 in
def price (j : ℕ) :=
  if j ≤ 416 then Grid.up (2^52*datum j*(cap j-2)) (10^14*cap j)
  else Grid.cubic (j-1) + Grid.err 32 (j-1) - Grid.err 32 j

set_option maxHeartbeats 1000000 in
def bucket (s : Finset ℕ) (j : ℕ) :=
  ∑ p ∈ s.filter (fun p => shift 32 p = j), 1/(p:ℝ)

set_option maxHeartbeats 1000000 in
lemma near_price (hl : 81 ≤ j) (hh : j ≤ 416) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (((j:ℝ)-1)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (price j:ℝ)/2^52 := by
  have hc : exp ((j:ℝ)/32) ≤ (cap j:ℝ) := by
    rw [show (j:ℝ)/32 = (j:ℝ)*(1/32) by ring,exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp (1/32) ≤ 103175/100000 by linarith only [Ticks.step_exp.2]) j) ?_
    rw [div_pow]
    simpa only [Nat.cast_pow,Nat.cast_ofNat,cap] using
      up_le (103175^j) (100000^j) (by positivity)
  have hj : (81:ℝ) ≤ j := by exact_mod_cast hl
  have hc₀ : (2:ℝ)<cap j := by linarith only [hj,hc,add_one_le_exp ((j:ℝ)/32)]
  have hm (p : ℕ) (hp : p ∈ s) :
      1/(p:ℝ) ≤ (((cap j:ℝ)-2)/cap j)*(1/((p:ℝ)-2)) := by
    have hp₀ : (2:ℝ)<p := by
      linarith only [hj,(hs p hp).2.1,add_one_le_exp (((j:ℝ)-1)/32)]
    have hpc := (hs p hp).2.2.trans hc
    have hpc₀ : 0 < (cap j:ℝ) := by linarith
    have hpp : 0 < (p:ℝ) := by linarith
    have hpp' : 0 < (p:ℝ)-2 := by linarith
    field_simp
    linarith
  apply le_trans (sum_le_sum hm)
  rw [← mul_sum,price,ite_eq_left hh,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (near j hl hh s hs) (div_nonneg (by linarith) (by positivity))) (by positivity)) ?_
  have hi : 2 ≤ cap j := by exact_mod_cast hc₀.le
  apply le_trans _ (up_le _ _ (Nat.mul_pos (by positivity) (by omega)))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_pow,Nat.cast_pow]
  push_cast
  have hc' : 0 < (cap j:ℝ) := by linarith
  field_simp
  exact le_of_eq (by ring)

set_option maxHeartbeats 1000000 in
lemma near_bucket (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hl : 81 ≤ j) (hh : j ≤ 416) :
    bucket s j ≤ (price j:ℝ)/2^52 := by
  apply near_price hl hh
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have h := hs p hp
  have hu : shift 32 p ≤ j := he.le
  have hl' : ¬ shift 32 p ≤ j-1 := by omega
  rw [shift_le (by decide) h.pos] at hu hl'
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hl'
  norm_num only [Nat.cast_ofNat] at hl' hu
  exact ⟨h,not_le.mp hl',hu⟩

set_option maxHeartbeats 1000000 in
lemma bucket_sum (s : Finset ℕ) (i j : ℕ) :
    (∑ k ∈ Ioc i j, bucket s k) =
      ∑ p ∈ s.filter (fun p => shift 32 p ∈ Ioc i j), 1/(p:ℝ) := by
  simp only [bucket,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

set_option maxHeartbeats 1000000 in
lemma err_le (hj : 416 ≤ j) : (Grid.extra 32 j:ℝ)/2^52 ≤ 0.00201 := by
  rw [Grid.extra]
  split
  swap
  · norm_num
  have he : Grid.err 32 j ≤ 4503599627371 := by
    unfold Grid.err Grid.up
    rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul (by positivity)]
    have ht := Nat.pow_le_pow_left hj 5
    omega
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at he' ⊢
  linarith only [he']

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerWeight -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Real Finset
open SpectralChen.Lanes (shift shift_le)

set_option maxHeartbeats 1200000 in
def R : ℕ := 1000000000
set_option maxHeartbeats 1200000 in
def top (k : ℕ) := Grid.up (R*984496438^k) (R^k)
set_option maxHeartbeats 1200000 in
def bot (k : ℕ) := R*984496437^(k+1) / R^(k+1)
set_option maxHeartbeats 1200000 in
def weight (k : ℕ) :=
  if 2*top k ≤ R then 2*top k*(R-top k)
  else if R ≤ 2*bot k then 2*bot k*(R-bot k)
  else R^2/2

set_option maxHeartbeats 1200000 in
lemma Rpos : (0:ℝ) < R := by norm_num [R]

set_option maxHeartbeats 1200000 in
lemma step : 984496437/(R:ℝ) ≤ exp (-1/64) ∧ exp (-1/64) ≤ 984496438/(R:ℝ) := by
  have h := abs_le.mp (exp_bound (by norm_num : |(-1:ℝ)/64| ≤ 1) (by decide : 0 < 8))
  norm_num [sum_range_succ,Nat.factorial] at h
  unfold R
  push_cast
  constructor <;> linarith only [h.1,h.2]

set_option maxHeartbeats 1200000 in
lemma top_bound (k : ℕ) : (R:ℝ)*exp (-(k:ℝ)/64) ≤ top k := by
  have he := Rpos
  rw [show -(k:ℝ)/64 = (k:ℝ)*(-1/64) by ring,exp_nat_mul]
  have h := Grid.up_le (R*984496438^k) (R^k) (by unfold R; positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat, mul_div_assoc,← div_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le step.2 k) he.le) h

set_option maxHeartbeats 1200000 in
lemma bot_bound (k : ℕ) : (bot k:ℝ) ≤ (R:ℝ)*exp (-(↑(k+1:ℕ):ℝ)/64) := by
  have he := Rpos
  rw [show -(↑(k+1:ℕ):ℝ)/64 = (↑(k+1:ℕ):ℝ)*(-1/64) by ring,exp_nat_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    step.1 (k+1)) he.le)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (R*984496437^(k+1)) (R^(k+1))

set_option maxHeartbeats 1200000 in
lemma weight_bound (k : ℕ) {x : ℝ} (hl : (bot k:ℝ) ≤ x)
    (hu : x ≤ top k) (hx : x ≤ R) : 2*x*(R-x) ≤ weight k := by
  rw [weight]
  split
  · rename_i h
    have h' : 2*(top k:ℝ) ≤ R := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (R:ℝ)-x-top k by linarith)]
  split
  · rename_i h
    have h' : (R:ℝ) ≤ 2*(bot k:ℝ) := by exact_mod_cast h
    have he : bot k ≤ R := by exact_mod_cast hl.trans hx
    rw [Nat.cast_mul,Nat.cast_sub he]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ x+(bot k:ℝ)-R by linarith)]
  have he : (↑(R^2/2:ℕ):ℝ) = (R:ℝ)^2/2 := by norm_num [R]
  rw [he]
  nlinarith only [sq_nonneg (2*x-(R:ℝ))]

set_option maxHeartbeats 1200000 in
lemma shape {p j : ℕ} (hp : p.Prime) (hj : shift 32 p ≤ j) :
    2*(√(exp ((j:ℝ)/32)/p)-1)*(R:ℝ)^2 ≤
      exp ((j:ℝ)/32) * (1/(p:ℝ)) * (weight (j-shift 32 p):ℝ) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht : 0 < shift 32 p := by
    rw [← not_le,shift_le (by decide) hp.pos]
    norm_num
    exact_mod_cast hp.one_lt
  let m := shift 32 p
  have h₁ := (shift_le (by decide : 0 < 32) hp.pos).mp (show shift 32 p ≤ m by rfl)
  have h₂ : ¬ shift 32 p ≤ m-1 := by unfold m; omega
  rw [shift_le (by decide) hp.pos,not_le] at h₂
  rw [Nat.cast_sub (by exact ht),Nat.cast_one] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have ha := (le_log_iff_exp_le hpos).mpr h₂.le
  have hb := (log_le_iff_le_exp hpos).mpr h₁
  let x := exp ((log p - (j:ℝ)/32)/2)
  have hr := Rpos
  have htm : m ≤ j := hj
  have hx : x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hb,(Nat.cast_le (α:=ℝ)).mpr htm])
  have hu : (R:ℝ)*x ≤ top (j-m) := by
    apply le_trans _ (top_bound _)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr.le
    rw [Nat.cast_sub htm]
    linarith only [hb]
  have hl : (bot (j-m):ℝ) ≤ (R:ℝ)*x := by
    apply le_trans (bot_bound _) _
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr.le
    rw [Nat.cast_add,Nat.cast_sub htm,Nat.cast_one]
    linarith only [ha]
  have hw := weight_bound _ hl hu (mul_le_of_le_one_right hr.le hx)
  have hx₀ : 0 < x := exp_pos _
  have he : exp ((j:ℝ)/32) / p * x^2 = 1 := by
    unfold x
    rw [← exp_nat_mul,← mul_div_right_comm,← exp_add,show (j:ℝ)/32+
      ↑(2:ℕ)*((log p - (j:ℝ)/32)/2) = log p by push_cast;ring,exp_log hpos,div_self hpos.ne']
  have he' : √(exp ((j:ℝ)/32)/p)*x = 1 := by
    have h := congrArg Real.sqrt he
    rwa [Real.sqrt_mul (by positivity),Real.sqrt_sq hx₀.le,Real.sqrt_one] at h
  apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
  rw [show exp ((j:ℝ)/32)*(1/(p:ℝ)) = exp ((j:ℝ)/32)/p by ring,
    mul_right_comm (exp _ / _),he,one_mul]
  linarith only [hw,congrArg (fun t => t*x*(R:ℝ)^2) he']

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerInterval -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
variable {i j : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 1200000 in
def delta (s : Finset ℕ) (k : ℕ) := bucket s k - (price k:ℝ)/2^52

set_option maxHeartbeats 1200000 in
def E (j : ℕ) := if 416 < j then (201:ℕ) else 0

set_option maxHeartbeats 1200000 in
lemma early (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : j ≤ 416) :
    (∑ k ∈ Ioc i j, delta s k) ≤ 0 :=
  sum_nonpos (fun k hk => sub_nonpos.mpr (near_bucket s hs
    (by have := mem_Ioc.mp hk;omega) ((mem_Ioc.mp hk).2.trans hj)))

set_option maxHeartbeats 1200000 in
lemma suffix (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 416 ≤ i) (hj : i ≤ j) :
    (∑ k ∈ Ioc i j, delta s k) ≤ 0.00201 := by
  let t := s.filter (fun p => shift 32 p ∈ Ioc i j)
  have h (p : ℕ) (hp : p ∈ t) :
      p.Prime ∧ exp (153/32) < (p:ℝ) ∧ exp ((i:ℝ)/(32:ℕ)) < (p:ℝ) ∧
        (p:ℝ) ≤ exp ((j:ℝ)/(32:ℕ)) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp he
    have ht := hs p hp
    rw [← not_le,shift_le (by decide) ht.pos,not_le] at hl
    rw [shift_le (by decide) ht.pos] at hr
    have hi' : (416:ℝ) ≤ i := by exact_mod_cast hi
    exact ⟨ht,(exp_lt_exp.mpr (by norm_num;linarith)).trans hl,hl,hr⟩
  have hh := Grid.grid_bound g (by decide : 32 ∣ 32) (by decide) (by omega : 32*153/32 ≤ i)
    hj t h
  have ha (p : ℕ) (hp : p ∈ t) : 1/(p:ℝ) ≤ 1/((p:ℝ)-2) :=
    one_div_le_one_div_of_le (by linarith only [(h p hp).2.1,add_one_le_exp (153/32)]) (by linarith)
  have he : (∑ k ∈ Ioc i j, Grid.tick 32 k) = ∑ k ∈ Ioc i j, price k := by
    refine sum_congr rfl (fun k hk => ?_)
    have := (mem_Ioc.mp hk).1
    rw [price,Grid.tick,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [he,Nat.cast_add,Nat.cast_sum] at hh
  unfold delta
  rw [sum_sub_distrib,bucket_sum,← sum_div]
  change (∑ p ∈ t, 1/(p:ℝ)) - _ ≤ _
  linarith only [hh,sum_le_sum ha,err_le (hi.trans hj)]

set_option maxHeartbeats 1200000 in
theorem interval (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : i ≤ j)
    {m : ℕ} (hm : j ≤ m) :
    (∑ k ∈ Ioc i j, delta s k) ≤ (E m:ℝ)/100000 := by
  rcases le_or_gt j 416 with h|h
  · exact (early hs hi h).trans (by positivity)
  rw [E,ite_eq_left (h.trans_le hm)]
  have hh : (↑(201:ℕ):ℝ)/100000 = 0.00201 := by norm_num
  rw [hh]
  rcases le_total 416 i with ha|ha
  · exact suffix g hs ha hj
  rw [← sum_Ioc_consecutive (delta s) ha h.le]
  linarith only [early hs hi (le_refl 416),suffix g hs (le_refl 416) h.le]

set_option maxHeartbeats 1200000 in
theorem weighted (g : GRH) (hs : ∀ p ∈ s, p.Prime) (hi : 80 ≤ i) (hj : i ≤ j)
    (w : ℕ → ℕ) :
    (∑ k ∈ Ioc i j, bucket s k * (w k:ℝ)) ≤
      (↑(∑ k ∈ Ioc i j, price k * w k):ℝ)/2^52 +
      (E j:ℝ)/100000 * (↑(w j + ∑ k ∈ Ioc i j, (w (k-1) - w k)):ℝ) := by
  have ht := abel (delta s) (fun k => (w k:ℝ)) (fun k => by positivity) hj
    (fun k l hk hl hm => interval g hs (hi.trans hk) hl hm)
  have he (k : ℕ) : max 0 ((w (k-1):ℝ)-w k) = (↑(w (k-1)-w k:ℕ):ℝ) := by
    rcases le_total (w k) (w (k-1)) with h|h
    · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  simp only [delta,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div,he] at ht
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul]
  linarith only [ht]

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Clocks.GlobalLaneTransfer -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Clock (P)
open SignedReflection.Targets
open Real

def limit (ref : Bool) : ℝ := if ref then 1.007 else 1.0005

def accept (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  validStream z.n (OpeningGroup.capInt ref) m z.K (z.initial ref) (lengthTo z.K r)

def terminal (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  finish z.n (OpeningGroup.capInt ref) m z.K (z.initial ref) r

def result (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  view z.n (limit ref) (terminal z ref m r)

variable {z : OpeningGroup} {ref : Bool} {r R m : ℕ} {Z t s : ℝ} {D : Sample}

theorem limit_nonneg (ref : Bool) : 0 ≤ limit ref := by cases ref <;> norm_num [limit]

theorem initial_bound (hi : z.certificate = true) (hZ : 9.875 ≤ Z)
    (he : Z = (r:ℝ)/z.K) : firstBin z.K ≤ r := by
  have h := (OpeningGroup.tables hi).pos
  have hk : (0:ℝ) < z.K := by positivity
  have hz : (153:ℝ)/32 ≤ (r:ℝ)/z.K := by linarith
  rw [div_le_div_iff₀ (by norm_num) hk] at hz
  have hh : z.K*153 ≤ r*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
  unfold firstBin
  exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])

theorem transfer (G : GRH) (hvalid : z.valid = true) (hi : z.certificate = true)
    (hh : z.K ∣ 32) (hZ : 9.875 ≤ Z) (he : Z = (r:ℝ)/z.K)
    (ht : t ≤ z.H/2) (hv : accept z ref m R = true) (hle : r ≤ R)
    (hp : pays (extra z.K r) = true) (hs : 0 < s)
    (h0 : Covers D s t (1/z.K) (outerList Z) opening (view z.n (limit ref) (z.initial ref)))
    (hc : Cap D s (limit ref) (P Z ++ seven)) :
    Covers D s t (1/z.K) [] (P Z ++ seven) (result z ref m r) := by
  have hT := OpeningGroup.tables hi
  have hK := hT.pos
  have hR := initial_bound hi hZ he
  have hmax := z.covers_range hvalid hT
  have hce : OpeningGroup.capInt ref < lim := by cases ref <;> decide
  have hL := limit_nonneg ref
  have hl : lengthTo z.K r ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le ref) hmax hR hv hl hp
  have hodd : ∀ p ∈ P Z ++ seven, 3 ≤ p := fun _ h =>
    ((Intervals.Rows.Ordered.Grid.mem_P_seven hZ).mp h).2.1
  have h' := Covers.guarded (J:=[]) (B:=outerList Z) h0 hs (Lanes.split hZ)
    hodd hc (view_valid _ hL _) (OpeningGroup.antitone hi ref hL)
    (fun p _ => shift_time hK p) (shift_sorted hZ _) hguard
    (transport_mass G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split hZ] at h'
  exact h'

end SpectralChen.Lanes
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerCost -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real SignedReflection.Targets
open SpectralChen.Lanes (shift shift_le)
variable {i j : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 1600000 in
def total (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f i n + f (i+n+1)

set_option maxHeartbeats 1600000 in
def W (i j k : ℕ) := if i < k then weight (j-k) else 0

set_option maxHeartbeats 1600000 in
def M (i j : ℕ) :=
  Grid.up (total price i (j-i)*10^9) (2^52) + E j*10000

set_option maxHeartbeats 1600000 in
def D (i j : ℕ) :=
  let energy := total (fun k => price k*W i j k) i (j-i)
  let diff := total (fun k => W i j (k-1)-W i j k) i (j-i)
  Grid.up (energy*10^9+(diff+W i j j)*E j*10000*2^52) (2^52*R^2)

set_option maxHeartbeats 1600000 in
theorem total_eq (f : ℕ → ℕ) (h : i ≤ j) : total f i (j-i) = ∑ k ∈ Ioc i j, f k := by
  induction j,h using Nat.le_induction with
  | base => simp [total]
  | succ j hj ih =>
    rw [Nat.succ_sub hj,total,ih,Nat.add_sub_of_le hj,sum_Ioc_succ_top hj]

set_option maxHeartbeats 1600000 in
theorem mass (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hs : ∀ p ∈ s, p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (M i j:ℝ)/10^9 := by
  have h := interval g (s:=s) (fun p hp => (hs p hp).1) hi hj le_rfl
  unfold delta at h
  rw [sum_sub_distrib,bucket_sum,← sum_div,filter_true_of_mem (fun p hp =>
    mem_Ioc.mpr (hs p hp).2)] at h
  have he := Grid.up_le ((∑ k ∈ Ioc i j, price k)*10^9) (2^52) (by positivity)
  rw [M,total_eq _ hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,h]

set_option maxHeartbeats 1600000 in
theorem debit (g : GRH) (hi : 80 ≤ i) (hj : i ≤ j)
    (hs : ∀ p ∈ s, p.Prime ∧ i < shift 32 p ∧ shift 32 p ≤ j) :
    (∑ p ∈ s, (1/(p:ℝ))*(weight (j-shift 32 p):ℝ)) ≤
      (D i j:ℝ)/10^9*(R:ℝ)^2 := by
  have h := weighted g (s:=s) (fun p hp => (hs p hp).1) hi hj (W i j)
  have he : (∑ k ∈ Ioc i j, bucket s k*(W i j k:ℝ)) =
      (∑ p ∈ s, (1/(p:ℝ))*(weight (j-shift 32 p):ℝ)) := by
    simp only [bucket,sum_filter,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,ha,hb⟩ := hs p hp
    rw [sum_ite_eq,ite_eq_left (mem_Ioc.mpr ⟨ha,hb⟩),W,ite_eq_left ha]
  rw [← he]
  refine h.trans ?_
  simp only [D,total_eq _ hj]
  generalize (∑ k ∈ Ioc i j, price k*W i j k) = a
  generalize (∑ k ∈ Ioc i j, (W i j (k-1) - W i j k)) = b
  have hh := Grid.up_le (a*10^9+(b+W i j j)*E j*10000*2^52) (2^52*R^2)
    (by unfold R; positivity)
  have hr := Rpos
  rw [div_le_iff₀ (by unfold R; positivity)] at hh
  push_cast at hh ⊢
  linarith only [hh]

end SpectralChen.Intervals.Rows.Ordered.Shell
end
end

/- SpectralChen.Clocks.GlobalLaneCharge -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open Finset

def fetch (x i : ℕ) := (x >>> (width*i)) &&& (B-1)

def tally (K X k z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let j := z + (m+1)
    tally K X k z m + tick K j * (S + fetch X (k-j))

def charge (K X k z y : ℕ) :=
  tally K X k z (y-z) + extra K y * (S + fetch X (k-y))

def units (x : ℕ) := (x:ℝ) / (S:ℝ)^2

theorem fetch_lane (x i : ℕ) : fetch x i = lane x i := by
  rw [fetch,B,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

theorem units_add (x y : ℕ) : units (x+y) = units x + units y := by
  rw [units,Nat.cast_add,add_div]
  rfl

theorem units_mul (m x : ℕ) : units (m*(S+x)) = val m * (1+val x) := by
  have hs := positive
  rw [units,Nat.cast_mul,Nat.cast_add]
  unfold val
  field_simp

theorem tally_cost (K X k z m : ℕ) :
    (∑ j ∈ Ioc z (z+m), val (tick K j)*(1+val (lane X (k-j)))) =
      units (tally K X k z m) := by
  induction m with
  | zero => simp [tally,units]
  | succ m ih =>
    rw [← Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right z m),ih]
    simp only [tally,units_add,units_mul,fetch_lane,Nat.add_assoc]

theorem charge_cost (K X k z y : ℕ) (hz : z ≤ y) :
    (∑ j ∈ Ioc z y, val (tick K j)*(1+val (lane X (k-j)))) +
    val (extra K y)*(1+val (lane X (k-y))) = units (charge K X k z y) := by
  have hh := tally_cost K X k z (y-z)
  rw [Nat.add_sub_of_le hz] at hh
  rw [charge,units_add,units_mul,fetch_lane,hh]

def fitsBudget (D X A M Z K T : ℕ) :=
  decide (1000*(2*D*S+X)*(738*128*T) + 2*1001*743*M*Z*K*(S+A)
      ≤ 2*997*S^2*(738*128*T))

end SpectralChen.Lanes
end
end
