import Conjectures.Goldbach.ZwsAll.Batch07
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch09
import Conjectures.Goldbach.ZwsAll.Batch18
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch12

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedLowerEuler -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset Filter Shift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
variable {q : ℕ} {x : ℝ}

theorem major_finite : (∑ n ∈ range 10, major n) ≤ 0.50 := by
  have h := sum_le_sum (s:=range 10) (fun n _ => major_small n)
  norm_num [sum_range_succ, show Nat.minFac 0 = 2 by norm_num,
    show Nat.minFac 1 = 1 by norm_num,
    show Nat.minFac 2 = 2 by norm_num,
    show Nat.minFac 3 = 3 by norm_num,
    show Nat.minFac 4 = 2 by norm_num,
    show Nat.minFac 5 = 5 by norm_num,
    show Nat.minFac 6 = 2 by norm_num,
    show Nat.minFac 7 = 7 by norm_num,
    show Nat.minFac 8 = 2 by norm_num,
    show Nat.minFac 9 = 3 by norm_num] at h ⊢
  linarith only [h,log_two_lt_d9,small_logs 3 (by norm_num) 2,small_logs 5 (by norm_num) 2,
    small_logs 7 (by norm_num) 3,small_logs 9 (by norm_num) 3]

lemma telescope (hx : 0 < x) :
    1 / ((x+1)*√(x+1)) ≤ 2/√x - 2/√(x+1) := by
  let y := √(x+1)
  let z := √x
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  have ht : z ≤ y := sqrt_le_sqrt (by linarith)
  have he : (y-z)*(y+z) = 1 := by
    rw [mul_comm,← sq_sub_sq,show y^2 = x+1 from sq_sqrt (by positivity),
      show z^2 = x from sq_sqrt hx.le]
    ring
  change 1/((x+1)*y) ≤ 2/z-2/y
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < y+z by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left ht hz.le,mul_le_mul_of_nonneg_left ht hy.le,
    show y^2 = x+1 from sq_sqrt (by positivity),congrArg ((x+1)*·) he]

lemma log_frac (hx : 0 < x) :
    log x * exp (-1.9*log x) ≤ 0.92 * (1/(x*√x)) := by
  have h₀ : log x ≤ 0.92 * exp (0.4*log x) := by
    have hh := mul_le_mul_of_nonneg_right exp_one_gt_d9.le (exp_pos (0.4*log x-1)).le
    rw [← exp_add,show 1+(0.4*log x-1) = 0.4*log x by ring] at hh
    linarith only [hh,add_one_le_exp (0.4*log x-1),exp_pos (0.4*log x-1)]
  have he : exp (-1.5*log x) = 1/(x*√x) := by
    apply Real.log_injOn_pos (show exp (-1.5*log x) ∈ Set.Ioi 0 from exp_pos _) (show 0 < 1/(x*√x) by positivity)
    change log (exp (-1.5*log x)) = log (1/(x*√x))
    rw [log_exp,
      log_div one_ne_zero (by positivity),log_one,log_mul hx.ne' (by positivity),log_sqrt hx.le]
    ring
  have h := mul_le_mul_of_nonneg_right h₀ (exp_pos (-1.9*log x)).le
  rwa [mul_assoc (0.92:ℝ),← exp_add,show 0.4*log x + -1.9*log x = -1.5*log x by ring,he] at h

variable (χ : DirichletCharacter ℂ q) (t : ℝ)

lemma small (n : ℕ) (hn : n < 10) :
    ‖term χ 1.9 t n‖ ≤ 1.25 * major n := by
  by_cases he : n = 0
  · subst n; simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero he
  have h : exp (0.1 * log n) ≤ 1.25 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1.25)
    rw [← exp_nat_mul,show ↑(10:ℕ)*(0.1*log n) = log n by push_cast; ring,exp_log hn']
    linarith only [show (n:ℝ) ≤ 9 by exact_mod_cast (show n ≤ 9 by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_two χ t n) (by norm_num : (0:ℝ) ≤ 1.25))
  rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le,
    show -1.9*log n = 0.1*log n + -2*log n by ring,exp_add,mul_left_comm (1.25:ℝ)]
  gcongr

lemma large (n : ℕ) (hn : 1 < n) :
    ‖term χ 1.9 t n‖ ≤ 1.84/√((n:ℝ)-1)-1.84/√(n:ℝ) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hl : 0 < (n:ℝ)-1 := by linarith
  have h := telescope hl
  rw [sub_add_cancel] at h
  rw [term,weighted,norm_mul,norm_mul,phase_norm,mul_one,SmoothingLimit.smoothlimit_gm_coefficient,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left vonMangoldt_nonneg
    (χ.norm_le_one _)).trans vonMangoldt_le_log) (exp_pos _).le).trans ?_
  refine (log_frac (by linarith : 0 < (n:ℝ))).trans ?_
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem euler_lower : ‖euler χ 1.9 t‖ ≤ 1.24 := by
  have hs := term_sum χ (by norm_num : (1:ℝ)<1.9) t
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum.tendsto_sum_nat ?_)
  have hi (m : ℕ) (hm : 10 ≤ m) :
      (∑ n ∈ range m, ‖term χ 1.9 t n‖) + 1.84/√(↑(m-1:ℕ):ℝ) ≤ 1.24 := by
    induction m,hm using Nat.le_induction with
    | base =>
      have h := sum_le_sum (s:=range 10) (fun n hn => small χ t n (mem_range.mp hn))
      rw [← mul_sum] at h
      norm_num [show √(9:ℝ) = 3 by norm_num]
      linarith only [h,major_finite]
    | succ m hm ih =>
      have hx := large χ t m (by omega)
      rw [sum_range_succ,Nat.succ_sub_one]
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ih
      linarith only [ih,hx]
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m hm)

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerCubes -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset
variable {u : ℝ} {p m : ℕ}

def cube (u : ℝ) (p k : ℕ) : ℝ :=
  if u < log (↑(p^(k+3):ℕ):ℝ) then 1/√(↑(p^(k+3):ℕ):ℝ) else 0

lemma cube_pos (u : ℝ) (p k : ℕ) : 0 ≤ cube u p k := by
  unfold cube; split <;> positivity

lemma first_le (hu : 15.2 ≤ u) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    1/√(↑(p^(k+3):ℕ):ℝ) ≤ 0.00056 := by
  have hp : 0 < (↑(p^(k+3):ℕ):ℝ) := by
    by_contra! ht
    rw [le_antisymm ht (Nat.cast_nonneg _),log_zero] at h
    linarith
  have he : (1800:ℝ)^2 ≤ (↑(p^(k+3):ℕ):ℝ) := calc
    _ ≤ (2.718:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ ≤ _ := by rw [← exp_nat_mul,← le_log_iff_exp_le hp]; norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith only [(Real.le_sqrt (by norm_num) hp.le).mpr he]

lemma cube_geom (hp : p.Prime) {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 1/√(p:ℝ) ≤ r) (hA : 0 ≤ A)
    (hb : ∀ k : ℕ, u < log (↑(p^(k+3):ℕ):ℝ) → 1/√(↑(p^(k+3):ℕ):ℝ) ≤ A) :
    (∑ k ∈ range m, cube u p k) ≤ A/(1-r) := by
  let s := (range m).filter fun k => u < log (↑(p^(k+3):ℕ):ℝ)
  rw [show (∑ k ∈ range m, cube u p k) =
    ∑ k ∈ s, 1/√(↑(p^(k+3):ℕ):ℝ) by simp only [s,sum_filter,cube]]
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj := hb j (mem_filter.mp (s.min'_mem hs)).2
    have hsub : s ⊆ Ico j m := fun k hk => mem_Ico.mpr
      ⟨s.min'_le _ hk,mem_range.mp (mem_filter.mp hk).1⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [sum_Ico_eq_sum_range]
    have hpow (k : ℕ) : √((p:ℝ)^k) = (√(p:ℝ))^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
    have hi (k : ℕ) : 1/√(↑(p^(j+k+3):ℕ):ℝ) ≤ A*r^k := by
      rw [show j+k+3=j+3+k by omega,pow_add,Nat.cast_mul,Nat.cast_pow p k,
        Real.sqrt_mul (by positivity),hpow,← one_div_mul_one_div,
        ← one_div_pow]
      exact mul_le_mul hj (pow_le_pow_left₀ (by positivity) ht _) (by positivity) hA
    apply le_trans (sum_le_sum (fun k _ => hi k))
    rw [← mul_sum,geom_sum_eq hr'.ne,show (r^(m-j)-1)/(r-1)=(1-r^(m-j))/(1-r)
      by rw [← neg_div_neg_eq]; ring_nf,← mul_div_assoc,div_le_div_iff_of_pos_right (by linarith)]
    linarith only [mul_nonneg hA (pow_nonneg hr (m-j))]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact div_nonneg hA (by linarith)

def fee (p : ℕ) := (if p < 17 then (0.00224:ℝ) else 0) +
  (if p < 145 then (0.00075:ℝ) else 0) +
  (if 145 ≤ p then 1.1 / ((p:ℝ)*√p) else 0)

theorem fee_pos (p : ℕ) : 0 ≤ fee p := by unfold fee; split_ifs <;> positivity

lemma cube_fee (hu : 15.2 ≤ u) (hp : p.Prime) :
    (∑ k ∈ range m, cube u p k) ≤ fee p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : 0 < (p:ℝ) := by linarith
  by_cases ht : p < 17
  · have hr : 1/√(p:ℝ) ≤ 0.75 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1.4) hpp.le).mpr (by linarith)]
    refine (cube_geom hp (by norm_num) (by norm_num) hr (by norm_num) (first_le hu)).trans ?_
    rw [fee,ite_eq_left ht,ite_eq_left (show p<145 by omega),ite_eq_right (show ¬145≤p by omega)]
    norm_num
  by_cases hm : p < 145
  · have ht' : (17:ℝ) ≤ p := by exact_mod_cast (not_lt.mp ht)
    have hr : 1/√(p:ℝ) ≤ 0.25 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 4) hpp.le).mpr (by linarith)]
    refine (cube_geom hp (by norm_num) (by norm_num) hr (by norm_num) (first_le hu)).trans ?_
    rw [fee,ite_eq_right ht,ite_eq_left hm,ite_eq_right (not_le.mpr hm)]
    norm_num
  have ht' : (145:ℝ) ≤ p := by exact_mod_cast (not_lt.mp hm)
  have hr : 1/√(p:ℝ) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num)
    ((Real.le_sqrt (by norm_num) hpp.le).mpr (by linarith))
  have he (k : ℕ) (_ : u < log (↑(p^(k+3):ℕ):ℝ)) :
      1/√(↑(p^(k+3):ℕ):ℝ) ≤ 1/((p:ℝ)*√p) := by
    rw [Nat.cast_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hpp.le,
      ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine (cube_geom hp (by norm_num) (by norm_num) hr (by positivity) he).trans ?_
  rw [fee,ite_eq_right ht,ite_eq_right hm,ite_eq_left (not_lt.mp hm)]
  field_simp; norm_num

theorem fee_sum (M : ℕ) : (∑ p ∈ range M, fee p) ≤ 0.336 := by
  have ha (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
      (∑ p ∈ range M, if p < n then x else 0) ≤ n*x := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card
      (show ((range M).filter (· < n)) ⊆ range n from fun _ h =>
        mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le)) hx
  have hb : (∑ p ∈ range M, if 145 ≤ p then 1.1 / ((p:ℝ)*√p) else 0) ≤ 0.184 := by
    rw [← sum_filter,show ((range M).filter fun p => 145 ≤ p) = Ico 145 M by
      ext p; simp only [mem_filter,mem_range,mem_Ico,and_comm]]
    have hi (p : ℕ) (hp : p ∈ Ico 145 M) :
        1.1 / ((p:ℝ)*√p) ≤ 2.2/√(↑(p-1:ℕ):ℝ) - 2.2/√(↑(p+1-1:ℕ):ℝ) := by
      have hl := (mem_Ico.mp hp).1
      have hl' : (145:ℝ) ≤ p := by exact_mod_cast hl
      have hh := telescope (show 0 < (p:ℝ)-1 by linarith)
      rw [sub_add_cancel] at hh
      rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [hh]
    apply le_trans (sum_le_sum hi)
    rcases le_total 145 M with h|h
    · have hs := sum_Ico_sub (fun p => 2.2/√(↑(p-1:ℕ):ℝ)) h
      rw [sum_sub_distrib] at hs ⊢
      rw [← neg_sub,hs,neg_sub]
      have h0 : 0 ≤ 2.2/√(↑(M-1:ℕ):ℝ) := by positivity
      apply (sub_le_self _ h0).trans
      norm_num
    rw [Ico_eq_empty_of_le h,sum_empty]
    norm_num
  unfold fee
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [ha 17 0.00224 (by norm_num),ha 145 0.00075 (by norm_num),hb]

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerPower -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {u v a b : ℝ} {p : ℕ}

set_option maxHeartbeats 800000 in
lemma square_sum (ha : 7.6 ≤ a) (hb : 11.5 ≤ b) (hab : a ≤ b) :
    (∑ d ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, Λ d / d) ≤ b-a+1.9 := by
  have hy : 65536 ≤ ⌊exp b⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    push_cast
    linarith only [hb,log_two_lt_d9]
  have hx : 1024 ≤ ⌊exp a⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (1024:ℝ) = 2^10 by norm_num,log_pow]
    push_cast
    linarith only [ha,log_two_lt_d9]
  have hsub := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := mangoldtMoment_lower (show 0 < ⌊exp a⌋₊ by omega)
  have h₂ := mangoldtMoment_upper hy
  have h₃ : log ⌊exp b⌋₊ ≤ b := (log_le_iff_le_exp
    (by exact_mod_cast (show 0 < ⌊exp b⌋₊ by omega))).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ : a - 0.1 ≤ log ⌊exp a⌋₊ := by
    have h₀ : (1024:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast hx
    have h := log_le_sub_one_of_pos (show 0 < exp a/(⌊exp a⌋₊:ℝ) by
      exact div_pos (exp_pos _) (by linarith))
    rw [log_div (exp_pos _).ne' (by linarith),log_exp] at h
    have hh : exp a/(⌊exp a⌋₊:ℝ) ≤ 1.1 :=
      (div_le_iff₀ (by linarith : (0:ℝ)<⌊exp a⌋₊)).mpr (by linarith [Nat.lt_floor_add_one (exp a)])
    linarith only [hh,h]
  have hd : Ioc 0 ⌊exp b⌋₊ \ Ioc 0 ⌊exp a⌋₊ = Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    ext n; simp only [mem_sdiff,mem_Ioc]; omega
  rw [← hd,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hsub)]
  unfold mangoldtMoment at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 800000 in
lemma cube_le (hu : 0 < u) (hp : p.Prime) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) / log (↑(p^(k+3):ℕ):ℝ) ≤ cube u p k / 3 := by
  have hl := hu.trans h
  have he : 3*log p ≤ log (↑(p^(k+3):ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (log_natCast_nonneg p)]
  have hpn := hp.pos
  have hs : 0 < √(↑(p^(k+3):ℕ):ℝ) := by positivity
  rw [cube,ite_eq_left h,Powers.error]
  split
  · rw [zero_div]; positivity
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  field_simp
  linarith only [he]

set_option maxHeartbeats 800000 in
private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k

set_option maxHeartbeats 800000 in
lemma power_cost_fine (hu : 15.2 ≤ u) (hv₀ : 23 ≤ v) (hv : u ≤ v) (hv' : v ≤ 1.58*u) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n / log n else 0) ≤
      0.527 := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d / u else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then cube u p k / 3 else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d / u :=
    div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by linarith)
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
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d / u else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
      exact div_le_div_of_nonneg_left (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hp'.le) (by linarith) (by rw [Nat.cast_pow] at hlog'; exact hlog'.le)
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
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ 0.415 := by
    apply le_trans (sum_delta I (fun d => Λ d/d/u) (fun d => d^2) hsq)
    rw [← sum_div,div_le_iff₀ (by linarith : 0 < u)]
    linarith only [square_sum (by linarith : 7.6 ≤ u/2) (by linarith : 11.5 ≤ v/2)
      (by linarith),hu,hv']
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.112 := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (hp : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then cube u p k /3 else 0)
          ≤ fee p /3 := by
      apply le_trans (sum_delta _ (fun k => cube u p k /3) (fun k => p^(k+3))
        (fun k => div_nonneg (cube_pos _ _ _) (by norm_num)))
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (cube_fee hu (mem_filter.mp hp).2) (by norm_num)
    apply le_trans (sum_le_sum hj)
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    have hsub : Powers.bases M ⊆ range (M+1) := fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hp).1).2)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => fee_pos p)).trans
      ((fee_sum _).trans (by norm_num))
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroEuler -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real Finset Filter Shift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
variable {q : ℕ} {x : ℝ}

open Lower (telescope major_finite)
lemma log_frac (hx : 0 < x) :
    log x * exp (-1.83*log x) ≤ 1.115 * (1/(x*√x)) := by
  have h₀ : log x ≤ 1.115 * exp (0.33*log x) := by
    have hh := mul_le_mul_of_nonneg_right exp_one_gt_d9.le (exp_pos (0.33*log x-1)).le
    rw [← exp_add,show 1+(0.33*log x-1) = 0.33*log x by ring] at hh
    linarith only [hh,add_one_le_exp (0.33*log x-1),exp_pos (0.33*log x-1)]
  have he : exp (-1.5*log x) = 1/(x*√x) := by
    apply Real.log_injOn_pos (show exp (-1.5*log x) ∈ Set.Ioi 0 from exp_pos _) (show 0 < 1/(x*√x) by positivity)
    change log (exp (-1.5*log x)) = log (1/(x*√x))
    rw [log_exp,
      log_div one_ne_zero (by positivity),log_one,log_mul hx.ne' (by positivity),log_sqrt hx.le]
    ring
  have h := mul_le_mul_of_nonneg_right h₀ (exp_pos (-1.83*log x)).le
  rwa [mul_assoc (1.115:ℝ),← exp_add,show 0.33*log x + -1.83*log x = -1.5*log x by ring,he] at h

variable (χ : DirichletCharacter ℂ q) (t : ℝ)

lemma small (n : ℕ) (hn : n < 10) :
    ‖term χ 1.83 t n‖ ≤ 1.46 * major n := by
  by_cases he : n = 0
  · subst n; simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero he
  have h : exp (0.17 * log n) ≤ 1.46 := by
    apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1.46)
    rw [← exp_nat_mul,show ↑(100:ℕ)*(0.17*log n) = ↑(17:ℕ)*log n by push_cast; ring,exp_nat_mul,exp_log hn']
    refine le_trans (pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ 9 by exact_mod_cast (show n ≤ 9 by omega)) 17) ?_
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_two χ t n) (by norm_num : (0:ℝ) ≤ 1.46))
  rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le,
    show -1.83*log n = 0.17*log n + -2*log n by ring,exp_add,mul_left_comm (1.46:ℝ)]
  gcongr

lemma large (n : ℕ) (hn : 1 < n) :
    ‖term χ 1.83 t n‖ ≤ 2.23/√((n:ℝ)-1)-2.23/√(n:ℝ) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hl : 0 < (n:ℝ)-1 := by linarith
  have h := telescope hl
  rw [sub_add_cancel] at h
  rw [term,weighted,norm_mul,norm_mul,phase_norm,mul_one,SmoothingLimit.smoothlimit_gm_coefficient,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left vonMangoldt_nonneg
    (χ.norm_le_one _)).trans vonMangoldt_le_log) (exp_pos _).le).trans ?_
  refine (log_frac (by linarith : 0 < (n:ℝ))).trans ?_
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem euler_lower : ‖euler χ 1.83 t‖ ≤ 1.474 := by
  have hs := term_sum χ (by norm_num : (1:ℝ)<1.83) t
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum.tendsto_sum_nat ?_)
  have hi (m : ℕ) (hm : 10 ≤ m) :
      (∑ n ∈ range m, ‖term χ 1.83 t n‖) + 2.23/√(↑(m-1:ℕ):ℝ) ≤ 1.474 := by
    induction m,hm using Nat.le_induction with
    | base =>
      have h := sum_le_sum (s:=range 10) (fun n hn => small χ t n (mem_range.mp hn))
      rw [← mul_sum] at h
      norm_num [show √(9:ℝ) = 3 by norm_num]
      linarith only [h,Lower.major_finite]
    | succ m hm ih =>
      have hx := large χ t m (by omega)
      rw [sum_range_succ,Nat.succ_sub_one]
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ih
      linarith only [ih,hx]
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m hm)

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerHeight -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset Filter DirichletPoisson SmoothingLimit
open scoped Topology Classical
open Shift
variable {a t s A : ℝ} {q : ℕ}
theorem radial_step {x t : ℝ} (hx : 1.9 ≤ x) (ht : 0 ≤ t) :
    radial (x+2) t - radial x t ≤ x/(x^2+t^2) + localLoss x t := by
  have hx0 : 0 < x := by linarith
  let D := x^2+t^2
  let r := ((x+2)^2+t^2)/D
  have hD : 0 < D := by unfold D; positivity
  have hr : 1 ≤ r := (one_le_div hD).mpr (by unfold D; linarith)
  have he : radial (x+2) t - radial x t = log r / 4 := by
    unfold radial r D
    rw [log_div (by positivity) (by positivity)]
    ring
  have er : r-1 = 4*(x+1)/D := by unfold r D; field_simp; ring
  rw [he,localLoss]
  split
  · rename_i h
    have h₁ := log_le_sub_one_of_pos (by linarith : 0 < r)
    rw [er] at h₁
    have ht' := hx0.trans h
    have h₂ : 1/D ≤ 1/t^2 := one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
    change log r / 4 ≤ x / D + _
    linarith [show 4*(x+1)/D = 4*(x/D + 1/D) by ring]
  rename_i h
  have htx : t^2 ≤ x^2 := pow_le_pow_left₀ ht (not_lt.mp h) _
  have h₁ : x+1 ≤ √r*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ r)]
    unfold r D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htx (by positivity : 0 ≤ 2*x+1),sq_nonneg x]
  have h₂ := log_sinh hr
  rw [er] at h₂
  rw [add_zero]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √r)
  change log r / 4 * √r ≤ x/D * √r
  have h₃ := div_le_div_of_nonneg_right h₁ hD.le
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem loss_bound {a t : ℝ} (ha : 1.9 ≤ a) (ht : a < t) :
    radial a t + 1/(1.9*t) ≤ log (a+1.3+t)/2 := by
  let r := (a+1.3+t)^2/(a^2+t^2)
  have ha0 : 0 < a := by linarith
  have ht0 := ha0.trans ht
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < a^2+t^2)).mpr (by nlinarith)
  have hl : 4/(1.9*t) ≤ 2*(r-1)/(r+1) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 1.9*t) (by linarith : 0 < r+1)]
    unfold r
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg t),show 0 ≤ a*t by positivity,
      show a^2 ≤ t^2 by nlinarith,show 5.2*a + 1.989*t + 3.38 ≤ 4.16*t^2 + 0.94*a*t by nlinarith [mul_le_mul_of_nonneg_right ha ht0.le],ht0]
  have h := hl.trans (log_lower hr)
  unfold r at h
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  unfold radial
  rw [show 1/(1.9*t) = (4/(1.9*t))/4 by ring]
  linarith

theorem loss_total (ha : 1.9 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    radial a t + ∑ j ∈ range n, localLoss (a+2*j) t ≤ log (a+1.3+t)/2 := by
  by_cases h : a < t
  · have hp := show 0 < t by linarith
    refine le_trans (add_le_add le_rfl ?_) (loss_bound ha h)
    unfold localLoss
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs : ((range n).filter fun j : ℕ => a+2*j < t) ⊆ range ⌊t/1.9⌋₊ := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      apply mem_range.mpr
      exact Nat.le_floor (by push_cast; rw [le_div_iff₀ (by norm_num)]; linarith [Nat.cast_nonneg (α:=ℝ) j] : (↑(j+1:ℕ):ℝ) ≤ t/1.9)
    have hc := card_le_card hs
    rw [card_range] at hc
    have h' := (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity : 0 ≤ t/1.9))
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1/t^2)).trans_eq ?_
    field_simp
  have he (j : ℕ) : ¬ a + 2*j < t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  simp only [localLoss,ite_eq_right (he _),sum_const_zero,add_zero,radial]
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (by positivity : 0 < a^2+t^2)
    (by nlinarith : a^2+t^2 ≤ (a+1.3+t)^2)
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem smooth_lower (ha : 1.9 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    log (a+2*n)/2 - log (a+1.3+t)/2 ≤
      ∑ j ∈ range n, (a+2*j)/((a+2*j)^2+t^2) := by
  have h := sum_le_sum (s:=range n) (fun j _ => radial_step
    (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 1.9 ≤ a+2*j) ht)
  have h' : ∀ j : ℕ, a+2*j+2 = a+2*(↑(j+1:ℕ):ℝ) := by intro j; push_cast; ring
  simp_rw [h'] at h
  rw [sum_range_sub (fun j : ℕ => radial (a+2*j) t),Nat.cast_zero,mul_zero, add_zero,sum_add_distrib] at h
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (show 0 < (a+2*n)^2 by positivity)
    (le_add_of_nonneg_right (sq_nonneg t))
  rw [log_pow] at hh
  norm_num at hh
  have he := loss_total ha ht n
  unfold radial at h he
  linarith only [h,he,hh]

theorem correction (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hs : 1.9 ≤ s)
    (hA : s ≤ A) (t : ℝ) :
    log A / 2 - log (s+2.3+|t|)/2 ≤ ∑' j, (trivialTerm χ s (A+2) t j).re := by
  have hs0 : 0 < s := by linarith
  have hA0 : 0 < A := by linarith
  have hκ : 0 ≤ parity χ ∧ parity χ ≤ 1 := by unfold parity; split <;> norm_num
  let a := s+parity χ
  have ha : 1.9 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have ht' : Summable (fun j => (trivialTerm χ s (A+2) t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by linarith : 1 < s) (by linarith : s ≤ A+2) t)
  have ht := ht'.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => (A-a)/(a+2*n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => a+2*n) atTop atTop :=
      tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop htop
  have bound (n : ℕ) : log A/2 - log (s+2.3+|t|)/2 ≤
      (∑ j ∈ range n, (trivialTerm χ s (A+2) t j).re) + (A-a)/(a+2*n)/2 := by
    have h₀ := smooth_lower ha (abs_nonneg t) n
    have h₁ := harmonic_upper hA0 n
    have h₂ := sum_le_sum (s:=range n) (fun j _ => trivial_lower (s:=s) hq χ hA0 t j)
    rw [sum_sub_distrib] at h₂
    have h₃ := log_le_log (by positivity : 0 < a+1.3+|t|)
      (show a+1.3+|t| ≤ s+2.3+|t| by unfold a; linarith)
    have h₄ := log_le_sub_one_of_pos (by positivity : 0 < (A+2*n)/(a+2*n))
    rw [log_div (by positivity) (by positivity),show (A+2*n)/(a+2*n)-1 = (A-a)/(a+2*n)
      by field_simp; ring] at h₄
    change (∑ j ∈ range n, (a+2*j)/((a+2*j)^2+|t|^2)) - _ ≤ _ at h₂
    linarith only [h₀,h₁,h₂,h₃,h₄]
  simpa using ge_of_tendsto (ht.add (hlim.div_const 2)) (Eventually.of_forall bound)

variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem mass_bound (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    {s : ℝ} (hs : 1.9 ≤ s) (t : ℝ) :
    mass χ (s-1/2) t ≤ (log q-log (2*π))/2 + log (s+2.3+|t|)/2 + ‖euler χ s t‖ := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (euler_limit χ t)
  have hm := (center_limit hp t).add he
  change Tendsto _ _ (𝓝 ((log q-log (2*π))/2 + (0:ℂ).re)) at hm
  rw [Complex.zero_re,add_zero] at hm
  apply ge_of_tendsto ((hm.add_const (log (s+2.3+|t|)/2)).add_const ‖euler χ s t‖)
  filter_upwards [eventually_ge_atTop s] with A hA
  have h := mass_difference hq hp grh (by linarith : 1<s) (by linarith : s ≤ A+2) t
  simp only [Function.comp_apply]
  linarith only [h,correction hq χ hs hA t,mass_compare hp (by linarith : 1≤A) t,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ s t))]

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerMass -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real SmoothingLimit
open Shift (term weighted euler term_sum sum_two mass log_pi)
variable {q : ℕ} {s L A B : ℝ}

theorem euler_large (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 58.5 ≤ s) :
    ‖euler χ s t‖ ≤ 0.03 := by
  have he (n : ℕ) : ‖term χ s t n‖ ≤ 0.03 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-((s-2))*log x) ≤ 0.03 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [add_one_le_exp ((s-2)*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-s*log x) ≤ 0.03 * (‖_‖ * exp (-2*log x))
    rw [show -s*log x = -(s-2)*log x + -2*log x by ring,exp_add,mul_left_comm (0.03:ℝ)]
    gcongr
  have h := term_sum χ (by linarith : (1:ℝ)<s) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]

theorem mass_pair [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (grh : smoothlimit_grh) (t : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ 0.34) (ha' : A ≤ 0.66)
    (hl : 58.5 ≤ L) (hl' : L ≤ 70) :
    A*mass χ 1.4 t + B*mass χ L t ≤ (A+B)/2 * log ((q:ℝ)*(4+|t|)) + 0.432 := by
  have h₁ := mass_bound hq hp grh (by norm_num : (1.9:ℝ) ≤ 1.9) t
  have h₂ := mass_bound hq hp grh (by linarith : (1.9:ℝ) ≤ L+1/2) t
  rw [show (1.9:ℝ)-1/2 = 1.4 by norm_num] at h₁
  rw [add_sub_cancel_right] at h₂
  have he := log_le_log (by linarith [abs_nonneg t] : (0:ℝ)<L+1/2+2.3+|t|)
    (show L+1/2+2.3+|t| ≤ 1.14*2^4*(4+|t|) by linarith [abs_nonneg t])
  have hf := log_le_log (by positivity : (0:ℝ)<1.9+2.3+|t|)
    (show 1.9+2.3+|t| ≤ 1.05*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at he
  rw [log_mul (by positivity) (by positivity)] at hf
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  have hm : mass χ 1.4 t ≤ (log q+log (4+|t|))/2 + 0.355 := by
    linarith only [h₁,log_pi,euler_lower χ t,hf,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)]
  have hn : mass χ L t ≤ (log q+log (4+|t|))/2 + 0.58 := by
    linarith only [h₂,he,log_pi,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.14),euler_large χ t (by linarith : 58.5 ≤ L+1/2)]
  linarith only [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hn hb,hb',ha']

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerWindow -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real SmoothingLimit
open Shift (density density_sum K)

structure Price (u v M α β L : ℝ) : Prop where
  ratio : log (v/u) ≤ M
  low : 0.41 ≤ M
  alpha : 1.4*M+1.75*(2/u)^2 ≤ α
  beta : 0 ≤ β
  upper : β ≤ 0.34
  cap : α ≤ 0.66
  shape : Shape L (2/u) (1.327*α) β

variable {M α β L : ℝ}

theorem Price.nonneg {u v : ℝ} (h : Price u v M α β L) : 0 ≤ α := by
  linarith only [h.low,h.alpha,sq_nonneg (2/u)]

theorem window_domination {u A B v : ℝ} (hu : 15.2 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (h : Price u v M α β L) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      α*K 1.4 τ ρ + β*K L τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have hb : 2/u ≤ 0.132 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 128.17*(2/u) := by
    field_simp
    linarith
  simpa only [K,sq_abs] using domination (abs_nonneg _) h.low (by positivity)
    hb h.alpha h.beta h.shape (h₀.trans h.ratio) h₁ (h₂.trans hc)

theorem critical {u A B v : ℝ} (hu : 15.2 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.432 := by
  classical
  have hα := h.nonneg
  obtain ⟨hl,hl',_,_⟩ := h.shape.bounds (by exact div_nonneg (by norm_num) (by linarith)) h.beta
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<1.4) τ).mul_left α
  have h₂ := (density_sum hp (by linarith : 0<L) τ).mul_left β
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      α*density χ 1.4 τ z + β*density χ L τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm α,
      mul_left_comm β,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB h τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ hα h.beta h.upper h.cap hl hl'

theorem window {u A B v : ℝ} (hu : 15.2 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.434 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Middle.trivial_bound (by linarith : 15 ≤ u) huA hAB hBv (by linarith) τ χ)
    (critical hu hA hAB hB hv h τ hq grh hp)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end

/- SpectralChen.Reflection.GlobalOrderedLower -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d : ℕ} {D M α β L J B₁ : ℝ}

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
theorem weighted_supported_fine (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      (if c.lo < log n then Powers.error n / log n else 0) := by
  by_cases hn' : c.lo < log n
  swap
  · rw [ite_eq_right hn']
    have h' := c.weighted_supported hu h χ τ n
    rwa [ite_eq_right hn',zero_div] at h'
  rw [ite_eq_left hn']
  by_cases hp : n.Prime
  · simp only [c.weighted_prime hu h χ τ hp,sub_self,norm_zero,Powers.error,
      ite_eq_left hp,zero_div,le_refl]
  have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hz := (c.G_bounds (log n)).1
  have hh : 0 < max c.lo (log n) := hu.trans_le (le_max_left _ _)
  rw [ite_eq_right (fun he => hp he.1),sub_zero,Powers.error,ite_eq_right hp]
  by_cases hn : n = 0
  · subst n
    simp [weighted,smoothlimit_gm_coefficient]
  rw [c.weighted_eq h χ τ (Nat.pos_of_ne_zero hn),norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hΛ,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Fourier.mellin_norm]
  have hw : c.G (log n) / max c.lo (log n) ≤ 1 / log n :=
    div_le_div₀ (by norm_num) (c.G_bounds _).2 (hu.trans hn') (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) hw (by positivity) hΛ) (by positivity)).trans_eq ?_
  ring

theorem weighted_lower_error (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U) (hv₀ : 23 ≤ c.hi)
    (hv : c.hi ≤ 1.58*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.527 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported_fine hl h χ τ n)).trans ?_)
  exact Lower.power_cost_fine hu hv₀ hh hv

theorem lower_T5 (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Lower.window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) (by linarith) hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_lower_error hu h hv₀ hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj hlog]))

theorem lower_F1 (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    (hd : d ∣ P D) (hc : N.Coprime d) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.F1_modulus hn hz hD hY hd hc (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (c.lower_T5 g hh hu h hv₀ hv hp hj hb d)

theorem lower_packet (g : GRH) (hh : c.h = 1/64) (hu : 15.2 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 23 ≤ c.hi) (hv : c.hi ≤ 1.58*c.lo) (hp : Lower.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.961 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    {A : Finset ℕ} (ha : A ⊆ active N D) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
      3*c.b / (2*√(N:ℝ)*V N c.z) *
        ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.packet_bound hn hz hD hY ha (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (fun d _ => c.lower_T5 g hh hu h hv₀ hv hp hj hb d) a

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddleWindow -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real SmoothingLimit
open Shift (density density_sum K)

structure Price (u v M α β L : ℝ) : Prop where
  ratio : log (v/u) ≤ M
  low : 0.45 ≤ M
  alpha : 1.5*M+1.5*(2/u)^2 ≤ α
  beta : 0 ≤ β
  upper : β ≤ 0.24
  shape : Shape L (2/u) (1.46*α) β

variable {M α β L : ℝ}

theorem Price.nonneg {u v : ℝ} (h : Price u v M α β L) : 0 ≤ α := by
  linarith only [h.low,h.alpha,sq_nonneg (2/u)]

theorem window_domination {u A B v : ℝ} (hu : 19 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (h : Price u v M α β L) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      α*K (3/2) τ ρ + β*K L τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have hb : 2/u ≤ 0.106 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 128.14*(2/u) := by
    field_simp
    linarith
  simpa only [K,sq_abs] using domination (abs_nonneg _) h.low (by positivity)
    hb h.alpha h.beta h.shape (h₀.trans h.ratio) h₁ (h₂.trans hc)

theorem critical {u A B v : ℝ} (hu : 19 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.21 := by
  classical
  have hα := h.nonneg
  obtain ⟨hl,hl',_,_⟩ := h.shape.bounds (by exact div_nonneg (by norm_num) (by linarith)) h.beta
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<3/2) τ).mul_left α
  have h₂ := (density_sum hp (by linarith : 0<L) τ).mul_left β
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      α*density χ (3/2) τ z + β*density χ L τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm α,
      mul_left_comm β,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB h τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ hα h.beta h.upper hl hl'

theorem window {u A B v : ℝ} (hu : 19 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.212 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound (by linarith : 15 ≤ u) huA hAB hBv (by linarith) τ χ)
    (critical hu hA hAB hB hv h τ hq grh hp)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Middle
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddle -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d : ℕ} {D M α β L J B₁ : ℝ}

theorem weighted_middle_error (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi)
    (hv : c.hi ≤ 1.7*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.75 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  exact Middle.power_cost hu hv₀ hh hv

theorem middle_T5 (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Middle.window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_middle_error hu h hv₀ hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj hlog]))

theorem middle_F1 (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    (hd : d ∣ P D) (hc : N.Coprime d) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      3*c.b/(2*√(N:ℝ)*V N c.z) * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.F1_modulus hn hz hD hY hd hc (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (c.middle_T5 g hh hu h hv₀ hv hp hj hb d)

theorem middle_packet (g : GRH) (hh : c.h = 1/64) (hu : 19 ≤ c.lo) (h : c.Y ≤ c.U)
    (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.7*c.lo) (hp : Middle.Price c.lo c.hi M α β L)
    (hj : (α+β)/2 ≤ J) (hb : 0.962 ≤ B₁)
    (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp c.lo)
    {A : Finset ℕ} (ha : A ⊆ active N D) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
      3*c.b / (2*√(N:ℝ)*V N c.z) *
        ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J :=
  c.packet_bound hn hz hD hY ha (by linarith [hp.nonneg,hp.beta]) (by linarith)
    (fun d _ => c.middle_T5 g hh hu h hv₀ hv hp hj hb d) a

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddlePrice -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Real SignedReflection.Targets

namespace Middle
variable {u v : ℝ}

theorem ratio_le {a M : ℝ} (hu : 0 < u) (hv₀ : 0 < v) (hv : v ≤ a*u)
    (h : a^3/4 - 1 + 2*0.693147181 ≤ 3*M) : log (v/u) ≤ M := by
  have hv' := (div_le_iff₀ hu).mpr hv
  have ha : 0 < a := (div_pos hv₀ hu).trans_le hv'
  refine (log_le_log (by positivity) hv').trans ?_
  have h' := log_le_sub_one_of_pos (by positivity : 0 < a^3/2^2)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h'
  push_cast at h'
  linarith only [h',h,log_two_lt_d9]

theorem price08 (hu : 23.4 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.605*u) :
    Price u v 0.4734 0.726 0.166 88 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/23.4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inr ⟨rfl,by linarith only [h],by linarith only [h]⟩

theorem price07 (hu : 21.92 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.597*u) :
    Price u v 0.4682 0.715 0.188 78 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/21.92 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inl ⟨rfl,by linarith only [h],by linarith only [h]⟩

theorem price06 (hu : 19.79 ≤ u) (hv₀ : 24 ≤ v) (hv : v ≤ 1.599*u) :
    Price u v 0.4695 0.720 0.210 78 := by
  have h₀ : 0 < u := by linarith
  have h : 2/u ≤ 2/19.79 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  refine ⟨ratio_le h₀ (by linarith) hv (by norm_num),by norm_num,?_,by norm_num,by norm_num,?_⟩
  · linarith only [pow_le_pow_left₀ (by positivity) h 2]
  exact Or.inl ⟨rfl,by linarith only [h],by linarith only [h]⟩

end Middle

namespace Cell
variable (c : Cell)

theorem T5_S08 (g : GRH) (hh : c.h = 1/64) (hu : 23.4 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.605*c.lo) (d : ℕ) :
    c.T5 d 0.446 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price08 hu hv₀ hv) (by norm_num) le_rfl d

theorem T5_S07 (g : GRH) (hh : c.h = 1/64) (hu : 21.92 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.597*c.lo) (d : ℕ) :
    c.T5 d 0.4515 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price07 hu hv₀ hv) (by norm_num) le_rfl d

theorem T5_S06 (g : GRH) (hh : c.h = 1/64) (hu : 19.79 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv₀ : 24 ≤ c.hi) (hv : c.hi ≤ 1.599*c.lo) (d : ℕ) :
    c.T5 d 0.465 0.962 :=
  c.middle_T5 g hh (by linarith) h hv₀ (by linarith)
    (Middle.price06 hu hv₀ hv) (by norm_num) le_rfl d

end Cell
end SpectralChen.Intervals.Rows.Ordered
end
end

/- SpectralChen.Reflection.GlobalOrderedArchGamma -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds
open PoissonMassBound PrimitiveQuadraticBound SignedReflection.Targets
open scoped Classical
variable {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}

theorem gamma_243 :
    ((Complex.digamma ((243:ℂ)/200)).re-log π)/2 ≤ -0.680 := by
  have h := (digamma_bounds (by norm_num : (0:ℝ)<243/200)).2
  have he := gamma_even
  unfold archBound at he
  rw [show (2.43:ℝ)/6.28=(243/200)/3.14 by norm_num,log_div (by norm_num) (by norm_num)] at he
  push_cast at h
  linarith only [h,he,log_le_log (by norm_num : (0:ℝ)<3.14) (by linarith [pi_gt_d20] : 3.14 ≤ π)]

def fee (χ : DirichletCharacter ℂ f) : ℝ :=
  -0.5635-0.1165*(χ (-1)).re + 0.325 - saving χ

theorem fee_le (χ : DirichletCharacter ℂ f) : fee χ ≤ 0 := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm (χ (-1))).trans (χ.norm_le_one _))).1
  unfold fee
  linarith only [h,saving_nonneg χ]

theorem fee_lower (χ : DirichletCharacter ℂ f) : -1.005 ≤ fee χ := by
  have h := (Complex.re_le_norm (χ (-1))).trans (χ.norm_le_one _)
  unfold fee
  linarith only [h,saving_le χ]

theorem marked_mass (g : GRH) (hf : f ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ (193/100) ≤ log f / 2 + fee χ := by
  have h := poisson_identity hf hp g.complete (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at h
  push_cast at h
  rw [eulerprice_logDeriv_completed χ (by norm_num [Complex.div_re]), Complex.add_re] at h
  have hf' := congrArg Complex.re (GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ)
    (z := (243/100:ℂ)) (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num [Complex.div_re])))
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hf'
  unfold fee
  rcases χ.even_or_odd with he|ho
  · rw [ite_eq_left he,add_zero,show ((243:ℂ)/100)/2=243/200 by norm_num] at hf'
    rw [show χ (-1)=1 from he,Complex.one_re]
    linarith only [h,hf',gamma_243,logderiv χ]
  rw [ite_eq_right ho.not_even,show ((243:ℂ)/100+1)/2=343/200 by norm_num] at hf'
  rw [show χ (-1)= -1 from ho,Complex.neg_re,Complex.one_re]
  linarith only [h,hf',digamma_gammaFee_odd,logderiv χ]

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end
