import Conjectures.Goldbach.ZwsAllSpectral.High102P05

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09.Adjust
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item Scene tr paid lower claim cost limitCost scene_of_shape scene_win Adequate adjusted reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
def zP (z : OpeningGroup) := TSharp.zP z (height z)
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) &&
  z.valid && z.certificate && (zP z).verified false &&
  accept (zP z) false (depth z) L && accept z true (depth z) R
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (r.minus (zP z)) (r.debit (zP z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && Near.shape z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (it.1.one (zP z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r z && Near.shape z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (job (zP z) false).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((job (zP z) false).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (job (zP z) false).Point i x) (hq : (job z true).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (job (zP z) false).Point ((job (zP z) false).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : (zP z).verified false = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end SignedReflection.Reciprocal.S09.Adjust
namespace SpectralChen
namespace Intervals.Rows.Ordered
namespace Shift
namespace Fifth
section
open Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open SmoothingLimit
def u (x : ℝ) := x ^ (-1.2:ℝ)
def v (x : ℝ) := Real.log x * u x
def w (n : ℕ) := vonMangoldt n * u n
def sigma : ℂ := (↑(1.2:ℝ):ℂ)
def l (n : ℕ) := Complex.log (n:ℂ)
def m (n : ℕ) : ℂ := vonMangoldt n
lemma pos : 1 < sigma.re := by norm_num [sigma]
lemma u_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u x := Real.rpow_nonneg hx _
lemma w_nonneg (n : ℕ) : 0 ≤ w n := mul_nonneg vonMangoldt_nonneg (u_nonneg (by positivity))
lemma factor (f : ℕ → ℂ) (n : ℕ) :
    LSeries.term f sigma n = f n * (u n:ℂ) := by
  rw [LSeries.term_of_ne_zero' (by norm_num [sigma] : sigma ≠ 0),u,
    Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,
    div_eq_mul_inv,sigma]
lemma l_term (n : ℕ) : LSeries.term l sigma n = (v n:ℂ) := by
  rw [factor,l,v,Complex.ofReal_mul,Complex.natCast_log]
lemma u_term (n : ℕ) : LSeries.term 1 sigma n = (u n:ℂ) := by
  rw [factor,Pi.one_apply,one_mul]
lemma w_term (n : ℕ) : LSeries.term m sigma n = (w n:ℂ) := by
  rw [factor,m,w,Complex.ofReal_mul]
lemma m_sum : LSeriesSummable m sigma :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt pos
lemma o_sum : LSeriesSummable 1 sigma := LSeriesSummable_one_iff.mpr pos
lemma v_sum : Summable (fun n : ℕ => v n) := by
  have h := m_sum.convolution o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeriesSummable at h
  rw [funext l_term] at h
  exact Complex.summable_ofReal.mp h
lemma u_sum : Summable (fun n : ℕ => u n) := by
  have h := o_sum
  unfold LSeriesSummable at h
  rw [funext u_term] at h
  exact Complex.summable_ofReal.mp h
lemma w_sum : Summable w := by
  have h := m_sum
  unfold LSeriesSummable at h
  rw [funext w_term] at h
  exact Complex.summable_ofReal.mp h
theorem coeff_exact :
    (∑' n, w n)*(∑' n : ℕ, u n) = ∑' n : ℕ, v n := by
  have h := LSeries_convolution' m_sum o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeries at h
  simp_rw [l_term,u_term,w_term] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_tsum,Complex.ofReal_tsum]
  exact h.symm
set_option maxHeartbeats 5000000 in
theorem euler_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.2 t‖ ≤ ∑' n, w n := by
  have h := term_sum χ (by norm_num : (1:ℝ)<1.2) t
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun n => ?_) w_sum)
  rw [euler_norm]
  change ‖LSeries.term (smoothlimit_gm_coefficient χ) sigma n‖ ≤ w n
  rw [factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u_nonneg (by positivity)),
    smoothlimit_gm_coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,w]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (u_nonneg (by positivity))
end
section
open Real Filter Finset MeasureTheory
lemma negpow_bounds {x l h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hl : l^5*x ≤ 1) (hu : 1 ≤ h^5*x) :
    l ≤ x ^ (-0.2:ℝ) ∧ x ^ (-0.2:ℝ) ≤ h := by
  have h4 : (x ^ (-0.2:ℝ))^5 = 1/x := by
    rw [←rpow_mul_natCast hx.le,show (-0.2:ℝ)*(↑(5:ℕ):ℝ) = -1 by norm_num,
      rpow_neg_one,one_div]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [h4,le_div_iff₀ hx]
    exact hl
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) hh
    rw [h4,div_le_iff₀ hx]
    exact hu
lemma u_scale {x : ℝ} (hx : 0 < x) : u x * x = x ^ (-0.2:ℝ) := by
  rw [u,← rpow_add_one hx.ne']
  norm_num
lemma u_two : 0.435 ≤ u 2 ∧ u 2 ≤ 0.436 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ) ≤ 0.872)
    (l:=0.87) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u_three : 0.267 ≤ u 3 ∧ u 3 ≤ 0.268 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ) ≤ 0.803)
    (l:=0.801) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
set_option maxHeartbeats 5000000 in
theorem zeta_lower : 5.49 ≤ ∑' n : ℕ, u n := by
  have hdown : AntitoneOn u (Set.Ici (↑(4:ℕ):ℝ)) := by
    intro x hx y hy hxy
    exact rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<(↑(4:ℕ):ℝ)).trans_le hx)
      hxy (by norm_num)
  have htail := AntitoneOn.integral_le_tsum_comp_add 4 hdown u_sum
    (fun x hx => u_nonneg ((by norm_num : (0:ℝ)<(↑(4:ℕ):ℝ)).trans hx).le)
  have hi : (∫ x in Set.Ioi (↑(4:ℕ):ℝ), u x) = 5 * (4:ℝ) ^ (-0.2:ℝ) := by
    rw [show u = fun x => x ^ (-1.2:ℝ) from rfl,
      integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
    ring
  rw [hi] at htail
  have hd := (negpow_bounds (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ) ≤ 1)
    (l:=0.7578) (by norm_num) (by norm_num)).1
  rw [← u_sum.sum_add_tsum_nat_add 4]
  have h0 : 0 ≤ u 0 := u_nonneg (by norm_num)
  have h1 : u 1 = 1 := by simp [u]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h0,h1,u_two.1,u_three.1,htail,hd]
end
section
open Real Filter MeasureTheory Finset
def anti (x : ℝ) := -(25 + 5*log x) * x ^ (-0.2:ℝ)
set_option maxHeartbeats 5000000 in
lemma v_down : AntitoneOn v (Set.Ici 3) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hx
  have hy0 := hx0.trans_le hxy
  have hl : 1 ≤ log x :=
    (show (1:ℝ) ≤ log 3 by linarith only [log_three_gt_d9]).trans (log_le_log (by norm_num) hx)
  have h := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne'] at h
  have hr : 0 ≤ y/x-1 := sub_nonneg.mpr ((one_le_div hx0).mpr hxy)
  have hk : log y ≤ log x * (y/x) := by
    linarith only [h,mul_le_mul_of_nonneg_right hl hr]
  have hv : u y * y ≤ u x * x := by
    rw [u_scale hy0,u_scale hx0]
    exact rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
  have hs : y/x*u y ≤ u x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx0,mul_comm]
    exact hv
  refine (mul_le_mul_of_nonneg_right hk (u_nonneg hy0.le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by linarith)
lemma anti_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt anti (v x) x := by
  have h₁ := (((hasDerivAt_log hx.ne').const_mul 5).const_add 25).neg
  have h₂ := hasDerivAt_rpow_const (p := -0.2) (Or.inl hx.ne')
  unfold anti
  convert h₁.mul h₂ using 1
  change log x * u x = _
  rw [show (-0.2:ℝ)-1 = -1.2 by norm_num,←u_scale hx]
  simp only [Pi.neg_apply]
  unfold u
  field_simp
  ring
set_option maxHeartbeats 5000000 in
lemma integral_tail (n : ℕ) :
    (∫ x in (3:ℝ)..3+n, v x) ≤ 24.4915 := by
  have hh : (3:ℝ) ≤ 3 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hv := v_down.mono (show Set.Icc (3:ℝ) (3+n) ⊆ Set.Ici 3 from fun _ h => h.1)
  have hi : IntervalIntegrable v volume 3 (3+n) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hh (by norm_num)).mpr
    exact hv.integrableOn_isCompact isCompact_Icc
  have hd : ∀ x ∈ Set.uIcc (3:ℝ) (3+n), HasDerivAt anti (v x) x := by
    rw [Set.uIcc_of_le hh]
    exact fun _ h => anti_deriv ((by norm_num : (0:ℝ)<3).trans_le h.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have he : anti (3+n) ≤ 0 := by
    have hl : 0 ≤ log (3+n) := log_nonneg ((by norm_num : (1:ℝ)≤3).trans hh)
    rw [anti,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have ht := (negpow_bounds (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ) ≤ 0.803)
    (l:=0.801) (by norm_num) (by norm_num)).2
  have hs := mul_le_mul (show 25 + 5*log 3 ≤ 30.5 by linarith only [log_three_lt_d9]) ht
    (by positivity) (by norm_num)
  rw [show anti 3 = -(25+5*log 3)*(3:ℝ)^(-0.2:ℝ) from rfl]
  linarith only [he,hs]
set_option maxHeartbeats 5000000 in
theorem log_upper : (∑' n : ℕ, v n) ≤ 25.1 := by
  have htail : (∑' n : ℕ, v (↑(n+4:ℕ):ℝ)) ≤ 24.4915 := by
    refine le_of_tendsto (((summable_nat_add_iff 4).2 v_sum).hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun n => ?_)
    have hv := v_down.mono (show Set.Icc (3:ℝ) (3+n) ⊆ Set.Ici 3 from fun _ h => h.1)
    have hb := hv.sum_le_integral.trans (integral_tail n)
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl (fun i _ => congrArg v (by push_cast;ring))
  have h₂ : v 2 ≤ 0.7*0.436 :=
    mul_le_mul (by linarith only [log_two_lt_d9]) u_two.2 (u_nonneg (by norm_num)) (by norm_num)
  have h₃ : v 3 ≤ 1.1*0.268 :=
    mul_le_mul (by linarith only [log_three_lt_d9]) u_three.2 (u_nonneg (by norm_num)) (by norm_num)
  have h₀ : v 0 = 0 := by simp [v]
  have h₁ : v 1 = 0 := by simp [v]
  rw [← v_sum.sum_add_tsum_nat_add 4]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h₀,h₁,h₂,h₃,htail]
end
end Fifth
namespace Quarter
section
open Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open SmoothingLimit
def u (x : ℝ) := x ^ (-1.25:ℝ)
def v (x : ℝ) := Real.log x * u x
def w (n : ℕ) := vonMangoldt n * u n
def sigma : ℂ := (↑(1.25:ℝ):ℂ)
def l (n : ℕ) := Complex.log (n:ℂ)
def m (n : ℕ) : ℂ := vonMangoldt n
lemma pos : 1 < sigma.re := by norm_num [sigma]
lemma u_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u x := Real.rpow_nonneg hx _
lemma w_nonneg (n : ℕ) : 0 ≤ w n := mul_nonneg vonMangoldt_nonneg (u_nonneg (by positivity))
lemma factor (f : ℕ → ℂ) (n : ℕ) :
    LSeries.term f sigma n = f n * (u n:ℂ) := by
  rw [LSeries.term_of_ne_zero' (by norm_num [sigma] : sigma ≠ 0),u,
    Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,
    div_eq_mul_inv,sigma]
lemma l_term (n : ℕ) : LSeries.term l sigma n = (v n:ℂ) := by
  rw [factor,l,v,Complex.ofReal_mul,Complex.natCast_log]
lemma u_term (n : ℕ) : LSeries.term 1 sigma n = (u n:ℂ) := by
  rw [factor,Pi.one_apply,one_mul]
lemma w_term (n : ℕ) : LSeries.term m sigma n = (w n:ℂ) := by
  rw [factor,m,w,Complex.ofReal_mul]
lemma m_sum : LSeriesSummable m sigma :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt pos
lemma o_sum : LSeriesSummable 1 sigma := LSeriesSummable_one_iff.mpr pos
lemma v_sum : Summable (fun n : ℕ => v n) := by
  have h := m_sum.convolution o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeriesSummable at h
  rw [funext l_term] at h
  exact Complex.summable_ofReal.mp h
lemma u_sum : Summable (fun n : ℕ => u n) := by
  have h := o_sum
  unfold LSeriesSummable at h
  rw [funext u_term] at h
  exact Complex.summable_ofReal.mp h
lemma w_sum : Summable w := by
  have h := m_sum
  unfold LSeriesSummable at h
  rw [funext w_term] at h
  exact Complex.summable_ofReal.mp h
theorem coeff_exact :
    (∑' n, w n)*(∑' n : ℕ, u n) = ∑' n : ℕ, v n := by
  have h := LSeries_convolution' m_sum o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeries at h
  simp_rw [l_term,u_term,w_term] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_tsum,Complex.ofReal_tsum]
  exact h.symm
set_option maxHeartbeats 5000000 in
theorem euler_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.25 t‖ ≤ ∑' n, w n := by
  have h := term_sum χ (by norm_num : (1:ℝ)<1.25) t
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun n => ?_) w_sum)
  rw [euler_norm]
  change ‖LSeries.term (smoothlimit_gm_coefficient χ) sigma n‖ ≤ w n
  rw [factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u_nonneg (by positivity)),
    smoothlimit_gm_coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,w]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (u_nonneg (by positivity))
end
section
open Real Filter Finset MeasureTheory
lemma negpow_bounds {x l h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hl : l^4*x ≤ 1) (hu : 1 ≤ h^4*x) :
    l ≤ x ^ (-0.25:ℝ) ∧ x ^ (-0.25:ℝ) ≤ h := by
  have h4 : (x ^ (-0.25:ℝ))^4 = 1/x := by
    rw [←rpow_mul_natCast hx.le,show (-0.25:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      rpow_neg_one,one_div]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [h4,le_div_iff₀ hx]
    exact hl
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hh
    rw [h4,div_le_iff₀ hx]
    exact hu
lemma u_scale {x : ℝ} (hx : 0 < x) : u x * x = x ^ (-0.25:ℝ) := by
  rw [u,← rpow_add_one hx.ne']
  norm_num
lemma u_two : 0.42 ≤ u 2 ∧ u 2 ≤ 0.421 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ) ≤ 0.842)
    (l:=0.84) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u_three : 0.253 ≤ u 3 ∧ u 3 ≤ 0.254 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ) ≤ 0.76)
    (l:=0.759) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
set_option maxHeartbeats 5000000 in
theorem zeta_lower : 4.5 ≤ ∑' n : ℕ, u n := by
  have hdown : AntitoneOn u (Set.Ici (↑(4:ℕ):ℝ)) := by
    intro x hx y hy hxy
    exact rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<(↑(4:ℕ):ℝ)).trans_le hx)
      hxy (by norm_num)
  have htail := AntitoneOn.integral_le_tsum_comp_add 4 hdown u_sum
    (fun x hx => u_nonneg ((by norm_num : (0:ℝ)<(↑(4:ℕ):ℝ)).trans hx).le)
  have hi : (∫ x in Set.Ioi (↑(4:ℕ):ℝ), u x) = 4 * (4:ℝ) ^ (-0.25:ℝ) := by
    rw [show u = fun x => x ^ (-1.25:ℝ) from rfl,
      integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
    ring
  rw [hi] at htail
  have hd := (negpow_bounds (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ) ≤ 1)
    (l:=0.707) (by norm_num) (by norm_num)).1
  rw [← u_sum.sum_add_tsum_nat_add 4]
  have h0 : 0 ≤ u 0 := u_nonneg (by norm_num)
  have h1 : u 1 = 1 := by simp [u]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h0,h1,u_two.1,u_three.1,htail,hd]
end
section
open Real Filter MeasureTheory Finset
def anti (x : ℝ) := -(16 + 4*log x) * x ^ (-0.25:ℝ)
set_option maxHeartbeats 5000000 in
lemma v_down : AntitoneOn v (Set.Ici 3) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hx
  have hy0 := hx0.trans_le hxy
  have hl : 1 ≤ log x :=
    (show (1:ℝ) ≤ log 3 by linarith only [log_three_gt_d9]).trans (log_le_log (by norm_num) hx)
  have h := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne'] at h
  have hr : 0 ≤ y/x-1 := sub_nonneg.mpr ((one_le_div hx0).mpr hxy)
  have hk : log y ≤ log x * (y/x) := by
    linarith only [h,mul_le_mul_of_nonneg_right hl hr]
  have hv : u y * y ≤ u x * x := by
    rw [u_scale hy0,u_scale hx0]
    exact rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
  have hs : y/x*u y ≤ u x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx0,mul_comm]
    exact hv
  refine (mul_le_mul_of_nonneg_right hk (u_nonneg hy0.le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by linarith)
lemma anti_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt anti (v x) x := by
  have h₁ := (((hasDerivAt_log hx.ne').const_mul 4).const_add 16).neg
  have h₂ := hasDerivAt_rpow_const (p := -0.25) (Or.inl hx.ne')
  unfold anti
  convert h₁.mul h₂ using 1
  change log x * u x = _
  rw [show (-0.25:ℝ)-1 = -1.25 by norm_num,←u_scale hx]
  simp only [Pi.neg_apply]
  unfold u
  field_simp
  ring
set_option maxHeartbeats 5000000 in
lemma integral_tail (n : ℕ) :
    (∫ x in (3:ℝ)..3+n, v x) ≤ 15.504 := by
  have hh : (3:ℝ) ≤ 3 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hv := v_down.mono (show Set.Icc (3:ℝ) (3+n) ⊆ Set.Ici 3 from fun _ h => h.1)
  have hi : IntervalIntegrable v volume 3 (3+n) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hh (by norm_num)).mpr
    exact hv.integrableOn_isCompact isCompact_Icc
  have hd : ∀ x ∈ Set.uIcc (3:ℝ) (3+n), HasDerivAt anti (v x) x := by
    rw [Set.uIcc_of_le hh]
    exact fun _ h => anti_deriv ((by norm_num : (0:ℝ)<3).trans_le h.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have he : anti (3+n) ≤ 0 := by
    have hl : 0 ≤ log (3+n) := log_nonneg ((by norm_num : (1:ℝ)≤3).trans hh)
    rw [anti,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have ht := (negpow_bounds (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ) ≤ 0.76)
    (l:=0.759) (by norm_num) (by norm_num)).2
  have hs := mul_le_mul (show 16 + 4*log 3 ≤ 20.4 by linarith only [log_three_lt_d9]) ht
    (by positivity) (by norm_num)
  rw [show anti 3 = -(16+4*log 3)*(3:ℝ)^(-0.25:ℝ) from rfl]
  linarith only [he,hs]
set_option maxHeartbeats 5000000 in
theorem log_upper : (∑' n : ℕ, v n) ≤ 16.1 := by
  have htail : (∑' n : ℕ, v (↑(n+4:ℕ):ℝ)) ≤ 15.504 := by
    refine le_of_tendsto (((summable_nat_add_iff 4).2 v_sum).hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun n => ?_)
    have hv := v_down.mono (show Set.Icc (3:ℝ) (3+n) ⊆ Set.Ici 3 from fun _ h => h.1)
    have hb := hv.sum_le_integral.trans (integral_tail n)
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl (fun i _ => congrArg v (by push_cast;ring))
  have h₂ : v 2 ≤ 0.7*0.421 :=
    mul_le_mul (by linarith only [log_two_lt_d9]) u_two.2 (u_nonneg (by norm_num)) (by norm_num)
  have h₃ : v 3 ≤ 1.1*0.254 :=
    mul_le_mul (by linarith only [log_three_lt_d9]) u_three.2 (u_nonneg (by norm_num)) (by norm_num)
  have h₀ : v 0 = 0 := by simp [v]
  have h₁ : v 1 = 0 := by simp [v]
  rw [← v_sum.sum_add_tsum_nat_add 4]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h₀,h₁,h₂,h₃,htail]
end
end Quarter
section
open Real Filter Finset SmoothingLimit DirichletPoisson
open scoped Topology Classical
variable {q : ℕ}
lemma radial_fifth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y = x + 0.8) (t : ℝ) :
    -(0.10 / (x*y)) ≤ x/(x^2+t^2)-y/(y^2+t^2) := by
  rw [←neg_div]
  field_simp
  have h₁ := sq_nonneg (t^2-3*x*y)
  have h₂ := mul_nonneg (sq_nonneg (x-y)) (sq_nonneg t)
  rw [hyx] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
set_option maxHeartbeats 5000000 in
lemma term_fifth (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) (j : ℕ) :
    -(0.10 / (1.2+2*(j:ℝ))^2) ≤ (trivialTerm χ 1.2 2 t j).re := by
  have hκ : 0 ≤ parity χ := by unfold parity; split <;> norm_num
  have he : GoldbachR581.dirichletTrivialZero χ j = -((parity χ + 2*(j:ℝ):ℝ):ℂ) := by
    by_cases h : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero,hq,h,parity,add_comm]
  have hi (p : ℝ) :
      (((p:ℂ)-atHeight t (GoldbachR581.dirichletTrivialZero χ j))⁻¹).re =
      (p+parity χ+2*j)/((p+parity χ+2*j)^2+t^2) := by
    rw [Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,height_re,height_im,he]
    simp [pow_two,div_eq_mul_inv]
    ring
  rw [trivialTerm,poisson_kernel,Complex.sub_re,hi,hi]
  refine le_trans ?_ (radial_fifth (by positivity) (by positivity) (by ring) t)
  apply neg_le_neg
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
set_option maxHeartbeats 5000000 in
lemma sum_fifth (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -0.12 ≤ ∑' j, (trivialTerm χ 1.2 2 t j).re := by
  have hs : Summable (fun j => (trivialTerm χ 1.2 2 t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by norm_num : (1:ℝ)<1.2) (by norm_num : (1.2:ℝ)≤2) t)
  have part (n : ℕ) : -0.12 + 0.05/(1.2+2*(n:ℝ)) ≤
      ∑ j ∈ range (n+1), (trivialTerm χ 1.2 2 t j).re := by
    induction n with
    | zero =>
      have h := term_fifth hq χ t 0
      norm_num at h ⊢
      linarith only [h]
    | succ n ih =>
      have hstep (x : ℝ) (hx : 0 < x) :
          0.05/(x+2) ≤ 0.05/x - 0.10/(x+2)^2 := by
        field_simp
        linarith only [hx]
      have h := term_fifth hq χ t (n+1)
      rw [sum_range_succ]
      push_cast at h ⊢
      rw [show 1.2+2*((n:ℝ)+1) = 1.2+2*n+2 by ring] at h ⊢
      linarith only [h,ih,hstep (1.2+2*n) (by positivity)]
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (part m)
variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem height_shift_fifth (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 0.7 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + ‖euler χ 1.2 t‖ - 0.79 := by
  have h := mass_difference hq hp grh (by norm_num : (1:ℝ)<1.2)
    (by norm_num : (1.2:ℝ) ≤ 2) t
  rw [show (1.2:ℝ)-1/2=0.7 by norm_num] at h
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq₀.ne' (by positivity)]
  linarith only [h,height_signed_two hq hp grh t,sum_fifth hq χ t,log_pi,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ 1.2 t))]
end
section
open Real SmoothingLimit
section
theorem euler_fifth {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.2 t‖ ≤ 4.58 := by
  have hp : 0 ≤ ∑' n, Fifth.w n := tsum_nonneg Fifth.w_nonneg
  have h := mul_le_mul_of_nonneg_left Fifth.zeta_lower hp
  rw [Fifth.coeff_exact] at h
  linarith only [Fifth.euler_bound χ t,h,Fifth.log_upper]
variable {q : ℕ} {s : ℝ}
set_option maxHeartbeats 5000000 in
theorem euler_atleast_54 (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 54 ≤ s) :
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
variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem mass_fifth (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 0.7 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 3.79 := by
  linarith only [height_shift_fifth hq hp grh t,euler_fifth χ t]
set_option maxHeartbeats 5000000 in
theorem mass_at_54 (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 54 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 0.51 := by
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 54.5) t
  rw [show (54.5:ℝ)-1/2 = 54 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<54.5+2+|t|)
    (show 54.5+2+|t| ≤ (2:ℝ)^4*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₂,he,log_pi,log_two_lt_d9,euler_atleast_54 χ t (by norm_num : (54:ℝ)≤54.5)]
theorem tight_low_mass_pair (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (τ : ℝ) :
    0.424*mass χ 0.7 τ + 0.152*mass χ 54 τ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.685 := by
  linarith only [mass_fifth hq hp grh τ,mass_at_54 hq hp grh τ]
end
section
set_option maxHeartbeats 5000000 in
theorem tight_low_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.594)
    (h₁ : r*w ≤ 0.05587) (h₂ : r^2*w ≤ 7.155) :
    w ≤ 0.424*(0.7/(0.7^2+r^2)) + 0.152*(54/(54^2+r^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc (0.152:ℝ)]
  have hs : 0 < 0.7^2+r^2 := by positivity
  have hl : 0 < 54^2+r^2 := by positivity
  by_cases h : r ≤ 5.1
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)
    rcases le_total r 0.095 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he),he]
  have h₃ : 0.291 ≤ r^2*(0.424*0.7/(0.7^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  rcases le_total r 128 with he|he
  · refine (show r^2*w ≤ 0.05587*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((show 0.05587*r ≤ 0.291 + r^2*(0.152*54/(54^2+r^2)) from ?_).trans
        (add_le_add_left h₃ _))
    rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hl]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (r-10.7)),
      sq_nonneg (0.304044*r-3.4812597)]
  refine h₂.trans ((show (7.155:ℝ) ≤ 0.291+6.9 by norm_num).trans
    (add_le_add h₃ ?_))
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith
set_option maxHeartbeats 5000000 in
theorem tight_low_domination {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.424*K 0.7 τ ρ + 0.152*K 54 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.594 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.81^7/2^6)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.05587 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 7.155 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tight_low_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
end
section
theorem euler_quarter {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.25 t‖ ≤ 3.58 := by
  have hp : 0 ≤ ∑' n, Quarter.w n := tsum_nonneg Quarter.w_nonneg
  have h := mul_le_mul_of_nonneg_left Quarter.zeta_lower hp
  rw [Quarter.coeff_exact] at h
  linarith only [Quarter.euler_bound χ t,h,Quarter.log_upper]
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
theorem mass_quarter_strong (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 0.75 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 2.77 := by
  linarith only [height_shift_quarter hq hp grh t,euler_quarter χ t]
end
end
end Shift
section
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
set_option maxHeartbeats 5000000 in
theorem tight_low_critical {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.685 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<0.7) τ).mul_left 0.424
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<54) τ).mul_left 0.152
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.424*density χ (0.7) τ z + 0.152*density χ 54 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm (0.424:ℝ),
      mul_left_comm (0.152:ℝ),← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (tight_low_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact tight_low_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tight_low_window {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.686 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound hu huA hAB hBv hv τ χ)
    (tight_low_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell) {q : ℕ}
set_option maxHeartbeats 5000000 in
theorem tight_low_power (hu : 35.8 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.477 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  have he := SignedReflection.Reciprocal.power_cost_fine hu hh
  change (∑ n ∈ range (⌊exp c.hi⌋₊+1), if c.lo < log n then Powers.error n else 0) ≤ _
  linarith only [he,hu,hv]
set_option maxHeartbeats 5000000 in
theorem tight_low_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tight_low_window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.tight_low_power hu h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
end Cell
end
end Intervals.Rows.Ordered
namespace Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real
set_option maxHeartbeats 5000000 in
private theorem product_lower13 {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]
set_option maxHeartbeats 5000000 in
theorem omitted_product13 {m : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hz : 13 ≤ Z) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (17*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    0.999961 ≤ ∏ p ∈ S, (1-g p) := by
  have hsub : S ⊆ m.primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 hm.ne'
  have hd : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun t : ℕ => t) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcnt : exp (S.card * Z) ≤ exp (17 * Z) := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le) (fun p h => (hp p h).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hb
  have hcard := le_of_mul_le_mul_right (exp_le_exp.mp hcnt) (by linarith : 0 < Z)
  have hex : 439998 + 1 ≤ exp Z := by
    have he : exp Grid.stop = 439999 := exp_log (by norm_num)
    exact (show (439998:ℝ)+1 ≤ 439999 by norm_num).trans
      (he.symm.trans_le (exp_le_exp.mpr (Grid.stop_bounds.2.trans hz)))
  exact le_trans (by linarith only [hcard])
    (product_lower13 (r:=439998) (by norm_num) (fun p h => hex.trans (hp p h).2.2.le))
set_option maxHeartbeats 5000000 in
theorem reflected_survival13 {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 13 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.00004 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hm : 0.999961 ≤ ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hq' : a.1 ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    have hN : 0 < N := by omega
    have hn : (N:ℝ) ≤ exp c.b := (log_le_iff_le_exp (by positivity)).mp hl
    have hh : (a.1:ℝ) ≤ exp (c.b-2*c.Y) := (Nat.cast_le.mpr hq').trans
      (Nat.floor_le (exp_pos _).le)
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (17*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product13 hz (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hmul : 1 ≤ 1.00004 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]
end Resolvent.Finite
end SpectralChen
namespace ChenTent
namespace Core
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
theorem inc (i : ℕ) (hL : 150 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem delta (hL : 150 ≤ L) (i : ℕ) :
    rate i * (log (edge L (i+1)/(0.089*L)) - log (edge L i/(0.089*L))) ≤ charge i := by
  have h0 : 0 < L := by linarith
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two]
set_option maxHeartbeats 5000000 in
lemma box (hL : 150 ≤ L) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    unit L q ≤ rate i * (1/(q:ℝ)) := by
  have hn : num i ≤ 999 := by unfold num; omega
  have hn' : num (i+1) ≤ 1000 := by unfold num; omega
  have h0 : 0 < L := by linarith
  have h₁ : 0 < L/3 := by linarith
  have hx : (num (i+1):ℝ) ≤ 1000 := by exact_mod_cast hn'
  have hq : log q ≤ L/3 := by
    unfold edge at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx h0.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - L/3)/(L/3) ≤ (↑(2000-num i:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub (show num i ≤ 2000 by omega),Nat.cast_ofNat,div_le_div_iff₀ h₁ (by norm_num)]
    unfold B
    unfold edge at hl
    linarith only [hl]
  have hp : 0 < (B L q - L/3)/(L/3) := div_pos (by unfold B; linarith) h₁
  have hg : log ((B L q - L/3)/(L/3)) ≤ (logval 1000 (2000-num i):ℝ)/D := by
    apply (log_le_log hp ht).trans
    simpa using logval_bound (a:=1000) (b:=2000-num i) (by decide) (by omega)
  have hd : (1:ℝ)/1000000000 ≤ (up D 1000000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=1000000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 1000000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (ChenTent.Medium.raw i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/1000000000) * 3000 ≤
      rate i * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [rate,←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ rate i := div_nonneg (Nat.cast_nonneg _) D_pos.le
  unfold unit
  rw [←div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
end Core
namespace Late.Core
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
set_option maxHeartbeats 5000000 in
lemma theta_flex_nat (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 48 ≤ u) (hN : log N ≤ 12*u) :
    0.999999 * exp u ≤ thetaN N (exp u) ∧ thetaN N (exp u) ≤ 1.000001 * exp u := by
  have he : (10:ℝ)^10 ≤ exp (48/2) := calc
    _ ≤ (2.7:ℝ)^24 := by norm_num
    _ ≤ (exp 1)^24 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(24:ℕ)*1) := (exp_nat_mul 1 24).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 48 ≤ 0.00000001 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00000025 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete N hn.ne' (exp u)
  have h₆ : 48 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,hN,exp_pos u]
lemma theta_flex (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 48 ≤ u) (hN : log N ≤ 12*u) (hx : exp u ≤ x) :
    0.999999 * x ≤ thetaN N x ∧ thetaN N x ≤ 1.000001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_flex_nat g N hn (hu.trans hlog) (by linarith)
set_option maxHeartbeats 5000000 in
theorem poly_flex (g : GRH) (m s : ℝ) (hy : exp 48 ≤ y) (hw : y ≤ w)
    (hR : w ≤ R) (hs : ∀ t ∈ Set.Icc y w, |slope R m s t| ≤ 3*b) :
    (∑ p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊, poly R m s p * thetaWeight 1 p)
      ≤ poly R m s w * thetaN 1 w - poly R m s y * thetaN 1 y +
        (errArea R m s b w - errArea R m s b y) := by
  have hy' := (exp_pos _).trans_le hy
  have hR' := (hy'.trans_le hw).trans_le hR
  have hc : ContinuousOn (slope R m s) (Set.Icc y w) := by unfold slope; fun_prop
  have hd : deriv (poly R m s) = slope R m s := funext fun t => (poly_deriv R m s t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy'.le hw
    (f := poly R m s) (fun t _ => (poly_deriv R m s t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope R m s t * thetaN 1 t) (Set.Icc y w) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy'.le hc.integrableOn_Icc
  have hj : (∫ t in Set.Ioc y w, -(slope R m s t * thetaN 1 t)) ≤
      errArea R m s b w - errArea R m s b y := by
    refine integral_le_diff (V := fun t => -slope R m s t*t+0.000003*b*R)
      hw hi.neg (by unfold slope; fun_prop) (fun t _ => errArea_deriv R m s b t) ?_
    intro t ht
    have hθ := theta_flex g 1 (by decide) (le_refl (48:ℝ)) (by norm_num)
      (hy.trans ht.1)
    have h₁ : |thetaN 1 t-t| ≤ 0.000001*R := abs_le.mpr (by
      constructor <;> linarith only [ht.2,hR,hθ.1,hθ.2])
    have h₂ := hs t ht
    have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)
    rw [← abs_mul] at h₃
    linarith only [(abs_le.mp h₃).1]
  rw [integral_neg] at hj
  rw [he]
  unfold thetaN at hj ⊢
  linarith only [hj]
set_option maxHeartbeats 5000000 in
theorem slab_flex (g : GRH) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp 50 ≤ R) :
    slab R b ≤ 2*b^3 + 0.000006*b^2*R := by
  have he : 4*exp 48 ≤ R := by
    refine le_trans ?_ hR
    have h₀ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have h₁ := mul_le_mul h₀ h₀ (by norm_num) (exp_pos _).le
    rw [← exp_add] at h₁
    exact (show 4*exp 48 ≤ exp (1+1)*exp 48 by
      linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos 48).le]).trans_eq
      (by rw [← exp_add]; norm_num)
  have h₁ := poly_flex (R:=R) (b:=b) (y:=R-3*b) (w:=R-2*b) g (3*b) (-1)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have h₂ := poly_flex (R:=R) (b:=b) (y:=R-2*b) (w:=R-b) g b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold poly errArea
  ring
end Late.Core
end ChenTent
namespace SignedReflection.Reciprocal.S09
namespace Ratio
open Real Targets Finset Clock SpectralChen.Intervals.Rows.Ordered SpectralChen.Resolvent
section
variable {x y z : ℝ} {t : ℕ}
def gap (x y : ℝ) := (Ioc ⌊exp x⌋₊ ⌊exp y⌋₊).filter Nat.Prime
lemma gap_mem {p : ℕ} : p ∈ gap x y ↔
    (exp x < (p:ℝ) ∧ (p:ℝ) ≤ exp y) ∧ p.Prime := by
  rw [gap,mem_filter,mem_Ioc,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le]
lemma gap_ge (hx : 13 ≤ x) (p : ℕ) (hp : p ∈ gap x y) : 3 ≤ p := by
  exact_mod_cast (show (3:ℝ) ≤ p by linarith only [(gap_mem.mp hp).1.1,hx,add_one_le_exp x])
set_option maxHeartbeats 5000000 in
lemma quotient (hx : 13 ≤ x) (hxy : x ≤ y) :
    v (P y ++ seven) = W (gap x y) * v (P x ++ seven) := by
  have hu : 9.875 ≤ x := by linarith
  let s := (P x ++ seven).toFinset
  let u := (P y ++ seven).toFinset
  have hs (p : ℕ) : p ∈ s ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp x :=
    List.mem_toFinset.trans (Grid.mem_P_seven hu)
  have hu' (p : ℕ) : p ∈ u ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp y :=
    List.mem_toFinset.trans (Grid.mem_P_seven (hu.trans hxy))
  have hsub : s ⊆ u := by
    intro p hp
    obtain ⟨a,b,c⟩ := (hs _).mp hp
    exact (hu' _).mpr ⟨a,b,c.trans (exp_le_exp.mpr hxy)⟩
  have hd : gap x y = u \ s := by
    ext p
    rw [mem_sdiff,hs,hu']
    constructor
    · intro hp
      obtain ⟨⟨a,b⟩,c⟩ := gap_mem.mp hp
      exact ⟨⟨c,gap_ge hx _ hp,b⟩,fun h => a.not_ge h.2.2⟩
    rintro ⟨⟨a,b,c⟩,h⟩
    exact gap_mem.mpr ⟨⟨lt_of_not_ge (fun he => h ⟨a,b,he⟩),c⟩,a⟩
  rw [v_eq_W,v_eq_W,hd]
  exact (prod_sdiff hsub (f:=fun p : ℕ => 1-1/((p:ℝ)-1))).symm
def value (x : ℝ) := x*v (P x ++ seven)
lemma value_pos (g : GRH) (hx : 13 ≤ x) : 0 < value x := by
  have hx₀ : 0 < x := by linarith
  exact mul_pos hx₀ ((by positivity : 0 < (0.738:ℝ)/x).trans_le
    (Grid.v_lower g (by linarith)))
lemma log_diff (g : GRH) (hx : 13 ≤ x) (hxy : x ≤ y) :
    log (value y) - log (value x) = log (y/x) + log (W (gap x y)) := by
  have h₁ : 0 < x := by linarith
  have h₂ := h₁.trans_le hxy
  have h₃ : 0 < v (P x ++ seven) := (by positivity : 0 < (0.738:ℝ)/x).trans_le
    (Grid.v_lower g (by linarith))
  have h₄ := W_pos (gap_ge (y:=y) hx)
  rw [value,value,quotient hx hxy,log_mul h₂.ne' (mul_pos h₄ h₃).ne',
    log_mul h₄.ne' h₃.ne',log_mul h₁.ne' h₃.ne',log_div h₂.ne' h₁.ne']
  ring
lemma forward (g : GRH) (hz : 13 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hxy : x ≤ y) :
    log (value y) - log (value x) ≤ budget z t := by
  rw [log_diff g (hz.trans hx) hxy]
  have h := prime_interval g hz ht he hx hy hxy
  have hw := log_W_upper (gap x y) (gap_ge (hz.trans hx))
  unfold gap at hw ⊢
  linarith only [h,hw]
end
section
variable {x y z ε : ℝ} {t : ℕ}
set_option maxHeartbeats 5000000 in
lemma backward (g : GRH) (hy : 17 ≤ y) (hyx : y ≤ x) :
    log (value y) - log (value x) ≤ 0.00031 := by
  have hy' : 13 ≤ y := by linarith
  have hx' := hy'.trans hyx
  have h₀ := log_diff g hy' hyx
  have hv := envelope g (by linarith [start_bounds.2] : start ≤ y) hyx (gap y x)
    (fun p hp => ⟨(gap_mem.mp hp).2,(gap_mem.mp hp).1.1.le,(gap_mem.mp hp).1.2⟩)
  have hs : 4800^2 ≤ exp y := by
    apply (le_sqrt (by positivity : (0:ℝ) ≤ 4800) (exp_pos _).le).mp
    rw [sqrt_exp]
    exact root17.trans (exp_le_exp.mpr (by linarith))
  have h₁ := double_tail (by linarith : 2 < exp y) (exp_le_exp.mpr hyx) (gap y x)
    (fun p hp => ⟨(gap_mem.mp hp).1.1.le,(gap_mem.mp hp).1.2⟩)
  rw [sum_sub_distrib] at h₁
  have h₂ : 0 ≤ 1/(exp x-1) := by
    have h := one_lt_exp_iff.mpr (show 0 < x by linarith)
    exact div_nonneg zero_le_one (by linarith)
  have h₃ : 2/(exp y-2) ≤ 2/(4800^2-2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h₄ := one_div_le_one_div_of_le (by norm_num) hs
  have hx := (decay (by norm_num : (0:ℝ)<4800) (by norm_num) root17 (hy.trans hyx)).1
  obtain ⟨ha,hb⟩ := decay (by norm_num : (0:ℝ)<4800) (by norm_num) root17 hy
  linarith only [h₀,hv,h₁,h₂,h₃,h₄,hx,ha,hb,log_W (gap y x) (gap_ge hy'),
    show 0 ≤ 1/exp x by positivity]
set_option maxHeartbeats 5000000 in
theorem ratio (g : GRH) (hz : 13 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hl : 0.00031 ≤ ε) (hu : budget z t ≤ ε) :
    (1-ε)*value y ≤ value x := by
  have hx₀ := value_pos g (hz.trans hx)
  have hy₀ := value_pos g (show 13 ≤ y by linarith)
  have h : log (value y) - log (value x) ≤ ε := by
    rcases le_total x y with ho|ho
    · exact (forward g hz ht he hx hy ho).trans hu
    · exact (backward g hy ho).trans hl
  refine (mul_le_mul_of_nonneg_right (show 1-ε ≤ exp (-ε) by linarith [add_one_le_exp (-ε)])
    hy₀.le).trans ?_
  rw [←log_le_log_iff (mul_pos (exp_pos _) hy₀) hx₀,
    log_mul (exp_pos _).ne' hy₀.ne',log_exp]
  linarith only [h]
theorem ratio13 (g : GRH) (hx : 13 ≤ x) (hy : 17 ≤ y) :
    (1-0.001751)*value y ≤ value x := by
  refine ratio (t:=660) g le_rfl (by decide) ?_ hx hy (by norm_num) (by norm_num [budget,power_fee])
  simpa only [Nat.cast_ofNat] using root_cert 13 660 (by norm_num)
end
end Ratio
section
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
def scale13 (N : ℕ) (c : Cell) := 1.00004*V N c.z/v (P c.Z ++ seven)
lemma scale13_pos (G : GRH) (c : Cell) (hz : 13 ≤ c.Z) (N : ℕ) :
    1 ≤ scale13 N c := by
  have hc : 9.875 ≤ c.Z := by linarith
  rw [scale13,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
set_option maxHeartbeats 5000000 in
theorem scale_relative (G : GRH) (c : Cell) (hz : 13 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) {a b e : ℝ}
    (hb : 0 ≤ b) (h : a ≤ b * (1-e))
    (h₁ : (1-e)*Ratio.value ξ ≤ Ratio.value c.Z) :
    a*V N c.z/v (P c.Z ++ seven) * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      b*M*c.Z/ξ*(1+A) := by
  have hξ : 0 < ξ := by linarith
  have hv := V_pos N c.z
  have hw := vpos G (by linarith : 9.875 ≤ c.Z)
  have hy := Ratio.value_pos G (by linarith : 13 ≤ ξ)
  have hv' : a*Ratio.value ξ ≤ b*Ratio.value c.Z := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_right h hy.le]
  have hr : a*(v (P ξ ++ seven) / v (P c.Z ++ seven)) ≤ b*c.Z/ξ := by
    rw [Ratio.value,Ratio.value] at hv'
    rw [←mul_div_assoc,div_le_div_iff₀ hw hξ]
    linarith only [hv']
  calc
    _ = (a*(v (P ξ ++ seven) / v (P c.Z ++ seven)))*M*(1+A) := by field_simp
    _ ≤ (b*c.Z/ξ)*M*(1+A) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr hm) (by positivity)
    _ = _ := by ring
theorem scale13_ratio (G : GRH) (c : Cell) (hz : 13 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale13 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.0018*M*c.Z/ξ*(1+A) :=
  scale_relative (a:=1.00004) (b:=1.0018) (e:=0.001751)
    G c hz hx hm ha N (by norm_num) (by norm_num) (Ratio.ratio13 G hz hx)
end
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Core
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, unit L p
def spare (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.089*L)) + 0.00176 - mass L S i
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_pos (g : GRH) (hL : 150 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (i : ℕ) : 0 ≤ spare L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 13 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by
    rw [← start]
    exact monotone_nat_of_le_succ (fun k => inc k hL) (Nat.zero_le _)
  have hh := SignedReflection.Reciprocal.S09.t2_13 g hu hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh]
lemma box_sum (hL : 150 ≤ L) (hi : i < 733) (S : Finset ℕ) :
    target L S (i+1) - target L S i ≤ rate i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using box (q:=q) hL hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
set_option maxHeartbeats 5000000 in
lemma grid_step (g : GRH) (hL : 150 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (k : ℕ) (hk : k ≤ 733) :
    target L S k + rate k * spare L S k ≤
      rate 0 * 0.00176 + ∑ i ∈ range k, charge i := by
  induction k with
  | zero =>
    have he : under L S 0 = ∅ := by
      rw [under,start]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.089 * L ≠ 0 := by linarith
    simp [target,spare,mass,he,start,div_self hh]
  | succ k ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hi) (spare_pos g hL hs (k+1))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hL hi S,delta hL k]
end Core
namespace Late.Core
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
section
variable {a R b y w x u : ℝ} {p : ℕ}
def kappa : ℝ := 1 + 1.4/100
def test (a R : ℝ) (p : ℕ) := kappa * (H a (p/R)*thetaWeight 1 p)
theorem test_zero (ha : Band a) (hR : 0 < R) (h : R ≤ p) : test a R p = 0 := by
  rw [test,end_zero ha hR h,zero_mul,mul_zero]
set_option maxHeartbeats 5000000 in
theorem test_sum (g : GRH) (ha : Band a) {u : ℝ} (hu : 50 ≤ u) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test a R p) ≤ 1.01402/6*R := by
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (theta_slab ha hR S).trans (slab_flex g (mul_pos ha' hR)
      hc ((exp_le_exp.mpr hu).trans h))
    unfold test
    rw [← mul_sum]
    apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
    rw [mul_assoc kappa]
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ kappa by norm_num [kappa])).trans ?_
    unfold kappa
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
      mul_nonneg (sq_nonneg (a*R)) hR.le]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
def A (L : ℝ) := L / 3
theorem large_nat (hL : 150 ≤ log N) : 100000 ≤ N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have hh : 100000 ≤ (N:ℝ) := by
    calc
      _ ≤ (2:ℝ)^17 := by norm_num
      _ ≤ (exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = _ := (exp_nat_mul 1 17).symm
      _ ≤ exp (log N) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log (by positivity)
  exact_mod_cast hh
set_option maxHeartbeats 5000000 in
lemma symmetric (d : Cell) (hv : Band (alpha N)) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hr : r.Prime) (hs : s.Prime) (hrL : 50 ≤ log r) (hsL : 50 ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)) ≤
      test (alpha N) (scale N q r) s + test (alpha N) (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hw : d.G (log r)*d.G (log s)*H (alpha N) x ≤ H (alpha N) x :=
    mul_le_of_le_one_left (H_bounds _ _).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans (d.G_bounds _).2)
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
  have hx₂ : (r:ℝ)/scale N q s = x := by
    rw [scale_eq hn hq hs]
    unfold x
    ring
  rw [test,test,theta_prime hr,theta_prime hs,hx₁,hx₂]
  by_cases hz : H (alpha N) x = 0
  · simp [hz]
  have he : B (log N) q = log r + log s - log x := by
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  have hB : B (log N) q ≤ kappa*(log r + log s) := by
    unfold kappa
    linarith only [log_quarter (H_range hv hz).1,he,hrL,hsL]
  linarith only [mul_le_mul_of_nonneg_right hB (H_bounds (alpha N) x).1]
lemma log_ceiling (hx : 0 < x) (h : x ≤ 0.751) : log x ≤ -0.28 := by
  have ha := log_le_log hx (h.trans (show (0.751:ℝ) ≤ 0.965^8 by norm_num))
  rw [log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  linarith only [ha,log_le_sub_one_of_pos (show (0:ℝ)<0.965 by norm_num)]
lemma log_upper (hx : 0 < x) (h : x ≤ 1.733) : log x ≤ 0.56 := by
  have ha := log_le_log hx (h.trans (show (1.733:ℝ) ≤ 1.035^16 by norm_num))
  rw [log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  linarith only [ha,log_le_sub_one_of_pos (show (0:ℝ)<1.035 by norm_num)]
set_option maxHeartbeats 5000000 in
lemma drop_log {a b : ℝ} (ha : 50 ≤ a) (hb : a ≤ b-0.28)
    (hu : b ≤ 110) (hc : b ≤ 1.733*a) :
    log ((b-0.28)/a) + 1/1000000000 ≤ 0.9955*(log (b/a)+1/1000000000) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have ht : 0 < b-0.28 := by linarith
  have hx := log_upper (div_pos hb' ha') ((div_le_iff₀ ha').mpr hc)
  have hr : (b-0.28)/b ≤ 0.99746 := by
    rw [div_le_iff₀ hb'];linarith only [hu]
  have h₀ := log_le_sub_one_of_pos (div_pos ht hb')
  rw [log_div ht.ne' hb'.ne'] at h₀
  rw [log_div ht.ne' ha'.ne',log_div hb'.ne' ha'.ne']
  rw [log_div hb'.ne' ha'.ne'] at hx
  linarith only [hr,hx,h₀]
end
section
variable {p : ℕ}
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
lemma row_bound (g : GRH) (hn : 0 < N) (hL : 150 ≤ log N) (hU : log N ≤ 190) (hq : q.Prime)
    (hz : 0.089*log N < log q) (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) ≤
      1.0095/6 * ((N:ℝ)/q) *
        (log ((B (log N) q - A (log N))/A (log N)) + 1/1000000000) := by
  let a := A (log N)
  let b := B (log N) q - a
  let T := S.filter fun r : ℕ => log r ≤ b-0.28
  have ha : 50 ≤ a := by unfold a A; linarith
  have hab : a ≤ b := by unfold b B a A; linarith
  have hlow : ∀ s ∈ S, exp a < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hpos : 0 ≤ log (b/a)+1/1000000000 := by
    have hx : 1 ≤ b/a := (one_le_div (by linarith : 0 < a)).mpr hab
    linarith only [log_nonneg hx]
  have hsum : (∑ r ∈ T, 1/(r:ℝ)) ≤ 0.9955*(log (b/a) + 1/1000000000) := by
    by_cases h : a ≤ b-0.28
    · apply le_trans _ (drop_log ha h (by unfold b B a A;linarith) (by unfold b B a A;linarith))
      apply S09.t2_50 g ha h
      intro p hp
      obtain ⟨hp,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hlow p hp).le,
        (log_le_iff_le_exp (by exact_mod_cast (hs p hp).1.pos)).mp h'⟩
    have hu : T = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun p hp hl => h ((hs p hp).2.le.trans hl)
    rw [hu,sum_empty]
    exact mul_nonneg (by norm_num) hpos
  have hdel : (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) =
      ∑ r ∈ T, ∑ s ∈ S, test (alpha N) (scale N q r) s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hr'
    have hor : b-0.28 < log r := lt_of_not_ge (fun h => hr' (mem_filter.mpr ⟨hr,h⟩))
    have h₀ := hq.pos
    have h₁ := (hs r hr).1.pos
    have hX := scale_pos hn hq (hs r hr).1
    apply sum_eq_zero
    intro s hs'
    have h₂ := (hs s hs').1.pos
    unfold test
    have he : H (alpha N) (s / scale N q r) = 0 := by
      by_contra hh
      have hh' := log_ceiling (by positivity) (H_range (band (large_nat hL)) hh).2
      rw [log_div (by positivity) hX.ne',scale,log_div (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)] at hh'
      unfold b B at hor
      linarith only [hor,hh',show a < log s from (hs s hs').2]
    rw [he,zero_mul,mul_zero]
  rw [hdel]
  have hnx : 0 ≤ (N:ℝ)/q := by positivity
  calc
    _ ≤ 1.01402/6*((N:ℝ)/q)*(∑ r ∈ T, 1/(r:ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hp := (hs r (mem_filter.mp hr).1).1
      refine (test_sum g (band (large_nat hL)) ha (scale_pos hn hq hp) S hlow).trans_eq ?_
      unfold scale
      have := hp.pos
      have := hq.pos
      field_simp
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      change _ ≤ 1.0095/6*((N:ℝ)/q)*(log (b/a) + _)
      linarith only [mul_nonneg hnx hpos]
end
end Late.Core
end ChenTent
namespace SignedReflection.Reciprocal.S09
open Real Targets Finset
variable {u v : ℝ}
lemma rt1335 : (788:ℝ) ≤ exp (13.35/2) := by
  have ha : (664:ℝ) ≤ exp (13/2) := by
    simpa only [Nat.cast_ofNat] using Ratio.root_cert 13 664 (by norm_num)
  have hb := add_one_le_exp 0.04375
  have h := mul_le_mul ha (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.04375+1) hb 4)
    (by norm_num) (exp_pos _).le
  rw [← exp_nat_mul,←exp_add] at h
  norm_num at h ⊢
  exact le_trans (by norm_num) h
lemma rt20 : (22000:ℝ) ≤ exp (20/2) := by
  simpa only [Nat.cast_ofNat] using Ratio.root_cert 20 22000 (by norm_num)
theorem t2_1335_20 (g : GRH) (hu : 13.35 ≤ u) (huv : u ≤ v) (hv : 20 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.000868 := by
  have h := t2_thresholds g (by linarith : 13 ≤ u) huv (a:=13.35) (b:=20)
    (by norm_num) (by norm_num) hu hv (by norm_num) (by norm_num) rt1335 rt20 s hs
  exact h.trans (add_le_add le_rfl (by norm_num))
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Core
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Window.Fast (D D_pos)
open scoped Classical
variable {L : ℝ} {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_tilt (g : GRH) (hL : 150 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    {i : ℕ} (hi : 133 ≤ i) : 0.000892 ≤ spare L S i := by
  have hm : Monotone (edge L) := monotone_nat_of_le_succ (fun k => inc k hL)
  have hu : 13.35 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by rw [← start]; exact hm (Nat.zero_le _)
  have ht : 20 ≤ edge L i := by
    refine le_trans ?_ (hm hi)
    norm_num [edge,num]
    linarith
  have hh := SignedReflection.Reciprocal.S09.t2_1335_20 g hu hv ht (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh]
set_option maxHeartbeats 5000000 in
lemma grid_step_tilt (g : GRH) (hL : 150 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    {k : ℕ} (hk : 133 ≤ k) (hk' : k ≤ 733) :
    target L S k + rate k * (spare L S k - 0.000892) ≤
      rate 0 * 0.00176 - rate 133 * 0.000892 + ∑ i ∈ range k, charge i := by
  induction k,hk using Nat.le_induction with
  | base =>
    linarith only [grid_step g hL hs 133 hk']
  | succ k hk ih =>
    have hi : k < 733 := hk'
    have h₀ := mul_le_mul_of_nonneg_right (rates hi)
      (sub_nonneg.mpr (spare_tilt g hL hs (Nat.le_succ_of_le hk)))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hL hi S,delta hL k]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma cost_tilt :
    rate 0 * 0.00176 - rate 133 * 0.000892 + ∑ i ∈ range 733, charge i ≤ 0.56182 := by
  have ht : rate 0 ≤ 0.604 := by
    rw [rate,div_le_iff₀ D_pos]
    have hv : 1000 * (ChenTent.Medium.raw 0:ℝ) ≤ 604 * D := by
      exact_mod_cast (show 1000 * ChenTent.Medium.raw 0 ≤ 604 * D by decide +kernel)
    linarith only [hv]
  have hm : 0.542 ≤ rate 133 := by
    rw [rate,le_div_iff₀ D_pos]
    have hv : 542 * (D:ℝ) ≤ 1000 * ChenTent.Medium.raw 133 := by
      exact_mod_cast (show 542 * D ≤ 1000 * ChenTent.Medium.raw 133 by decide +kernel)
    linarith only [hv]
  have hl : (↑(11386322765947370905698833704519:ℕ):ℝ)/(D:ℝ)^2 ≤ 0.56139 := by norm_num [D]
  have hp := (price_aux _ _ cert.2).trans hl
  linarith only [hp,ht,hm]
set_option maxHeartbeats 5000000 in
theorem grid_tilt (g : GRH) (hL : 150 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, unit L q ≤ 0.56182 := by
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := grid_step_tilt g hL hr (show 133 ≤ 733 by decide) le_rfl
  have h := ((le_add_of_nonneg_right (mul_nonneg (rate_pos _)
    (sub_nonneg.mpr (spare_tilt g hL hr (show 133 ≤ 733 by decide))))).trans hm).trans cost_tilt
  rwa [target,htt] at h
end Core
namespace Late.Core
open ChenTent.Medium (unit)
open ChenTent.Core (grid_tilt)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 150 ≤ log N) (hU : log N ≤ 190)
    (hq : q.Prime) (_hz : 0.089*log N < log q) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (1.0095/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hs₀ : ∀ p ∈ d.long, 50 ≤ log p := fun p hp => by
    have hh := (hs p hp).2
    unfold A at hh
    linarith only [hh,hL]
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      symmetric d (band (large_nat hL)) hn hq hb.le (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound g hn hL hU hq _hz hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem cell_main (g : GRH) (hL : 150 ≤ log N) (hU : log N ≤ 190) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.2836 := by
  have hn : 0 < N := by have := large_nat hL; omega
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  have h₁ := grid_tilt g hL (d.short N) hshort
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (1.0095/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL hU (hshort q hq).1
        (hshort q hq).2.1 (hshort q hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]
end Late.Core
end ChenTent
namespace SpectralChen
namespace Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem core_triple_bound (hn : 4 ≤ N) (hL : 150 ≤ log N)
    (hl : log N ≤ c.b) (hx : ξ ≤ 0.2 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.mid_reflected_reading hc hk
  rw [tReflection_eq] at hmain
  have hD : exp ξ ≤ ((N/4:ℕ):ℝ) := by
    have h₁ : 7 ≤ exp (log N - ξ) := by
      linarith only [hL,hx,add_one_le_exp (log N-ξ)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos ξ).le
    rw [←exp_add,show ξ + (log N - ξ) = log N by ring,exp_log hN] at h₂
    have h₃ : (N:ℝ) ≤ 7*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 7*(N/4) by omega)
    linarith only [h₂,h₃]
  apply (div_le_div_of_nonneg_right (c.tTest hn hl hD hpos ht) (B_pos hn _ _).le).trans
  apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
  change c.tL N F / B .first N c.z ≤ c.tL N F / ((N:ℝ)/6) / V N c.z
  rw [B]
  exact le_of_eq (by ring)
end MidInput
end Resolvent.Finite
namespace Intervals.Rows.Ordered
namespace Shift
open Real SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem tight_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.552)
    (h₁ : r*w ≤ 0.03334) (h₂ : r^2*w ≤ 4.269) :
    w ≤ 0.422*(0.75/(0.75^2+r^2)) + 0.078*(78/(78^2+r^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc (0.078:ℝ)]
  have hs : 0 < 0.75^2+r^2 := by positivity
  have hl : 0 < 78^2+r^2 := by positivity
  by_cases h : r ≤ 8
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)
    rcases le_total r 0.061 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he),he]
  have h₃ : 0.313 ≤ r^2*(0.422*0.75/(0.75^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  rcases le_total r 128 with he|he
  · refine (show r^2*w ≤ 0.03334*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((show 0.03334*r ≤ 0.313 + r^2*(0.078*78/(78^2+r^2)) from ?_).trans
        (add_le_add_left h₃ _))
    rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hl]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (r-18)),
      sq_nonneg (1.85848*r-38.40768)]
  refine h₂.trans ((show (4.269:ℝ) ≤ 0.313+4 by norm_num).trans
    (add_le_add h₃ ?_))
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith
set_option maxHeartbeats 5000000 in
theorem tight_domination {u A B v : ℝ} (hu : 60 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.735*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.422*K 0.75 τ ρ + 0.078*K 78 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.552 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.735^5/2^4)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.03334 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 4.269 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tight_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
end Shift
section
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
theorem tight_mass_pair {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (τ : ℝ) :
    0.422*mass χ 0.75 τ + 0.078*mass χ 78 τ ≤
      0.25*log ((q:ℝ)*(4+|τ|)) + 1.238 := by
  have ha := mass_quarter_strong hq hp grh τ
  have hb := Middle.mass_pair hq hp grh τ (A:=0) (B:=0.24) (L:=78)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
  linarith only [ha,hb]
set_option maxHeartbeats 5000000 in
theorem tight_critical {u A B v : ℝ} (hu : 60 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.735*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.25*log ((q:ℝ)*(4+|τ|)) + 1.238 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<0.75) τ).mul_left 0.422
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<78) τ).mul_left 0.078
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.422*density χ (0.75) τ z + 0.078*density χ 78 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm (0.422:ℝ),
      mul_left_comm (0.078:ℝ),← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (tight_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact tight_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tight_window {u A B v : ℝ} (hu : 60 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.735*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.25*log ((q:ℝ)*(4+|τ|)) + 1.239 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound (by linarith : 35.8 ≤ u) huA hAB hBv (by linarith : v ≤ 1.81*u) τ χ)
    (tight_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell)
set_option maxHeartbeats 5000000 in
theorem tight_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 60 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.735*c.lo) (d : ℕ) :
    c.T5 d 0.25 1.77 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tight_window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.weighted_finite_error (by linarith) h (by linarith) χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
end Cell
end
end Intervals.Rows.Ordered
end SpectralChen
namespace SignedReflection.Reciprocal.S09.Near.Extend236
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨236,250,32,4001,320318523496724,6305039478318696,9062,256,5328730941332315,131112225⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p512:CPX p:=by
 have h:=prep p448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p544:CPX p:=by
 have h:=prep p512 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p559:CPX p:=by
 have h:=prep p544 15
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q768 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q832 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q960:CPX q:=by
 have h:=prep q896 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q992:CPX q:=by
 have h:=prep q960 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1024:CPX q:=by
 have h:=prep q992 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1035:CPX q:=by
 have h:=prep q1024 11
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 18 30208 0x4004780300476030047403004720300470030046e030046c030046a02804680280c660280465020046302804620200460028045f018045e018045d020045b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 712 1188 true block0 :=
  restart p512.ok q960.ok (by decide +kernel)
def block1:=openRows 4 30952 0x480482048047f040047d038047a
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 712 1188 true block1 :=
  restart p512.ok q992.ok (by decide +kernel)
def block2:=openRows 6 31216 0x5804950500c92048048f048048c05004880480485
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 712 1188 true block2 :=
  restart p544.ok q992.ok (by decide +kernel)
def block3:=openRows 4 31680 0x280ca406004a0060049c0580499
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 712 1188 true block3 :=
  restart p544.ok q1024.ok (by decide +kernel)
def table := ((block0 ++ block1) ++ (block2 ++ block3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 712 1188 true table = true :=
  ((b0.join b1).join (b2.join b3)).entire p559.ok q1035.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SignedReflection.Reciprocal.S09.Near.Extend236
end
