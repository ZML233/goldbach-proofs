import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.LiurmtTiltMixedDeficit : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun t : ℝ => if |4*t-2| < 1 then Real.exp (1 - 1/(1-(4*t-2)^2)) else 0
    let z := fun a : (ZMod N)ˣ => 4 * ((a : ZMod N).val : ℝ) / (N:ℝ) - 2
    let v := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val:ℝ) * W (((a : ZMod N).val:ℝ) / (N:ℝ)) else 0
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let A := fun (s : ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((1+s*z a)*v a : ℝ):ℂ) * χ (a : ZMod N)
    let D := ∑ a : (ZMod N)ˣ, (1 - (z a)^2) * (v a)^2
    let C := fun χ : DirichletCharacter ℂ N => (A 1 χ * star (A (-1) χ)).re
    let d := (N.totient : ℝ)
    let B := D - 2/d * ∑ χ ∈ O, C χ
    B = ∑ a : (ZMod N)ˣ, (1+(z a)^2) * v a * v (-a)) := by
  classical
  intro N inst hn he W z v O A D C d B
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
  haveI : Fact (1 < N) := ⟨by omega⟩
  have va (a : (ZMod N)ˣ) : (↑(-a) : ZMod N).val = N - (a:ZMod N).val := by
    haveI : NeZero (a:ZMod N) := ⟨a.ne_zero⟩
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero]
  have zn (a : (ZMod N)ˣ) : z (-a) = -z a := by
    unfold z
    rw [va,Nat.cast_sub (ZMod.val_lt _).le]
    field_simp
    ring
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  let F := fun (s : ℝ) (a : (ZMod N)ˣ) => (1+s*z a)*v a
  have dual (s : ℝ) (a : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * A s χ) = (d : ℂ) * F s a := by
    change (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * ∑ b : (ZMod N)ˣ, (F s b:ℂ) * χ (b:ZMod N)) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ b : (ZMod N)ˣ, (F s b:ℂ) * ∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)
    · simp only [Finset.mul_sum,mul_left_comm]
    · simp only [ort];simp [d,mul_comm]
  have od (s : ℝ) (a : (ZMod N)ˣ) :
      2 * (∑ χ ∈ O, star (χ (a:ZMod N)) * A s χ) = (d : ℂ) * (F s a - (F s (-a):ℂ)) := by
    rw [mul_sub,← dual,← dual,← Finset.sum_sub_distrib,Finset.mul_sum]
    unfold O
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have e : χ ((↑(-a)):ZMod N)=χ (-1)*χ (a:ZMod N) := by rw [←map_mul]; simp
    rw [e]
    rcases χ.even_or_odd with u|u
    · rw [show χ (-1)=1 from u];norm_num
    · rw [show χ (-1)= -1 from u];simp;ring
  have proj (s t : ℝ) :
      2/d * (∑ χ ∈ O, (A s χ * star (A t χ)).re) =
        ∑ a : (ZMod N)ˣ, F t a * (F s a - F s (-a)) := by
    have e : 2 * (∑ χ ∈ O, A s χ * star (A t χ)) =
        (d:ℂ) * (∑ a : (ZMod N)ˣ, (F t a:ℂ) * (F s a - (F s (-a):ℂ))) := by
      change 2 * (∑ χ ∈ O, A s χ * star (∑ a : (ZMod N)ˣ, (F t a:ℂ) * χ (a:ZMod N))) = _
      simp only [star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm (d:ℂ),← od]
      simp only [Finset.mul_sum,Complex.star_def]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    have q := congrArg Complex.re e
    simp only [Complex.re_sum, Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re, Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at q
    rw [div_mul_eq_mul_div,div_eq_iff hd.ne']
    rw [mul_comm _ d]
    simpa only [Complex.mul_re] using q
  unfold B C
  rw [proj 1 (-1)]
  unfold D
  rw [← Finset.sum_sub_distrib]
  let G := fun a => (1-z a)^2 * v a * v (-a)
  have e : (∑ a, G a) = ∑ a, (1+z a ^ 2)*v a*v (-a) := by
    have f := Equiv.sum_comp (Equiv.neg (ZMod N)ˣ) G
    have q : (∑ a, G a) + (∑ a, G (-a)) = 2 * ∑ a, (1+z a ^ 2)*v a*v (-a) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [G,zn,neg_neg]
      ring
    change (∑ a, G (-a)) = _ at f
    linarith
  rw [← e]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [G,F,zn]
  ring
namespace Tilt
noncomputable section
open Finset Filter
open scoped Topology
def W (t : ℝ) := if |4*t-2| < 1 then Real.exp (1 - 1/(1-(4*t-2)^2)) else 0
def F (t : ℝ) := (1+(4*t-2)^2) * (W t)^2
def w (p : ℕ) := if p.Prime then Real.log p else 0
def e (p : ℕ) := w p - 1
def Dis (k : ℕ) := ∑ p ∈ range k, e p
def ratio (a i : ℕ) := (i:ℝ) / ((a:ℝ)+i)
def row (a i : ℕ) := F (ratio a i)
def window (X a : ℕ) := Ico (X+1-a) (2*X+1-a)
def pairs (X : ℕ) (u v : ℕ → ℝ) :=
  ∑ a ∈ range (2*X+1), u a * ∑ i ∈ window X a, row a i * v i
def I := ∫ t in (0:ℝ)..1, F t
lemma wc : ContDiff ℝ 1 W := by
  have eq : W = fun t : ℝ => Real.exp 1 * expNegInvGlue (1-(4*t-2)^2) := by
    funext t
    unfold W expNegInvGlue
    by_cases h : |4*t-2| < 1
    · have h' : (4*t-2)^2 < 1 := by nlinarith [abs_lt.mp h |>.1, abs_lt.mp h |>.2]
      rw [ite_eq_left h,ite_eq_right (by linarith),← Real.exp_add]
      congr 1
      ring
    · have h' : 1 ≤ (4*t-2)^2 := by
        rw [← sq_abs]
        nlinarith [not_lt.mp h]
      rw [ite_eq_right h,ite_eq_left (by linarith),mul_zero]
  rw [eq]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2)))
lemma fc : ContDiff ℝ 1 F :=
  (contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2)).mul (wc.pow 2)
lemma reflect (x : ℝ) : F (1-x) = F x := by
  unfold F W
  rw [show 4*(1-x)-2 = -(4*x-2) by ring,abs_neg,neg_sq]
lemma fz : F 0 = 0 := by norm_num [F,W]
lemma wl (p : ℕ) : 0 ≤ w p := by
  unfold w
  split
  · rename_i h;exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl
lemma prim (n : ℕ) : (∑ p ∈ range (n+1), w p) = Chebyshev.theta n := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast,Finset.sum_filter]
  rw [← Nat.Ico_zero_eq_range,show Ico 0 (n+1) = insert 0 (Ioc 0 n) by ext i;simp,
    sum_insert (by simp)]
  simp [w]
lemma dpnt : Tendsto (fun n : ℕ => Dis (n+1)/(n:ℝ)) atTop (𝓝 0) := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have v : Tendsto (fun n : ℕ => Chebyshev.theta n / n - 1 - 1 / (n:ℝ)) atTop (𝓝 (1-1-0)) := by
    exact (h.sub tendsto_const_nhds).sub tendsto_one_div_atTop_nhds_zero_nat
  norm_num at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Dis,e,sum_sub_distrib,prim,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring
def Lips (K : ℝ) : Prop := ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |F x - F y| ≤ K * |x-y|
lemma ratio_mem (a i : ℕ) : ratio a i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold ratio;positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
lemma rm (a : ℕ) : Monotone (ratio a) := by
  intro i j hij
  unfold ratio
  by_cases h : a+i = 0
  · rw [show i=0 by omega,Nat.cast_zero,zero_div]
    positivity
  have h1 : 0 < (a:ℝ)+i := by exact_mod_cast (by omega : 0 < a+i)
  have h2 : 0 < (a:ℝ)+j := by exact_mod_cast (by omega : 0 < a+j)
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ j by exact_mod_cast hij) (Nat.cast_nonneg (α:=ℝ) a)]
lemma rowcost {R K : ℝ} {X : ℕ} (a : ℕ) (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hz : F 0 = 0) (hl : Lips K) (hd : ∀ n ≤ 2*X+1, |Dis n| ≤ R) :
    |∑ i ∈ window X a, row a i * e i| ≤ 3*K*R := by
  let m := X+1-a
  let n := 2*X+1-a
  have hN : n ≤ 2*X+1 := Nat.sub_le _ _
  change |∑ i ∈ Ico m n, row a i * e i| ≤ _
  by_cases hmn : m < n
  swap
  · rw [Ico_eq_empty_of_le (le_of_not_gt hmn),sum_empty,abs_zero]
    positivity
  have hrow (i : ℕ) : |row a i| ≤ K := by
    have e1 := hl _ (ratio_mem a i) 0 ⟨le_rfl,zero_le_one⟩
    rw [hz,sub_zero,sub_zero,abs_of_nonneg (ratio_mem a i).1] at e1
    exact e1.trans (mul_le_of_le_one_right hk (ratio_mem a i).2)
  have part := Finset.sum_Ico_by_parts (row a) e hmn
  simp only [smul_eq_mul] at part
  rw [part]
  refine (abs_sub _ _).trans ?_
  have h1 : |row a (n-1)*Dis n| ≤ K*R := by
    rw [abs_mul]
    exact mul_le_mul (hrow _) (hd n hN) (abs_nonneg _) hk
  have h2 : |row a m*Dis m| ≤ K*R := by
    rw [abs_mul]
    exact mul_le_mul (hrow _) (hd m (by omega)) (abs_nonneg _) hk
  have h3 : |∑ i ∈ Ico m (n-1), (row a (i+1) - row a i)*Dis (i+1)| ≤ K*R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Ico m (n-1), K * (ratio a (i+1) - ratio a i) * R := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        have eq := hl _ (ratio_mem a (i+1)) _ (ratio_mem a i)
        rw [abs_of_nonneg (sub_nonneg.mpr (rm a (Nat.le_succ i)))] at eq
        exact mul_le_mul eq (hd _ (by have := mem_Ico.mp hi;omega)) (abs_nonneg _)
          ((abs_nonneg _).trans eq)
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum,sum_Ico_sub (ratio a) (by omega)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk
          ((sub_le_self _ (ratio_mem a m).1).trans (ratio_mem a _).2)) hr
  exact (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans (by ring_nf;exact le_rfl)
def term (u v : ℕ → ℝ) (n a : ℕ) := u a * (F ((a:ℝ)/n) * v (n-a))
def diagonal (u v : ℕ → ℝ) (n : ℕ) := ∑ a ∈ range (n+1), term u v n a
lemma rflip (h : ∀ x, F (1-x) = F x) (n a : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    F (((n-a:ℕ):ℝ)/n) = F ((a:ℝ)/n) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub ha,sub_div,div_self hp,h]
lemma reindex (h : ∀ x, F (1-x) = F x) (X : ℕ) (u v : ℕ → ℝ) :
    pairs X u v = ∑ n ∈ Ioc X (2*X), diagonal u v n := by
  unfold pairs
  trans ∑ a ∈ range (2*X+1), ∑ n ∈ Ioc X (2*X), if a ≤ n then term u v n a else 0
  · refine sum_congr rfl fun a ha => ?_
    rw [mul_sum,← sum_filter]
    refine sum_bij (fun i _ => a+i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [window,mem_Ico] at hi
      simp only [mem_filter,mem_Ioc]
      omega
    · intro i hi j hj he;omega
    · intro n hn
      simp only [mem_filter,mem_Ioc] at hn
      refine ⟨n-a,?_,by omega⟩
      simp only [window,mem_Ico]
      omega
    · intro i hi
      simp only [window,mem_Ico] at hi
      have e := rflip h (a+i) a (by omega) (by omega)
      rw [Nat.add_sub_cancel_left,Nat.cast_add] at e
      simp only [term,row,ratio,e,Nat.cast_add,Nat.add_sub_cancel_left]
  · rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_filter]
    have e : (range (2*X+1)).filter (fun a => a ≤ n) = range (n+1) := by
      ext a
      have := mem_Ioc.mp hn
      simp only [mem_filter,mem_range]
      omega
    rw [e];rfl
lemma flip (h : ∀ x, F (1-x) = F x) (X : ℕ) (u v : ℕ → ℝ) :
    pairs X u v = pairs X v u := by
  rw [reindex h,reindex h]
  refine sum_congr rfl fun n hn => ?_
  unfold diagonal
  rw [← sum_range_reflect (term u v n)]
  refine sum_congr rfl fun a ha => ?_
  have h1 := mem_range.mp ha
  have h2 := mem_Ioc.mp hn
  unfold term
  rw [Nat.add_sub_cancel,rflip h n a (by omega) (by omega),Nat.sub_sub_self (by omega : a ≤ n)]
  ring
def R (X : ℕ) := (range (2*X+2)).sup' (nonempty_range_iff.mpr (by omega)) (fun n => |Dis n|)
lemma rge (X n : ℕ) (h : n ≤ 2*X+1) : |Dis n| ≤ R X :=
  Finset.le_sup' (fun k => |Dis k|) (mem_range.mpr (by omega))
lemma rp (X : ℕ) : 0 ≤ R X := (abs_nonneg _).trans (rge X 0 (by omega))
lemma smallR : Tendsto (fun X : ℕ => R X / X) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp dpnt (ε/3) (by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (R M / ε)),
    eventually_gt_atTop (0:ℕ)] with X hx hpos
  have hX : 0 < (X:ℝ) := by positivity
  have hl : R M < ε*X := by
    rw [mul_comm];exact (div_lt_iff₀ hε).mp hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (rp X) hX.le),div_lt_iff₀ hX]
  unfold R
  rw [Finset.sup'_lt_iff]
  intro n hn
  by_cases h : n ≤ M+1
  · exact (rge M n (by omega)).trans_lt hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hh := hM k (by omega)
  have hk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hk,div_lt_iff₀ hk] at hh
  have hk' : (k:ℝ) ≤ 2*X := by exact_mod_cast (by have := mem_range.mp hn;omega : k ≤ 2*X)
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hk' hε.le])
lemma firstcost {K : ℝ} (hk : 0 ≤ K) (hl : Lips K) (X : ℕ)
    (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) :
    |pairs X u w - pairs X u (fun _ => 1)| ≤
      (∑ a ∈ range (2*X+1), u a) * (3*K*R X) := by
  unfold pairs
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (hu _)]
  simp only [← mul_sub]
  exact mul_le_mul_of_nonneg_left (rowcost a (rp X) hk fz hl (rge X)) (hu a)
lemma pcost {K : ℝ} (hk : 0 ≤ K) (hl : Lips K) (X : ℕ) :
    |pairs X w w - pairs X (fun _ => 1) (fun _ => 1)| ≤
      (4*(X:ℝ)+2+R X)*(3*K*R X) := by
  have h1 := firstcost hk hl X w wl
  have h2 := firstcost hk hl X (fun _ => 1) (fun _ => zero_le_one)
  rw [flip reflect X (fun _ => 1) w] at h2
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h2
  have h3 := (le_abs_self _).trans (rge X (2*X+1) le_rfl)
  simp only [Dis,e,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h3
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (rp X))
lemma cell {K : ℝ} (hl : Lips K) (n i : ℕ) (hi : i < n) :
    |F ((i:ℝ)/n) - ∫ x in (i:ℝ)..((i+1:ℕ):ℝ), F (x/n)| ≤ K / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by simp
  have hi' : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast hi
  have c : Continuous (fun x : ℝ => F (x/n)) := fc.continuous.comp (continuous_id.div_const _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(i:ℝ)) (b:=((i+1:ℕ):ℝ)) (f:=fun x => F ((i:ℝ)/n) - F (x/n)) (C:=K/n) (by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      have hx' : 0 ≤ x := le_trans (by positivity) hx.1.le
      rw [Real.norm_eq_abs]
      refine (hl _ ⟨by positivity, (div_le_one hn).mpr (hle.trans hi')⟩ _
        ⟨div_nonneg hx' hn.le, (div_le_one hn).mpr (hx.2.trans hi')⟩).trans ?_
      rw [← sub_div,abs_div,abs_of_pos hn,abs_of_nonpos (sub_nonpos.mpr hx.1.le),← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn.le
      have hk : 0 ≤ K := by
        have := hl 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩
        simpa using (abs_nonneg _).trans this
      exact mul_le_of_le_one_right hk (by have h := hx.2;push_cast at h;linarith))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs] at h
  simpa using h
lemma ordinary {K : ℝ} (hl : Lips K) (n : ℕ) (hn : 0 < n) :
    |diagonal (fun _ => 1) (fun _ => 1) n - (n:ℝ)*I| ≤ K := by
  have hp : 0 < (n:ℝ) := by positivity
  have c : Continuous (fun x : ℝ => F (x/n)) := fc.continuous.comp (continuous_id.div_const _)
  have h := intervalIntegral.sum_integral_adjacent_intervals (f:=fun x => F (x/n))
    (μ:=MeasureTheory.volume) (a:=fun k : ℕ => (k:ℝ)) (n:=n)
    (fun k _ => c.intervalIntegrable _ _)
  rw [Nat.cast_zero,intervalIntegral.integral_comp_div F hp.ne',zero_div,div_self hp.ne',smul_eq_mul] at h
  have e1 : F 1 = 0 := by simpa [fz] using reflect 0
  simp only [diagonal,term,one_mul,mul_one,sum_range_succ,div_self hp.ne',e1,add_zero]
  unfold I
  rw [← h,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, K/n := sum_le_sum fun i hi => cell hl n i (mem_range.mp hi)
    _ = K := by rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
lemma nsum (X : ℕ) :
    (∑ n ∈ Ioc X (2*X), (n:ℝ)) = (3*(X:ℝ)^2+X)/2 := by
  have eq (k : ℕ) : (∑ n ∈ range (k+1), (n:ℝ))*2 = (k+1:ℝ)*k := by
    have h := sum_range_id_mul_two (k+1)
    rw [Nat.add_sub_cancel] at h
    have q := congrArg (fun x : ℕ => (x:ℝ)) h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_one,Nat.cast_ofNat] using q
  rw [show Ioc X (2*X) = Ico (X+1) (2*X+1) by ext n;simp only [mem_Ico,mem_Ioc];omega,
    sum_Ico_eq_sub _ (by omega)]
  have h := eq (2*X)
  push_cast at h
  linarith [eq X]
lemma usum {K : ℝ} (hl : Lips K) (X : ℕ) :
    |pairs X (fun _ => 1) (fun _ => 1) - (3*(X:ℝ)^2+X)/2*I| ≤ (X:ℝ)*K := by
  rw [reindex reflect,← nsum,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Ioc X (2*X), K := sum_le_sum fun i hi => ordinary hl i (by have := mem_Ioc.mp hi;omega)
    _ = _ := by rw [sum_const,Nat.card_Ioc,show 2*X-X=X by omega,nsmul_eq_mul]
def eff (n : ℕ) := ∑ p ∈ (range (n+1)).filter (fun p => p.Coprime n), term w w n p
lemma eff_odd (n : ℕ) (hn : 8 ≤ n) (he : ¬Even n) : eff n = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have hp' := mem_range.mp (mem_filter.mp hp).1
  unfold term w
  by_cases h : p.Prime
  swap
  · simp [h]
  by_cases q : (n-p).Prime
  swap
  · simp [q]
  have dis : p = 2 ∨ n-p = 2 := by
    rcases h.eq_two_or_odd with r|hk
    · exact Or.inl r
    rcases q.eq_two_or_odd with r|hl
    · exact Or.inr r
    rw [Nat.even_iff] at he;omega
  have hn' : 0 < (n:ℝ) := by positivity
  have a : ¬ |4*((p:ℝ)/n)-2| < 1 := by
    intro hx
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    rw [← mul_div_assoc] at hl hu
    have u := (div_lt_iff₀ hn').mp (show 4*(p:ℝ)/n < 3 by linarith)
    have l := (lt_div_iff₀ hn').mp (show 1 < 4*(p:ℝ)/n by linarith)
    rw [one_mul] at l
    have l' : n < 4*p := by exact_mod_cast l
    have u' : 4*p < 3*n := by exact_mod_cast u
    omega
  simp [F,W,a]
lemma eff_cost (n : ℕ) (hn : 8 ≤ n) :
    |diagonal w w n - eff n| ≤ (Real.log n)^2 := by
  let P := (range (n+1)).filter (fun p => p.Coprime n)
  have sub : P ⊆ range (n+1) := filter_subset _ _
  unfold diagonal eff
  rw [← sum_sdiff_eq_sub sub]
  have off (p : ℕ) (hp : p ∈ range (n+1) \ P) (hneq : 2*p ≠ n) : term w w n p = 0 := by
    obtain ⟨hm,hu⟩ := mem_sdiff.mp hp
    have hc : ¬p.Coprime n := fun h => hu (mem_filter.mpr ⟨hm,h⟩)
    have hpn := mem_range.mp hm
    by_cases h : p.Prime
    swap
    · simp [term,w,h]
    by_cases q : (n-p).Prime
    swap
    · simp [term,w,q]
    have dv : p ∣ n := by simpa [h.coprime_iff_not_dvd] using hc
    have hpq : p ∣ n-p := Nat.dvd_sub dv (dvd_refl _)
    have heq := (Nat.prime_dvd_prime_iff_eq h q).mp hpq
    omega
  by_cases dh : n/2 ∈ range (n+1) \ P
  · rw [sum_eq_single_of_mem (n/2) dh]
    · have hf : 0 < n/2 := by omega
      by_cases h : 2*(n/2)=n
      · have e : ((n/2:ℕ):ℝ)/n = 1/2 := by
          apply (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr
          have : 2*((n/2:ℕ):ℝ) = n := by exact_mod_cast h
          linarith
        unfold term
        rw [e,show n-n/2=n/2 by omega,show F (1/2)=1 by norm_num [F,W]]
        have u : w (n/2) ≤ Real.log n := by
          unfold w
          split
          · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self _ _)
          · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        rw [one_mul,← sq,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (wl _) u _
      · rw [off _ dh h,abs_zero];exact sq_nonneg _
    · exact fun p hp hne => off p hp (by omega)
  · rw [sum_eq_zero (fun p hp => off p hp (by
        intro hh
        exact dh ((show p=n/2 by omega) ▸ hp))),abs_zero]
    exact sq_nonneg _
lemma transfer {f g e : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 c))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ x in atTop, |f x - g x| ≤ e x) :
    Tendsto f atTop (𝓝 c) := by
  have lo := hg.sub he
  have hi := hg.add he
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [h] with x hx
    linarith [(abs_le.mp hx).1]
  · filter_upwards [h] with x hx
    linarith [(abs_le.mp hx).2]
lemma boundLip : ∃ K : ℝ, 0 ≤ K ∧ Lips K := by
  obtain ⟨K,hK⟩ := fc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K,K.coe_nonneg,fun x hx y hy => ?_⟩
  simpa only [Real.dist_eq] using hK.dist_le_mul x hx y hy
lemma avg : Tendsto (fun X : ℕ => (∑ n ∈ Ioc X (2*X), eff n)/(X:ℝ)^2) atTop (𝓝 (3/2*I)) := by
  obtain ⟨K,hk,hl⟩ := boundLip
  have u : Tendsto (fun X : ℕ => 1/(X:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have main : Tendsto (fun X : ℕ => (3*(X:ℝ)^2+X)/2*I/(X:ℝ)^2) atTop (𝓝 (3/2*I)) := by
    have h := ((u.const_add 3).div_const 2).mul_const I
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    field_simp <;> ring
  have plain : Tendsto (fun X : ℕ => pairs X (fun _ => 1) (fun _ => 1)/(X:ℝ)^2) atTop (𝓝 (3/2*I)) := by
    have h := u.mul_const K
    rw [zero_mul] at h
    refine transfer main h ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    rw [← sub_div,abs_div,show |(X:ℝ)^2| = (X:ℝ)^2 from abs_of_nonneg (sq_nonneg _)]
    refine (div_le_div_of_nonneg_right (usum hl X) (sq_nonneg _)).trans ?_
    apply le_of_eq;field_simp
  have weighted : Tendsto (fun X : ℕ => pairs X w w/(X:ℝ)^2) atTop (𝓝 (3/2*I)) := by
    have h := (((u.const_mul 2).const_add 4).add smallR).mul (smallR.const_mul (3*K))
    simp only [mul_zero,add_zero] at h
    refine transfer plain h ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    rw [← sub_div,abs_div,show |(X:ℝ)^2| = (X:ℝ)^2 from abs_of_nonneg (sq_nonneg _)]
    refine (div_le_div_of_nonneg_right (pcost hk hl X) (sq_nonneg _)).trans ?_
    apply le_of_eq;field_simp <;> ring
  have hlog : Tendsto (fun X : ℕ => (Real.log (2*(X:ℝ)))^2/(2*X)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
    simpa only [Function.comp_def,Real.rpow_one,Real.rpow_two] using h
  have ht := hlog.const_mul 2
  rw [mul_zero] at ht
  refine transfer weighted ht ?_
  filter_upwards [eventually_ge_atTop (8:ℕ)] with X hx
  rw [reindex reflect,← sub_div,abs_div,show |(X:ℝ)^2| = (X:ℝ)^2 from abs_of_nonneg (sq_nonneg _),abs_sub_comm,
    ← sum_sub_distrib]
  have hc : |∑ n ∈ Ioc X (2*X), (diagonal w w n - eff n)| ≤
      X * (Real.log (2*(X:ℝ)))^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc X (2*X), (Real.log (2*(X:ℝ)))^2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
        exact (eff_cost n (by omega)).trans (pow_le_pow_left₀
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hi)) _)
      _ = _ := by rw [sum_const,Nat.card_Ioc,show 2*X-X=X by omega,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hc (sq_nonneg _)).trans ?_
  have hp : 0 < X := by omega
  apply le_of_eq;field_simp
end
end Tilt
open Tilt
set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.LiurmtTiltDyadicAverage : (by
  classical
  exact let gap := fun (N : ℕ) (hN : NeZero N) =>
      letI : NeZero N := hN
      let W := fun t : ℝ => if |4*t-2| < 1 then Real.exp (1 - 1/(1-(4*t-2)^2)) else 0
      let z := fun a : (ZMod N)ˣ => 4 * ((a : ZMod N).val : ℝ) / (N:ℝ) - 2
      let v := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val:ℝ) * W (((a : ZMod N).val:ℝ) / (N:ℝ)) else 0
      let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
      let A := fun (s : ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((1+s*z a)*v a : ℝ):ℂ) * χ (a : ZMod N)
      let D := ∑ a : (ZMod N)ˣ, (1 - (z a)^2) * (v a)^2
      let C := fun χ : DirichletCharacter ℂ N => (A 1 χ * star (A (-1) χ)).re
      let d := (N.totient : ℝ)
      let B := D - 2/d * ∑ χ ∈ O, C χ
      B
    let W := fun t : ℝ => if |4*t-2| < 1 then Real.exp (1 - 1/(1-(4*t-2)^2)) else 0
    Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Ioc X (2*X), if hn : 0 < n then (if Even n then gap n ⟨hn.ne'⟩ else 0) else 0) / (X:ℝ)^2) Filter.atTop
      (nhds ((3:ℝ)/2 * ∫ t in (0:ℝ)..1, (1+(4*t-2)^2) * (W t)^2))) := by
  classical
  intro gap W
  apply Tilt.avg.congr'
  filter_upwards [Filter.eventually_ge_atTop (8:ℕ)] with X hx
  refine congrArg (fun y : ℝ => y / (X:ℝ)^2) (Finset.sum_congr rfl ?_)
  intro N hN
  have hn : 8 ≤ N := by have := Finset.mem_Ioc.mp hN;omega
  have hp : 0 < N := by omega
  rw [dif_pos hp]
  by_cases he : Even N
  swap
  · rw [ite_eq_right he,Tilt.eff_odd _ hn he]
  rw [ite_eq_left he]
  letI : NeZero N := ⟨hp.ne'⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  rw [show gap N _ = _ from Conjectures.Goldbach.LiurmtTiltMixedDeficit N (by omega) he]
  symm
  unfold Tilt.eff
  refine Finset.sum_bij (fun a _ => (a:ZMod N).val) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := ZMod.val_lt (a:ZMod N);omega),
      ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ eq
    exact Units.ext (ZMod.val_injective N eq)
  · intro p hmem
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hmem
    have lt : p < N := by
      have := Finset.mem_range.mp ha
      by_contra! hh
      have h := show p=N by omega
      subst p
      have : N = 1 := hc.eq_one_of_dvd (dvd_refl _)
      omega
    exact ⟨ZMod.unitOfCoprime p hc,Finset.mem_univ _,ZMod.val_natCast_of_lt lt⟩
  · intro a ha
    haveI : NeZero (a:ZMod N) := ⟨a.ne_zero⟩
    have hn' : (N:ℝ) ≠ 0 := by positivity
    have l : (a:ZMod N).val ≤ N := (ZMod.val_lt _).le
    have eq (x : ℝ) : Tilt.W (1-x) = Tilt.W x := by
      unfold Tilt.W
      rw [show 4*(1-x)-2= -(4*x-2) by ring,neg_sq,abs_neg]
    change (1+(4*((a:ZMod N).val:ℝ)/(N:ℝ)-2)^2) *
      (if (a:ZMod N).val.Prime then Real.log ((a:ZMod N).val:ℝ) * Tilt.W (((a:ZMod N).val:ℝ)/N) else 0) *
      (if (↑(-a):ZMod N).val.Prime then Real.log ((↑(-a):ZMod N).val:ℝ) * Tilt.W (((↑(-a):ZMod N).val:ℝ)/N) else 0) =
      Tilt.term Tilt.w Tilt.w N (a:ZMod N).val
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero,show ((↑(N-(a:ZMod N).val:ℕ):ℝ)/N) =
        1 - ((a:ZMod N).val:ℝ)/N by rw [Nat.cast_sub l,sub_div,div_self hn'],eq]
    unfold Tilt.term Tilt.w Tilt.F
    rw [mul_div_assoc]
    split_ifs <;> ring
