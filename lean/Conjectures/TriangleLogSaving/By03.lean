import Mathlib

import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.TriangleLogSaving.By17

/- The contour lemmas use Goldbach.GrhProgressionError. The estimate for
   the empty rows uses GrhGoldbachExceptionDensity and Gap17.pnt. -/

namespace WindowGram
noncomputable section
open Goldbach GoldbachSmoothing Filter
open scoped Classical Topology

/- The progression-error theorem uses a smoothing interval of length
   sqrt x. We adapt its contour method to the full interval [x,2x].
   This yields a single logarithm of the conductor. The second half
   of the proof applies this estimate to a weighted Gram matrix. -/
section
open Complex MeasureTheory Set
open scoped Interval

lemma one_log {q : ℝ} (hq : 1 ≤ q) : 1 ≤ Real.log (4*q) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at h
  have h2 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact h2.trans (Real.log_le_log (by norm_num) (by linarith))

set_option maxHeartbeats 1400000 in
lemma kernel_bd {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (h1 : 9/20 ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖kernel x x s‖ ≤ 80 * Real.sqrt x / (1+|s.im|)^2 := by
  have x0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hp (y : ℝ) (hy : 1 ≤ y) : y^(s.re+1) ≤ Real.sqrt y * y := by
    have hy0 : 0 < y := by linarith
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one hy0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have hu : Real.sqrt (x+x) ≤ 2*Real.sqrt x := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt x0.le]
    exact ⟨by positivity,by linarith⟩
  have ht : (x+x)^(s.re+1)+x^(s.re+1) ≤ 5*Real.sqrt x*x := by
    refine (add_le_add ((hp _ (by linarith : 1 ≤ x+x)).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))) (hp _ hx1)).trans_eq (by ring)
  let d := (1+|s.im|)/4
  have hd : 0 < d := by unfold d; positivity
  have hs : d ≤ ‖s‖ := by
    unfold d
    linarith [Complex.re_le_norm s,Complex.abs_im_le_norm s]
  have hs' : d ≤ ‖s+1‖ := by
    have h := Complex.abs_im_le_norm (s+1)
    have h' := Complex.re_le_norm (s+1)
    simp only [add_im,one_im,add_zero,add_re,one_re] at h h'
    unfold d
    linarith
  calc
    _ ≤ _ := norm_kernel_le_tail x0 x0
    _ ≤ (5*Real.sqrt x*x)/(x*d*d) :=
      div_le_div₀ (by positivity) ht (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hs x0.le) hs' hd.le (by positivity))
    _ = _ := by unfold d; field_simp; ring

set_option maxHeartbeats 1400000 in
lemma log_bd {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    Real.log (2*q*(2+|t|)) ≤ 3*Real.log (4*q)*Real.sqrt (1+|t|) := by
  have hq0 : 0 < q := by linarith
  have ht := abs_nonneg t
  have h1 := one_log hq
  have he : 1 ≤ Real.sqrt (1+|t|) := Real.one_le_sqrt.mpr (by linarith)
  have h2 : Real.log (1+|t|) ≤ 2*Real.sqrt (1+|t|) := calc
    _ = Real.log (Real.sqrt (1+|t|)^2) := by rw [Real.sq_sqrt (by positivity)]
    _ = 2*Real.log (Real.sqrt (1+|t|)) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_self (Real.sqrt_nonneg (1+|t|))]
  refine (Real.log_le_log (by positivity)
    (show 2*q*(2+|t|) ≤ 4*q*(1+|t|) by nlinarith)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith
end

section
open Complex MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 1400000 in
lemma left_line :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : ℝ → ℂ) (x q A a b : ℝ), 2 ≤ x → 1 ≤ q → 0 ≤ A →
    Continuous g → (∀ t, ‖g t‖ ≤ A * Real.log (2*q*(2+|t|))) →
    ‖∫ t : ℝ in a..b, g t * kernel x x (((9/20:ℝ):ℂ) + (t:ℂ)*I)‖ ≤
        D*A*Real.sqrt x*Real.log (4*q) := by
  let w := fun t : ℝ => (1+|t|)^(-(3/2:ℝ))
  have hw : Integrable w := by
    simpa only [w,Real.norm_eq_abs] using
      integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by norm_num)
  have hw0 : 0 ≤ ∫ t, w t := integral_nonneg (fun t => by unfold w; positivity)
  refine ⟨240*(1 + ∫ t, w t),by positivity,?_⟩
  intro g x q A a b hx hq hA hg he
  let K := fun t : ℝ => kernel x x (((9/20:ℝ):ℂ)+(t:ℂ)*I)
  let D := 240*A*Real.sqrt x*Real.log (4*q)
  have hl := one_log hq
  have hd : 0 ≤ D := by unfold D; positivity
  have hf (t : ℝ) : ‖g t*K t‖ ≤ D*w t := by
    have hk : ‖K t‖ ≤ 80*Real.sqrt x/(1+|t|)^2 := by
      simpa [K] using kernel_bd hx (s:=((9/20:ℝ):ℂ)+(t:ℂ)*I)
        (by norm_num) (by norm_num)
    rw [norm_mul]
    have ht := (he t).trans (mul_le_mul_of_nonneg_left (log_bd hq t) hA)
    refine (mul_le_mul ht hk (norm_nonneg _) (by positivity)).trans_eq ?_
    have hm : Real.sqrt (1+|t|)/(1+|t|)^2 = w t := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub (by positivity)]
      unfold w
      norm_num
    rw [← hm]
    unfold D
    ring
  have hx0 : 0 < x := by linarith
  have hK : Integrable K := kernel_verticalIntegrable hx0 hx0 (by norm_num)
  have hw' := hw.const_mul D
  have hgK : Integrable (fun t => g t*K t) :=
    hw'.mono' (hg.aestronglyMeasurable.mul hK.aestronglyMeasurable) (Eventually.of_forall hf)
  calc
    _ ≤ ∫ t in Ι a b, ‖g t*K t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t, ‖g t*K t‖ := setIntegral_le_integral hgK.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫ t, D*w t := integral_mono hgK.norm hw' hf
    _ = D*∫ t, w t := integral_const_mul _ _
    _ ≤ D*(1 + ∫ t, w t) := mul_le_mul_of_nonneg_left (by linarith) hd
    _ = _ := by unfold D; ring
end

section
open Complex Set

set_option maxHeartbeats 1400000 in
lemma bucket_sum {q C : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ C)
    (S : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ z, 0 ≤ m z)
    (hb : ∀ k : ℕ, (∑ z ∈ S.filter (fun z => ⌊|z.im|⌋₊ = k), m z) ≤
        C*Real.log (2*q*((k:ℝ)+2))) :
    (∑ z ∈ S, m z / (1+|z.im|)^2) ≤ 4*C*Real.log (4*q) := by
  let d := fun z : ℂ => ⌊|z.im|⌋₊
  let M := S.sup d + 1
  let w := fun k => ∑ z ∈ S.filter (fun z => d z = k), m z
  have h1 : 1 ≤ M := Nat.succ_pos _
  have h0 : ∀ z ∈ S, d z ∈ Finset.Icc 0 M := fun z hz =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.le_sup hz).trans (Nat.le_succ _)⟩
  have ht := weighted_log_tail_Icc_le hq hc 1 M (by decide) h1 w (fun k _ => hb k)
  have h : w 0 ≤ C*Real.log (4*q) := by
    have hz := hb 0
    rw [Nat.cast_zero,zero_add,show 2*q*2 = 4*q by ring] at hz
    exact hz
  calc
    _ ≤ ∑ z ∈ S, m z / ((d z:ℝ)+1)^2 := by
      refine Finset.sum_le_sum fun z _ => div_le_div_of_nonneg_left (hm z)
        (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [add_comm]
      exact add_le_add_right (Nat.floor_le (abs_nonneg _)) _
    _ = ∑ i ∈ Finset.Icc 0 M, w i / ((i:ℝ)+1)^2 := by
      rw [← Finset.sum_fiberwise_of_maps_to h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
    _ ≤ _ := by
      rw [show Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) by ext; simp; omega,
        Finset.sum_insert (by simp),Nat.cast_zero,zero_add,one_pow,div_one]
      rw [Nat.cast_one,show (1:ℝ)+1=2 by norm_num,show 2*q*2=4*q by ring] at ht
      linarith

set_option maxHeartbeats 1400000 in
lemma residues (G : GRH) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (S : Finset ℂ), 2 ≤ x →
    (∀ z ∈ S, 0 < z.re ∧ regularizedL χ z = 0) →
    ‖∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z:ℂ)*kernel x x z‖ ≤
      Z*Real.sqrt x*Real.log (4*(q:ℝ)) := by
  obtain ⟨C,hc,hz⟩ := uniform_dirichlet_zero_slice G
  refine ⟨1280*C,by positivity,?_⟩
  intro q _ χ x S hx hs
  let F := regularizedL χ
  let m := fun z => (analyticOrderNatAt F z:ℝ)
  have hm (z) : 0 ≤ m z := by unfold m;positivity
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hline (z) (ha : z ∈ S) := regularizedL_zero_line χ G (hs z ha).1 (hs z ha).2
  have win (t : ℝ) : ∑ z ∈ S, (criticalZeroSlice F t).indicator m z ≤
      C*Real.log (2*(q:ℝ)*(2+|t|)) := by
    obtain ⟨hfin,hb⟩ := hz q χ t
    have hs' : Function.support ((criticalZeroSlice F t).indicator m) ⊆
        (hfin.toFinset : Set ℂ) := by
      exact fun z h => hfin.mem_toFinset.mpr (by
        by_contra he; exact h (indicator_of_notMem he _))
    rw [finsum_eq_sum_of_support_subset _ hs'] at hb
    have hsup : Function.support ((criticalZeroSlice F t).indicator m) ⊆
        ((S ∪ hfin.toFinset : Finset ℂ) : Set ℂ) :=
      hs'.trans (by simp)
    have he := finsum_eq_sum_of_support_subset _ hsup
    rw [finsum_eq_sum_of_support_subset _ hs'] at he
    refine le_trans ?_ (he.symm.le.trans hb)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun z _ _ => indicator_nonneg (fun _ _ => hm _) _)
  have mass (k : ℕ) : (∑ z ∈ S.filter (fun z => ⌊|z.im|⌋₊ = k), m z) ≤
      (4*C)*Real.log (2*(q:ℝ)*((k:ℝ)+2)) := by
    let t := (k:ℝ)+1/2
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' := add_le_add (win t) (win (-t))
    rw [abs_neg,abs_of_nonneg ht] at ht'
    have e : 2*(q:ℝ)*(2+t) ≤ (2*(q:ℝ)*((k:ℝ)+2))^2 := by
      have hl : 2 ≤ 2*(q:ℝ)*((k:ℝ)+2) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) k)]
      have hu : 2+t ≤ 2*((k:ℝ)+2) := by unfold t;linarith [Nat.cast_nonneg (α:=ℝ) k]
      nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(q:ℝ))]
    have he := Real.log_le_log (by positivity) e
    rw [Real.log_pow,Nat.cast_ofNat] at he
    refine le_trans ?_ (ht'.trans (by linarith [mul_le_mul_of_nonneg_left he hc.le]))
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z h
    have hl (u : ℝ) : 0 ≤ (criticalZeroSlice F u).indicator m z :=
      indicator_nonneg (fun _ _ => hm _) _
    split
    next hd =>
      have ha := Nat.floor_le (abs_nonneg z.im)
      have hb := Nat.lt_floor_add_one |z.im|
      rw [hd] at ha hb
      have ho : z.re < 1 := by rw [hline z h];norm_num
      by_cases hj : 0 ≤ z.im
      · rw [abs_of_nonneg hj] at ha hb
        have hu : z ∈ criticalZeroSlice F t :=
          ⟨(hs z h).1,ho,abs_le.mpr (by unfold t; constructor <;> linarith),(hs z h).2⟩
        rw [indicator_of_mem hu]
        exact le_add_of_nonneg_right (hl _)
      · rw [abs_of_neg (not_le.mp hj)] at ha hb
        have hu : z ∈ criticalZeroSlice F (-t) :=
          ⟨(hs z h).1,ho,abs_le.mpr (by unfold t; constructor <;> linarith),(hs z h).2⟩
        rw [indicator_of_mem hu]
        exact le_add_of_nonneg_left (hl _)
    · exact add_nonneg (hl _) (hl _)
  have hres := bucket_sum hq (by positivity) S m hm mass
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hres
    (by positivity : 0 ≤ 80*Real.sqrt x)).trans_eq (by ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (kernel_bd hx (by rw [hline z hz];norm_num)
    (hline z hz).le) (hm z)).trans_eq (by ring)
end

section
open Complex Set MeasureTheory

def Thin (D : ℝ) := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 2 ≤ x → ‖∑' j, twistedCoefficient χ j * cutoff x x j‖ ≤
      D*Real.sqrt x*Real.log (4*(q:ℝ))

set_option maxHeartbeats 1400000 in
lemma thin (G : GRH) : ∃ D, 0 < D ∧ Thin D := by
  obtain ⟨A,B,hA,hB,h⟩ := dirichlet_contour_bounds G uniform_dirichlet_log_control
  obtain ⟨D,hD,hl⟩ := left_line
  obtain ⟨Z,hZ,hz⟩ := residues G
  refine ⟨1/(2*Real.pi)*(D*A)+Z,by positivity,?_⟩
  intro q _ χ hc x hx
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h0 : 0 < x := by linarith
  obtain ⟨hleft,hh⟩ := h q χ
  obtain ⟨a,b,_,hab,he,hm,hp,ha,hb⟩ := exists_height_sequences _ hh
  let F := regularizedL χ
  let K := kernel x x
  let f := fun z => contourLog χ z * K z
  let line := fun (σ y : ℝ) => f ((σ:ℂ)+(y:ℂ)*I)
  let H := fun t : ℝ => ∫ σ : ℝ in (9/20:ℝ)..2, line σ t
  let E := fun n => I * (H (a n) - H (b n))
  have hE : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => H (a n)) atTop (𝓝 0) :=
      tendsto_horizontal_kernel_integral_zero hx h0 (by norm_num) hq hB.le (contourLog χ) a
        ha (Eventually.of_forall fun n => (he n).1.2)
    have h2 : Tendsto (fun n => H (b n)) atTop (𝓝 0) :=
      tendsto_horizontal_kernel_integral_zero hx h0 (by norm_num) hq hB.le (contourLog χ) b
        hb (Eventually.of_forall fun n => (he n).2.2)
    simpa [E] using (h1.sub h2).const_mul I
  choose S hS hi hj using fun n =>
    exists_regularizedL_contourZeros χ G (a n) (b n) (he n).1.1 (he n).2.1
  let V := fun n => ∫ t : ℝ in a n..b n, line (9/20) t
  let P := fun n => ∑ z ∈ S n, (analyticOrderNatAt F z:ℂ)*K z
  have hV (n) : ‖V n‖ ≤ D*A*Real.sqrt x*Real.log (4*(q:ℝ)) :=
    hl _ x q A _ _ hx hq hA.le (contourLog_continuous_left χ G) hleft
  have hP (n) : ‖P n‖ ≤ Z*Real.sqrt x*Real.log (4*(q:ℝ)) :=
    hz q χ x _ hx (hj n)
  have hR (n) : (∫ t : ℝ in a n..b n, line 2 t) =
      V n + (2*Real.pi) • ((0:ℂ) - P n) + E n := by
    have hK : AnalyticOnNhd ℂ K (Icc (9/20:ℝ) 2 ×ℂ Icc (a n) (b n)) :=
      (kernel_analytic h0 h0).mono (fun _ e => lt_of_lt_of_le (by norm_num : (0:ℝ)<9/20) e.1.1)
    have ht := right_vertical_integral_of_rect
      (rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) (principalFlag χ)
        (by norm_num) (by norm_num) (hab n).1 (hab n).2
        ((analytic_regularizedL χ).mono (subset_univ _)) hK
        (fun z h => by rw [hS];exact ⟨fun e => ⟨h,e⟩,And.right⟩)
        (fun z h => ⟨(hi n z h).1.1,(hi n z h).1.2,(hi n z h).2.1,(hi n z h).2.2⟩)
        (fun z _ => regularizedL_analyticOrder_ne_top χ z) (regularizedL_ne_zero_at_one χ))
    simpa only [line,V,E,P,H,f,contourLog,Complex.real_smul,ofReal_mul,ofReal_ofNat,
      principalFlag,hc,ite_false,zero_mul] using ht
  have hT : line 2 = fun t : ℝ => -logDeriv (DirichletCharacter.LFunction χ) (2+(t:ℂ)*I) *
      K (2+(t:ℂ)*I) := by
    ext1 t
    let s := (2:ℂ)+(t:ℂ)*I
    have hr : s.re = 2 := by simp [s]
    have hn : s ≠ 1 := fun e => by rw [e,one_re] at hr; norm_num at hr
    have hf := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hn)
      (by rw [hr];norm_num)
    unfold line f contourLog
    rw [ofReal_ofNat]
    change (-logDeriv (regularizedL χ) s + _)*K s = _
    rw [logDeriv_regularizedL_eq χ hn hf]
    ring
  have hI : Integrable (line 2) := by rw [hT]; exact integrable_twist_vertical χ h0 h0
  have hC := vertical_contour_error_le hI hm hp hE (Eventually.of_forall hR)
    (Eventually.of_forall hV) (Eventually.of_forall hP)
  rw [hT,sub_zero] at hC
  rw [smoothed_twist_eq_vertical χ h0 h0]
  exact hC.trans_eq (by ring)
end

open ArithmeticFunction Finset

def rows (n : ℕ) := (range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
def m (n : ℕ) := (rows n).card
def bit (q j : ℕ) := if ∃ x : ℕ, x < q ∧ x*x % q = Nat.nth Nat.Prime j % q
  then (0:ℕ) else 1
def P (i : ℕ) := Nat.nth Nat.Prime i
def d (V : Finset ℕ) := ∏ j ∈ V.erase 0, P j
def tag (V : Finset ℕ) : Bool × Bool := (decide (0 ∈ V),decide (Odd (d V/2)))
def T (V : Finset ℕ) (q : ℕ) : ℝ := jacobiSym q (d V)

lemma pp (i : ℕ) : (P i).Prime := Nat.prime_nth_prime _
lemma pi : Function.Injective P := Nat.nth_injective Nat.infinite_setOfPred_prime
lemma po {j : ℕ} (h : j ≠ 0) : Odd (P j) :=
  (pp j).odd_of_ne_two (fun e => h (pi (e.trans Nat.nth_prime_zero_eq_two.symm)))
lemma dp (V : Finset ℕ) : 0 < d V := prod_pos fun _ _ => (pp _).pos
lemma odd_d (V : Finset ℕ) : Odd (d V) := by
  have h (S : Finset ℕ) (hn : 0 ∉ S) : Odd (∏ j ∈ S, P j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact (po (fun h => hn (h ▸ mem_insert_self ..))).mul
        (ih (fun h => hn (mem_insert_of_mem h)))
  exact h _ (notMem_erase _ _)

lemma row {n q : ℕ} (h : q ∈ rows n) :
    q < n ∧ n < 2*q ∧ q.Prime ∧ Odd q ∧ (n-q).Prime ∧ Odd (n-q) :=
  ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

set_option maxHeartbeats 1400000 in
lemma below {n q i : ℕ} (hq : q ∈ rows n) (hi : i < m n) : P i < q := by
  have hc : m n ≤ Nat.count Nat.Prime q := by
    rw [Nat.count_eq_card_filter_range]
    refine card_le_card_of_injOn (fun r => n-r) ?_ ?_
    · intro r hr
      have h := row hr
      have h1 := row hq
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),h.2.2.2.2.1⟩
    · intro r hr s hs e
      have h1 := (row hr).1
      have h2 := (row hs).1
      dsimp at e
      omega
  exact lt_of_not_ge (fun h => (hi.trans_le hc).not_ge
    ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr h))

lemma jac_congr {a b d : ℕ} (h : a ≡ b [MOD d]) :
    jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_emod,← Int.natCast_emod,show a % d = b % d from h]

def mask (d : ℕ) [NeZero d] : DirichletCharacter ℂ d where
  toFun z := (jacobiSym z.val d : ℂ)
  map_one' := by
    have h1 := jac_congr (d:=d) (a:=(1:ZMod d).val) (b:=1)
      ((ZMod.natCast_eq_natCast_iff _ _ d).mp (by simp))
    rw [h1,Nat.cast_one,jacobiSym.one_left,Int.cast_one]
  map_mul' x y := by
    rw [ZMod.val_mul, jac_congr (Nat.mod_modEq _ _),Nat.cast_mul,
      jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' z h := by
    have hh : ¬ z.val.Coprime d := fun hc => h (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val d).mpr hc)
    have h0 : jacobiSym z.val d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast]; exact hh)
    rw [h0,Int.cast_zero]

lemma mask_val (d : ℕ) [NeZero d] (m : ℕ) :
    mask d (m:ZMod d) = (jacobiSym m d : ℂ) := by
  change (jacobiSym (m:ZMod d).val d : ℂ) = _
  rw [ZMod.val_natCast,jac_congr (Nat.mod_modEq _ _)]

set_option maxHeartbeats 1400000 in
lemma nonsquare {p D : ℕ} (hp : p.Prime) (ho : Odd p) (hD : 0 < D)
    (hc : p.Coprime D) {r : ℕ} [NeZero r] (he : r = p*D) : mask r ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := fun h => (by rw [h] at ho; exact (by decide : ¬Odd (2:ℕ)) ho)
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder hc a.val 1
  have hsym : jacobiSym t r = -1 := by
    rw [he,jacobiSym.mul_right' _ hp.ne_zero hD.ne',jac_congr ht,jac_congr ht',
        Nat.cast_one,jacobiSym.one_left,mul_one,← jacobiSym.legendreSym.to_jacobiSym]
    change quadraticChar (ZMod p) ((a.val:ℤ) : ZMod p) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,ha]
  have hu : IsUnit (t : ZMod r) := by
    apply (MulChar.apply_ne_zero_iff (χ := mask r)).mp
    rw [mask_val,hsym]
    norm_num
  intro hh
  have hval := mask_val r t
  rw [hh,MulChar.one_apply hu,hsym] at hval
  norm_num at hval

lemma prime_sep {i : ℕ} {S : Finset ℕ} (h : i ∉ S) :
    (P i).Coprime (∏ j ∈ S, P j) :=
  Nat.coprime_prod_right_iff.mpr fun j hj =>
    (Nat.coprime_primes (pp i) (pp j)).mpr (fun e => h (pi e ▸ hj))

set_option maxHeartbeats 1400000 in
lemma cross_ne {V U : Finset ℕ} (ht : tag V = tag U) (hd : V ≠ U)
    [NeZero (d V*d U)] : mask (d V*d U) ≠ 1 := by
  have hm : 0 ∈ V ↔ 0 ∈ U := by simpa [tag] using congrArg Prod.fst ht
  have aux (S W : Finset ℕ) (he : d V*d U = d S*d W)
      (hi : ¬ (S.erase 0) ⊆ (W.erase 0)) : mask (d V*d U) ≠ 1 := by
    obtain ⟨i,h1,h2⟩ := not_subset.mp hi
    let B := (S.erase 0).erase i
    have hb : 0 < ∏ j ∈ B, P j := prod_pos fun j _ => (pp j).pos
    have hw := dp W
    refine nonsquare (pp i) (po (mem_erase.mp h1).1) (mul_pos hb hw)
      ((prime_sep (S := B) (notMem_erase _ _)).mul_right (prime_sep h2)) ?_
    rw [he,← mul_assoc]
    exact congrArg (· * d W) (mul_prod_erase _ P h1).symm
  by_cases h : V.erase 0 ⊆ U.erase 0
  · refine aux U V (Nat.mul_comm _ _) (fun e => hd ?_)
    ext i
    by_cases hi : i = 0
    · simpa [hi] using hm
    · simpa [hi] using (show i ∈ V.erase 0 ↔ i ∈ U.erase 0 by rw [Subset.antisymm h e])
  · exact aux V U rfl h

set_option maxHeartbeats 1400000 in
lemma test_symbol {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hj : Nat.nth Nat.Prime j = p) :
    jacobiSym p q = (-1:ℤ) ^ bit q j := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (p:ZMod q) ≠ 0 := fun h =>
    hlt.not_ge (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p q).mp h))
  rw [← jacobiSym.legendreSym.to_jacobiSym,bit,hj]
  split
  · rename_i h
    obtain ⟨x,_,hx⟩ := h
    rw [pow_zero]
    apply (legendreSym.eq_one_iff' q hn).mpr
    refine ⟨x,?_⟩
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr hx.symm
  · rename_i h
    rw [pow_one,legendreSym.eq_neg_one_iff']
    rintro ⟨x,hx⟩
    apply h
    refine ⟨x.val,ZMod.val_lt _,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,hx]

lemma sign_mod (k : ℕ) : (-1:ℤ)^(k % 2) = (-1:ℤ)^k := by
  have h := Nat.mod_add_div k 2
  nth_rw 2 [← h]
  rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

def Fine (n : ℕ) (c : ℝ) (Y : Finset ℕ) (V : Finset ℕ) :=
  V ⊆ range (m n) ∧ (V.card:ℝ)*Real.sqrt n ≤ c*m n ∧
  (rows n).filter (fun q => Odd (∑ j ∈ V, bit q j)) = Y

def code (V : Finset ℕ) (q : ℕ) :=
  q/2*(d V/2) + ∑ j ∈ V.erase 0, bit q j

set_option maxHeartbeats 1400000 in
lemma encode {n q : ℕ} (hq : q ∈ rows n) {V : Finset ℕ} (hv : V ⊆ range (m n)) :
    T V q = (-1:ℝ)^code V q := by
  have hp := (row hq).2.2.1
  have ho := (row hq).2.2.2.1
  have he (S : Finset ℕ) (h : S ⊆ V) :
      jacobiSym (∏ j ∈ S, P j:ℕ) q = (-1:ℤ)^(∑ j ∈ S, bit q j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have e := mem_range.mp (hv (h (mem_insert_self ..)))
      rw [prod_insert hj,Nat.cast_mul,jacobiSym.mul_left,ih (fun _ ha => h (mem_insert_of_mem ha)),
        test_symbol (pp j) hp (below hq e) rfl,sum_insert hj,pow_add]
  have h1 : jacobiSym q (d V) = (-1:ℤ)^code V q := by
    rw [jacobiSym.quadratic_reciprocity ho (odd_d V),code,pow_add,
      show jacobiSym (d V) q = _ from he _ (erase_subset _ _)]
  rw [T,h1]
  push_cast
  rfl

set_option maxHeartbeats 1400000 in
lemma code_eq {n q : ℕ} {c : ℝ} {Y V U : Finset ℕ} (hq : q ∈ rows n)
    (hv : Fine n c Y V) (hu : Fine n c Y U) (ht : tag V = tag U) :
    code V q % 2 = code U q % 2 := by
  have he : 0 ∈ V ↔ 0 ∈ U := by simpa [tag] using congrArg Prod.fst ht
  have hd : Odd (d V/2) ↔ Odd (d U/2) := by simpa [tag] using congrArg Prod.snd ht
  have hf : Odd (∑ j ∈ V, bit q j) ↔ Odd (∑ j ∈ U, bit q j) := by
    have h1 := congrArg (fun S : Finset ℕ => q ∈ S) (hv.2.2.trans hu.2.2.symm)
    simpa [hq] using h1
  rw [Nat.odd_iff,Nat.odd_iff] at hd hf
  have hg : d V/2 ≡ d U/2 [MOD 2] := (show d V/2 % 2 = d U/2 % 2 by omega)
  have hm : (∑ j ∈ V.erase 0, bit q j) ≡ ∑ j ∈ U.erase 0, bit q j [MOD 2] := by
    by_cases ha : 0 ∈ V
    · rw [← add_sum_erase V _ ha,← add_sum_erase U _ (he.mp ha)] at hf
      rw [Nat.ModEq]
      omega
    · rw [erase_eq_of_notMem ha,erase_eq_of_notMem (mt he.mpr ha),Nat.ModEq]
      omega
  exact (hg.mul_left (q/2)).add hm

lemma agree {n q : ℕ} {c : ℝ} {Y V U : Finset ℕ} (hq : q ∈ rows n)
    (hv : Fine n c Y V) (hu : Fine n c Y U) (ht : tag V = tag U) :
    T V q * T U q = 1 := by
  have hm := code_eq hq hv hu ht
  have e : (code V q + code U q) % 2 = 0 := by omega
  rw [encode hq hv.1,encode hq hu.1,← pow_add]
  have h1 := sign_mod (code V q+code U q)
  rw [e,pow_zero] at h1
  exact_mod_cast h1.symm

lemma t_le (V : Finset ℕ) (j : ℕ) : |T V j| ≤ 1 := by
  let _ : NeZero (d V) := ⟨(dp V).ne'⟩
  have h := DirichletCharacter.norm_le_one (mask (d V)) (j:ZMod (d V))
  rw [mask_val,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

def taper (x y : ℝ) := (max (x+x-y) 0 - max (x-y) 0)/x
def w (n j : ℕ) : ℝ := Λ j * taper n j
def region (n : ℕ) := range (2*n+1)
def corr (n : ℕ) (V U : Finset ℕ) :=
  ∑ j ∈ region n, w n j * (T V j * T U j)

set_option maxHeartbeats 1400000 in
lemma cutoff_eq (x y : ℝ) : cutoff x x y = ↑(taper x y) := by
  simp only [cutoff,triangle,taper,Complex.ofReal_div,Complex.ofReal_sub]
lemma w_bounds {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 ≤ w n j ∧ w n j ≤ Λ j := by
  have h1 : 0 ≤ taper n j :=
    div_nonneg (sub_nonneg.mpr (max_le_max_right _ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))) (by positivity)
  have h := norm_cutoff_le_one n (by positivity : (0:ℝ)<n) j
  rw [cutoff_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1] at h
  exact ⟨mul_nonneg vonMangoldt_nonneg h1,mul_le_of_le_one_right vonMangoldt_nonneg h⟩
lemma w_on {n q : ℕ} (h : q ∈ rows n) : w n q = Real.log q := by
  have hn := (row h).1
  have h0 : 0 < n := by omega
  have he := cutoff_eq_one (by positivity : (0:ℝ)<n)
    (by exact_mod_cast hn.le : (q:ℝ) ≤ n)
  rw [cutoff_eq] at he
  rw [w,vonMangoldt_apply_prime (row h).2.2.1,Complex.ofReal_eq_one.mp he,mul_one]

set_option maxHeartbeats 1400000 in
lemma diag {n : ℕ} (hn : 0 < n) (V : Finset ℕ) : corr n V V ≤ 12*(n:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ ((2*n:ℕ):ℝ))
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,show Icc 0 (2*n) = region n by
      ext; simp [region]] at h
  refine le_trans (b := ∑ j ∈ region n, Λ j) ?_ (h.trans ?_)
  · apply sum_le_sum
    intro j _
    have h1 := t_le V j
    have h2 : T V j*T V j ≤ 1 := by
      rw [← sq,← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h1
    exact (mul_le_of_le_one_right (w_bounds hn j).1 h2).trans (w_bounds hn j).2
  · push_cast
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma corr_eq {n : ℕ} (V U : Finset ℕ) [NeZero (d V*d U)] :
    (corr n V U:ℂ) = ∑' j, twistedCoefficient (mask (d V*d U)) j * cutoff n n j := by
  rw [tsum_eq_sum (s := region n)]
  · rw [corr,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [twistedCoefficient,Pi.mul_apply,mask_val,jacobiSym.mul_right' _ (dp V).ne' (dp U).ne',
      cutoff_eq]
    unfold w T
    push_cast
    ring
  · intro j hj
    have hle : n+n ≤ j := by simp [region] at hj; omega
    rw [cutoff_eq_zero (by positivity) (by exact_mod_cast hle),mul_zero]

lemma log_d {V : Finset ℕ} {n : ℕ} (hv : V ⊆ range (m n)) {q : ℕ} (hq : q ∈ rows n) :
    Real.log (d V) ≤ (V.card:ℝ)*Real.log n := by
  have hn := (row hq).1
  have ht : d V ≤ n^V.card := by
    unfold d
    refine le_trans (b := n^(V.erase 0).card) ?_ (Nat.pow_le_pow_right (by omega)
      (card_le_card (erase_subset ..)))
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi =>
      (below hq (mem_range.mp (hv (mem_of_mem_erase hi)))).le.trans hn.le)
  have h := Real.log_le_log (by exact_mod_cast dp V : (0:ℝ) < d V)
    (by exact_mod_cast ht : (d V:ℝ) ≤ (n:ℝ)^V.card)
  rwa [Real.log_pow] at h

def small (D : ℝ) := 1/(16*D)

set_option maxHeartbeats 1400000 in
lemma off {n : ℕ} {D : ℝ} {Y V U : Finset ℕ}
    (hD : 0 < D) (hd : Thin D) (hn : 4 ≤ n) (hm : 0 < m n)
    (hv : Fine n (small D) Y V) (hu : Fine n (small D) Y U)
    (ht : tag V = tag U) (hne : V ≠ U) :
    corr n V U ≤ (m n:ℝ)*Real.log n/4 := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (rows n).card from hm)
  have h1 := dp V
  have h2 := dp U
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  let _ : NeZero (d V*d U) := ⟨by positivity⟩
  have e := hd _ _ (cross_ne ht hne) n (by exact_mod_cast (show 2 ≤ n by omega))
  rw [← corr_eq,Complex.norm_real,Real.norm_eq_abs,Nat.cast_mul,
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at e
  have hs : (1:ℝ) ≤ V.card + (U.card:ℝ) := by
    have hz : 0 < V.card + U.card := by
      by_contra! h
      exact hne ((card_eq_zero.mp (by omega : V.card=0)).trans
        (card_eq_zero.mp (by omega : U.card=0)).symm)
    exact_mod_cast (show 1 ≤ V.card + U.card from hz)
  have h3 : Real.log 4 + (Real.log (d V)+Real.log (d U)) ≤
      2*((V.card:ℝ)+U.card)*Real.log n := by
    have he : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [log_d hv.1 hq,log_d hu.1 hq,mul_le_mul_of_nonneg_right hs hl]
  have hc : ((V.card:ℝ)+U.card)*Real.sqrt n ≤ 2*small D*m n := by
    linarith only [hv.2.1,hu.2.1]
  calc
    _ ≤ _ := (le_abs_self _).trans e
    _ ≤ D*Real.sqrt n*(2*((V.card:ℝ)+U.card)*Real.log n) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2*D*Real.log n*(((V.card:ℝ)+U.card)*Real.sqrt n) := by ring
    _ ≤ 2*D*Real.log n*(2*small D*m n) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold small;field_simp;ring

lemma row_mass {n : ℕ} (hn : 4 ≤ n) :
    (m n:ℝ)*Real.log n/2 ≤ ∑ j ∈ rows n, w n j := by
  rw [mul_div_assoc,m,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have h := (row hj).2.1
  have h2 : n ≤ j^2 := by nlinarith
  have hh := Real.log_le_log (by positivity : (0:ℝ) < n)
    (by exact_mod_cast h2 : (n:ℝ) ≤ (j:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  rw [w_on hj]
  linarith

set_option maxHeartbeats 1400000 in
lemma lower {n : ℕ} {Y : Finset ℕ} {c : ℝ} {S : Finset (Finset ℕ)}
    (hn : 4 ≤ n) (hf : ∀ V ∈ S, Fine n c Y V) (e : Bool × Bool)
    (ht : ∀ V ∈ S, tag V = e) :
    (m n:ℝ)*Real.log n/2 * S.card^2 ≤ ∑ V ∈ S, ∑ U ∈ S, corr n V U := by
  have hb : rows n ⊆ region n := fun j hj => mem_range.mpr (by have := (row hj).1;omega)
  let A := fun j => ∑ V ∈ S, ∑ U ∈ S, w n j * (T V j * T U j)
  have h1 (j : ℕ) : A j = w n j * (∑ V ∈ S, T V j)^2 := by
    unfold A
    rw [sq,sum_mul,mul_sum]
    exact sum_congr rfl (fun V _ => by rw [mul_sum,mul_sum])
  have h2 (j) (hj : j ∈ rows n) : A j = w n j * S.card^2 := by
    have he (V) (hv : V ∈ S) (U) (hu : U ∈ S) :=
      agree hj (hf V hv) (hf U hu) ((ht V hv).trans (ht U hu).symm)
    calc
      _ = ∑ _ ∈ S, ∑ _ ∈ S, w n j := by
        refine sum_congr rfl (fun V hv => sum_congr rfl (fun U hu => ?_))
        rw [he V hv U hu,mul_one]
      _ = _ := by simp [nsmul_eq_mul];ring
  have h3 : (∑ V ∈ S, ∑ U ∈ S, corr n V U) = ∑ j ∈ region n, A j := by
    unfold corr A
    simp_rw [sum_comm (t := region n)]
  rw [h3]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb (f:=A)
    (fun j _ _ => by rw [h1];exact mul_nonneg (w_bounds (by omega) j).1 (sq_nonneg _)))
  rw [sum_congr rfl h2,← sum_mul]
  exact mul_le_mul_of_nonneg_right (row_mass hn) (by positivity)

set_option maxHeartbeats 1400000 in
lemma gram {n : ℕ} {D : ℝ} {Y : Finset ℕ} {S : Finset (Finset ℕ)}
    (hD : 0 < D) (hd : Thin D) (hn : 4 ≤ n) (hm : 0 < m n)
    (hf : ∀ V ∈ S, Fine n (small D) Y V) (e : Bool × Bool)
    (ht : ∀ V ∈ S, tag V = e) :
    (S.card:ℝ)*m n*Real.log n ≤ 48*n := by
  by_cases hs : S.card = 0
  · rw [hs,Nat.cast_zero,zero_mul,zero_mul];positivity
  have hs0 : (0:ℝ) < S.card := by positivity
  let A := (m n:ℝ)*Real.log n/4
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hA : 0 ≤ A := by unfold A; positivity
  have hv (V) (hV : V ∈ S) :
      (∑ U ∈ S, corr n V U) ≤ 12*n + (S.card:ℝ)*A := by
    rw [← add_sum_erase S _ hV]
    refine add_le_add (diag (by omega) V) ?_
    refine (sum_le_card_nsmul _ _ A (fun U hU => ?_)).trans ?_
    · obtain ⟨he,hU⟩ := mem_erase.mp hU
      exact off hD hd hn hm (hf V hV) (hf U hU) ((ht V hV).trans (ht U hU).symm) he.symm
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset ..)) hA
  have h := (lower hn hf e ht).trans (sum_le_card_nsmul _ _ _ hv)
  rw [nsmul_eq_mul] at h
  unfold A at h
  apply le_of_mul_le_mul_left _ hs0
  linarith only [h]

def family (n : ℕ) (c : ℝ) (Y : Finset ℕ) :=
  (range (m n)).powerset.filter fun V =>
    (V.card:ℝ)*Real.sqrt n ≤ c*m n ∧ (rows n).filter (fun q => Odd (∑ j ∈ V, bit q j)) = Y

set_option maxHeartbeats 1400000 in
lemma family_bound {n : ℕ} {D : ℝ} (hD : 0 < D) (hd : Thin D)
    (hn : 4 ≤ n) (hm : 0 < m n) (Y : Finset ℕ) :
    ((family n (small D) Y).card:ℝ)*m n*Real.log n ≤ 192*n := by
  let F := family n (small D) Y
  let U := fun e => F.filter (fun V => tag V = e)
  have h1 (e) : ((U e).card:ℝ)*m n*Real.log n ≤ 48*n := by
    refine gram (Y:=Y) hD hd hn hm ?_ e (fun _ h => (mem_filter.mp h).2)
    intro V h
    have hv := mem_filter.mp (mem_filter.mp h).1
    exact ⟨mem_powerset.mp hv.1,hv.2⟩
  have h2 : F.card = ∑ e, (U e).card := by
    simpa [U] using (sum_fiberwise F tag (fun _ => (1:ℕ))).symm
  change (F.card:ℝ)*m n*Real.log n ≤ 192*n
  rw [h2,Nat.cast_sum,sum_mul,sum_mul]
  exact (sum_le_card_nsmul _ _ _ (fun e _ => h1 e)).trans_eq (by simp [nsmul_eq_mul];ring)

def ev (X : ℕ) := (Icc 2 X).filter Even
def bad (c : ℝ) (n : ℕ) := m n = 0 ∨
    ∃ Y ∈ (rows n).powerset, 192*(n:ℝ) < ((family n c Y).card:ℝ)*m n*Real.log n
def raw (n : ℕ) := (range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
def exceptions (X : ℕ) := (range (X+1)).filter fun n =>
    4 ≤ n ∧ n % 2 = 0 ∧ (raw n).card = 0

lemma ev_count (X : ℕ) : (ev X).card = X/2 := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1
  ext i
  simp only [ev,mem_filter,mem_Icc,mem_Ioc,even_iff_two_dvd]
  constructor
  · exact fun h => ⟨⟨by omega,h.1.2⟩,h.2⟩
  · intro h
    have := Nat.le_of_dvd h.1.1 h.2
    exact ⟨⟨this,h.1.2⟩,h.2⟩

lemma raw_row {n p : ℕ} (hn : 5 ≤ n) (he : n % 2 = 0)
    (hp : p ∈ raw n) (hd : n ≠ 2*p) : 0 < m n := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
  have h4 := h2.two_le
  have h5 := h3.two_le
  have h6 := h2.eq_two_or_odd
  have h7 := h3.eq_two_or_odd
  have e1 : Odd p := Nat.odd_iff.mpr (by omega)
  have e2 : Odd (n-p) := Nat.odd_iff.mpr (by omega)
  rw [m,card_pos]
  by_cases h : n < 2*p
  · exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),h,h2,e1,h3,e2⟩⟩
  · exact ⟨n-p,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h3,e2,
      by rwa [show n-(n-p) = p by omega],by rwa [show n-(n-p) = p by omega]⟩⟩

set_option maxHeartbeats 1400000 in
lemma few {D : ℝ} (hD : 0 < D) (hd : Thin D) (X : ℕ) :
    ((ev X).filter (bad (small D))).card ≤ 5 + (exceptions X).card + X.primeCounting := by
  have he : (ev X).filter (bad (small D)) ⊆
      range 5 ∪ exceptions X ∪ X.primesLE.image (fun p => 2*p) := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hx := (mem_Icc.mp hn).2
    rw [Nat.even_iff] at he
    by_cases h : n < 5
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr h))
    have ho : m n = 0 := by
      rcases hb with hz|⟨Y,_,hy⟩
      · exact hz
      · by_contra hm
        exact hy.not_ge (family_bound hD hd (by omega) (Nat.pos_of_ne_zero hm) Y)
    by_cases hr : (raw n).card = 0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),by omega,he,hr⟩))
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hr)
    have hd : n = 2*p := by
      by_contra h'
      exact (raw_row (by omega) he hp h').ne' ho
    exact mem_union_right _ (mem_image.mpr
      ⟨p,Nat.mem_primesLE.mpr ⟨by omega,(mem_filter.mp hp).2.1⟩,hd.symm⟩)
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans_eq (by rw [card_range])) card_image_le))

lemma logs {a C : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*(Real.log x)^d ≤ x^a := by
  have he := ((Real.tendsto_exp_div_pow_atTop d).comp
    (Real.tendsto_log_atTop.const_mul_atTop ha)).eventually_ge_atTop (C/a^d)
  filter_upwards [he,eventually_gt_atTop 1] with x h hx
  have hl := Real.log_pos hx
  change C/a^d ≤ Real.exp (a*Real.log x)/(a*Real.log x)^d at h
  rw [mul_pow,mul_comm a (Real.log x),← Real.rpow_def_of_pos (by positivity)] at h
  field_simp at h
  exact h

set_option maxHeartbeats 1400000 in
lemma main (G : GRH) : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ x : ℕ, 3 ≤ x ∧ ∀ X : ℕ, x ≤ X →
    (((ev X).filter (bad c)).card:ℝ) < ε*(ev X).card := by
  obtain ⟨D,hD,hd⟩ := thin G
  refine ⟨small D,by unfold small; positivity,?_⟩
  intro ε hε
  obtain ⟨C,N,hC,hE⟩ := Conjectures.Goldbach.GrhGoldbachExceptionDensity G
    (1/4) (by norm_num)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (logs (C:=12*C/ε) (by norm_num : (0:ℝ)<1/4) 0)
  have evn : ∀ᶠ X : ℕ in atTop,
      (((ev X).filter (bad (small D))).card:ℝ) < ε*(ev X).card := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3,ht,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (60/ε),
      Gap17.log_grows.eventually_ge_atTop (24/ε),
      Gap17.pnt.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
      with X hn hx ha hb hc hp
    have hx0 : (0:ℝ) < X := by positivity
    have h1 : ((exceptions X).card:ℝ) ≤ C*(X:ℝ)^((1:ℝ)/2+1/4) := hE X hn
    have h2 : 12*((exceptions X).card:ℝ) ≤ ε*X := by
      rw [pow_zero,mul_one,div_le_iff₀ hε] at ha
      have hm := mul_le_mul_of_nonneg_right ha
        (by positivity : 0 ≤ (X:ℝ)^((1:ℝ)/2+1/4))
      rw [mul_right_comm (_^_) ε,← Real.rpow_add hx0,
        show (1:ℝ)/4+(1/2+1/4) = 1 by norm_num,Real.rpow_one] at hm
      linarith
    change (X.primeCounting:ℝ)*Real.log X/X < 2 at hp
    rw [div_lt_iff₀ hx0] at hp
    have h3 : 12*(X.primeCounting:ℝ) ≤ ε*X := by
      have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg X.primeCounting)
      rw [← mul_div_assoc,div_le_iff₀ hε] at hh
      nlinarith [mul_lt_mul_of_pos_right hp hε]
    have h4 : (X:ℝ) ≤ 3*(ev X).card := by rw [ev_count]; exact_mod_cast (show X ≤ 3*(X/2) by omega)
    have h5 : (((ev X).filter (bad (small D))).card:ℝ) ≤ 5 + (exceptions X).card + X.primeCounting :=
      by exact_mod_cast few hD hd X
    change 60/ε < (X:ℝ) at hb
    rw [div_lt_iff₀ hε] at hb
    nlinarith [mul_le_mul_of_nonneg_left h4 hε.le]
  obtain ⟨x,hx⟩ := eventually_atTop.mp evn
  exact ⟨max 3 x,le_max_left _ _,fun X h => hx X ((le_max_right _ _).trans h)⟩

end
end WindowGram

theorem Conjectures.TriangleLogSaving.By03 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let m := fun n : ℕ => (rows n).card
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let inds := fun n : ℕ => Finset.range (m n)
let ev := fun X : ℕ => (Finset.Icc 2 X).filter Even
∃ c C : ℝ, 0 < c ∧ 0 < C ∧
let bad := fun n : ℕ => m n = 0 ∨
  ∃ Y ∈ (rows n).powerset,
    let H := (inds n).powerset.filter fun V =>
      (V.card:ℝ)*Real.sqrt n ≤ c*m n ∧ ((rows n).filter fun q => Odd (∑ j ∈ V, bit q j)) = Y
    C*(n:ℝ) < (H.card:ℝ)*m n*Real.log n
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
(((ev X).filter bad).card:ℝ) < ε*(ev X).card) := by
  classical
  obtain ⟨c,hc,h⟩ := WindowGram.main LFunction_eq_zero_re
  refine ⟨c,192,hc,by norm_num,?_⟩
  dsimp only
  intro ε hε
  obtain ⟨x,hx,he⟩ := h ε hε
  refine ⟨x,hx,?_⟩
  intro X hX
  apply lt_of_eq_of_lt _ (he X hX)
  congr 2
  ext n
  simp only [Finset.mem_filter,WindowGram.ev,WindowGram.bad,WindowGram.family,
    WindowGram.m,WindowGram.rows,WindowGram.bit]
  rfl
