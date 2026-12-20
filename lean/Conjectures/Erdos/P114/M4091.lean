import Conjectures.Erdos.P114.M2741
import Conjectures.Erdos.P114.M3952
import Conjectures.Erdos.P114.M2586
import Conjectures.Erdos.P114.M0710
import Conjectures.Erdos.P114.M0648
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Erdos.P114.M0718
section
noncomputable section
open Complex Finset MeasureTheory
open scoped ENNReal BigOperators
namespace EHP
namespace SepticChord
private def eval (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::as => a+t*eval t as
private def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::add as bs
private def scale (q : ℤ) (p : List ℤ) : List ℤ := p.map (q*·)
private def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)
private theorem eval_add (t : ℝ) (p q : List ℤ) :
    eval t (add p q)=eval t p+eval t q := by
  induction p generalizing q with
  | nil => simp [eval,add]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,Int.cast_add,ih]; ring
private theorem eval_scale (t : ℝ) (a : ℤ) (p : List ℤ) :
    eval t (scale a p)=a*eval t p := by
  induction p with
  | nil => simp [eval,scale]
  | cons b p ih =>
    change (↑(a*b):ℝ)+t*eval t (scale a p)=a*(b+t*eval t p)
    rw [Int.cast_mul,ih]
    ring
private theorem eval_mul (t : ℝ) (p q : List ℤ) :
    eval t (mul p q)=eval t p*eval t q := by
  induction p with
  | nil => simp [eval,mul]
  | cons a p ih =>
    rw [mul,eval_add,eval_scale,eval,eval,ih]
    push_cast
    ring
private theorem eval_nonneg (t : ℝ) (ht : 0≤t) (p : List ℤ)
    (h : p.all (fun a => decide (0≤a))=true) : 0≤eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ha : (0:ℝ) ≤ a := by exact_mod_cast h.1
    exact add_nonneg ha (mul_nonneg ht (ih h.2))
private structure State where
  prev : List ℤ
  curr : List ℤ
  margin : List ℤ
private def state : ℕ → State
  | 0 => ⟨[1],[103,126],[-57]⟩
  | k+1 =>
    let s := state k
    let i : ℤ := k
    ⟨s.curr,
      add (scale (14*(i+1)+1) (mul [103,126] s.curr))
        (scale (-280000*(i+1)*(7*i+1)) (mul [1,2,1] s.prev)),
      add (scale ((1400*(i+1))^2) (mul [1,2,1] s.margin))
        (scale 5000 (mul s.curr s.curr))⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem positive_coefficients :
    (state 16).margin.all (fun a => decide (0≤a))=true := by decide +kernel
private def weight (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1400*((k:ℝ)+1)*(1+t)*weight t k
private theorem weight_pos (t : ℝ) (ht : 0≤t) (k : ℕ) : 0<weight t k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [weight]; positivity
private theorem state_spec (t C : ℝ) (hC : 103+126*t=200*C*(1+t)) (k : ℕ) :
    let g := chordTaylorCoefficient (1/7) C
    eval t (state k).prev=weight t k*g k ∧
    eval t (state k).curr=weight t (k+1)*g (k+1) ∧
    eval t (state k).margin=(weight t k)^2*
      (5000*(∑ j∈range (k+1), g j^2)-5057) := by
  let g := chordTaylorCoefficient (1/7) C
  induction k with
  | zero =>
    simp only [state,eval,weight,chordTaylorCoefficient,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.cast_zero,zero_add,Int.cast_ofNat,one_mul,
      mul_zero,add_zero,one_pow]
    constructor
    · norm_num
    constructor
    · linear_combination hC
    · norm_num
  | succ k ih =>
    obtain ⟨h₀,h₁,hm⟩ := ih
    refine ⟨h₁,?_,?_⟩
    · change eval t (add _ _) = weight t (k+2)*g (k+2)
      rw [eval_add,eval_scale,eval_scale,eval_mul,eval_mul,h₀,h₁]
      simp only [eval,Int.cast_one,Int.cast_ofNat,mul_zero,add_zero,
        Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_natCast,mul_one]
      rw [show (103:ℝ)+t*126=200*C*(1+t) by linarith only [hC]]
      change _ = weight t (k+2)*chordTaylorCoefficient (1/7) C (k+2)
      rw [chordTaylorCoefficient]
      have hn : (k:ℝ)+2≠0 := by positivity
      simp only [weight,Nat.cast_succ]
      field_simp [hn]
      ring
    · change eval t (add _ _) = (weight t (k+1))^2*(5000*(∑ j∈range (k+2),g j^2)-5057)
      rw [Finset.sum_range_succ (f:=fun j => g j^2) (k+1),
        eval_add,eval_scale,eval_scale,eval_mul,eval_mul,hm,h₁]
      simp only [eval,Int.cast_one,Int.cast_ofNat,Int.cast_pow,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,mul_zero,add_zero,mul_one,weight,g]
      ring
theorem sum_squares_lower {C : ℝ} (hlo : 103/200≤C) (hhi : C<63/100) :
    5057/5000 ≤ ∑ k∈range 17, chordTaylorCoefficient (1/7) C k ^ 2 := by
  let t := (200*C-103)/(126-200*C)
  have hden : 0<126-200*C := by linarith only [hhi]
  have ht : 0≤t := div_nonneg (by linarith only [hlo]) hden.le
  have hC : 103+126*t=200*C*(1+t) := by dsimp only [t]; field_simp; ring
  have h := eval_nonneg t ht (state 16).margin positive_coefficients
  rw [(state_spec t C hC 16).2.2] at h
  have H := nonneg_of_mul_nonneg_right h (sq_pos_of_pos (weight_pos t ht 16))
  linarith only [H]
end SepticChord
theorem septic_chord_mean_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hlo : 7/9≤‖a-b‖/2) (hhi : ‖a-b‖/2≤6/7) :
    ENNReal.ofReal (5057/5000) ≤ ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b (1/7) z)
      ∂unitCircleProbability := by
  have hp := parallelogram_law_with_norm ℝ a b
  rw [ha,hb] at hp
  have hlow : 103/200 ≤ ‖a+b‖/2 := by
    by_contra! h
    have h₀ := sq_lt_sq' (by linarith only [norm_nonneg (a+b)] : -(103/200:ℝ)<‖a+b‖/2) h
    have h₁ := pow_le_pow_left₀ (by positivity : 0≤‖a-b‖/2) hhi 2
    nlinarith only [hp,h₀,h₁]
  have hhigh : ‖a+b‖/2 < 63/100 := by
    by_contra! h
    have h₀ := pow_le_pow_left₀ (by norm_num : 0≤(63/100:ℝ)) h 2
    have h₁ := pow_le_pow_left₀ (by norm_num : 0≤(7/9:ℝ)) hlo 2
    nlinarith only [hp,h₀,h₁]
  exact (ENNReal.ofReal_le_ofReal (SepticChord.sum_squares_lower hlow hhigh)).trans
    (mobius_pair_chord_taylor_lower a b ha hb (1/7) (by norm_num) 17 (by linarith only [hlow]))
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set
namespace EHP
open Certificates
theorem septic_upper_arc_excludes_maximizer (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hlo : 7/9≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤6/7) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) := by
  let m : ℝ := 5057/5000
  have hpair : PairMeanLowerAt 7 (diam (criticalValues p)) m := by
    intro a b ha hb hab
    have h₀ : 7/9≤‖a-b‖/2 := hab ▸ hlo
    have h₁ : ‖a-b‖/2≤6/7 := hab ▸ hhi
    simpa only [m,Nat.cast_ofNat,one_div] using septic_chord_mean_lower a b ha hb h₀ h₁
  refine not_maximizing_of_circular_arc_cost 7 6 (by decide) (A:=167/100)
    (L:=367/500) (K:=9/25) (gap:=181/250) (Or.inr ⟨rfl,by norm_num⟩)
    (18109/10000) (by norm_num) (by norm_num) (by norm_num) septic_universal_bounds.1
    ?_ ?_ (by simpa using hline) p hp hd hc m (by norm_num [m]) hpair ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert septic_universal_bounds.2 using 1; norm_num
  · apply CircularArcCell.lower_of_cover_with (fun _ => 5057/5000) 7 (by decide)
      FiniteCircle.septicUpperArcCells FiniteCircle.septicUpperArcCells_checked (by norm_num)
      (by simpa using hlo) (by simpa using hhi)
    intro C hC hgeo
    norm_num [m]
theorem septic_maximizer_remaining_short_arc (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/130) := by
  rcases septic_maximizer_remaining_arcs hline p hp hd hc hu hpos hm with h | h
  · exact h
  · exact False.elim (septic_upper_arc_excludes_maximizer hline p hp hd hc h.1.le h.2.le hm)
theorem septic_comparison_and_equality_of_short_arc (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/130) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (septic_maximizer_remaining_short_arc hline q hq hdeg hc hu hpos hm) hm
end EHP
end
end
section
noncomputable section
namespace EHP
private theorem short_interval_powers (x : ℝ) (hlo : 1/7≤x) (hhi : x≤1/6) :
    (3/2:ℝ)^x≤27/25 ∧ (3:ℝ)^x≤121/100 ∧
      (3/2:ℝ)^(4*x)≤33/25 ∧ (3:ℝ)^(-3*x)≤63/100 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3/2) hhi).trans
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hhi).trans
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3/2)
      (show 4*x≤2/3 by linarith)).trans
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
      (show -3*x≤-(3/7) by linarith)).trans
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 7,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
def movedCoreBound (U t : ℝ) :=
  (t*(100/33)+(t*(100/33))^2)*(U*(27/25)/(5/6))+11*t^2
theorem moved_core_error (x Y U τ t : ℝ) (hx₀ : 1/7≤x) (hx₁ : x≤1/6)
    (hY₀ : 0≤Y) (hY : Y≤U) (hτ : 0≤τ) (htt : τ≤t) (ht : t≤1/100) :
    seriesPerturbationFactor (τ*3)*(Y*(3/2:ℝ)^x/(1-x))+
      (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ movedCoreBound U t := by
  obtain ⟨h15,h3,-,-⟩ := short_interval_powers x hx₀ hx₁
  have ht₀ := hτ.trans htt
  have hU₀ := hY₀.trans hY
  have ht₂ := pow_le_pow_left₀ hτ htt 2
  have hd₂ := pow_le_pow_left₀ hτ (htt.trans ht) 2
  have hrad : 0≤1-(τ*3)^2 := by nlinarith only [hd₂]
  have hd : 99/100≤Real.sqrt (1-(τ*3)^2) := by
    nlinarith only [Real.sq_sqrt hrad,Real.sqrt_nonneg (1-(τ*3)^2),hd₂]
  have he : τ*3/Real.sqrt (1-(τ*3)^2)≤t*(100/33) := by
    apply (div_le_iff₀ (by linarith only [hd])).mpr
    nlinarith only [htt,mul_le_mul_of_nonneg_left hd ht₀]
  have he₂ := add_le_add he (pow_le_pow_left₀ (by positivity) he 2)
  have hM : Y*(3/2:ℝ)^x/(1-x)≤U*(27/25)/(5/6) :=
    div_le_div₀ (by positivity) (mul_le_mul hY h15 (by positivity) (hY₀.trans hY))
      (by norm_num) (by linarith)
  have hterm := mul_le_mul he₂ hM
    (div_nonneg (by positivity) (by linarith)) (by positivity)
  have hbig : (3:ℝ)^(2+x)≤11 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3)]
    norm_num
    linarith
  have hprod := mul_le_mul ht₂ hbig (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) _) (sq_nonneg t)
  have hedge : (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ 11*t^2 := by
    calc
      _ = ((1+x)/(2+x))*(τ^2*(3:ℝ)^(2+x)) := by ring
      _ ≤ 1*(t^2*11) := mul_le_mul ((div_le_one (by linarith)).mpr (by linarith))
        hprod (by positivity) zero_le_one
      _ = _ := by ring
  exact add_le_add hterm hedge
def movedStraightBound (x H t : ℝ) :=
  (4*(H*(121/100)*(1/2)^2/(44/25))+
    2*(2*H^2*(33/25)*(63/100)/(3*x*(1-(1/2:ℝ)^4))))*t/(1/3-t)
theorem moved_straight_error (x E H τ t : ℝ) (hx₀ : 1/7≤x) (hx₁ : x≤1/6)
    (hE₀ : 0≤E) (hH : 0≤H) (hE : E≤H^2) (hτ : 0≤τ) (htt : τ≤t) (ht : t≤1/100) :
    (4*(Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)))+
      2*(2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4))))*τ/(1/3-τ)
      ≤ movedStraightBound x H t := by
  obtain ⟨-,h3,h4,hneg⟩ := short_interval_powers x hx₀ hx₁
  have hroot : Real.sqrt E≤H := by nlinarith only [Real.sq_sqrt hE₀,hE,hH,Real.sqrt_nonneg E]
  have hr : 24/25≤Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(1/2:ℝ)^4),
      Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : 44/25≤(2-x)*Real.sqrt (1-(1/2:ℝ)^4) := by
    have hd := mul_le_mul (show (11/6:ℝ)≤2-x by linarith) hr
      (by norm_num : (0:ℝ)≤24/25) (by linarith : 0≤2-x)
    linarith only [hd]
  have hlin := div_le_div₀ (show 0≤H*(121/100)*(1/2:ℝ)^2 by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul hroot h3 (by positivity) hH)
      (by norm_num : (0:ℝ)≤(1/2:ℝ)^2)) (by norm_num : (0:ℝ)<44/25) hden
  have hnum := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2))
    h4 (by positivity) (by positivity)) hneg (by positivity) (by positivity)
  have xPos : 0<x := by linarith
  have ht₀ := hτ.trans htt
  have hdpos : 0<3*x*(1-(1/2:ℝ)^4) := mul_pos (by positivity) (by norm_num)
  have hquad := div_le_div_of_nonneg_right hnum hdpos.le
  have hb := add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hquad (by norm_num : (0:ℝ)≤2))
  unfold movedStraightBound
  have ha : 0≤2-x := by linarith
  have hb0 : 0≤4*(H*(121/100)*(1/2)^2/(44/25))+
      2*(2*H^2*(33/25)*(63/100)/(3*x*(1-(1/2:ℝ)^4))) := by positivity
  apply div_le_div₀ _ (mul_le_mul hb htt hτ hb0) (by linarith) (by linarith)
  positivity
def movedCurvedBound (N K H T t z : ℝ) :=
  2*(t/2+K*(3/5))*(2*N+2)*z+2*t*(363/100)*(T*H^2+2*H)
theorem moved_bent_error (N K H T τ t z s : ℝ) (hN : 6≤N) (hN₁ : N≤7)
    (hK : 0≤K) (hH : 0≤H) (hT : 0≤T) (hs : 0≤s) (hs₁ : s≤3)
    (hτ : 0≤τ) (htt : τ≤t) (hz : τ^(1-N⁻¹)≤z) :
    2*((1/(2*N))*(N-1)*τ+K*(3/5))*realBetaIntegral (N⁻¹/2) (1/2)*τ^(1-N⁻¹) +
      2*τ*s^(1+N⁻¹)*(T*H^2+2*H) ≤ movedCurvedBound N K H T t z := by
  have hN0 : 0<N := by linarith
  have hx₀ : 1/7≤N⁻¹ := by rw [←one_div N]; exact one_div_le_one_div_of_le hN0 hN₁
  have hx₁ : N⁻¹≤1/6 := by rw [←one_div N]; exact one_div_le_one_div_of_le (by norm_num) hN
  have hb := short_arc_beta_bound (N⁻¹/2) (by positivity)
  rw [show 1/(N⁻¹/2)=2*N by field_simp] at hb
  have hb' : realBetaIntegral (N⁻¹/2) (1/2)≤2*N+2 := by
    linarith only [hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : 1/(2*N)*(N-1)≤1/2 := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hct : 1/(2*N)*(N-1)*τ≤t/2 := by
    linarith only [mul_le_mul hl htt hτ (by norm_num : (0:ℝ)≤1/2)]
  have hf := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hct (le_refl (K*(3/5)))) (by norm_num : (0:ℝ)≤2))
      hb' (realBetaIntegral_pos _ _ (by positivity) (by norm_num)).le
      (by have : 0≤t := hτ.trans htt; positivity))
    hz (Real.rpow_nonneg hτ _) (by have : 0≤t := hτ.trans htt; positivity)
  have h3 := (short_interval_powers _ hx₀ hx₁).2.1
  have hp : s^(1+N⁻¹)≤363/100 := by
    apply (Real.rpow_le_rpow hs hs₁ (by positivity : 0≤1+N⁻¹)).trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]
    linarith only [h3]
  exact add_le_add hf (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left htt (by norm_num : (0:ℝ)≤2)) hp
      (Real.rpow_nonneg hs _) (by have : 0≤t := hτ.trans htt; positivity)) (by positivity))
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal
namespace EHP
private theorem short_family_at_cutoff (n : ℕ) (K H U t z L τ : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (hH : 0≤H) (hU : mobiusUniversalBound n≤U)
    (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H^2)
    (hτ : 0<τ) (htt : τ≤t) (ht : t≤1/100) (hz : t^(1-(n:ℝ)⁻¹)≤z)
    (hcost : movedCoreBound U t + movedStraightBound (n:ℝ)⁻¹ H t +
      movedCurvedBound n K H (if n=6 then (5/2:ℝ) else 21/10) t z ≤ L)
    (hline : CollinearLineBound n L) : ShortArcFamilyStrict n τ := by
  have h67 : n=6 ∨ n=7 := hnK.imp And.left And.left
  have hN : (6:ℝ)≤n ∧ (n:ℝ)≤7 := by rcases h67 with rfl | rfl <;> norm_num
  have hx : 1/7≤(n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹≤1/6 := by rcases h67 with rfl | rfl <;> norm_num
  have hK : 0≤K := by rcases hnK with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hT : 0≤(if n=6 then (5/2:ℝ) else 21/10) := by split <;> norm_num
  have hs := moved_cutoff_three_radius τ hτ (htt.trans ht)
  have hpwr := (Real.rpow_le_rpow hτ.le htt (by linarith only [hx.2] : 0≤1-(n:ℝ)⁻¹)).trans hz
  apply short_arc_family_of_moved_bounds n (by omega) τ L
    (movedCoreBound U t) (movedStraightBound (n:ℝ)⁻¹ H t)
    (movedCurvedBound n K H (if n=6 then (5/2:ℝ) else 21/10) t z)
    hτ (by linarith only [ht,htt]) (by linarith only [hs.1]) hline hcost
  · exact moved_core_error _ _ U τ t hx.1 hx.2 (mobiusUniversalBound_nonneg n (by omega))
      hU hτ.le htt ht
  · exact moved_straight_error _ _ H τ t hx.1 hx.2 (mobius_energy_bounds n (by omega)).1
      hH hE hτ.le htt ht
  · intro q hq hd hc hcv
    apply (moved_six_seven_curved_tail n K H hnK q hq hd hc τ hτ (htt.trans ht) hcv hH hE).trans
    exact moved_bent_error n K H _ τ t z _ hN.1 hN.2 hK hH hT (by linarith only [hs.1])
      hs.2 hτ.le htt hpwr
private theorem small_universal_of_energy (n : ℕ) (E : ℝ) (hE₀ : 0≤E)
    (hE : mobiusUniversalBound n/(2*Real.pi)-1≤E) :
    mobiusUniversalBound n ≤ (44/7)*(1+E) := by
  have hu := (div_le_iff₀ Real.two_pi_pos).mp
    (show mobiusUniversalBound n/(2*Real.pi)≤1+E by linarith only [hE])
  have hπ : 2*Real.pi≤44/7 := by linarith only [Real.pi_lt_d4]
  linarith only [hu,mul_le_mul_of_nonneg_left hπ (show 0≤1+E by positivity)]
private theorem sextic_family_to_213 (τ : ℝ) (hτ : 0<τ) (htt : τ≤1/213)
    (hline : CollinearLineBound 6 (73/100)) : ShortArcFamilyStrict 6 τ := by
  apply short_family_at_cutoff 6 (27/100) (49/40) 16 (1/213) (287/25000) (73/100) τ
    (Or.inl ⟨rfl,rfl⟩) (by norm_num) _ (sextic_universal_bounds.1.trans (by norm_num))
    hτ htt (by norm_num) _ _ hline
  · exact (small_universal_of_energy 6 _ (by norm_num : (0:ℝ)≤14963/10000) sextic_universal_bounds.1).trans
      (by norm_num)
  · apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/213)]
    norm_num [Real.rpow_natCast]
  · norm_num [movedCoreBound,movedStraightBound,movedCurvedBound]
private theorem septic_family_to_259 (τ : ℝ) (hτ : 0<τ) (htt : τ≤1/259)
    (hline : CollinearLineBound 7 (367/500)) : ShortArcFamilyStrict 7 τ := by
  apply short_family_at_cutoff 7 (9/25) (27/20) 18 (1/259) (43/5000) (367/500) τ
    (Or.inr ⟨rfl,rfl⟩) (by norm_num) _ (septic_universal_bounds.1.trans (by norm_num))
    hτ htt (by norm_num) _ _ hline
  · exact (small_universal_of_energy 7 _ (by norm_num : (0:ℝ)≤18109/10000) septic_universal_bounds.1).trans
      (by norm_num)
  · apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 7,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/259)]
    norm_num [Real.rpow_natCast]
  · norm_num [movedCoreBound,movedStraightBound,movedCurvedBound]
theorem septic_short_arc_from_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hmax : diam (criticalValues p)/2≤1/130) :
    length p < length (model 7) := by
  apply short_arc_strict_of_chord_family 7 (by decide) (1/130) (by norm_num) _ p hp hd hc hu hpos hmax
  intro τ hτ ht hchord
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hchord
  exact septic_family_to_259 τ hτ (by linarith only [hsq,hch]) hline
theorem sextic_short_arc_to_107 (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hmax : diam (criticalValues p)/2≤1/107) :
    length p < length (model 6) := by
  apply short_arc_strict_of_chord_family 6 (by decide) (1/107) (by norm_num) _ p hp hd hc hu hpos hmax
  intro τ hτ ht hchord
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hchord
  exact sextic_family_to_213 τ hτ (by linarith only [hsq,hch]) hline
theorem septic_comparison_and_equality_of_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_short_arc hline _ p hp hd
  intro q hq hdeg hc hu hint _
  exact septic_short_arc_from_line hline q hq hdeg hc hu
    (by linarith only [hint.1]) hint.2.le
theorem sextic_maximizer_short_middle_arc (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/107) (1/54) := by
  have prev := sextic_maximizer_remaining_arc hline p hp hd hc hu hpos hm
  refine ⟨lt_of_not_ge ?_,prev.2⟩
  intro hs
  have hstrict := sextic_short_arc_to_107 hline p hp hd hc hu hpos hs
  have hmodel := hm (model 6) (monic_X_pow_sub_C 1 (by decide)) (natDegree_X_pow_sub_C (1:ℂ))
  exact (not_lt_of_ge hmodel) hstrict
theorem sextic_comparison_and_equality_of_short_middle_arc (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/107) (1/54) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (sextic_maximizer_short_middle_arc hline q hq hdeg hc hu hpos hm) hm
end EHP
end
end
