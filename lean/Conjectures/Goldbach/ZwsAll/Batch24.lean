import Conjectures.Goldbach.ZwsAll.Batch22
import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch20

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedArchPrimitive -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds
open PoissonMassBound PrimitiveQuadraticBound SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem cubic_marked {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (g : GRH) (hq : q≠1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2≤x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)+fee χ*(100/193))*(sqrt x+12/x)+1/2+12/(7*x) := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W x))
  let T := fun j => smoothlimit_laplace (W x) (GoldbachR581.dirichletTrivialZero χ j)
  have hh := critical_bound g.complete hp hx
  have hn := (norm_tsum_le_tsum_norm hh.1).trans hh.2
  change ‖∑' z, F z‖ ≤ _ at hn
  have hx0 : 0<x := by linarith
  have hc := mul_le_mul_of_nonneg_left (marked_mass g hq hp)
    (show 0 ≤ (sqrt x+12/x)*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 1/2+12/(7*x) := (trivsharp χ hx).2.2
  have hpsi := smoothlimit_gm_continuous_formula g.complete hp (Complex.continuous_ofReal.comp (betalap_window_continuous x))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx) hh.1
  change smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = _ at hpsi
  rw [real_sum χ hx, ite_eq_right hq,zero_sub] at hpsi
  change psiReal χ x = -(∑' j,T j) - (∑' z,F z) at hpsi
  have hsum := norm_sub_le (-(∑' j,T j)) (∑' z,F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hn,hc,ht,hsum]

set_option maxHeartbeats 1200000 in
def tail (N f : ℕ) := 1/2+(log f+70)*(N:ℝ)^(-(1/4:ℝ))

set_option maxHeartbeats 1200000 in
theorem nonprincipal {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (g : GRH) (hq : q ≠ 1) (hp : χ.IsPrimitive) (hN : 16 ≤ (N:ℝ)) :
    ‖Q N χ - centerTerm N q‖ ≤ √N*(eta*log q+fee χ*(100/193)) + tail N q := by
  have hn : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N:ℝ))
  rw [Q_eq_closed hn,centerTerm,delta,ite_eq_right hq,zero_mul,Complex.ofReal_zero,sub_zero]
  unfold eta tail
  generalize (N:ℝ) = x at hN ⊢
  have hx : 0 < x := by linarith
  have hlarge := hN
  have hlq := log_natCast_nonneg q
  have hpow : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h := cubic_marked g hq hp (show 2≤x by linarith)
  have h4 : (4:ℝ) ≤ x^(3/4:ℝ) := by
    calc
      _ ≤ (16:ℝ)^(3/4:ℝ) := by
        rw [show (3/4:ℝ) = (1/4:ℝ)*(3:ℕ) by norm_num,rpow_mul (by norm_num : (0:ℝ)≤16),hpow]
        norm_num
      _ ≤ _ := rpow_le_rpow (by norm_num) hlarge (by norm_num)
  have h4x : 4/x ≤ x^(-(1/4:ℝ)) := by
    apply (div_le_iff₀ hx).mpr
    calc
      4 ≤ x^(3/4:ℝ) := h4
      _ = x^(-(1/4:ℝ) + 1) := by norm_num
      _ = x^(-(1/4:ℝ))*x := by rw [rpow_add hx, rpow_one]
  have hT : 12/(7*x) ≤ 70*(4/x) := by
    rw [show 12/(7*x)=(12/7)/x by ring,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hx.le
  have hm : ((50/193:ℝ)*log (q:ℝ)+fee χ*(100/193))*(12/x) ≤ log (q:ℝ)*(4/x) := by
    rw [←mul_div_assoc _ 12 x,←mul_div_assoc _ 4 x]
    exact div_le_div_of_nonneg_right (by linarith only [hlq,fee_le χ]) hx.le
  have hm' := mul_le_mul_of_nonneg_left h4x (show 0≤log (q:ℝ)+70 by linarith)
  linarith only [h,hT,hm,hm']

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedArchStar -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets
variable {N f q : ℕ} {z ε : ℝ}

def Cost (N : ℕ) (z : ℝ) (q : ℕ) (ε : ℝ) := ∀ {f : ℕ} [NeZero f], (f:ℝ) ≤ √N →
  ∀ χ : DirichletCharacter ℂ f,
    ‖starQ N (starPrimes N z q) χ - Q N χ‖ + tail N f ≤ ε*√N

theorem high_cost (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (q : ℕ) :
    Cost N z q 0.001 := by
  intro f inst hf χ
  have hn : 0 < N := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have he : ∀ p ∈ starPrimes N z q, Nat.Prime p :=
    fun _ hp => ((mem_starPrimes hn).mp hp).1
  exact (add_le_add_left (starQ_log hn he χ) _).trans (star_cost_budget hL hz q hf)

theorem micro_cost (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hq : (q:ℝ) ≤ √N) : Cost N z q 0.004 := by
  intro f inst hf χ
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let s := starPrimes N z q
  have hs := starQ_geometric hn (E:=s)
    (fun p h => ((mem_starPrimes hn).mp h).1) χ
  have hc := sum_filter_add_sum_filter_not s (fun p => p ≤ 240) Micro.weight
  have ha := Micro.short (s:=s.filter (fun p => p ≤ 240))
    (fun p h => ⟨((mem_starPrimes hn).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hb := Micro.long hn hu hq (s:=s.filter (fun p => ¬p ≤ 240)) (by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := (mem_starPrimes hn).mp hm
    have ht : (240:ℝ) < p := by exact_mod_cast lt_of_not_ge hp
    exact ⟨hpr,lt_of_not_ge hp,hh.resolve_left (by linarith)⟩)
  have hd := add_le_add ha hb
  rw [hc] at hd
  have he := hs.trans hd
  unfold s at he
  unfold tail
  linarith only [he,Micro.bound hn hl hu hf]

theorem main_estimate [NeZero f] (g : GRH) (hN : 16 ≤ (N:ℝ))
    (hc : Cost N z q ε) {M K : ℝ} (hf : (f:ℝ) ≤ √N) (hl : log f ≤ M)
    (hk : 1.06 ≤ eta*M + K) (hk₀ : 0 ≤ K)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤
      √N*(eta*M + fee χ*(100/193) + ε + K*delta f) := by
  have ht : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N:ℝ))
  have hq : ‖Q N χ - centerTerm N f‖ ≤
      √N*(eta*M + fee χ*(100/193) + K*delta f) + tail N f := by
    by_cases he : f=1
    · refine (g.quadratic ht hp).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) _)
      rw [C,delta,ite_eq_left he,show log f=0 by rw [he,Nat.cast_one,log_one]]
      linarith only [hk,fee_lower χ]
    rw [delta,ite_eq_right he,mul_zero,add_zero]
    refine (nonprincipal g he hp hN).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) (sqrt_nonneg _)) _)
    exact mul_le_mul_of_nonneg_left hl (by norm_num [eta])
  rw [←sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  exact (norm_add_le _ _).trans (by linarith only [hc hf χ,hq])

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedArchOrthogonal -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Finset Real Local DirichletCharacter
open scoped Classical
local instance weiRootsGlobalOrderedArchOrthogonal (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m
variable {m d n : ℕ} [NeZero m] [NeZero d]

def induced (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d) :=
  (tensor ψ χ).primitiveCharacter

theorem at_neg (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d) :
    induced ψ χ (-1) = ψ (-1) * χ (-1) := by
  rw [induced,primitive_neg,tensor,MulChar.mul_apply]
  have h₁ := changeLevel_eq_cast_of_dvd' ψ (dvd_mul_right m d)
    (a:=-1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))
  have h₂ := changeLevel_eq_cast_of_dvd' χ (dvd_mul_left d m)
    (a:=-1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))
  simpa using congrArg₂ (· * ·) h₁ h₂

theorem at_small (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d)
    (hn : n.Coprime m) : induced ψ χ n = ψ n * χ.primitiveCharacter n := by
  have h := primitiveCharacter_changeLevel_apply (dvd_mul_right m d) ψ (n:ℤ)
  have h' := primitiveCharacter_changeLevel_apply (dvd_mul_left d m) χ (n:ℤ)
  simp only [Int.cast_natCast] at h h'
  have hx := ψ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)
  simp only [Int.cast_natCast] at hx
  have hzero : (changeLevel (dvd_mul_right m d) ψ).primitiveCharacter n ≠ 0 := by
    rw [h,hx]
    simpa using (apply_ne_zero_iff ψ (n:ℤ)).mpr (Nat.isCoprime_iff_coprime.mpr hn)
  rw [induced,tensor,primitive_translate _ _ hzero,h,h',hx]

theorem cancel (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hn : n ∈ small) (hc : n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ n).re) = 0 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have he : (n:ZMod m) ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),← Nat.cast_one (R:=ZMod m),
      ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  simp_rw [at_small _ _ hc]
  rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ he,zero_mul,Complex.zero_re]

theorem saving_sum (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hc : ∀ n ∈ small, n.Coprime m) :
    0.292*m.totient ≤ ∑ ψ : DirichletCharacter ℂ m, saving (induced ψ χ) := by
  unfold saving
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_right small_lower (Nat.cast_nonneg _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum,sum_add_distrib,cancel χ hm hn (hc n hn),sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_one,add_zero]

theorem fee_sum (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hc : ∀ n ∈ small, n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, fee (induced ψ χ)) ≤ -0.5305*m.totient := by
  have he : (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ (-1)).re) = 0 := by
    simp_rw [at_neg]
    rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ (neg_ne (by omega : 2 < m)),
      zero_mul,Complex.zero_re]
  unfold fee
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    sum_const,sum_const,card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [saving_sum χ hm hc]

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedArchAverage -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
local instance weiRootsGlobalOrderedArchAverage (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m
variable {N m d q : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}

set_option maxHeartbeats 1800000 in
theorem tensor_one (hc : m.Coprime d) (ψ : DirichletCharacter ℂ m)
    (χ : DirichletCharacter ℂ d) :
    (tensor ψ χ).conductor = 1 ↔ ψ = 1 ∧ χ = 1 := by
  rw [← eq_one_iff_conductor_eq_one]
  by_cases h : ψ = 1
  · simp [tensor,h,changeLevel_eq_one_iff]
  simp [h,tensor_ne_one hc h χ]

set_option maxHeartbeats 1800000 in
theorem average (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 13 ≤ m) (hsmall : ∀ n ∈ small, n.Coprime m)
    (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5305*(100/193)-ε-B)*m.totient)
    (χ : DirichletCharacter ℂ d) :
    (∑ ψ : DirichletCharacter ℂ m,
       ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖) ≤
      (m.totient:ℝ)*(√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  have h₁ (ψ : DirichletCharacter ℂ m) (_ : ψ ∈ univ) :
      ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖ ≤
      √N*(eta*log ((m*d:ℕ):ℝ)+fee (induced ψ χ)*(100/193)+ε +
          (if ψ = 1 then K else 0)) := by
    let ξ := tensor ψ χ
    have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hlevel : (ξ.conductor:ℝ) ≤ ((m*d:ℕ):ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos _) ξ.conductor_dvd_level)
    have hl := log_le_log (Nat.cast_pos.mpr (NeZero.pos ξ.conductor) : 0 < (ξ.conductor:ℝ)) hlevel
    rw [induced_star he]
    refine (main_estimate g hN ht (hlevel.trans h) hl hk hk₀ ξ.primitiveCharacter_isPrimitive).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply add_le_add_right
    change K * delta (tensor ψ χ).conductor ≤ _
    by_cases hψ : ψ = 1 <;> by_cases hχ : χ = 1 <;> simp [delta,tensor_one hc,hψ,hχ,hk₀]
  apply le_trans (sum_le_sum h₁)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul,← sum_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_left_comm (m.totient:ℝ) (√(N:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  linarith only [fee_sum χ hm hsmall,hb]

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedArchHit -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
local instance weiRootsGlobalOrderedArchHit (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m
variable {N m d q : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}

set_option maxHeartbeats 1800000 in
theorem hit {w : ℕ → ℝ} (hw : Support N (m*d) w) (hN : N.Coprime m)
    (hc : m.Coprime d) (χ : DirichletCharacter ℂ d) :
    ∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ *
      (transform N w (tensor ψ χ) - centerTerm N (tensor ψ χ).conductor) =
    (m.totient:ℂ) * (transform N (fun n => if m ∣ N-n then w n else 0) χ -
      @ite ℂ (χ = 1) (Classical.propDecidable _) (((N:ℝ)/6/m.totient:ℝ):ℂ) 0) := by
  have hi : IsUnit (N : ZMod m)⁻¹ := by
    have hu := (ZMod.isUnit_iff_coprime N m).mpr hN
    have h : IsUnit ((N:ℤ) : ZMod m) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  have h₁ : transform N w χ - transform N (off N m w) χ =
      transform N (fun n => if m ∣ N-n then w n else 0) χ := by
    unfold transform
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : m ∣ N-n <;> simp [off,h]
  have ht : (m.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [mul_sub, sum_sub_distrib]
  rw [hit_transform hw hN,h₁]
  congr 1
  by_cases hχ : χ = 1
  · simp [centerTerm,delta,tensor_one hc,hχ,ite_mul,apply_ite Complex.ofReal,mul_ite,MulChar.one_apply hi,
      mul_div_cancel₀ _ ht]
  simp [centerTerm,delta,tensor_one hc,hχ]

set_option maxHeartbeats 1800000 in
theorem band (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 13 ≤ m) (hsmall : ∀ n ∈ small, n.Coprime m)
    (hc : m.Coprime d) (hunit : N.Coprime m) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5305*(100/193)-ε-B)*m.totient) :
    Local.Band N d (fun n => if m ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/m.totient) (√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  intro χ
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (hit (star_support he) hunit hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (average g hN ht hm hsmall hc h he hk hk₀ hb χ)
  refine sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedArchBand -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local
open scoped Classical
variable {N q Q d : ℕ} [NeZero Q] [NeZero d] {z : ℝ}

omit [NeZero Q] [NeZero d] in
set_option maxHeartbeats 1800000 in
theorem facts (hl : 21 ≤ log N) (hp : q.Prime) (hb : 13 ≤ q)
    (he : Q=q ∨ Q=q^2)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    16 ≤ (N:ℝ) ∧ q ≤ Q ∧ q-1 ≤ Q.totient ∧ (∀ n ∈ small, n.Coprime Q) ∧
    (∀ p, Nat.Prime p → p ∣ Q*d → p ∈ starPrimes N z q) := by
  have hn : 0 < N := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have ht := add_one_le_exp (log N)
  rw [exp_log (by positivity)] at ht
  refine ⟨by linarith only [hl,ht],?_,?_,?_,?_⟩
  · rcases he with rfl|rfl
    · exact le_rfl
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  · rcases he with rfl|rfl
    · exact (Nat.totient_prime hp).ge
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
    exact Nat.le_mul_of_pos_left _ hp.pos
  · intro n h
    obtain ⟨ha,hb'⟩ := mem_Icc.mp h
    have hc := (hp.coprime_iff_not_dvd.mpr (show ¬q∣n from
      fun hh => (show n < q by omega).not_ge (Nat.le_of_dvd (by omega) hh))).symm
    rcases he with he|he <;> rw [he]
    · exact hc
    exact hc.pow_right _
  intro p hpr h
  rcases hpr.dvd_mul.mp h with h|h
  · have hq : p ∣ q := by
      rcases he with he|he <;> rw [he] at h
      · exact h
      exact hpr.dvd_of_dvd_pow h
    exact (mem_starPrimes hn).mpr ⟨hpr,Or.inr (Or.inr
      ((Nat.dvd_prime hp).mp hq |>.resolve_left hpr.ne_one))⟩
  exact hd p hpr h

set_option maxHeartbeats 1800000 in
theorem band_micro (g : GRH) (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hp : q.Prime) (hb : 13 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.207)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 21 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 2.5 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 13)
      (le_trans (by exact_mod_cast hb : (13:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 13) 118
    norm_num at ht
    linarith only [ht]
  refine band (K:=0.42) g hm (micro_cost hl hu hz (hqd.trans h)) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (12:ℝ) ≤ Q.totient := by exact_mod_cast (show 12 ≤ Q.totient by omega)
  linarith only [hφ']

set_option maxHeartbeats 1800000 in
theorem band_high (g : GRH) (hl : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (hp : q.Prime) (hb : 59 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.27)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 21 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 4 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 59)
      (le_trans (by exact_mod_cast hb : (59:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 59) 188
    norm_num at ht
    linarith only [ht]
  refine band (K:=0.1) g hm (high_cost hl hz q) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (58:ℝ) ≤ Q.totient := by exact_mod_cast (show 58 ≤ Q.totient by omega)
  linarith only [hφ']

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyAverage -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets Local DirichletCharacter
open scoped Classical
local instance weiRootsGlobalOrderedEarlyAverage (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m
set_option maxHeartbeats 1800000 in
def tiny := Icc 2 10
set_option maxHeartbeats 1800000 in
lemma tiny_lower : 0.285 ≤ ∑ n ∈ tiny, coeff n := by
  have h2 : 128/1000 ≤ coeff 2 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 2 = 2^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h3 : 76/1000 ≤ coeff 3 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 3 = 3^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h4 : 23/1000 ≤ coeff 4 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 4 = 2^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h5 : 32/1000 ≤ coeff 5 := by
    refine coeff_lower (a:=1608/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 5 = 5^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<5) 74
    norm_num at h
    linarith only [h]
  have h7 : 17/1000 ≤ coeff 7 := by
    refine coeff_lower (a:=1945/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 7 = 7^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<7) 90
    norm_num at h
    linarith only [h]
  have h8 : 4/1000 ≤ coeff 8 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 8 = 2^3 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h9 : 5/1000 ≤ coeff 9 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 9 = 3^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  rw [tiny,show Icc 2 10 = Ico 2 11 by decide,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]
  linarith only [h2,h3,h4,h5,h7,h8,h9,coeff_pos 6,coeff_pos 10]

variable {N m d q n : ℕ} [NeZero m] [NeZero d] {z ε K B : ℝ}
set_option maxHeartbeats 1800000 in
theorem cancel (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hn : n ∈ tiny) (hc : n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ n).re) = 0 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have he : (n:ZMod m) ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),← Nat.cast_one (R:=ZMod m),
      ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  simp_rw [at_small _ _ hc]
  rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ he,zero_mul,Complex.zero_re]

set_option maxHeartbeats 1800000 in
theorem saving_sum (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hc : ∀ n ∈ tiny, n.Coprime m) :
    0.285*m.totient ≤ ∑ ψ : DirichletCharacter ℂ m, saving (induced ψ χ) := by
  unfold saving
  rw [sum_comm]
  refine le_trans (b:=∑ n ∈ tiny, ∑ ψ : DirichletCharacter ℂ m, coeff n * (1+(induced ψ χ n).re)) ?_ ?_
  swap
  ·
    refine sum_le_sum_of_subset_of_nonneg (show tiny ⊆ small by decide) ?_
    intro n _ _
    refine sum_nonneg fun ψ _ => mul_nonneg (coeff_pos n) ?_
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm (induced ψ χ n)).trans
      ((induced ψ χ).norm_le_one _))).1]
  refine le_trans (mul_le_mul_of_nonneg_right tiny_lower (Nat.cast_nonneg _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum,sum_add_distrib,cancel χ hm hn (hc n hn),sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_one,add_zero]

set_option maxHeartbeats 1800000 in
theorem fee_sum (χ : DirichletCharacter ℂ d) (hm : 11 ≤ m)
    (hc : ∀ n ∈ tiny, n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, fee (induced ψ χ)) ≤ -0.5235*m.totient := by
  have he : (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ (-1)).re) = 0 := by
    simp_rw [at_neg]
    rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ (neg_ne (by omega : 2 < m)),
      zero_mul,Complex.zero_re]
  unfold fee
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    sum_const,sum_const,card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [saving_sum χ hm hc]

set_option maxHeartbeats 1800000 in
theorem average (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 11 ≤ m) (hsmall : ∀ n ∈ tiny, n.Coprime m)
    (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5235*(100/193)-ε-B)*m.totient)
    (χ : DirichletCharacter ℂ d) :
    (∑ ψ : DirichletCharacter ℂ m,
       ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖) ≤
      (m.totient:ℝ)*(√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  have h₁ (ψ : DirichletCharacter ℂ m) (_ : ψ ∈ univ) :
      ‖transform N (starWeight N (starPrimes N z q)) (tensor ψ χ) -
         centerTerm N (tensor ψ χ).conductor‖ ≤
      √N*(eta*log ((m*d:ℕ):ℝ)+fee (induced ψ χ)*(100/193)+ε +
          (if ψ = 1 then K else 0)) := by
    let ξ := tensor ψ χ
    have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hlevel : (ξ.conductor:ℝ) ≤ ((m*d:ℕ):ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos _) ξ.conductor_dvd_level)
    have hl := log_le_log (Nat.cast_pos.mpr (NeZero.pos ξ.conductor) : 0 < (ξ.conductor:ℝ)) hlevel
    rw [induced_star he]
    refine (main_estimate g hN ht (hlevel.trans h) hl hk hk₀ ξ.primitiveCharacter_isPrimitive).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply add_le_add_right
    change K * delta (tensor ψ χ).conductor ≤ _
    by_cases hψ : ψ = 1 <;> by_cases hχ : χ = 1 <;> simp [delta,tensor_one hc,hψ,hχ,hk₀]
  apply le_trans (sum_le_sum h₁)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul,← sum_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_left_comm (m.totient:ℝ) (√(N:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  linarith only [Early.fee_sum χ hm hsmall,hb]

set_option maxHeartbeats 1800000 in
theorem band (g : GRH) (hN : 16 ≤ (N:ℝ)) (ht : Cost N z q ε)
    (hm : 11 ≤ m) (hsmall : ∀ n ∈ tiny, n.Coprime m)
    (hc : m.Coprime d) (hunit : N.Coprime m) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ m*d → p ∈ starPrimes N z q)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (0.5235*(100/193)-ε-B)*m.totient) :
    Local.Band N d (fun n => if m ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/m.totient) (√N*(eta*log ((m*d:ℕ):ℝ)-B)) := by
  intro χ
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (hit (star_support he) hunit hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (Early.average g hN ht hm hsmall hc h he hk hk₀ hb χ)
  refine sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)

end SpectralChen.Intervals.Rows.Quadratic.Mark.Early
end
end

/- SpectralChen.Reflection.GlobalOrderedShortTheta -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal

variable {x a d : ℝ} {y i : ℕ}

theorem theta_base (g : GRH) (ha : 9 ≤ a) (hx : a ≤ x) (hd : 0 ≤ d)
    (he : 0.04*a^2 ≤ d*exp (a/2)) :
    Chebyshev.theta (exp x) ≤ (1+d)*exp x := by
  have hle : x ≤ a*exp ((x-a)/4) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((x-a)/4))
      (show 0 ≤ a by linarith)
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a-4 by linarith)]
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ x) hle 2) (by norm_num : (0:ℝ) ≤ 0.04)
  rw [mul_pow,← exp_nat_mul,← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [mul_assoc,← exp_add,show a/2+↑(2:ℕ)*((x-a)/4) = x/2 by push_cast;ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos (x/2)).le
  have h₄ : exp (x/2)*exp (x/2) = exp x := by rw [← exp_add]; congr 1; ring
  have h := (abs_le.mp (psi_error g (ha.trans hx))).2
  refine (Chebyshev.theta_le_psi _).trans ?_
  rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add] at h
  unfold Chebyshev.psi
  have h₅ : d*(exp (x/2)*exp (x/2)) = d*exp x := by rw [h₄]
  nlinarith only [h,h₃,h₅,
    show 0 ≤ exp (x/2)*x^2 by positivity]

theorem theta (g : GRH) (h : (y:ℝ) ≤ 128*x+i) :
    Chebyshev.theta (exp x) ≤ (density y i:ℝ)/1000 * exp x := by
  unfold density
  split
  · rename_i hi
    have he : 0.04*16^2 ≤ 0.004*exp (16/2) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 8
      rw [← exp_nat_mul] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1004:ℕ):ℝ)/1000 = 1+0.004 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  split
  · rename_i hi
    have he : 0.04*13^2 ≤ 0.011*exp (13/2) := by
      have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
        (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) 6)
        (show (1.6:ℝ) ≤ exp 0.5 by
          have hr := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 3
          norm_num [sum_range_succ] at hr; linarith)
        (by norm_num) (by positivity)
      rw [← exp_nat_mul,← exp_add] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1011:ℕ):ℝ)/1000 = 1+0.011 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  split
  · rename_i hi
    have he : 0.04*9^2 ≤ 0.04*exp (9/2) := by
      have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 4)
        (show (1.6:ℝ) ≤ exp 0.5 by
          have hr := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 3
          norm_num [sum_range_succ] at hr; linarith)
        (by norm_num) (by positivity)
      rw [← exp_nat_mul,← exp_add] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1040:ℕ):ℝ)/1000 = 1+0.04 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  refine (Chebyshev.theta_le_log4_mul_x (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_lt_d9]

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
end
end

/- SpectralChen.Reflection.GlobalOrderedShortFee -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset
variable {i a r y z p h : ℕ} {x : ℝ}

theorem T_pos : 0 < (T:ℝ) := by norm_num [T]

theorem step_bound (a u : ℕ) :
    (a:ℝ)*u/100000000 ≤ step a u := by
  rw [div_le_iff₀ (by norm_num),mul_comm (step a u:ℝ)]
  have := Nat.div_add_mod (a*u+99999999) 100000000
  have := Nat.mod_lt (a*u+99999999) (by decide : 0 < 100000000)
  exact_mod_cast (show a*u ≤ 100000000*step a u by unfold step;omega)

theorem up_bound (ha : exp ((i:ℝ)/256)*T ≤ a) :
    exp ((↑(i+1:ℕ):ℝ)/256)*T ≤ step a 100391389 := by
  have he : exp (1/256) ≤ 100391389/100000000 := by
    have h := abs_le.mp (exp_bound (by norm_num : |(1:ℝ)/256| ≤ 1) (by decide : 0 < 4))
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h.2]
  rw [Nat.cast_add,Nat.cast_one,add_div,exp_add,mul_right_comm]
  refine (mul_le_mul ha he (exp_pos _).le (by positivity)).trans ?_
  simpa only [Nat.cast_ofNat,mul_div_assoc] using step_bound a 100391389

theorem down_bound (hr : exp (-(i:ℝ)/128)*T ≤ r) :
    exp (-(↑(i+1:ℕ):ℝ)/128)*T ≤ step r 99221794 := by
  have he : exp (-1/128) ≤ 99221794/100000000 := by
    have h := abs_le.mp (exp_bound (by norm_num : |(-1:ℝ)/128| ≤ 1) (by decide : 0 < 5))
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h.2]
  rw [Nat.cast_add,Nat.cast_one,neg_add,add_div,exp_add,mul_right_comm]
  refine (mul_le_mul hr he (exp_pos _).le (by positivity)).trans ?_
  simpa only [Nat.cast_ofNat,mul_div_assoc] using step_bound r 99221794

def raw (x : ℝ) (p : ℕ) := √(exp x/(p:ℝ))-1
def clipped (x : ℝ) (h p : ℕ) := min (T*raw x p) ((h:ℝ)*log p)

theorem raw_le (hp : 0 < p) (ht : exp (x-i/128) ≤ p) :
    raw x p ≤ exp ((i:ℝ)/256)-1 := by
  unfold raw
  rw [sub_le_sub_iff_right]
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [← exp_nat_mul,← exp_add]
  exact exp_le_exp.mpr (by push_cast; linarith)

theorem fee_bound (hz : 0 < z) (hy : (y:ℝ) ≤ 128*x)
    (ha : exp ((i:ℝ)/256)*T ≤ a) (hp : 0 < p)
    (hl : (z:ℝ) ≤ 128*log p) (ht : exp (x-i/128) ≤ p) :
    T*raw x p ≤ (fee y z i a:ℝ)*log p := by
  let d := max z (y-i)
  have hd : 0 < d := hz.trans_le (le_max_left _ _)
  have h₁ : ((a-T:ℕ):ℝ)*128 ≤ (d:ℝ)*(fee y z i a:ℝ) := by
    have := Nat.div_add_mod ((a-T)*128+(d-1)) d
    have := Nat.mod_lt ((a-T)*128+(d-1)) hd
    exact_mod_cast (show (a-T)*128 ≤ d*fee y z i a by change _ ≤ d*(((a-T)*128+(d-1))/d);omega)
  have h₂ : (a:ℝ)-T ≤ ((a-T:ℕ):ℝ) := by
    rw [sub_le_iff_le_add,←Nat.cast_add]
    exact_mod_cast (show a ≤ a-T+T by omega)
  have h₃ : (d:ℝ) ≤ 128*log p := by
    rw [show d = max z (y-i) by rfl,Nat.cast_max]
    refine max_le hl ?_
    rcases le_total i y with he|he
    · rw [Nat.cast_sub he]
      linarith only [hy,(le_log_iff_exp_le (by positivity : 0<(p:ℝ))).mpr ht]
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) z]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (fee y z i a))
  linarith only [h₁,h₂,h₄,ha,mul_le_mul_of_nonneg_left (raw_le hp ht) T_pos.le]

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
end
end

/- SpectralChen.Reflection.GlobalOrderedShortRun -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset SignedReflection.Targets

variable {x : ℝ} {y z i a r h h' b u n : ℕ} {s : Finset ℕ}

theorem theta_rem (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hs : ∀ p ∈ s, p.Prime)
    (hr : exp (-(i:ℝ)/128)*T ≤ r) :
    (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)), log p) * (1000*T) ≤
      (density y i:ℝ)*r*exp x := by
  have hsub : s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)) ⊆
      (Ioc 0 ⌊exp (x-i/128)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).pos,Nat.le_floor he.le⟩,hs p hp⟩
  have hθ : (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-i/128)), log p) ≤
      Chebyshev.theta (exp (x-i/128)) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)
  have he := hθ.trans (theta g (show (y:ℝ) ≤ 128*(x-i/128)+i by linarith))
  rw [show x-(i:ℝ)/128 = x+ (-(i:ℝ)/128) by ring,exp_add] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he T_pos.le,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (density y i:ℝ)*exp x by positivity)]

def Cost (x : ℝ) (s : Finset ℕ) (h b : ℕ) :=
  (∑ p ∈ s, clipped x h p)*(1000*T) ≤ (b:ℝ)*exp x

theorem grow (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hs : ∀ p ∈ s, p.Prime)
    (hr : exp (-(i:ℝ)/128)*T ≤ r) (hc : Cost x s h b) (hh : h ≤ h')
    (hc' : ∀ p ∈ s, exp (x-i/128) ≤ (p:ℝ) → T*raw x p ≤ (h:ℝ)*log p) :
    Cost x s h' (b+(h'-h)*density y i*r) := by
  have he (p : ℕ) (hp : p ∈ s) :
      clipped x h' p ≤ clipped x h p +
        ((↑(h'-h:ℕ):ℝ)*(if (p:ℝ)<exp (x-i/128) then log p else 0)) := by
    unfold clipped
    split
    · rw [Nat.cast_sub hh]
      rcases le_total (T*raw x p) ((h:ℝ)*log p) with h₁|h₁
      · rw [min_eq_left h₁]
        have hd : (h:ℝ) ≤ h' := by exact_mod_cast hh
        exact (min_le_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr hd) (log_natCast_nonneg p)))
      rw [min_eq_right h₁]
      exact (min_le_right _ _).trans_eq (by ring)
    rename_i hn
    rw [min_eq_left (hc' p hp (not_lt.mp hn)),mul_zero,add_zero]
    exact min_le_left _ _
  have hj := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hj
  unfold Cost at *
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right hj
    (by positivity : 0 ≤ 1000*(T:ℝ)),mul_le_mul_of_nonneg_left
    (theta_rem g hy hs hr) (Nat.cast_nonneg (α:=ℝ) (h'-h))]

theorem sound (g : GRH) (hy : (y:ℝ) ≤ 128*x) (hz : 0<z)
    (hs : ∀ p ∈ s, p.Prime ∧ (z:ℝ) ≤ 128*log p)
    (ha : exp ((i:ℝ)/256)*T ≤ a) (hr : exp (-(i:ℝ)/128)*T ≤ r)
    (hc : Cost x s h b)
    (hc' : ∀ p ∈ s, exp (x-i/128) ≤ (p:ℝ) → T*raw x p ≤ (h:ℝ)*log p)
    (hi : i+n = 2560) (he : run y z u i a r h b n = true) :
    ∃ l : ℕ, (∑ p ∈ s, clipped x l p) ≤ (u:ℝ)*exp x*T/10000 ∧
      ∀ p ∈ s, exp (x-20) ≤ (p:ℝ) → T*raw x p ≤ (l:ℝ)*log p := by
  induction n generalizing i a r h b with
  | zero =>
    simp only [run,decide_eq_true_eq] at he
    refine ⟨h,?_,?_⟩
    · have he' := (Nat.cast_le (α:=ℝ)).mpr he
      push_cast at he'
      unfold Cost at hc
      apply le_of_mul_le_mul_right _ T_pos
      linarith only [hc,mul_le_mul_of_nonneg_right he' (exp_pos x).le]
    have h₀ : i = 2560 := by omega
    subst i
    norm_num at hc'
    exact hc'
  | succ n ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ih (up_bound ha) (down_bound hr)
      (grow g hy (fun p hp => (hs p hp).1) hr hc he.1 hc')
      (fun p hp => fee_bound hz hy (up_bound ha) (hs p hp).1.pos (hs p hp).2)
      (by omega) he.2

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
end
end

/- SpectralChen.Reflection.GlobalOrderedShort -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Real Finset SignedReflection.Targets SpectralChen.Intervals.Fourier

namespace ShortGrid

theorem low {s : Finset ℕ} {x : ℝ} (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s.filter (fun p : ℕ => (p:ℝ)<exp (x-20)), √(exp x/(p:ℝ))) ≤ exp x/10000 := by
  let M := ⌊exp (x-20)⌋₊
  let A := s.filter (fun p : ℕ => (p:ℝ)<exp (x-20))
  have hsub : A ⊆ range (M+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (mem_filter.mp hp).2.le))
  have h (p : ℕ) (hp : p ∈ A) :
      √(exp x/(p:ℝ)) ≤ √(exp x) * (2*(√(p:ℝ)-√(↑(p-1:ℕ):ℝ))) := by
    rw [Real.sqrt_div (exp_pos _).le,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (Cell.step (hs _ (mem_filter.mp hp).1).pos) (sqrt_nonneg _)
  have hh := sum_le_sum h
  rw [← mul_sum,← mul_sum] at hh
  have hg := sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p : ℕ => √(p:ℝ) - √(↑(p-1:ℕ):ℝ)) (fun p _ _ => sub_nonneg.mpr
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)))
  rw [Cell.telescoping] at hg
  have hg' := hg.trans (sqrt_le_sqrt (Nat.floor_le (exp_pos (x-20)).le))
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg'
    (by norm_num : (0:ℝ) ≤ 2)) (sqrt_nonneg _)).trans ?_)
  rw [SignedReflection.Reciprocal.sqrt_exp,SignedReflection.Reciprocal.sqrt_exp,mul_left_comm,
    ← exp_add,show x/2+(x-20)/2 = x-10 by ring,exp_sub,← mul_div_assoc]
  have he : 20000 ≤ exp 10 := by
    have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 10
    rw [← exp_nat_mul] at hr
    norm_num at hr
    linarith only [hr]
  rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos x).le]

theorem total (g : GRH) {y z u : ℕ} (he : valid y z u) {x : ℝ} (hy : (y:ℝ) ≤ 128*x)
    (hz : 0 < z) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (z:ℝ) ≤ 128*log p ∧ (p:ℝ) ≤ exp x) :
    2*(∑ p ∈ s, raw x p) ≤ ((u:ℝ)+1)/5000 * exp x := by
  have hp (p : ℕ) (h : p ∈ s) : 0 ≤ raw x p := sub_nonneg.mpr
    (one_le_sqrt.mpr ((one_le_div (by exact_mod_cast (hs p h).1.pos : 0 < (p:ℝ))).mpr
      (hs p h).2.2))
  have hc : Cost x s 0 0 := by
    have h (p : ℕ) (h' : p ∈ s) : clipped x 0 p = 0 := by
      simp only [clipped,Nat.cast_zero,zero_mul,min_eq_right (mul_nonneg T_pos.le (hp _ h'))]
    rw [Cost,sum_eq_zero h]
    simp
  have hc' : ∀ p ∈ s, exp (x-(↑(0:ℕ):ℝ)/128) ≤ (p:ℝ) → T*raw x p ≤ (↑(0:ℕ):ℝ)*log p := by
    intro p h ht
    have := raw_le (hs p h).1.pos ht
    norm_num at this ⊢
    exact mul_nonpos_of_nonneg_of_nonpos T_pos.le this
  obtain ⟨l,h₁,h₂⟩ := sound g hy hz (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
    (by simp) (by simp) hc hc' (by decide) he
  have point (p : ℕ) (h : p ∈ s) : T*raw x p ≤ clipped x l p +
      (T:ℝ)*(if (p:ℝ)<exp (x-20) then √(exp x/(p:ℝ)) else 0) := by
    split
    · have he : 0 ≤ clipped x l p := le_min (mul_nonneg T_pos.le (hp p h))
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
      unfold raw
      linarith only [he,T_pos]
    rename_i hh
    rw [clipped,min_eq_left (h₂ p h (not_lt.mp hh)),mul_zero,add_zero]
  have h₃ := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at h₃
  apply le_of_mul_le_mul_left _ T_pos
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (low (x:=x) (fun p h => (hs p h).1)) T_pos.le]

end ShortGrid

namespace Cell
open ShortGrid
variable (c : Cell)

theorem spacing_grid (g : GRH) {y z' u : ℕ} (he : valid y z' u)
    (hy : (y:ℝ) ≤ 128*(c.b-2*c.Y)) (hz : 0 < z') (hl : (z':ℝ) ≤ 128*c.Z)
    (N : ℕ) :
    spacing (c.short N) c.Q ≤ ((u:ℝ)+1)/5000 * exp (c.b-2*c.Y) := by
  have hq : (c.Q:ℝ) ≤ exp (c.b-2*c.Y) := Nat.floor_le (exp_pos _).le
  have hs (p : ℕ) (hp : p ∈ c.short N) :
      p.Prime ∧ (z':ℝ) ≤ 128*log p ∧ (p:ℝ) ≤ exp (c.b-2*c.Y) := by
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hp
    have hu := (lt_log_iff_exp_lt (by exact_mod_cast h₁.pos : 0 < (p:ℝ))).mpr h₂
    exact ⟨h₁,by linarith,(Nat.cast_le.mpr (c.short_le N p hp)).trans hq⟩
  refine le_trans ?_ (total g he hy hz _ hs)
  unfold spacing raw
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ =>
    sub_le_sub (sqrt_le_sqrt (div_le_div_of_nonneg_right hq (Nat.cast_nonneg p))) le_rfl))
    (by norm_num)

theorem spacing_S08 (g : GRH) (hy : 20.375 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.12 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2608) (z':=800) (u:=598) g upper08
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08b (g : GRH) (hy : 22.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.105 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2912) (z':=800) (u:=523) g upper08b
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08c (g : GRH) (hy : 25.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.09 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=3296) (z':=800) (u:=449) g upper08c
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S08d (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.08 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=3680) (z':=800) (u:=399) g upper08d
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S07 (g : GRH) (hy : 18.125 ≤ c.b-2*c.Y) (hz : 4.875 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.14 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2320) (z':=624) (u:=698) g upper07
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

theorem spacing_S06 (g : GRH) (hy : 16.375 ≤ c.b-2*c.Y) (hz : 4.875 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 0.162 * exp (c.b-2*c.Y) := by
  have h := c.spacing_grid (y:=2096) (z':=624) (u:=809) g upper06
    (by push_cast; linarith) (by decide) (by push_cast; linarith) N
  push_cast at h
  linarith only [h,exp_pos (c.b-2*c.Y)]

end Cell
end SpectralChen.Intervals.Rows.Ordered
end
end

/- SpectralChen.Reflection.GlobalOrderedMicroData -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Micro

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def word (p : ℕ) := (0x2000001800000a7015000000029bde200000008000006000002000002800000a6da200000002000001800000a6c67800000020000098000008000006000002000008800000800000e000002000001800000a68b480000002000002800000800000600000299b620000000800002e000002000001800000800000a0000029917000000008000006000002000005800000a627c80000002000001800000800000e000002982700000000800000600000297d6c0000000800000a000002000001800000800003e0000020000038000008000006000002000002800000a5af100000002000001800000800001a0000029642a0000000800000600000200000b800000a572280000002000001800000a55dc000000020000028000008000006000002000003800000a534d80000002000001800000800000a00000200000680000080000060000029405c0000000800000e00000200000180000080000160000029360600000008000006000002930d80000000800000a000002000001800000800002200000200000e80000080000060000020000028000008000026000002000001800000800000e000002916c200000008000006000002911820000000a43b800000002000001800000a42668000000200000280000080000060000020000068000008000016000002000001800000800000a0000028f710000000080000060000028f1be0000000a3bc480000002000001800000a3a6e8000000200000b8000008000006000002000003800000800000a000002000001800000800003a0000028d6ec00000008000006000002000002800000800000e000002000001800000a3259800000028c6b0000000080000060000028c13e0000000a2fa100000002000001800000800002600000200000280000080000060000028b0d80000000a2b8680000002000001800000800000a0000020000058000008000006000002000008800000a276380000002000001800000800001a000002000003800000800000600000288fae0000000800000a00000200000180000080000160000020000098000008000006000002000002800000a1f0600000002000001800000a1d9e000000020000068000008000006000002000003800000a1acb00000002000001800000a196000000002000002800000800000600000285cf60000000800000e000002000001800000800000a000002851880000000800000600000284bca00000008000016000002000001800000a10c980000002000008800000800000600000283a7a0000000800000a000002000001800000800000e00000282eda00000008000006000002000002800000800002e000002000001800000a080f000000020000038000008000006000002000009800000a051e0000000200000180000080000220000020000028000008000006000002805a80000000800001a000002000001800000800000a0000027f9bc000000080000060000020000038000009fc30000000020000018000009faaf00000002000005800000800000600000200000b800000800000a0000020000018000009f625800000027d58a000000080000060000020000028000009f3190000000200000180000080000160000027c332000000080000060000027bd0c00000009ee7d80000002000001800000800000e00000200000280000080000060000027aa7a00000008000022000002000001800000800000a0000020000038000008000006000002797ba00000009e525000000020000018000009e392000000020000068000008000006000002784ca0000000800000a0000020000018000009ded08000000277810000000080000060000020000028000009db9d800000020000018000008000026000002764d000000008000006000002000005800000800000e0000020000018000009d52800000002000002800000800000600000274ad800000009d1e480000002000001800000800000a00000273db8000000080000060000020000068000009ccf400000002000001800000800000e0000020000098000008000006000002723300000000800000a0000020000018000009c649000000020000038000008000006000002000002800000800001a000002000001800000800002e00000200000880000080000060000026faa600000009bdcf00000002000001800000800001600000200000280000080000060000020000038000009b8a500000002000001800000800000a0000026d828000000080000060000026d12e0000000800000e00000200000180000080000220000026c322000000080000060000026bc100000000800000a000002000001800000800001a0000026add8000000080000060000020000028000008000016000002000001800000800000e0000026984a000000080000060000026910c00000009a35a800000020000018000009a18780000002000002800000800000600000200000580000099ddc00000002000001800000800000a00000266c5600000008000006000002664e6000000080000260000020000018000009966b00000002655ea00000008000006000002000003800000800000a000002000001800000990bf0000000263f2c00000008000006000002000002800000800000e00000200000180000098afe8000000200000580000080000060000020000068000009871c80000002000001800000985280000000200000280000080000060000020000088000009813700000002000001800000800000a0000025f8ee000000080000060000025f0ee0000000800001a000002000001800000979360000000200000380000080000060000025d8a80000000800000a00000200000180000080000260000025c8400000000800000600000200000280000096ef50000000200000180000096cdf800000025af4e0000000800000600000200000380000080000160000020000018000009668b80000002000002800000800000600000258d5c0000000800000e000002000001800000800000a000002000008800000800000600000200000580000095bbe000000020000018000009598b00000002561be00000008000006000002558dc0000000800000a000002000001800000800000e000002000006800000800000600000200000280000094e5200000002000001800000800002200000200000380000080000060000025224400000009476700000002000001800000945108000000200000280000080000060000025061800000009405600000002000001800000800000a0000024f2f8000000080000060000020000038000009391c0000000200000180000080000160000024d5ba00000008000006000002000006800000800000a00000200000180000092f34800000024b7c80000000800000600000200000280000092a21800000020000018000009278f80000002499120000000800000600000248ea60000000800001a000002000001800000800000e000002000002800000800000600000246ed400000008000016000002000001800000800000a000002000003800000800000600000244e160000000912220000000200000180000090f5600000002437b400000008000006000002000005800000800000a000002000001800000906c4000000024153c00000008000006000002000002800000900e480000002000001800000800001a0000023f198000000080000060000023e56e0000000800000e0000020000018000008f4b98000000200000280000080000060000023c00400000008ee6880000002000001800000800000a00000200000580000080000060000023991400000008e49b00000002000001800000800000e00000237e2e000000080000060000023706c0000000800000a000002000001800000800001600000200000380000080000060000020000028000008cf9e800000020000018000008cbe9800000023282000000008000006000002318e000000008c449000000020000018000008c05c0000000200000280000080000060000020000038000008b84180000002000001800000800000a0000022c7c0000000080000060000022b6620000000800000e0000020000018000008a6e0000000022924a0000000800000600000227f7a0000000800000a0000020000018000008988b00000002258160000000800000600000200000280000088e3080000002000001800000800000e00000221798000000080000060000022004c000000087d0f80000002000001800000876cd8000000200000280000080000060000021b2fa00000008692d80000002000001800000800000a000002176ac0000000800000600000215488000000085087800000020000018000008466b800000021031c000000080000060000020ceb2000000082bac000000020875000373e00000000000000 >>> (25*p)) % 2^25
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def factor (p : ℕ) := word p  %  64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def Y (p : ℕ) := word p / 64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def base (p : ℕ) := max 320000 (p*Y p)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def fee (p : ℕ) := if factor p = 0 then
  Grid.up (10^9*Y p*10000) (base p*(Y p-10000)) else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
def test (p : ℕ) : Bool :=
  decide (p < 2 ∨ (1 < factor p ∧ factor p < p ∧ p % factor p = 0) ∨
    (factor p = 0 ∧ 10000 < Y p ∧ Y p ^ 2 ≤ 100000000*p))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem check_fees : (List.range 1025).all test = true ∧
    Shell.total fee 0 1024 ≤ 481000000 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem valid {p : ℕ} (hp : p.Prime) (h : p ≤ 1024) :
    factor p = 0 ∧ 10000 < Y p ∧ Y p ^ 2 ≤ 100000000*p := by
  have ht := List.all_eq_true.mp check_fees.1 p (List.mem_range.mpr (by omega))
  rw [test,decide_eq_true_eq] at ht
  rcases ht with h₁|⟨h₁,h₂,h₃⟩|h₄
  · exact False.elim (hp.two_le.not_gt h₁)
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with h|h <;> omega
  exact h₄
end SpectralChen.Intervals.Rows.Ordered.Micro
end

/- SpectralChen.Reflection.GlobalOrderedMicroCubes -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Finset Real
open Lower (cube cube_geom telescope)
variable {p m : ℕ} {u : ℝ}

set_option maxHeartbeats 1500000 in
lemma first_le (hu : 7 ≤ u) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    32 ≤ √(↑(p^(k+3):ℕ):ℝ) := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  have ht : 0 < (↑(p^(k+3):ℕ):ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),log_zero] at h
    linarith
  apply (log_le_log_iff (by positivity) ht).mp
  rw [show (32:ℝ)^2 = 2^10 by norm_num,log_pow]
  push_cast at h ⊢
  linarith only [log_two_lt_d9,h,hu]

set_option maxHeartbeats 1500000 in
lemma power_le (hp : p.Prime) (k : ℕ) :
    (p:ℝ)*√p ≤ √(↑(p^(k+3):ℕ):ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Nat.cast_pow,Real.le_sqrt (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by positivity),← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by omega)

set_option maxHeartbeats 1500000 in
lemma small_cube (hp : p.Prime) (hl : p ≤ 1024) (hu : 7 ≤ u) :
    (∑ k ∈ range m, cube u p k) ≤ (fee p:ℝ)/10^9 := by
  obtain ⟨hf,hy,hy'⟩ := valid hp hl
  have hy₁ : (10000:ℝ) < Y p := by exact_mod_cast hy
  have hy₀ : (0:ℝ) < Y p := by linarith
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hb : (0:ℝ) < base p := by unfold base; exact_mod_cast (show 0 < max 320000 (p*Y p) by omega)
  have hroot : (Y p:ℝ) ≤ 10000*√(p:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp₀.le,show (10000:ℝ)^2=100000000 by norm_num]
    exact_mod_cast hy'
  have hratio : 1/√(p:ℝ) ≤ 10000/Y p := by
    rw [div_le_div_iff₀ (by positivity) hy₀,one_mul]
    exact hroot
  have hfirst (k : ℕ) (hk : u < log (↑(p^(k+3):ℕ):ℝ)) :
      1/√(↑(p^(k+3):ℕ):ℝ) ≤ 10000/base p := by
    have hh := hp.pos
    rw [div_le_div_iff₀ (by positivity) hb,one_mul,base,Nat.cast_max,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    exact max_le (by linarith only [first_le hu k hk])
      (by linarith only [mul_le_mul_of_nonneg_left hroot hp₀.le,power_le hp k])
  apply le_trans (cube_geom hp (by positivity) ((div_lt_one hy₀).mpr hy₁)
    hratio (by positivity) hfirst)
  rw [fee,ite_eq_left hf,le_div_iff₀ (by positivity)]
  apply le_trans _ (Grid.up_le _ _ (Nat.mul_pos (by exact_mod_cast hb) (by omega)))
  rw [Nat.cast_mul (base p),Nat.cast_sub (by omega)]
  push_cast
  have h₁ : 0 < (Y p:ℝ)-10000 := by linarith
  have h₂ : 0 < 1-10000/(Y p:ℝ) := sub_pos.mpr ((div_lt_one hy₀).mpr hy₁)
  field_simp
  exact le_of_eq (by ring)

set_option maxHeartbeats 1500000 in
lemma big_cube (hp : p.Prime) (hl : 1024 < p) (u : ℝ) :
    (∑ k ∈ range m, cube u p k) ≤ 2.08/√(↑(p-1:ℕ):ℝ) - 2.08/√(↑(p+1-1:ℕ):ℝ) := by
  have h : (1024:ℝ) < p := by exact_mod_cast hl
  have hp₀ : (0:ℝ) < p := by linarith
  have hr : 1/√(p:ℝ) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num)
    ((Real.le_sqrt (by norm_num) hp₀.le).mpr (by linarith))
  have he (k : ℕ) (_ : u < log (↑(p^(k+3):ℕ):ℝ)) :=
    one_div_le_one_div_of_le (by positivity : 0 < (p:ℝ)*√p) (power_le hp k)
  refine (cube_geom hp (by norm_num) (by norm_num) hr (by positivity) he).trans ?_
  have hh := telescope (show 0 < (p:ℝ)-1 by linarith)
  rw [sub_add_cancel] at hh
  rw [Nat.add_sub_cancel,Nat.cast_sub (by omega),Nat.cast_one]
  have hn : 0 ≤ 1/((p:ℝ)*√p) := by positivity
  simp only [div_eq_mul_inv] at hh hn ⊢
  norm_num at *
  linarith only [hh,hn]

end SpectralChen.Intervals.Rows.Ordered.Micro
end
end
