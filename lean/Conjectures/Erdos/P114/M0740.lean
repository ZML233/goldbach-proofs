import Conjectures.Erdos.P114.M0728
import Conjectures.Erdos.P114.M0213
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Conjectures.Erdos.P114.M0735
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Conjectures.Erdos.P114.M0726
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem cubic_joukowski_injective (u v U : ℂ) (hu : u≠0) (hv : v≠0)
    (hu3 : u^3=U) (hv3 : v^3=U) (hU : U^2≠1)
    (he : u+u⁻¹=v+v⁻¹) : u=v := by
  have hfactor : (u-v)*(u*v-1)=0 := by
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp hfactor with hh|hh
  · exact sub_eq_zero.mp hh
  · have hprod := sub_eq_zero.mp hh
    apply False.elim
    apply hU
    calc
      U^2=u^3*v^3 := by rw [hu3,hv3]; ring
      _=(u*v)^3 := (mul_pow _ _ _).symm
      _=1 := by rw [hprod]; norm_num
theorem cubic_joukowski_target_regular (ζ b u : ℂ) (hζ : ζ≠0) (hu : u≠0)
    (hu6 : u^6≠1) :
    b+ζ^3*(u^3+u⁻¹^3) ∉ criticalValues (cubicNormalPolynomial ζ b) := by
  rw [cubicNormalPolynomial_critical_values]
  simp only [mem_insert_iff,mem_singleton_iff,not_or]
  have hu3 : u^3≠0 := pow_ne_zero _ hu
  have hn (e : ℂ) (he : e^2=1)
      (h : b+ζ^3*(u^3+u⁻¹^3)=b+2*ζ^3*e) : False := by
    have hh : u^3+u⁻¹^3=2*e := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hζ)
      linear_combination h
    have hf : (u^3-e)^2=0 := by
      rw [inv_pow] at hh
      have hh' := (div_eq_iff hu3).mp (show 1/u^3=2*e-u^3 by
        rw [one_div]; linear_combination hh)
      linear_combination hh'+he
    have huE : u^3=e := sub_eq_zero.mp (sq_eq_zero_iff.mp hf)
    apply hu6
    calc u^6=(u^3)^2 := by ring
         _=1 := by rw [huE,he]
  constructor
  · intro h
    apply hn (-1) (by norm_num)
    linear_combination h
  · intro h
    apply hn 1 (by norm_num)
    simpa only [mul_one] using h
theorem cubic_joukowski_fiber_bijective (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    ∃ e : Fin 3 ≃ ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}),
      ∀ j, (e j).1=ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹) := by
  classical
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hj0 (j : Fin 3) : u*ω^(j:ℕ)≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
  have hj3 (j : Fin 3) : (u*ω^(j:ℕ))^3=u^3 := by
    rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
  let f : Fin 3 → ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := fun j =>
    ⟨ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹),by
      change (cubicNormalPolynomial ζ b).eval _=_
      rw [cubic_joukowski_identity _ _ _ (hj0 j),inv_pow,hj3,←inv_pow]⟩
  have hf : Function.Injective f := by
    intro j k h
    have hh := congrArg Subtype.val h
    change ζ*(_+_)=ζ*(_+_) at hh
    have hsum := mul_left_cancel₀ hζ hh
    have hr := cubic_joukowski_injective (u*ω^(j:ℕ)) (u*ω^(k:ℕ)) (u^3)
      (hj0 j) (hj0 k) (hj3 j) (hj3 k) (by simpa only [←pow_mul] using hu6) hsum
    exact Fin.ext (hω.pow_inj j.isLt k.isLt (mul_left_cancel₀ hu hr))
  have hn : 0<(cubicNormalPolynomial ζ b).natDegree := by
    rw [(cubicNormalPolynomial_normalization ζ b).2.1]; norm_num
  let : Fintype ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := (fiber_finite _ hn _).fintype
  have hcard : Fintype.card (Fin 3)=Fintype.card
      ((cubicNormalPolynomial ζ b).eval ⁻¹' {b+ζ^3*(u^3+u⁻¹^3)}) := by
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
    change 3= {z : ℂ | (cubicNormalPolynomial ζ b).eval z=
      b+ζ^3*(u^3+u⁻¹^3)}.ncard
    rw [regular_fiber_ncard _ hn _ (cubic_joukowski_target_regular ζ b u hζ hu hu6),
      (cubicNormalPolynomial_normalization ζ b).2.1]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩),
    fun _ => rfl⟩
theorem cubic_joukowski_derivative_product (ζ b u : ℂ) (hu : u≠0) :
    (cubicNormalPolynomial ζ b).derivative.eval (ζ*(u+u⁻¹))*(u-u⁻¹)=
      3*ζ^2*(u^3-u⁻¹^3) := by
  rw [cubicNormalPolynomial_derivative]
  simp only [eval_mul,eval_C,eval_sub,eval_add,eval_X]
  field_simp
  ring
theorem cubic_resolvent_difference_ne_zero (u : ℂ) (hu : u≠0) (hu6 : u^6≠1) :
    u^3-u⁻¹^3≠0 := by
  intro h
  have hh := sub_eq_zero.mp h
  rw [inv_pow] at hh
  have hh' : u^3*u^3=1 := by
    calc u^3*u^3=u^3*(u^3)⁻¹ := congrArg (fun x : ℂ => u^3*x) hh
         _=1 := mul_inv_cancel₀ (pow_ne_zero 3 hu)
  apply hu6
  convert hh' using 1; ring
theorem cubic_joukowski_inverse_speed (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) =
      ENNReal.ofReal ((∑ j : Fin 3, ‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖)/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  classical
  obtain ⟨e,he⟩ := cubic_joukowski_fiber_bijective ζ b u ω hζ hu hu6 hω
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hden : 0<3*‖ζ‖^2*‖u^3-u⁻¹^3‖ :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hζ)))
      (norm_pos_iff.mpr (cubic_resolvent_difference_ne_zero u hu hu6))
  have hterm (j : Fin 3) :
      (‖(cubicNormalPolynomial ζ b).derivative.eval
        (ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹))‖₊ : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
    let s := u*ω^(j:ℕ)
    have hs0 : s≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
    have hs3 : s^3=u^3 := by
      dsimp only [s]
      rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
    have hp := congrArg norm (cubic_joukowski_derivative_product ζ b s hs0)
    rw [inv_pow,hs3,←inv_pow] at hp
    simp only [norm_mul,norm_pow,norm_ofNat] at hp
    have hdpos : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖ := by
      have hh : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖*
          ‖s-s⁻¹‖ := by rwa [hp]
      exact (mul_pos_iff.mp hh).resolve_right (by
        rintro ⟨hh,_⟩; exact (norm_nonneg _).not_gt hh) |>.1
    have hr : ‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖⁻¹ =
        ‖s-s⁻¹‖/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖) := by
      apply (eq_div_iff hden.ne').mpr
      rw [←hp]
      rw [←mul_assoc,inv_mul_cancel₀ hdpos.ne',one_mul]
    rw [←ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖(cubicNormalPolynomial ζ b).derivative.eval
      (ζ*(s+s⁻¹))‖)⁻¹=ENNReal.ofReal _
    rw [←ENNReal.ofReal_inv_of_pos hdpos,hr]
  rw [inverseSpeed,←e.tsum_eq]
  simp only [he,hterm,tsum_fintype]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_div]
end EHP
end
end
section
noncomputable section
namespace EHP
theorem cubic_sqrt_quadratic_majorant (a b x : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3) (hx : x∈Set.Icc (-1:ℝ) 1) :
    Real.sqrt (b^2+1-2*x) ≤
      b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2) := by
  let D := (a+b)^2
  let y := x-1/2
  have hb0 : 0<b := by linarith
  have ha2 : 2≤a := by nlinarith
  have hD : 9≤D := by dsimp only [D]; nlinarith
  have hD0 : 0<D := by linarith
  have hy : -(3/2:ℝ)≤y ∧ y≤1/2 := by dsimp only [y]; constructor <;> linarith [hx.1,hx.2]
  have hy2 : y^2≤9/4 := by nlinarith [sq_nonneg (y-1/2)]
  have hDrel : D^2-(4*b^2+6)*D+9=0 := by
    dsimp only [D]
    linear_combination (a^2+4*a*b+3*b^2-3)*hab
  let N := b^2*D-y*D-2*y^2
  have hN : 0≤N := by
    dsimp only [N]
    nlinarith [mul_nonneg hD0.le (by nlinarith : 0≤b^2-1),
      mul_nonneg hD0.le (sub_nonneg.mpr hy.2)]
  have hpoly : N^2-b^2*D^2*(b^2-2*y) =
      4*y^2*(y+3/2)*(y+D-3/2) := by
    dsimp only [N]
    linear_combination y^2*hDrel
  have hright : 0≤4*y^2*(y+3/2)*(y+D-3/2) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg y)) (by linarith)
    · linarith
  have hsq : b^2*D^2*(b^2-2*y)≤N^2 := by linarith
  have hP : b-y/b-2*y^2/(b*D)=N/(b*D) := by
    dsimp only [N]
    field_simp
  rw [show b^2+1-2*x=b^2-2*y by dsimp only [y]; ring]
  change Real.sqrt (b^2-2*y)≤b-y/b-2*y^2/(b*D)
  rw [hP]
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hN (mul_pos hb0 hD0).le, ?_⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (mul_pos hb0 hD0)), mul_pow]
  simpa only [mul_comm] using hsq
theorem cubic_three_square_roots_bound (a b x y z : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3)
    (hx : x∈Set.Icc (-1:ℝ) 1) (hy : y∈Set.Icc (-1:ℝ) 1) (hz : z∈Set.Icc (-1:ℝ) 1)
    (hs : x+y+z=0) (hq : x^2+y^2+z^2=3/2) :
    Real.sqrt (b^2+1-2*x)+Real.sqrt (b^2+1-2*y)+Real.sqrt (b^2+1-2*z) ≤ a+2*b := by
  have h1 := cubic_sqrt_quadratic_majorant a b x ha hb hab hx
  have h2 := cubic_sqrt_quadratic_majorant a b y ha hb hab hy
  have h3 := cubic_sqrt_quadratic_majorant a b z ha hb hab hz
  have hb0 : b≠0 := by linarith
  have hab0 : a+b≠0 := by linarith
  have hs1 : (x-1/2)+(y-1/2)+(z-1/2)=-(3/2:ℝ) := by linarith
  have hs2 : (x-1/2)^2+(y-1/2)^2+(z-1/2)^2=9/4 := by nlinarith
  have he : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
      (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
      (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2))=a+2*b := by
    have he1 : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
        (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
        (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2)) =
        3*b-((x-1/2)+(y-1/2)+(z-1/2))/b -
          2*((x-1/2)^2+(y-1/2)^2+(z-1/2)^2)/(b*(a+b)^2) := by ring
    rw [he1,hs1,hs2]
    field_simp
    linear_combination (12-8*b*(a+b))*hab
  linarith
end EHP
end
end
section
noncomputable section
open Complex Real
namespace EHP
theorem cubic_cosine_moments (t : ℝ) :
    Real.cos t + Real.cos (t+2*Real.pi/3) + Real.cos (t+4*Real.pi/3) = 0 ∧
    (Real.cos t)^2+(Real.cos (t+2*Real.pi/3))^2+(Real.cos (t+4*Real.pi/3))^2=3/2 := by
  have ha : 2*Real.pi/3=Real.pi-Real.pi/3 := by ring
  have hb : 4*Real.pi/3=Real.pi/3+Real.pi := by ring
  rw [ha,hb, Real.cos_add,Real.cos_add,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq t, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
theorem joukowski_branch_norm (ρ θ : ℝ) (hρ : 0<ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ =
      Real.sqrt (ρ^2+ρ⁻¹^2-2*Real.cos (2*θ)) := by
  have hs : ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖^2 =
      ρ^2+ρ⁻¹^2-2*Real.cos (2*θ) := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
      zero_mul,sub_zero,add_zero]
    rw [Real.cos_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sq_nonneg (ρ^2-1)) (sq_nonneg (Real.sin θ))]
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]
theorem joukowski_three_branch_sharp (ρ θ : ℝ) (hρ : 1≤ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+2*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+2*Real.pi/3):ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+4*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+4*Real.pi/3):ℝ):ℂ)*I)‖ ≤
      ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) := by
  have hρ0 : 0<ρ := by linarith
  let b := Real.sqrt (ρ^2+ρ⁻¹^2-1)
  have hv : 1≤ρ^2+ρ⁻¹^2-1 := by
    have hh := sq_nonneg (ρ-ρ⁻¹)
    have hprod := mul_inv_cancel₀ hρ0.ne'
    nlinarith
  have hb : 1≤b := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ)≤1) (by linarith : 0≤ρ^2+ρ⁻¹^2-1)).mpr
    simpa using hv
  have hbq : b^2=ρ^2+ρ⁻¹^2-1 := Real.sq_sqrt (by linarith)
  have hab : (ρ+ρ⁻¹)^2=b^2+3 := by nlinarith [mul_inv_cancel₀ hρ0.ne']
  have hm := cubic_cosine_moments (2*θ)
  have hc (v : ℝ) : Real.cos v ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨Real.neg_one_le_cos v,Real.cos_le_one v⟩
  have hh := cubic_three_square_roots_bound (ρ+ρ⁻¹) b
    (Real.cos (2*θ)) (Real.cos (2*θ+2*Real.pi/3)) (Real.cos (2*θ+4*Real.pi/3))
    (by positivity) hb hab (hc _) (hc _) (hc _) hm.1 hm.2
  rw [joukowski_branch_norm ρ θ hρ0, joukowski_branch_norm ρ _ hρ0,
    joukowski_branch_norm ρ _ hρ0]
  have he1 : 2*(θ+2*Real.pi/3)=2*θ+4*Real.pi/3 := by ring
  have he2 : 2*(θ+4*Real.pi/3)=(2*θ+2*Real.pi/3)+2*Real.pi := by ring
  rw [he1,he2,Real.cos_add_two_pi]
  rw [hbq] at hh
  convert hh using 1; ring
theorem joukowski_radial_bound (ρ : ℝ) (hρ : 1≤ρ) :
    ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ 3*ρ+ρ⁻¹^3 := by
  have hρ0 : 0<ρ := by linarith
  have hs : Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ ρ-ρ⁻¹/2+ρ⁻¹^3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · have hi : 0<ρ⁻¹ := inv_pos.mpr hρ0
      have hi1 : ρ⁻¹≤1 := (inv_le_one₀ hρ0).mpr hρ
      have hi3 : 0≤ρ⁻¹^3 := pow_nonneg hi.le 3
      linarith
    · have he : (ρ-ρ⁻¹/2+ρ⁻¹^3/2)^2-(ρ^2+ρ⁻¹^2-1) =
          (ρ^2-1)^2/(4*ρ^6) := by field_simp; ring
      have hh : 0≤(ρ^2-1)^2/(4*ρ^6) := by positivity
      linarith
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem cubic_root_branch_sum_bound (u : ℂ) (hu : 1≤‖u‖) :
    (∑ j : Fin 3,
      ‖u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)-
        (u*Complex.exp (2*Real.pi*I/3)^(j:ℕ))⁻¹‖) ≤
      3*‖u‖+‖u‖⁻¹^3 := by
  let ρ := ‖u‖
  let θ := u.arg
  have hρ : 1≤ρ := hu
  have hpolar : u=(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have he (j : Fin 3) :
      u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)=
      (ρ:ℂ)*Complex.exp (((θ+2*Real.pi*(j:ℕ)/3:ℝ):ℂ)*I) := by
    rw [hpolar,←Complex.exp_nat_mul,mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi (t : ℝ) : ((ρ:ℂ)*Complex.exp ((t:ℂ)*I))⁻¹=
      (ρ⁻¹:ℝ)*Complex.exp (((-t:ℝ):ℂ)*I) := by
    rw [mul_inv_rev,←Complex.exp_neg]
    push_cast
    ring
  simp_rw [he,hi]
  rw [Fin.sum_univ_three]
  norm_num only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,mul_one,zero_div,add_zero]
  have h2 : θ+2*Real.pi*2/3=θ+4*Real.pi/3 := by ring
  rw [h2]
  exact (joukowski_three_branch_sharp ρ θ hρ).trans (joukowski_radial_bound ρ hρ)
theorem cubic_inverse_speed_bound (ζ b u : ℂ) (hζ : ζ≠0)
    (hu : 1≤‖u‖) (hu6 : u^6≠1) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) ≤
      ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  have hu0 : u≠0 := norm_pos_iff.mp (by linarith)
  rw [cubic_joukowski_inverse_speed ζ b u (Complex.exp (2*Real.pi*I/3))
    hζ hu0 hu6 (Complex.isPrimitiveRoot_exp 3 (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (cubic_root_branch_sum_bound u hu) (by positivity)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal
namespace EHP
def cubicResolvent (η : ℂ) : ℂ := (1+η)/(1-η)
theorem cubicResolvent_nonzero (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η≠0 := div_ne_zero hp hm
theorem cubicResolvent_sum (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η+(cubicResolvent η)⁻¹=2*(1+η^2)/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring
theorem cubicResolvent_difference (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η-(cubicResolvent η)⁻¹=4*η/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring
theorem cubicResolvent_norm_ge_one (η : ℂ) (hη : 0≤η.re) (hm : 1-η≠0) :
    1≤‖cubicResolvent η‖ := by
  rw [cubicResolvent,norm_div,le_div_iff₀ (norm_pos_iff.mpr hm),one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
    one_re,one_im,zero_add,zero_sub]
  nlinarith
theorem cubicResolvent_cubic_regular (η u : ℂ) (hm : 1-η≠0) (hp : 1+η≠0)
    (hη : η≠0) (hu3 : u^3=cubicResolvent η) : u≠0 ∧ u^6≠1 := by
  have hU := cubicResolvent_nonzero η hm hp
  have hu : u≠0 := by intro h; simp [h] at hu3; exact hU hu3.symm
  refine ⟨hu,?_⟩
  intro he
  have hUsq : (cubicResolvent η)^2=1 := by rw [←hu3]; convert he using 1; ring
  have hUinv : (cubicResolvent η)⁻¹=cubicResolvent η := by
    apply mul_left_cancel₀ hU
    rw [mul_inv_cancel₀ hU,←pow_two,hUsq]
  have hd := cubicResolvent_difference η hm hp
  rw [hUinv,sub_self] at hd
  have hzero := (div_eq_zero_iff.mp hd.symm).resolve_right (by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp)
  exact hη ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
theorem cubicResolvent_target_identity (ζ b q η x : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hm : 1-η≠0) (hp : 1+η≠0) (hη : η^2=q*x) :
    b+ζ^3*(cubicResolvent η+(cubicResolvent η)⁻¹)=unitCircleRealParameter q x := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  have hdx : 1-q*x≠0 := by rwa [hη] at hd
  rw [cubicResolvent_sum η hm hp,hη,unitCircleRealParameter]
  field_simp
  linear_combination -x*hprod-hq
theorem cubic_circle_parameter_numerator (ζ b q : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1) (hqn : ‖q‖=1) :
    ‖q^2-1‖=4*‖ζ‖^3 := by
  have he : q^2-1=4*q*ζ^3 := by
    linear_combination q*hq+hprod
  rw [he,norm_mul,norm_mul,norm_pow,norm_ofNat,hqn,mul_one]
theorem nonreal_ray_resolvent_no_poles (v : ℂ) (hvi : v.im≠0) (t : ℝ) (ht : 0<t) :
    1-(t:ℂ)*v≠0 ∧ 1+(t:ℂ)*v≠0 := by
  have him : ((t:ℂ)*v).im≠0 := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_ne_zero ht.ne' hvi
  constructor
  · intro h
    have hh := congrArg Complex.im h
    simp only [sub_im,one_im,zero_im] at hh
    apply him
    linarith
  · intro h
    have hh := congrArg Complex.im h
    simp only [add_im,one_im,zero_im,zero_add] at hh
    exact him hh
theorem cubicResolvent_ray_norm_sq (v : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    ‖1+(t:ℂ)*v‖^2=1+t^2+2*t*v.re ∧
    ‖1-(t:ℂ)*v‖^2=1+t^2-2*t*v.re := by
  have hv2 := unit_norm_coordinates v hv
  constructor <;>
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,
      mul_re,mul_im,one_re,one_im,ofReal_re,ofReal_im,zero_mul,
      zero_add,add_zero,sub_zero] <;>
    linear_combination t^2*hv2
theorem cubicResolvent_ray_norm (v : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    ‖cubicResolvent ((t:ℂ)*v)‖^2=(1+t^2+2*t*v.re)/(1+t^2-2*t*v.re) := by
  rw [cubicResolvent,norm_div,div_pow,
    (cubicResolvent_ray_norm_sq v hv t).1,(cubicResolvent_ray_norm_sq v hv t).2]
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem lintegral_positive_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2) := by
  have him : (fun t : ℝ => t^2) '' Ioi (0:ℝ)=Ioi (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact sq_pos_of_pos (show 0 < t from ht)
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hi : InjOn (fun t : ℝ => t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp he
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => t^2) (f':=fun t : ℝ => 2*t)
    (fun t _ => by simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] using
      (hasDerivAt_pow 2 t).hasDerivWithinAt (s:=Ioi (0:ℝ)))
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_of_pos (mul_pos (by norm_num) ht)]
theorem lintegral_negative_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Iio (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2) := by
  have him : (fun t : ℝ => -t^2) '' Ioi (0:ℝ)=Iio (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact neg_neg_of_pos (sq_pos_of_pos (show 0 < t from ht))
    · intro hx
      refine ⟨Real.sqrt (-x),Real.sqrt_pos.mpr (neg_pos.mpr hx),?_⟩
      dsimp only
      rw [Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hx)),neg_neg]
  have hi : InjOn (fun t : ℝ => -t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp (neg_injective he)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => -t^2) (f':=fun t : ℝ => -(2*t))
    (fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => -x^2) (-(2*t)) t := by
        convert (hasDerivAt_pow 2 t).neg using 1; simp
      exact hd.hasDerivWithinAt)
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_neg,abs_of_pos (mul_pos (by norm_num) ht)]
theorem lintegral_real_square_halves (g : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, g x)=
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2))+
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2)) := by
  have he := lintegral_add_compl (μ:=volume) g (measurableSet_Ioi (a:=(0:ℝ)))
  rw [compl_Ioi,←setLIntegral_congr (Iio_ae_eq_Iic (a:=(0:ℝ)))] at he
  rw [lintegral_positive_square_parameter,lintegral_negative_square_parameter] at he
  exact he.symm
theorem lintegral_reciprocal_tail (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (1:ℝ), g x)=
      ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹ := by
  have him : (fun t : ℝ => t⁻¹) '' Ioo (0:ℝ) 1=Ioi (1:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (one_lt_inv₀ ht.1).mpr ht.2
    · intro hx
      have hxp : 0<x := lt_trans zero_lt_one hx
      exact ⟨x⁻¹,⟨inv_pos.mpr hxp,(inv_lt_one₀ hxp).mpr hx⟩,inv_inv x⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f:=fun t : ℝ => t⁻¹) (f':=fun t : ℝ => -(t⁻¹^2))
    (fun t ht => by simpa only [inv_pow] using
      (hasDerivAt_inv ht.1.ne').hasDerivWithinAt (s:=Ioo (0:ℝ) 1)) inv_injective.injOn g
  rw [him] at he
  simpa only [abs_neg,abs_sq] using he
theorem lintegral_positive_reciprocal_symmetry (g : ℝ → ℝ≥0∞)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹=g t) :
    (∫⁻ t in Ioi (0:ℝ), g t)=2*∫⁻ t in Ioo (0:ℝ) 1, g t := by
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [←hu,lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ←setLIntegral_congr (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),lintegral_reciprocal_tail]
  rw [setLIntegral_congr_fun measurableSet_Ioo hg,two_mul]
end EHP
end
end
section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace EHP
def cubicRayMajorant (c t : ℝ) : ℝ :=
  (1+t^2)⁻¹*cubicComparisonIntegrand (2*c*t/(1+t^2))
theorem cubicRayMajorant_expansion (c t : ℝ)
    (hm : 0<1+t^2-2*c*t) (hp : 0<1+t^2+2*c*t) :
    cubicRayMajorant c t=
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
  have hD : 0<1+t^2 := by positivity
  have hminus : 1-2*c*t/(1+t^2)=(1+t^2-2*c*t)/(1+t^2) := by field_simp
  have hplus : 1+2*c*t/(1+t^2)=(1+t^2+2*c*t)/(1+t^2) := by field_simp
  have hprod : ((1+t^2-2*c*t)/(1+t^2))^2*((1+t^2+2*c*t)/(1+t^2))=
      ((1+t^2-2*c*t)^2*(1+t^2+2*c*t))/(1+t^2)^3 := by field_simp
  unfold cubicRayMajorant cubicComparisonIntegrand
  rw [hminus,hplus,hprod,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg _) hp.le,
    ←Real.rpow_natCast_mul hm.le,←Real.rpow_natCast_mul hD.le]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(-(1/3:ℝ))= -1 by norm_num,
    show (2:ℝ)*(-(1/3:ℝ))= -(2/3:ℝ) by norm_num,Real.rpow_neg_one]
  field_simp
theorem cubicRayMajorant_reciprocal (c t : ℝ) (ht : 0<t) :
    t⁻¹^2*cubicRayMajorant c t⁻¹=cubicRayMajorant c t := by
  have hD : 0<1+t^2 := by positivity
  have hDi : 0<1+t⁻¹^2 := by positivity
  have harg : 2*c*t⁻¹/(1+t⁻¹^2)=2*c*t/(1+t^2) := by field_simp; ring
  unfold cubicRayMajorant
  rw [harg]
  field_simp; ring
theorem cubic_ray_quadratics_pos (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0<1+t^2-2*c*t ∧ 0<1+t^2+2*c*t := by
  constructor
  · by_cases ht : 0≤t
    · by_cases hz : t=0
      · simp [hz]
      · nlinarith [sq_nonneg (t-1),mul_pos (sub_pos.mpr hc1) (lt_of_le_of_ne ht (Ne.symm hz))]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge ht),sq_nonneg t]
  · by_cases ht : 0≤t
    · nlinarith [mul_nonneg hc ht,sq_nonneg t]
    · nlinarith [sq_nonneg (t+1),mul_neg_of_pos_of_neg (sub_pos.mpr hc1) (lt_of_not_ge ht)]
theorem continuous_cubicRayMajorant (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    Continuous (cubicRayMajorant c) := by
  have he : cubicRayMajorant c=fun t : ℝ =>
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
    funext t
    exact cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2
  rw [he]
  apply Continuous.add
  · apply Continuous.mul
    · exact ((by fun_prop : Continuous (fun t : ℝ => 1+t^2-2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).1.ne')).const_mul 3
    · exact (by fun_prop : Continuous (fun t : ℝ => 1+t^2+2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).2.ne')
  · exact continuous_const.div (show Continuous (fun t : ℝ => 1+t^2+2*c*t) from by fun_prop)
      (fun t => (cubic_ray_quadratics_pos c t hc hc1).2.ne')
theorem cubicRayMajorant_nonneg (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0≤cubicRayMajorant c t := by
  rw [cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2]
  have hp := (cubic_ray_quadratics_pos c t hc hc1).2
  have hm := (cubic_ray_quadratics_pos c t hc hc1).1
  positivity
theorem cubic_sin_two_arctan (t : ℝ) :
    Real.sin (2*Real.arctan t)=2*t/(1+t^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  have hD : 0<1+t^2 := by positivity
  have hs := Real.sq_sqrt hD.le
  field_simp
  linear_combination -t*hs
theorem cubic_ray_interval_integral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    2*(∫ t in (0:ℝ)..1, cubicRayMajorant c t)=
      ∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t) := by
  have hsin : Continuous (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t)) := by
    have heq : (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))=
        (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) ∘ (fun t : ℝ => Real.pi/2-t) := by
      funext t
      dsimp only [Function.comp_def]
      rw [Real.cos_pi_div_two_sub]
    rw [heq]
    exact (continuous_cubic_comparison_integrand_cos c hc hc1).comp
      (continuous_const.sub continuous_id)
  have he := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => 2*Real.arctan t)
    (f':=fun t : ℝ => 2/(1+t^2))
    (g:=fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))
    (fun t _ => by convert (Real.hasDerivAt_arctan t).const_mul 2 using 1; ring)
    ((continuous_const.div (by fun_prop) (fun t => by positivity)).continuousOn) hsin
  simp only [Function.comp_def,cubic_sin_two_arctan,Real.arctan_zero,mul_zero,
    Real.arctan_one,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring] at he
  have hr := intervalIntegral.integral_comp_sub_left
    (a:=(0:ℝ)) (b:=Real.pi/2)
    (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) (Real.pi/2)
  simp only [sub_self,sub_zero,Real.cos_pi_div_two_sub] at hr
  rw [←hr,←he,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold cubicRayMajorant
  rw [show c*(2*t/(1+t^2))=2*c*t/(1+t^2) by ring]
  ring
theorem cubic_ray_lintegral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (cubicRayMajorant c t))=
      ENNReal.ofReal (∫ t in (0:ℝ)..(Real.pi/2),
        cubicComparisonIntegrand (c*Real.cos t)) := by
  rw [lintegral_positive_reciprocal_symmetry _ (by
    intro t ht
    rw [←ENNReal.ofReal_mul (by positivity),cubicRayMajorant_reciprocal c t ht.1])]
  have hi : IntegrableOn (cubicRayMajorant c) (Ioo 0 1) :=
    (continuous_cubicRayMajorant c hc hc1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => cubicRayMajorant_nonneg c t hc hc1))]
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    cubic_ray_interval_integral c hc hc1]
end EHP
end
end
section
noncomputable section
open Real
namespace EHP
theorem cubic_radial_density_identity (A B ρ : ℝ) (hA : 0<A) (hB : 0<B)
    (hρ : 0<ρ) (hρ3 : ρ^3=B/A) :
    (3*ρ+ρ⁻¹^3)/(A*B)=
      3*(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ))+1/B^2 := by
  have hfirst : ρ/(A*B)=(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ)) := by
    apply (pow_left_inj₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    simp only [div_pow,mul_pow]
    rw [←Real.rpow_mul_natCast (sq_nonneg A),
      ←Real.rpow_mul_natCast (sq_nonneg B),hρ3]
    norm_num [Real.rpow_neg (sq_nonneg A),Real.rpow_neg (sq_nonneg B)]
    field_simp
  have hsecond : ρ⁻¹^3/(A*B)=1/B^2 := by
    rw [inv_pow,hρ3]
    field_simp
  calc
    (3*ρ+ρ⁻¹^3)/(A*B)=3*(ρ/(A*B))+ρ⁻¹^3/(A*B) := by ring
    _=_ := by rw [hfirst,hsecond]; ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real Set
open scoped ENNReal
namespace EHP
theorem cubic_ray_inverse_speed_bound (ζ b q v : ℂ) (σ t : ℝ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hv : ‖v‖=1) (hvi : v.im≠0) (hvr : 0≤v.re)
    (hv2 : v^2=q*(σ:ℂ)) (ht : 0<t) :
    ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        inverseSpeed (cubicNormalPolynomial ζ b)
          (unitCircleRealParameter q (σ*t^2:ℝ))≤
      ENNReal.ofReal ((2*‖ζ‖/3)*cubicRayMajorant v.re t) := by
  let η := (t:ℂ)*v
  let A := ‖1-η‖
  let B := ‖1+η‖
  have hmp := nonreal_ray_resolvent_no_poles v hvi t ht
  have hA : 0<A := norm_pos_iff.mpr hmp.1
  have hB : 0<B := norm_pos_iff.mpr hmp.2
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hη0 : η≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hv0
  have hη2 : η^2=q*(σ*t^2:ℝ) := by
    dsimp only [η]
    rw [mul_pow,hv2]
    push_cast
    ring
  have hD : ‖1-q*(σ*t^2:ℝ)‖=A*B := by
    rw [←hη2,show 1-η^2=(1-η)*(1+η) by ring,norm_mul]
  have hDe : ‖1-η^2‖=A*B := by rw [hη2,hD]
  obtain ⟨u,hu3⟩ := IsAlgClosed.exists_pow_nat_eq (cubicResolvent η)
    (by norm_num : 0<(3:ℕ))
  have hureg := cubicResolvent_cubic_regular η u hmp.1 hmp.2 hη0 hu3
  have hρ3 : ‖u‖^3=B/A := by
    rw [←norm_pow,hu3,cubicResolvent,norm_div]
  have hρpos : 0<‖u‖ := norm_pos_iff.mpr hureg.1
  have hρ : 1≤‖u‖ := by
    have hge := cubicResolvent_norm_ge_one η (by
      dsimp only [η]
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg ht.le hvr) hmp.1
    rw [←hu3,norm_pow] at hge
    by_contra hn
    exact (pow_lt_one₀ (norm_nonneg u) (lt_of_not_ge hn) (by norm_num : (3:ℕ)≠0)).not_ge hge
  have htarget : b+ζ^3*(u^3+u⁻¹^3)=unitCircleRealParameter q (σ*t^2:ℝ) := by
    rw [inv_pow,hu3]
    exact cubicResolvent_target_identity ζ b q η _ hq hprod hmp.1 hmp.2 hη2
  have hdiff : ‖u^3-u⁻¹^3‖=4*t/(A*B) := by
    rw [inv_pow,hu3,cubicResolvent_difference η hmp.1 hmp.2,norm_div,norm_mul,
      Complex.norm_ofNat,hDe]
    dsimp only [η]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hv,mul_one]
  have hspeed := cubic_inverse_speed_bound ζ b u hζ hρ hureg.2
  rw [htarget,hdiff] at hspeed
  have hpos : 0<‖ζ‖ := norm_pos_iff.mpr hζ
  have hA2 : A^2=1+t^2-2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).2 using 1; ring
  have hB2 : B^2=1+t^2+2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).1 using 1; ring
  have hmajor : (3*‖u‖+‖u‖⁻¹^3)/(A*B)=cubicRayMajorant v.re t := by
    rw [cubic_radial_density_identity A B ‖u‖ hA hB hρpos hρ3,hA2,hB2,
      cubicRayMajorant_expansion v.re t
        (by rw [←hA2]; positivity) (by rw [←hB2]; positivity)]
  calc
    _≤ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*(4*t/(A*B)))) :=
      mul_le_mul' le_rfl hspeed
    _=ENNReal.ofReal ((2*‖ζ‖/3)*((3*‖u‖+‖u‖⁻¹^3)/(A*B))) := by
      rw [←ENNReal.ofReal_mul (by positivity),hD,cubic_circle_parameter_numerator ζ b q hq hprod hqn]
      congr 1
      field_simp
    _=_ := by rw [hmajor]
end EHP
end
end
