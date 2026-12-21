import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Oeis.A160324Goal1.Mass

-- SPDX-License-Identifier: Apache-2.0

section
noncomputable section
namespace Polygonal456.Ideals
open Real Set

def quartic (a b c d e t : ℝ) := (((a*t+b)*t+c)*t+d)*t+e

def quad := quartic 28524768269424013175788887187500 (-74522789880157330040216137280625) 22745893414900319661829149832500 (-1078264995598216866687397200000) 4441638627555802505101440000

def top (t : ℝ) := (t-1/100)*(t-1/10)*(t-8/15)*quad t

def denom (t : ℝ) := 64*(1+(21/16)*t)*(1+(2)*t)*(1+(45/16)*t)*(1+(15/4)*t)*(1+(77/16)*t)*(1+(6)*t)*(1+(117/16)*t)*(1+(35/4)*t)

lemma denominator {t : ℝ} (ht : 0 ≤ t) : 0 < denom t := by unfold denom; positivity

theorem kernel_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt kernel (top t / denom t) t := by
  let f (x y : ℝ) := log (1+(x+x^2)*y)
  let g (x y : ℝ) := (x+x^2)/(1+(x+x^2)*y)
  have hd (x : ℝ) (hx : 0 < x) (_ : x ≤ 5/2) : HasDerivAt (f x) (g x t) t := by
    have h := (((hasDerivAt_id' t).const_mul (x+x^2)).const_add 1).log (by positivity)
    rw [mul_one] at h
    exact h
  have hh := mix_deriv hd
  have he : mix (fun x => g x t) = top t / denom t := by
    unfold mix g top quad quartic denom
    norm_num
    field_simp
    ring
  rw [he] at hh
  exact hh

lemma rising {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hp : ∀ t ∈ Icc x y, 0 ≤ top t) : kernel x ≤ kernel y := by
  have hg (t : ℝ) (ht : t ∈ Icc x y) := kernel_deriv (hx.trans ht.1)
  have hm : MonotoneOn kernel (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have he := hx.trans (interior_subset ht).1
    exact div_nonneg (hp _ (interior_subset ht)) (denominator he).le
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma falling {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hp : ∀ t ∈ Icc x y, top t ≤ 0) : kernel y ≤ kernel x := by
  have hg (t : ℝ) (ht : t ∈ Icc x y) := kernel_deriv (hx.trans ht.1)
  have hm : AntitoneOn kernel (Icc x y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have he := hx.trans (interior_subset ht).1
    exact div_nonpos_of_nonpos_of_nonneg
      (hp _ (interior_subset ht)) (denominator he).le
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

end Polygonal456.Ideals
end
end

section
/-! Locate all the remaining critical points by interlacing.
The residual polynomial has degree four. -/

noncomputable section
namespace Polygonal456.Ideals
open Real Set

lemma quartic_four {a b c d e u v w z : ℝ} (h₁ : u < v) (h₂ : v < w) (h₃ : w < z)
    (hu : quartic a b c d e u = 0) (hv : quartic a b c d e v = 0)
    (hw : quartic a b c d e w = 0) (hz : quartic a b c d e z = 0) (x : ℝ) :
    quartic a b c d e x = a*(x-u)*(x-v)*(x-w)*(x-z) := by
  let b' := a*u+b
  let c' := b'*u+c
  let f (x : ℝ) := ((a*x+b')*x+c')*x+(c'*u+d)
  let g (x : ℝ) := (a*x+(a*v+b'))*x+((a*v+b')*v+c')
  have he (x) : quartic a b c d e x = (x-u)*f x := by
    unfold quartic at *
    unfold f c' b'
    linear_combination hu
  have h₄ := (mul_eq_zero.mp ((he v).symm.trans hv)).resolve_left (sub_ne_zero.mpr h₁.ne')
  have hf (x) : f x = (x-v)*g x := by
    unfold f at h₄ ⊢
    unfold g
    linear_combination h₄
  have h₅ (x) (hx : v < x) (ha : quartic a b c d e x = 0) : g x = 0 := by
    rw [he,hf] at ha
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left
      (sub_ne_zero.mpr (h₁.trans hx).ne'))).resolve_left (sub_ne_zero.mpr hx.ne')
  have ht := h₅ w h₂ hw
  have ht' := h₅ z (h₂.trans h₃) hz
  have hg (x) : g x = (x-w)*(a*x+(a*w+(a*v+b'))) := by
    unfold g at ht ⊢
    linear_combination ht
  have hj := (mul_eq_zero.mp ((hg z).symm.trans ht')).resolve_left (sub_ne_zero.mpr h₃.ne')
  rw [he,hf,hg]
  linear_combination (x-u)*(x-v)*(x-w)*hj

lemma dip {a b t u : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ t) (h₂ : t ≤ b)
    (h₃ : kernel a ≤ 0) (h₄ : kernel b ≤ 0)
    (h : ∀ x ∈ Icc a b,∃ r, 0 ≤ r ∧ top x = (x-u)*r) : kernel t ≤ 0 := by
  rcases le_total t u with hl|hl
  · refine (falling ha h₁ ?_).trans h₃
    intro x hx
    obtain ⟨r,hr,he⟩ := h x ⟨hx.1,hx.2.trans h₂⟩
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.2.trans hl)) hr
  · refine (rising (ha.trans h₁) h₂ ?_).trans h₄
    intro x hx
    obtain ⟨r,hr,he⟩ := h x ⟨h₁.trans hx.1,hx.2⟩
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr (hl.trans hx.1)) hr

theorem kernel_nonpos {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 4) : kernel t ≤ 0 := by
  have hc : Continuous quad := by unfold quad quartic;fun_prop
  have q0 : 0 < quad 0 := by norm_num [quad,quartic]
  have q1 : quad (1/100) < 0 := by norm_num [quad,quartic]
  have q2 : 0 < quad (1/10) := by norm_num [quad,quartic]
  have q3 : quad (8/15) < 0 := by norm_num [quad,quartic]
  have q4 : 0 < quad 4 := by norm_num [quad,quartic]
  obtain ⟨u,⟨_,u₁⟩,hu⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1/100)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨q1,q0⟩)
  obtain ⟨v,⟨v₀,v₁⟩,hv⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/100 ≤ 1/10)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨q1,q2⟩)
  obtain ⟨w,⟨w₀,w₁⟩,hw⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ)/10 ≤ 8/15)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨q3,q2⟩)
  obtain ⟨z,⟨z₀,_⟩,hz⟩ := intermediate_value_Ioo (by norm_num : (8:ℝ)/15 ≤ 4)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨q3,q4⟩)
  let K : ℝ := 28524768269424013175788887187500
  have he (x) : quad x = K*(x-u)*(x-v)*(x-w)*(x-z) :=
    quartic_four (u₁.trans v₀) (v₁.trans w₀) (w₁.trans z₀) hu hv hw hz x
  rcases le_total t (1/100) with h|h
  · refine dip (u:=u) le_rfl h₀ h (by simp [kernel,mix]) peak1 ?_
    rintro x ⟨_,hx⟩
    have h₂ : x ≤ v := hx.trans v₀.le
    have h₃ : x ≤ 1/10 := by linarith
    have h₄ := h₃.trans w₀.le
    have h₅ : x ≤ 8/15 := by linarith
    have h₆ := h₅.trans z₀.le
    refine ⟨K*(1/100-x)*(v-x)*(1/10-x)*(w-x)*(8/15-x)*(z-x),by positivity,?_⟩
    rw [top,he];ring
  rcases le_total t (1/10) with h'|h'
  · refine dip (u:=v) (by norm_num) h h' peak1 peak2 ?_
    rintro x ⟨hl,hx⟩
    have h₂ := u₁.le.trans hl
    have h₄ := hx.trans w₀.le
    have h₅ : x ≤ 8/15 := by linarith
    have h₆ := h₅.trans z₀.le
    refine ⟨K*(x-u)*(x-1/100)*(1/10-x)*(w-x)*(8/15-x)*(z-x),by positivity,?_⟩
    rw [top,he];ring
  rcases le_total t (8/15) with h''|h''
  · refine dip (u:=w) (by norm_num) h' h'' peak2 peak3 ?_
    rintro x ⟨hl,hx⟩
    have h₂ : 1/100 ≤ x := by linarith
    have h₃ := u₁.le.trans h₂
    have h₄ := v₁.le.trans hl
    have h₆ := hx.trans z₀.le
    refine ⟨K*(x-u)*(x-1/100)*(x-v)*(x-1/10)*(8/15-x)*(z-x),by positivity,?_⟩
    rw [top,he];ring
  refine dip (u:=z) (by norm_num) h'' h₁ peak3 peak4 ?_
  rintro x ⟨hl,_⟩
  have h₂ : 1/100 ≤ x := by linarith
  have h₃ := u₁.le.trans h₂
  have h₄ : 1/10 ≤ x := by linarith
  have h₅ := v₁.le.trans h₄
  have h₆ := w₁.le.trans hl
  refine ⟨K*(x-u)*(x-1/100)*(x-v)*(x-1/10)*(x-w)*(x-8/15),by positivity,?_⟩
  rw [top,he];ring

end Polygonal456.Ideals
end
end

section
/-! A square content d and a root t of −2N modulo m, of weight d²m.
Coprime weights combine by the Chinese remainder theorem. -/

namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Finset

abbrev Label := ℕ × ℕ × ℕ

def tokens (N a : ℕ) : Finset Label :=
  ((Icc 1 a) ×ˢ ((Icc 1 a) ×ˢ range a)).filter fun q =>
    a = q.1^2 * q.2.1 ∧ q.2.2 < q.2.1 ∧ q.2.1 ∣ q.2.2^2+2*N

variable {N a b m d k t p : ℕ}

lemma mem_tokens {q : Label} : q ∈ tokens N a ↔
    0 < q.1 ∧ a = q.1^2*q.2.1 ∧ q.2.2 < q.2.1 ∧ q.2.1 ∣ q.2.2^2+2*N := by
  simp only [tokens,mem_filter,mem_product,mem_Icc,mem_range]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  rintro ⟨hd,he,ht,h⟩
  have hh : 0 < q.2.1 := by omega
  have hx : q.1 ≤ q.1^2 := Nat.le_self_pow (by decide) _
  have hk := Nat.le_mul_of_pos_right (q.1^2) hh
  have hl := Nat.le_mul_of_pos_left q.2.1 (pow_pos hd 2)
  exact ⟨by omega,he,ht,h⟩

lemma mem_factors {q : Label} (h : q ∈ tokens N a) : q.1 ∣ a ∧ q.2.1 ∣ a := by
  rw [(mem_tokens.mp h).2.1,sq,mul_assoc]
  exact ⟨dvd_mul_right _ _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

lemma merge (hc : a.Coprime b) (q l : Label) (hq : q ∈ tokens N a) (hl : l ∈ tokens N b) :
    ∃ r ∈ tokens N (a*b), r.1 = q.1*l.1 ∧ r.2.1 = q.2.1*l.2.1 ∧
      r.2.2 ≡ q.2.2 [MOD q.2.1] ∧ r.2.2 ≡ l.2.2 [MOD l.2.1] := by
  have hc' := (hc.of_dvd_left (mem_factors hq).2).of_dvd_right (mem_factors hl).2
  obtain ⟨hd,he,ht,hw⟩ := mem_tokens.mp hq
  obtain ⟨hd',he',ht',hw'⟩ := mem_tokens.mp hl
  let x := Nat.chineseRemainder hc' q.2.2 l.2.2
  have hx := x.property
  refine ⟨(q.1*l.1,q.2.1*l.2.1,x.val),mem_tokens.mpr ⟨mul_pos hd hd',?_,?_,?_⟩,
    rfl,rfl,hx⟩
  · dsimp only
    rw [he,he']
    ring
  · exact Nat.chineseRemainder_lt_mul hc' _ _ (by omega) (by omega)
  · exact hc'.mul_dvd_of_dvd_of_dvd
      ((((hx.1.pow 2).add_right (2*N)).dvd_iff (dvd_refl _)).mpr hw)
      ((((hx.2.pow 2).add_right (2*N)).dvd_iff (dvd_refl _)).mpr hw')

lemma coprime_unique (hc : a.Coprime b) {q l r : Label}
    (hq : q ∈ tokens N a) (hl : l ∈ tokens N b)
    (hd : r.1 = q.1*l.1) (hm : r.2.1 = q.2.1*l.2.1) (ht : r.2.2 ≡ q.2.2 [MOD q.2.1]) :
    q = (r.1.gcd a,r.2.1.gcd a,r.2.2 % r.2.1.gcd a) := by
  have hd' := hc.symm.of_dvd_left (mem_factors hl).1
  have hm' := hc.symm.of_dvd_left (mem_factors hl).2
  rw [hd,hm,hd'.gcd_mul_right_cancel,hm'.gcd_mul_right_cancel,
    Nat.gcd_eq_left (mem_factors hq).1,Nat.gcd_eq_left (mem_factors hq).2]
  unfold Nat.ModEq at ht
  rw [ht,Nat.mod_eq_of_lt (mem_tokens.mp hq).2.2.1]

lemma tokens_mul (hc : a.Coprime b) : (tokens N a).card*(tokens N b).card ≤
    (tokens N (a*b)).card := by
  classical
  choose! f hf hd hm ht using merge (N := N) hc
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => f p.1 p.2) ?_ ?_
  · intro i hi
    exact hf _ _ (mem_product.mp hi).1 (mem_product.mp hi).2
  have inv (i : Label × Label) (hi : i ∈ tokens N a ×ˢ tokens N b) :
      let r := f i.1 i.2
      i = ((r.1.gcd a,r.2.1.gcd a,r.2.2 % r.2.1.gcd a),
        r.1.gcd b,r.2.1.gcd b,r.2.2 % r.2.1.gcd b) := by
    obtain ⟨h,g⟩ := mem_product.mp hi
    exact Prod.ext (coprime_unique hc h g (hd _ _ h g) (hm _ _ h g) (ht _ _ h g).1)
      (coprime_unique hc.symm g h ((hd _ _ h g).trans (mul_comm _ _))
        ((hm _ _ h g).trans (mul_comm _ _)) (ht _ _ h g).2)
  intro i hi j hj he
  have hh := inv i hi
  dsimp only at he hh
  rw [he] at hh
  exact hh.trans (inv j hj).symm

def roots (N m : ℕ) := (range m).filter fun t => m ∣ t^2+2*N

lemma roots_le : (roots N m).card ≤ (tokens N m).card := by
  refine card_le_card_of_injOn (fun t => (1,m,t)) ?_ (by intro i _ j _ h; exact congrArg (·.2.2) h)
  intro t ht
  obtain ⟨ht',hd⟩ := mem_filter.mp ht
  exact mem_tokens.mpr ⟨Nat.zero_lt_one,by simp,mem_range.mp ht',hd⟩

lemma tokens_step (hp : 1 < p) : (tokens N a).card+(roots N (p^2*a)).card ≤
    (tokens N (p^2*a)).card := by
  let T := tokens N (p^2*a)
  rw [← card_filter_add_card_filter_not (s := T) (fun r => r.1 ≠ 1)]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn (fun q => (p*q.1,q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hd,he,ht,hw⟩ := mem_tokens.mp hq
      have hh : p ≤ p*q.1 := Nat.le_mul_of_pos_right _ hd
      refine mem_filter.mpr ⟨mem_tokens.mpr ⟨by dsimp;omega,?_,ht,hw⟩,ne_of_gt (hp.trans_le hh)⟩
      dsimp only
      rw [he,mul_pow,mul_assoc]
    · intro i _ j _ h
      obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) h₀) h₁
  · refine card_le_card_of_injOn (fun t => (1,p^2*a,t)) ?_
      (by intro i _ j _ h; exact congrArg (·.2.2) h)
    intro t ht
    obtain ⟨ht',hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_tokens.mpr ⟨Nat.zero_lt_one,by simp,mem_range.mp ht',hd⟩,not_not.mpr rfl⟩

end Polygonal456.Ideals
end

section
/-! The divisor sum of the quadratic character counts odd ideal labels.
We use the lower inequality. -/

namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Finset

variable {N p k m a b : ℕ}

def rho (N a : ℕ) : ℤ := ∑ d ∈ a.divisors, symbol N d

lemma rho_mul (N : ℕ) (hc : a.Coprime b) : rho N (a*b) = rho N a*rho N b := by
  let χ : ArithmeticFunction ℤ := ⟨symbol N,by simp [symbol]⟩
  have hc' : χ.IsMultiplicative := ⟨by simp [χ,symbol],fun {_ _} _ => symbol_mul ..⟩
  have h := (ArithmeticFunction.isMultiplicative_zeta.natCast.mul hc').map_mul_of_coprime hc
  rw [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.coe_zeta_mul_apply] at h
  exact h

lemma rho_power (N : ℕ) (hp : p.Prime) (k : ℕ) :
    rho N (p^k) = ∑ i ∈ range (k+1), (symbol N p)^i := by
  rw [rho,Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => simp [symbol]
  | succ i ih => rw [pow_succ,pow_succ,symbol_mul,ih]

lemma at_odd (N : ℕ) (hp : p.Prime) (ho : Odd p) :
    symbol N p = 0 ∧ p ∣ 2*N ∨ symbol N p = -1 ∨
      symbol N p = 1 ∧ ∃ x : ℤ, (p:ℤ) ∣ x^2+2*N ∧ ¬(p:ℤ) ∣ 2*x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [symbol,ite_eq_left ho,← jacobiSym.legendreSym.to_jacobiSym]
  by_cases hz : ((-2*(N:ℤ) : ℤ) : ZMod p) = 0
  · refine Or.inl ⟨(legendreSym.eq_zero_iff _ _).mpr hz,?_⟩
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    rw [neg_mul,dvd_neg] at hd
    exact_mod_cast hd
  right
  by_cases hs : IsSquare ((-2*(N:ℤ) : ℤ) : ZMod p)
  · refine Or.inr ⟨(legendreSym.eq_one_iff p hz).mpr hs,?_⟩
    obtain ⟨u,hu⟩ := hs
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective u
    have hd : (p:ℤ) ∣ x^2+2*N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,sq,← hu,← Int.cast_add]
      simp
    refine ⟨x,hd,?_⟩
    intro hx
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hx with hf|hf
    · have hh : p ∣ 2 := by exact_mod_cast hf
      have ht := (Nat.prime_two.eq_one_or_self_of_dvd _ hh).resolve_left hp.ne_one
      subst p
      exact (by decide : ¬ Odd (2:ℕ)) ho
    · have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf
      exact hz (by rw [hu,hu',zero_mul])
  exact Or.inl ((legendreSym.eq_neg_one_iff p).mpr hs)

lemma lift_root (hp : p.Prime) (h : ∃ x : ℤ, (p:ℤ) ∣ x^2+2*N ∧ ¬(p:ℤ) ∣ 2*x)
    (k : ℕ) : ∃ x : ℤ, (p:ℤ)^(k+1) ∣ x^2+2*N ∧ ¬(p:ℤ) ∣ 2*x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨x,⟨c,hc⟩,hx⟩ := ih
    obtain ⟨s,t,he⟩ := Hamilton.prime_coprime hp hx
    let D := (p:ℤ)^k
    have hd : x^2+2*N = D*p*c := by rw [hc,pow_succ]
    refine ⟨x-D*p*c*t,⟨c*s+D*c^2*t^2,?_⟩,?_⟩
    · rw [pow_succ (p:ℤ),pow_succ (p:ℤ) k]
      change (x-D*p*c*t)^2+2*N=D*p*p*(c*s+D*c^2*t^2)
      linear_combination hd - D*p*c*he
    · intro hq
      exact hx (by rw [show 2*x=2*(x-D*p*c*t)+p*(2*D*c*t) by ring]
                   exact dvd_add hq (dvd_mul_right _ _))

lemma two_roots {x : ℤ} (hm : 0 < m) (hd : (m:ℤ) ∣ x^2+2*N) (hx : ¬(m:ℤ) ∣ 2*x) :
    2 ≤ (roots N m).card := by
  let r (x : ℤ) := (x % (m:ℤ)).toNat
  have hp : 0 < (m:ℤ) := by omega
  have hr (u : ℤ) : (r u:ℤ) ≡ u [ZMOD m] := by
    unfold r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact Int.mod_modEq _ _
  have mem (u : ℤ) (hu : (m:ℤ) ∣ u^2+2*N) : r u ∈ roots N m := by
    have hh := Int.emod_lt_of_pos u hp
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold r;omega),?_⟩
    have hd' := (((hr u).pow 2).add_right (2*(N:ℤ))).dvd_iff.mpr hu
    exact_mod_cast hd'
  have hne : r x ≠ r (-x) := by
    intro he
    have h := (hr x).symm
    rw [he] at h
    have hn := Int.modEq_iff_dvd.mp ((h.trans (hr _)).symm)
    rw [sub_neg_eq_add,← two_mul] at hn
    exact hx hn
  have hsub : {r x,r (-x)} ⊆ roots N m := by
    exact insert_subset (mem x hd) (singleton_subset_iff.mpr (mem (-x) (by rwa [neg_sq])))
  simpa [hne] using card_le_card hsub

lemma power_bound (N : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    0 ≤ rho N (p^k) ∧ rho N (p^k) ≤ (tokens N (p^k)).card := by
  have one : 1 ≤ (tokens N 1).card := card_pos.mpr ⟨(1,1,0),
    mem_tokens.mpr ⟨by decide,by decide,by decide,one_dvd _⟩⟩
  have h : ∀ k : ℕ, 0 ≤ rho N (p^(k+2)) - rho N (p^k) ∧
      rho N (p^(k+2)) - rho N (p^k) ≤ (roots N (p^(k+2))).card := by
    intro k
    rw [rho_power N hp,rho_power N hp,sum_range_succ,sum_range_succ _ (k+1)]
    have hv := at_odd N hp ho
    rcases hv with ⟨h₀,_⟩|h₀|⟨h₀,hr⟩
    · simp [h₀]
    · rw [h₀,pow_succ (-1 : ℤ) (k+1)]
      constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (roots N (p^(k+2))).card]
    · obtain ⟨x,hx,hh⟩ := lift_root hp hr (k+1)
      have ht := two_roots (N := N) (m := p^(k+2)) (pow_pos hp.pos _)
        (by push_cast;exact hx) (x := x) (fun e => hh (dvd_trans
          (by push_cast;exact dvd_pow_self _ (by omega : k+2 ≠ 0)) e))
      simp only [h₀,one_pow]
      omega
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero,rho,Nat.divisors_one,sum_singleton,symbol,ite_eq_left (by decide : Odd (1:ℕ)),
      jacobiSym.one_right]
    omega
  | one =>
    rw [rho_power N hp,show (1:ℕ)+1=2 by decide,sum_range_succ,sum_range_one,pow_one,pow_zero,pow_one]
    have ht := roots_le (N := N) (m := p)
    rcases at_odd N hp ho with ⟨h₀,hd⟩|h₀|⟨h₀,x,hx,hh⟩
    · have h₁ : 0 < (roots N p).card :=
        card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr hp.pos,by simpa using hd⟩⟩
      omega
    · omega
    · have := two_roots hp.pos hx hh
      omega
  | more k ih _ =>
    have hh := h k
    have ht := tokens_step (N := N) (a := p^k) hp.one_lt
    rw [← pow_add,add_comm 2 k] at ht
    omega

theorem rho_bounds (N a : ℕ) (ho : Odd a) :
    0 ≤ rho N a ∧ rho N a ≤ (tokens N a).card := by
  induction a using Nat.recOnPrimeCoprime with
  | zero => exact False.elim ((by decide : ¬Odd (0:ℕ)) ho)
  | prime_pow p k hp =>
    by_cases hz : k = 0
    · subst k
      rw [pow_zero,← pow_zero (3:ℕ)]
      exact power_bound N Nat.prime_three (by decide) 0
    exact power_bound N hp (ho.of_dvd_nat (dvd_pow_self _ hz)) k
  | coprime a b _ _ hc ha hb =>
    obtain ⟨h₁,h₂⟩ := Nat.odd_mul.mp ho
    rw [rho_mul N hc]
    exact ⟨mul_nonneg (ha h₁).1 (hb h₂).1,
      (mul_le_mul (ha h₁).2 (hb h₂).2 (hb h₂).1 (by positivity)).trans
        (by exact_mod_cast tokens_mul (N := N) hc)⟩

end Polygonal456.Ideals
end

section
noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 Hamilton Quaternion Plane Real Finset

abbrev Index := (_a : ℕ) × Label × Bool

def packet (N a : ℕ) := if Odd a then tokens N a ×ˢ (univ : Finset Bool) else ∅

def marks (N B : ℕ) : Finset Index := (range (B+1)).sigma (fun a => packet N a)

def coeff (N a : ℕ) : ℝ := if Odd a then (rho N a:ℝ) else 0

variable {N B n : ℕ} {v : H}

lemma marks_mem {i : Index} : i ∈ marks N B ↔
    i.1 ≤ B ∧ Odd i.1 ∧ i.2.1 ∈ tokens N i.1 := by
  by_cases h : Odd i.1 <;> simp [marks,packet,h]

lemma below (N B : ℕ) : 2 * ∑ a ∈ range (B+1), coeff N a ≤ ((marks N B).card:ℝ) := by
  rw [marks,card_sigma,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ho : Odd a
  · rw [packet,ite_eq_left ho,coeff,ite_eq_left ho,card_product,card_univ,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (rho_bounds N a ho).2) (by norm_num)
  simp [coeff,packet,ho]

lemma enc_inj {z : H} {m d : ℕ} {i j : Bool} (hd : 0 < d)
    (hz : normSq z = m) (hm : 0 < m) (h : enc i d z = enc j d z) : i = j := by
  have hh : (d:ℤ) • z ≠ 0 := smul_ne_zero (by omega) (normSq_ne_zero.mp (by rw [hz];omega))
  have hn : ∀ x : H, x = -x → x = 0 := by
    intro x h
    have hx : (2:ℤ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hx).resolve_left (by decide)
  cases i <;> cases j <;> simp only [enc,Bool.false_eq_true,↓reduceIte] at h ⊢
  · exact hh (hn _ h)
  · exact (hh (hn _ h.symm)).elim

lemma model (h : Seed n v) (B : ℕ) :
    ∃ f : Index → H, ∃ g : Index → V,
      (∀ i ∈ marks (6*n+1) B, Point n (g i) ∧ Spans v (g i) ∧ normSq (f i) % 2 = 1 ∧
        ((normSq (f i):ℤ):ℝ) ≤ (B:ℝ) ∧ f i*v = embed (g i)*f i) ∧
      Set.InjOn f ↑(marks (6*n+1) B) := by
  classical
  let A := marks (6*n+1) B
  have ho (i : Index) (hi : i ∈ A) : Odd i.2.1.2.1 := by
    have h₀ := marks_mem.mp hi
    exact h₀.2.1.of_dvd_nat (mem_factors h₀.2.2).2
  have mem (i : Index) (hi : i ∈ A) := mem_tokens.mp (marks_mem.mp hi).2.2
  have H (q : Label) (hq : Odd q.2.1) (ht : q.2.1 ∣ q.2.2^2+2*(6*n+1)) :
      ∃ w : V, Point n w ∧ ∃ z : H, Sends v q.2.1 q.2.2 w z :=
    send h hq (by exact_mod_cast ht)
  let : Inhabited V := ⟨⟨0,0,0⟩⟩
  choose! g hg z hz using H
  let f (i : Index) := enc i.2.2 i.2.1.1 (z i.2.1)
  have S (i : Index) (hi : i ∈ A) := hz i.2.1 (ho i hi) (mem _ hi).2.2.2
  have norm (i : Index) (hi : i ∈ A) : normSq (f i) = i.1 := by
    unfold f
    rw [enc_norm,(S _ hi).norm]
    exact_mod_cast (mem _ hi).2.1.symm
  refine ⟨f,fun i => g i.2.1,?_,?_⟩
  · intro i hi
    have h₁ := S _ hi
    have h₂ := ho _ hi
    have h₃ := marks_mem.mp hi
    refine ⟨hg _ h₂ (mem _ hi).2.2.2,⟨_,h₁.prim,by rw [h₁.norm];exact_mod_cast h₂.pos,
      by rw [h₁.norm];exact_mod_cast Nat.odd_iff.mp h₂,h₁.conj⟩,?_,?_,enc_conj h₁.conj _ _⟩
    · rw [norm _ hi]
      exact_mod_cast Nat.odd_iff.mp h₃.2.1
    rw [norm _ hi]
    exact_mod_cast h₃.1
  rintro ⟨a,q,b⟩ hi ⟨a',q',b'⟩ hj he
  have hq := mem _ hi
  have hr := mem _ hj
  have h₁ : a = a' := by
    have hh := congrArg normSq he
    rw [norm _ hi,norm _ hj] at hh
    exact_mod_cast hh
  subst a'
  have h₂ := enc_unique (S _ hi) (S _ hj)
    ⟨Int.natCast_nonneg _,by exact_mod_cast hq.2.2.1⟩
    ⟨Int.natCast_nonneg _,by exact_mod_cast hr.2.2.1⟩ hq.1 hr.1 (b := b) (b' := b') he
  have heq : q = q' := Prod.ext h₂.1 (Prod.ext h₂.2.1 (by exact_mod_cast h₂.2.2))
  subst q'
  have hf : b = b' := enc_inj hq.1 (S _ hi).norm (ho _ hi).pos he
  subst b'
  rfl

theorem mass (h : Seed n v) : ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    2 * ∑ a ∈ range (B+1), coeff (6*n+1) a ≤ rate n v * B + C*√(B:ℝ) := by
  obtain ⟨C,hC⟩ := family (ι := Index) h
  refine ⟨C,fun B hB => ?_⟩
  obtain ⟨f,g,hm,hi⟩ := model h B
  exact (below _ _).trans (hC _ f g B (by exact_mod_cast hB) hm hi)

end Polygonal456.Ideals
end
end

section
/-! Comparison of the finite sums with the residue of a product of
Dirichlet series, by the one-sided Abel inequality. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Hamilton Finset Real Filter DirichletCharacter
open scoped Topology

variable {n N : ℕ} {v : H} {s ε : ℝ}

def series (N : ℕ) [NeZero N] : ℕ → ℂ :=
  LSeries.convolution (fun m => character N (m : ZMod (8*N)))
    (fun m => (1 : DirichletCharacter ℂ 2) (m : ZMod 2))

lemma coeff_eq [NeZero N] (m : ℕ) : series N m = (coeff N m:ℂ) := by
  unfold series coeff
  rw [LSeries.convolution_def]
  dsimp only
  have ht (i : ℕ) : (1 : DirichletCharacter ℂ 2) (i : ZMod 2) =
      if Odd i then 1 else 0 := by
    by_cases h : Odd i
    · exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime i 2).mpr
        (Nat.coprime_two_right.mpr h))).trans (ite_eq_left h).symm
    rw [ite_eq_right h,MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime,Nat.coprime_two_right])]
  split
  · rename_i h
    rw [rho,Int.cast_sum,Complex.ofReal_sum,
      Nat.sum_divisorsAntidiagonal (fun d e =>
        character N (d : ZMod (8*N)) * (1 : DirichletCharacter ℂ 2) (e : ZMod 2))]
    refine sum_congr rfl fun d hd => ?_
    have ho := h.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    rw [ht,ite_eq_left ho,mul_one,character_nat,Complex.ofReal_intCast]
  · rename_i h
    rw [Complex.ofReal_zero]
    apply sum_eq_zero
    intro d hd
    rw [ht,character_nat]
    by_cases h₁ : Odd d.1
    · have h₂ : ¬Odd d.2 := fun hh => h ((Nat.mem_divisorsAntidiagonal.mp hd).1 ▸
        Nat.odd_mul.mpr ⟨h₁,hh⟩)
      rw [ite_eq_right h₂,mul_zero]
    rw [symbol,ite_eq_right h₁,Int.cast_zero,zero_mul]

lemma sum_limit (f : ℕ → ℂ) (h : LSeriesSummable f s) :
    Tendsto (fun k => ∑ i ∈ range k, (f (i+1)).re * (((i+1:ℕ):ℝ)^s)⁻¹)
      atTop (𝓝 (LSeries f s).re) := by
  have ht : Tendsto (fun k => ∑ i ∈ range k, LSeries.term f s i) atTop (𝓝 (LSeries f s)) :=
    (show Summable (LSeries.term f s) from h).hasSum.tendsto_sum_nat
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (ht.comp (tendsto_add_atTop_nat 1))
  apply h₁.congr'
  filter_upwards with k
  simp only [Function.comp_apply,sum_range_succ',LSeries.term_zero,add_zero,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LSeries.term_of_ne_zero (by omega),← Complex.ofReal_natCast,← Complex.ofReal_cpow (by positivity),
    Complex.div_ofReal_re,div_eq_mul_inv]

lemma excess (h : Seed n v) (he : 0 < ε) :
    ∃ M : ℝ, ∀ k : ℕ, ∑ i ∈ range k, (2*coeff (6*n+1) (i+1) - (rate n v + ε)) ≤ M := by
  obtain ⟨C,hc⟩ := mass h
  refine ⟨C^2/(4*ε),fun k => ?_⟩
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [range_zero,sum_empty]; positivity
  have hh := hc k hk
  rw [sum_range_succ',show coeff (6*n+1) 0 = 0 by simp [coeff],add_zero] at hh
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,le_div_iff₀ (by positivity)]
  have he₁ := sq_nonneg (2*ε*√(k:ℝ)-C)
  rw [sub_sq,mul_pow,sq_sqrt (by positivity)] at he₁
  linarith only [he₁,mul_le_mul_of_nonneg_right hh he.le]

lemma comparison (h : Seed n v) (he : 0 < ε) :
    ∃ M : ℝ, ∀ s : ℝ, 1 < s →
      2 * ((character (6*n+1)).LFunction s * LFunctionTrivChar 2 s).re -
        (rate n v + ε)*(riemannZeta s).re ≤ M := by
  obtain ⟨M,hM⟩ := excess h he
  refine ⟨M,fun s hs => ?_⟩
  have hs' : 1 < (s:ℂ).re := hs
  let N := 6*n+1
  have : NeZero N := ⟨by unfold N; omega⟩
  have hh := (character N).LSeriesSummable_of_one_lt_re hs'
  have hh' := (1 : DirichletCharacter ℂ 2).LSeriesSummable_of_one_lt_re hs'
  have ha := (sum_limit (series N) (s := s) (hh.convolution hh')).const_mul (2:ℝ)
  have hb := (sum_limit 1 (s := s) (LSeriesSummable_one_iff.mpr hs')).const_mul (rate n v + ε)
  have h₁ := ha.sub hb
  have hu : 2 * (LSeries (series N) s).re - (rate n v+ε) * (LSeries 1 s).re ≤ M := by
    apply le_of_tendsto h₁
    filter_upwards with k
    let g (i : ℕ) := (((i+1:ℕ):ℝ)^s)⁻¹
    have hu : 0 ≤ g := fun i => by unfold g; dsimp; positivity
    have hg : Antitone g := by
      intro i j hij
      unfold g
      have hsp : 0 ≤ s := by linarith
      gcongr
    have hw := sum_mul_le_mul_of_sum_range_le (n := k) (fun i _ => hM i) hu (hg.antitoneOn _)
    rw [show g 0 = 1 by simp [g],mul_one] at hw
    simp only [coeff_eq,Complex.ofReal_re,
      Pi.one_apply,Complex.one_re,one_mul,mul_sum,← sum_sub_distrib]
    simp only [sub_mul,mul_assoc,g] at hw
    simpa only [N,mul_assoc] using hw
  rw [series,LSeries_convolution' hh hh',← LFunction_eq_LSeries _ hs',
    ← LFunction_eq_LSeries _ hs',LSeries_one_eq_riemannZeta hs'] at hu
  exact hu

end Polygonal456.Ideals
end
end

section
/-! A class-number lower bound, obtained by taking the residue in the
transport inequality. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Hamilton Real Filter DirichletCharacter
open scoped Topology

variable {n N : ℕ} {v : H}

lemma to_one : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 1 < t := ht
  exact show (t:ℂ) ≠ 1 from by exact_mod_cast h.ne'

lemma at_one (h : Seed n v) : ((character (6*n+1)).LFunction 1).re ≤ rate n v := by
  have h₀ : (character (6*n+1)) ≠ 1 := nontrivial_char _ (Nat.odd_iff.mpr (by omega))
  have hl := ((character (6*n+1)).differentiableAt_LFunction 1
    (Or.inr h₀)).continuousAt.tendsto.comp (to_one.mono_right nhdsWithin_le_nhds)
  have ht := (LFunctionTrivChar_residue_one (N:=2)).comp to_one
  rw [Nat.prime_two.primeFactors,Finset.prod_singleton,Nat.cast_ofNat,
    show (1:ℂ)-2⁻¹ = 1/2 by norm_num] at ht
  have hz := riemannZeta_residue_one.comp to_one
  refine le_of_forall_pos_lt_add fun ε he => ?_
  obtain ⟨M,hM⟩ := comparison h (half_pos he)
  have h₁ := (Complex.continuous_re.continuousAt.tendsto.comp (hl.mul ht)).const_mul (2:ℝ)
  have h₂ := (Complex.continuous_re.continuousAt.tendsto.comp hz).const_mul (rate n v + ε/2)
  have h₃ : Tendsto (fun s : ℝ => (s-1)*M) (𝓝[>] 1) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (1:ℝ)).mul_const M :
      Tendsto (fun s : ℝ => (s-1)*M) (𝓝[>] 1) (𝓝 ((1-1)*M)))
  have h₄ : 2*((character (6*n+1)).LFunction 1*(1/2)).re - (rate n v+ε/2)*(1:ℂ).re ≤ 0 := by
    refine le_of_tendsto_of_tendsto (h₁.sub h₂) h₃ ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpos : 1 < s := hs
    have hw := mul_le_mul_of_nonneg_left (hM s hpos) (sub_nonneg.mpr hpos.le)
    simp only [Function.comp_apply]
    rw [mul_left_comm _ ((s:ℂ)-1)]
    have hs' : (s:ℂ)-1 = ((s-1:ℝ):ℂ) := by push_cast;rfl
    rw [hs',Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    linarith only [hw]
  rw [← mul_div_assoc,mul_one,Complex.div_ofNat_re,Complex.one_re] at h₄
  linarith

def L (N : ℕ) [NeZero N] := ((character N).LFunction 1).re

theorem class_count (hs : Squarefree (6*n+1)) :
    (2 * √(2 * ((6*n+1:ℕ):ℝ)) / π) * L (6*n+1) ≤ (points n).card := by
  obtain ⟨v,hv⟩ := get_seed hs
  have h := at_one hv
  unfold rate area at h
  rw [hv.norm] at h
  push_cast at h ⊢
  unfold L
  field_simp at h ⊢
  linarith

end Polygonal456.Ideals
end
end

section
/-! Local tests for the character of discriminant −8N. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum DirichletCharacter

variable {N p : ℕ} [NeZero N]

lemma char_test {b : ℕ} (hs : symbol N b = -1) :
    ¬ b ≡ 1 [MOD (character N).conductor] := by
  have hc := unit_symbol N b (by rw [hs]; decide)
  have he := (character N).primitiveCharacter_apply_of_isCoprime hc.isCoprime
  intro h
  have hz := (ZMod.natCast_eq_natCast_iff b 1 _).mpr h
  simp only [Int.cast_natCast,hz,character_nat,hs,Nat.cast_one,map_one] at he
  norm_num at he

lemma prime_test (hp : p.Prime) (ho : Odd N) (hs : Squarefree N)
    (hd : p ∣ N) : ∃ b : ℕ, b ≡ 1 [MOD 8 * (N/p)] ∧ symbol N b = -1 := by
  have hp₂ := (Nat.coprime_two_right.mpr ho).of_dvd_left hd
  have hcp : p.Coprime (8*(N/p)) :=
    Nat.coprime_mul_iff_right.mpr ⟨hp₂.pow_right 3,Nat.coprime_of_squarefree_mul
      (by rw [Nat.mul_div_cancel' hd]; exact hs)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact fun he => (show ¬Nat.Coprime 2 2 by decide) (he ▸ hp₂))
  obtain ⟨b,hb,h₁⟩ := Nat.chineseRemainder hcp a.val 1
  refine ⟨b,h₁,?_⟩
  have h₂ : b % 8 = 1 := h₁.of_dvd (dvd_mul_right _ _)
  have hob := Nat.odd_iff.mpr (show b % 2 = 1 by omega)
  have ht : jacobiSym (-2) b = 1 := by
    rw [jacobiSym.at_neg_two hob,ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have ht₁ : jacobiSym (b:ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff ..).mpr hb,ZMod.natCast_zmod_val]
    exact ha
  have ht₂ : jacobiSym (b:ℤ) (N/p) = 1 := by
    have hmod := Int.natCast_modEq_iff.mpr (h₁.of_dvd (dvd_mul_left (N/p) 8))
    rw [Nat.cast_one] at hmod
    rw [jacobiSym.mod_left' hmod,jacobiSym.one_left]
  have hu : N/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) hp.pos).ne'
  rw [symbol,ite_eq_left hob,jacobiSym.mul_left,ht,
    jacobiSym.quadratic_reciprocity_one_mod_four' ho (by omega)]
  conv => lhs; rhs; rhs; rw [← Nat.mul_div_cancel' hd]
  rw [jacobiSym.mul_right' _ hp.ne_zero hu,ht₁,ht₂,one_mul,mul_one]

theorem primitive (ho : Odd N) (hs : Squarefree N) : (character N).IsPrimitive := by
  obtain ⟨m,hm⟩ := (character N).conductor_dvd_level
  suffices m = 1 by simpa only [isPrimitive_def,this,mul_one] using hm.symm
  by_contra hn
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hn
  rw [hk,mul_left_comm] at hm
  rcases hp.eq_two_or_odd with rfl|h
  · have he : 4*N = (character N).conductor*k := by omega
    apply char_test (symbol_test N ho)
    rw [he]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  · have h₈ : p.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)).pow_right 3
    have hd : p ∣ N := h₈.dvd_of_dvd_mul_left ⟨_,hm⟩
    obtain ⟨b,hb,hb'⟩ := prime_test hp ho hs hd
    apply char_test hb'
    apply hb.of_dvd
    exact ⟨k,mul_left_cancel₀ hp.ne_zero (by
      rw [mul_left_comm p 8,Nat.mul_div_cancel' hd]; exact hm)⟩

lemma odd_char (ho : Odd N) : character N (-1) = -1 := by
  let b := 8*N-1
  have hn := NeZero.pos N
  have h : b+1 = 8*N := by unfold b;omega
  have he : (b : ZMod (8*N)) = -1 := eq_neg_of_add_eq_zero_left (by
    rw [← Nat.cast_add_one,h,ZMod.natCast_self])
  have hb := Nat.odd_iff.mpr (show b % 2 = 1 by omega)
  have ht : jacobiSym (-2) b = -1 := by
    rw [jacobiSym.at_neg_two hb,ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hj : jacobiSym (b:ℤ) N = jacobiSym (-1) N := by
    apply jacobiSym.mod_left'
    have hh : (b:ℤ) = -1 + 8 * N := by omega
    rw [hh,Int.add_mul_emod_self_right]
  rw [← he,character_nat,symbol,ite_eq_left hb,jacobiSym.mul_left,ht,
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ho) (Nat.odd_iff.mp hb),
    hj,jacobiSym.at_neg_one ho,ZMod.χ₄_nat_eq_if_mod_four]
  rw [Nat.odd_iff] at ho
  split_ifs <;> first | norm_num1; done | omega

end Polygonal456.Ideals
end
end

section
/-! The real part of the completed logarithmic derivative on the real axis. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum DirichletCharacter Real Filter
open scoped Topology

variable {N : ℕ} [NeZero N] {u : ℝ}

lemma logder {f : ℂ → ℂ} {x : ℝ} (h : DifferentiableAt ℂ f x)
    (hn : f x ≠ 0) : HasDerivAt (fun t : ℝ => log ‖f t‖) (deriv f x / f x).re x := by
  have hh := ((h.hasDerivAt.div_const (f x)).clog
    (by rw [div_self hn];exact Complex.one_mem_slitPlane)).real_of_complex
  rw [div_self hn,div_one] at hh
  apply (hh.add_const (log ‖f x‖)).congr_of_eventuallyEq
  have ht := (h.continuousAt.comp (Complex.continuous_ofReal.continuousAt (x:=x))).eventually
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn)
  filter_upwards [ht] with y hy
  change f (y:ℂ) ≠ 0 at hy
  rw [Complex.log_re,norm_div,log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

def order (N : ℕ) [NeZero N] (γ : ℝ) : ℝ :=
  ((analyticOrderAt (character N).completedLFunction
    ((((1/2:ℝ) : ℂ))+(γ : ℂ)*Complex.I)).toNat : ℝ)

def F (N : ℕ) [NeZero N] (u : ℝ) :=
  log ‖(character N).LFunction ((1+u:ℝ) : ℂ)‖ +
    u*log (((8*N:ℕ) : ℝ)/π)/2 + log (Gamma (1+u/2))

def density (N : ℕ) [NeZero N] (γ u : ℝ) :=
  order N γ * (1/2+u) / ((1/2+u)^2+γ^2)

lemma gamma_deriv {t : ℝ} (hp : 0 < t) :
    HasDerivAt (fun x => log (Gamma x)) (deriv Complex.Gamma t / Complex.Gamma t).re t := by
  have h₁ : DifferentiableAt ℂ Complex.Gamma t := by
    apply Complex.differentiableAt_Gamma
    intro n h
    have he := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at he
    linarith [(show (0:ℝ) ≤ n by positivity)]
  have h₂ : Complex.Gamma t ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos hp).ne'
  apply (logder h₁ h₂).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with x hx
  rw [Complex.Gamma_ofReal,Complex.norm_real,norm_eq_abs,abs_of_pos (Gamma_pos_of_pos hx)]

set_option maxHeartbeats 4000000 in
theorem logarithmic (ho : Odd N) (hs : Squarefree N) (hu : -(1/2) < u) :
    Summable (fun γ => density N γ u) ∧ HasDerivAt (F N) (∑' γ, density N γ u) u := by
  have h₀ := nontrivial_char N ho
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    LFunction_eq_zero_re (8*N) (by have := NeZero.pos N;omega) (character N)
    (primitive ho hs) (1/2+u) 0 (by linarith)
  have ht := h.2.2
  dsimp only at ht
  have hz : character N (-1) ≠ 1 := by rw [odd_char ho]; norm_num
  have a : 1/2+(1/2+u) = 1+u := by ring
  have b : ((((1+u:ℝ) : ℂ)) + 1)/2 = ((1+u/2:ℝ):ℂ) := by push_cast; ring
  simp only [add_zero,zero_sub,neg_sq,a,Complex.ofReal_zero,zero_mul,hz,↓reduceIte,b] at ht
  refine ⟨ht.1,?_⟩
  unfold density order
  rw [ht.2]
  have hl := logder ((character N).differentiableAt_LFunction ((1+u:ℝ):ℂ) (Or.inr h₀))
    (zero_free _ _ _ (by rw [Complex.ofReal_re]; linarith) (Or.inl h₀))
  have hh := hl.comp u ((hasDerivAt_id' u).const_add 1)
  have hk := (gamma_deriv (t:=1+u/2) (by linarith)).comp u
    (((hasDerivAt_id' u).div_const 2).const_add 1)
  have hc := ((hasDerivAt_id' u).mul_const (log (((8*N:ℕ):ℝ)/π))).div_const 2
  have hn := (hh.add hc).add hk
  simp only [Function.comp_def,one_mul,mul_one,mul_one_div] at hn
  exact hn

end Polygonal456.Ideals
end
end

section
/-! Termwise integration of the Hadamard identity. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Real Set

variable {N : ℕ} [NeZero N] {u : ℝ}

def contribution (N : ℕ) [NeZero N] (γ u : ℝ) :=
  order N γ/2 * log (((1/2+u)^2+γ^2) / ((1/2)^2 + γ^2))

def domain := Ioo (-(1/4):ℝ) 3

lemma domain_zero : (0:ℝ) ∈ domain := by constructor <;> norm_num

lemma order_nonneg (N : ℕ) [NeZero N] (γ : ℝ) : 0 ≤ order N γ := Nat.cast_nonneg _

lemma contribution_zero : Summable fun γ => contribution N γ 0 := by
  have h (γ : ℝ) : ((1/2:ℝ)^2 + γ^2) ≠ 0 := by positivity
  simp only [contribution,add_zero,div_self (h _),log_one,mul_zero]
  exact summable_zero

lemma contribution_deriv (N : ℕ) [NeZero N] (γ : ℝ) (u : ℝ) (hu : u ∈ domain) :
    HasDerivAt (contribution N γ) (density N γ u) u := by
  have hp : 0 < 1/2 + u := by linarith [hu.1]
  have h₁ : 0 < (1/2 + u)^2 + γ^2 := by positivity
  have h₂ : 0 < (1/2:ℝ)^2 + γ^2 := by positivity
  have hd := ((((((hasDerivAt_id' u).const_add (1/2)).pow 2).add_const
    (γ^2)).div_const ((1/2:ℝ)^2 + γ^2)).log (by dsimp; positivity)).const_mul (order N γ/2)
  convert hd using 1
  · rfl
  unfold density
  norm_num
  field_simp

lemma density_bound (N : ℕ) [NeZero N] (γ : ℝ) (u : ℝ) (hu : u ∈ domain) :
    ‖density N γ u‖ ≤ 28 * density N γ 0 := by
  have hp : 1/4 < 1/2 + u := by linarith [hu.1]
  have hp' : 0 < 1/2 + u := by linarith
  have h₁ : 0 < (1/2 + u)^2 + γ^2 := by positivity
  have h₂ : 0 < (1/2:ℝ)^2 + γ^2 := by positivity
  have hm := order_nonneg N γ
  unfold density
  rw [add_zero,norm_eq_abs,abs_of_nonneg (by positivity),mul_div_assoc,
    mul_div_assoc (order N γ),mul_left_comm 28]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [← mul_div_assoc,div_le_div_iff₀ h₁ h₂]
  have hq : (1/4:ℝ)^2 ≤ (1/2+u)^2 := by gcongr
  linarith only [hq,sq_nonneg γ,mul_le_mul_of_nonneg_right
    (show 1/2+u ≤ 7/2 by linarith [hu.2]) h₂.le]

theorem integrated (ho : Odd N) (hs : Squarefree N) (hu : u ∈ domain) :
    Summable (fun γ => contribution N γ u) ∧
      F N u - F N 0 = ∑' γ, contribution N γ u := by
  have hm := (logarithmic ho hs (u:=0) (by norm_num)).1.mul_left 28
  have h₀ := contribution_zero (N:=N)
  have hi : IsOpen domain := isOpen_Ioo
  have hj : IsPreconnected domain := isPreconnected_Ioo
  refine ⟨summable_of_summable_hasDerivAt_of_isPreconnected hm hi hj
    (contribution_deriv N) (density_bound N) domain_zero h₀ hu,?_⟩
  let f (x : ℝ) := F N x - ∑' γ, contribution N γ x
  have hd (x : ℝ) (hx : x ∈ domain) : HasDerivAt f 0 x := by
    have ht := hasDerivAt_tsum_of_isPreconnected hm hi hj (contribution_deriv N)
      (density_bound N) domain_zero h₀ hx
    have he := (logarithmic ho hs (u:=x) (by linarith [hx.1])).2.sub ht
    rw [sub_self] at he
    exact he
  have h := hi.is_const_of_deriv_eq_zero hj (f:=f)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hu domain_zero
  have hh (γ : ℝ) : contribution N γ 0 = 0 := by
    unfold contribution
    rw [add_zero,div_self (by positivity),log_one,mul_zero]
  unfold f at h
  rw [show (fun γ => contribution N γ 0) = (fun _ => 0) from funext hh,tsum_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mpr (by rw [← h];ring)

end Polygonal456.Ideals
end
end

section
/-! A lower bound for the completed L-value. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Real Set Filter
open scoped Topology

lemma mixed_sum {α : Type*} {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ u : ℝ, 1/2 ≤ u → u ≤ 5/2 → HasSum (fun i => f i u) (g u)) :
    HasSum (fun i => mix (f i)) (mix g) := by
  exact
    ((((((((h (3/4) (by norm_num) (by norm_num)).mul_left 2117034318595078615171891200).sub
    ((h (1) (by norm_num) (by norm_num)).mul_left 13893952634299517221970841600)).add
    ((h (5/4) (by norm_num) (by norm_num)).mul_left 41580712748763352087663346600)).sub
    ((h (3/2) (by norm_num) (by norm_num)).mul_left 71791757996170784014599861760)).add
    ((h (7/4) (by norm_num) (by norm_num)).mul_left 76211523058569681408320606808)).sub
    ((h (2) (by norm_num) (by norm_num)).mul_left 49344200026414453415307624448)).add
    ((h (9/4) (by norm_num) (by norm_num)).mul_left 17949220052286632745106329600)).sub
    ((h (5/2) (by norm_num) (by norm_num)).mul_left 2819866011622239633857126400)

lemma mixed_limit {α : Type*} {f : α → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter α}
    (h : ∀ u : ℝ, 1/2 ≤ u → u ≤ 5/2 → Tendsto (fun i => f i u) l (𝓝 (g u))) :
    Tendsto (fun i => mix (f i)) l (𝓝 (mix g)) := by
  exact
    ((((((((h (3/4) (by norm_num) (by norm_num)).const_mul 2117034318595078615171891200).sub
    ((h (1) (by norm_num) (by norm_num)).const_mul 13893952634299517221970841600)).add
    ((h (5/4) (by norm_num) (by norm_num)).const_mul 41580712748763352087663346600)).sub
    ((h (3/2) (by norm_num) (by norm_num)).const_mul 71791757996170784014599861760)).add
    ((h (7/4) (by norm_num) (by norm_num)).const_mul 76211523058569681408320606808)).sub
    ((h (2) (by norm_num) (by norm_num)).const_mul 49344200026414453415307624448)).add
    ((h (9/4) (by norm_num) (by norm_num)).const_mul 17949220052286632745106329600)).sub
    ((h (5/2) (by norm_num) (by norm_num)).const_mul 2819866011622239633857126400)

variable {N : ℕ} [NeZero N]

lemma contribution_nonpos (N : ℕ) [NeZero N] (γ : ℝ) : mix (contribution N γ) ≤ 0 := by
  let t := (1/2:ℝ)^2+γ^2
  have ht : 0 < t := by unfold t;positivity
  have h₁ : 1 / t ≤ 4 := by rw [div_le_iff₀ ht]; unfold t; nlinarith [sq_nonneg γ]
  have he (x : ℝ) : ((1/2+x)^2+γ^2)/t = 1+(x+x^2)*(1/t) := by
    field_simp
    unfold t
    ring
  have hh : mix (contribution N γ) = order N γ/2 * kernel (1/t) := by
    change mix (fun u => order N γ/2 * log (((1/2+u)^2+γ^2)/t)) = _
    unfold kernel mix
    simp only [he]
    ring
  rw [hh]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (order_nonneg _ _) (by norm_num))
    (kernel_nonpos (by positivity) h₁)

theorem completed (ho : Odd N) (hs : Squarefree N) : mix (F N) ≤ 8713509707750570526720000 * F N 0 := by
  have hh : HasSum (fun γ => mix (contribution N γ)) (mix (fun u => F N u - F N 0)) := by
    refine mixed_sum fun u hu hv => ?_
    have ht := integrated ho hs (u:=u) (by constructor <;> linarith)
    rw [ht.2]
    exact ht.1.hasSum
  have ht : mix (fun u => F N u - F N 0) ≤ 0 := by
    rw [← hh.tsum_eq]
    exact tsum_nonpos fun i => contribution_nonpos _ _
  unfold mix at ht ⊢
  linarith

end Polygonal456.Ideals
end
end

section
/-! The archimedean term contributes nonnegatively by Euler's limit formula. -/

noncomputable section
namespace Polygonal456.Ideals
open Real Filter Finset
open scoped Topology

def auxG (t : ℝ) := mix (fun x => log (1+x/2*t)) + 38782698916973560146986*log (1+t)

lemma auxG_nonpos {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : auxG t ≤ 0 := by
  let f (x y : ℝ) := log (1+x/2*y)
  let g (x y : ℝ) := x/2/(1+x/2*y)
  let D (x : ℝ) := mix (fun u => g u x) + 38782698916973560146986*(1/(1+x))
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 1) : HasDerivAt auxG (D x) x := by
    have hm := hx.1
    have hd (u : ℝ) (hu : 0 < u) (_ : u ≤ 5/2) : HasDerivAt (f u) (g u x) x := by
      have he := (((hasDerivAt_id' x).const_mul (u/2)).const_add 1).log (by positivity)
      rw [mul_one] at he
      exact he
    exact (mix_deriv hd).add ((((hasDerivAt_id' x).const_add 1).log (by positivity)).const_mul 38782698916973560146986)
  have ha : AntitoneOn auxG (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hl,hr⟩ := interior_subset hx
    let P := 15880159342657591991211459398400*x^7 - 32575213819610700129069789104640*x^6 + 16690162708855495501795357151232*x^5 - 31677865269588954665081993355264*x^4 - 7462372524694150023601030692864*x^3 - 6200513024920519826323743965184*x^2 - 820752053005282121726155554816*x
    let Q := (8+3*x)*(8+4*x)*(8+5*x)*(8+6*x)*(8+7*x)*(8+8*x)*(8+9*x)*(8+10*x)
    have he : D x = P / Q := by
      unfold D mix g P Q
      norm_num
      field_simp
      ring
    rw [he]
    have hu : P ≤ 0 := by
      unfold P
      linarith only [hl, pow_nonneg hl 2,pow_nonneg hl 3,pow_nonneg hl 4,pow_nonneg hl 6,
        mul_le_mul_of_nonneg_right hr (pow_nonneg hl 4),
        mul_le_mul_of_nonneg_right hr (pow_nonneg hl 6)]
    exact div_nonpos_of_nonpos_of_nonneg hu (by unfold Q; positivity)
  simpa [auxG,mix] using ha (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht,ht'⟩ ht

def app (n : ℕ) (x : ℝ) := log (x/2 * GammaSeq (x/2) n)

lemma app_log {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    app n x = x/2 * log n - ∑ j ∈ range n, log (1+x/2*(1/(j+1))) := by
  have hp : 0 < x/2 := by positivity
  have hp₁ : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h (j : ℕ) (_ : j ∈ range n) : x/2 + ((j+1:ℕ):ℝ) ≠ 0 := by positivity
  have h₁ : (∏ j ∈ range n, (x/2+((j+1:ℕ):ℝ))) ≠ 0 := prod_ne_zero_iff.mpr h
  rw [app, GammaSeq, prod_range_succ', Nat.cast_zero, add_zero, mul_div_assoc',
    mul_comm (x/2),mul_div_mul_right _ _ hp.ne']
  rw [log_div (by positivity) h₁,log_mul (by positivity) hp₁.ne',
    log_rpow (by positivity),log_prod h, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod,log_prod (by intros; positivity)]
  rw [add_sub_assoc, ← neg_sub, ← sub_eq_add_neg,sub_right_inj,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

lemma teles (n : ℕ) : (∑ j ∈ range n, log (1+1/(j+1))) = log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp

lemma app_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ mix (app n) := by
  have h : ∑ j ∈ range n, auxG (1/(j+1)) ≤ 0 := by
    apply sum_nonpos
    intro j _
    apply auxG_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity)]
    simp
  simp only [auxG,mix,sum_add_distrib,sum_sub_distrib,← mul_sum,teles] at h
  unfold mix
  rw [app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn,
    app_log (by norm_num) hn]
  linarith only [h, log_le_log (show 0 < (n:ℝ) by positivity) (show (n:ℝ) ≤ n+1 by linarith)]

theorem gamma_nonneg : 0 ≤ mix (fun x => log (Gamma (1+x/2))) := by
  have h : Tendsto (fun n => mix (app n)) atTop (𝓝 (mix (fun x => log (Gamma (1+x/2)))) ) := by
    apply mixed_limit
    intro u hu _
    have hp : 0 < u/2 := by linarith
    rw [add_comm 1,Gamma_add_one hp.ne']
    exact ((GammaSeq_tendsto_Gamma (u/2)).const_mul _).log (mul_pos hp (Gamma_pos_of_pos hp)).ne'
  exact ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun _ hn => app_nonneg hn⟩)

end Polygonal456.Ideals
end
end

section
/-! Integral bounds for the zeta series with an integer cutoff. -/

noncomputable section
namespace Polygonal456.Calc
open Real Filter Finset
open scoped Topology

def ζr (s : ℝ) := (riemannZeta s).re

variable {s : ℝ}

lemma zeta_series (hs : 1 < s) :
    HasSum (fun n : ℕ => (n:ℝ)^(-s)) (ζr s) := by
  have hm := summable_nat_rpow.mpr (show -s < -1 by linarith)
  rw [hm.hasSum_iff,ζr,zeta_eq_tsum_one_div_nat_cpow (show 1 < (s:ℂ).re from hs)]
  have he (n : ℕ) : 1/((n:ℂ)^((s:ℝ):ℂ)) = (((n:ℝ)^(-s):ℝ):ℂ) := by
    rw [rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast,one_div]
  simp only [he,← Complex.ofReal_tsum,Complex.ofReal_re]

def tail (s x : ℝ) := x^(-(s-1))/(s-1)

lemma tail_change (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    (x+1)^(-s) ≤ tail s x - tail s (x+1) ∧ tail s x - tail s (x+1) ≤ x^(-s) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (tail s) (-(t^(-s))) t := by
    have h := (Real.hasDerivAt_rpow_const (p:=-(s-1)) (Or.inl ht.ne')).div_const (s-1)
    rwa [show -(s-1)-1 = -s by ring,neg_mul,neg_div,mul_div_cancel_left₀ _ (by linarith)] at h
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope' (tail s) (show x < x+1 by linarith)
    (fun t ht => (hd _ (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hd _ (hx.trans ht.1)).differentiableAt.differentiableWithinAt)
  rw [(hd _ (hx.trans hy.1)).deriv,slope_def_field,add_sub_cancel_left,div_one] at he
  rw [show tail s x - tail s (x+1) = y^(-s) by linarith]
  exact ⟨rpow_le_rpow_of_nonpos (hx.trans hy.1) hy.2.le (by linarith),
    rpow_le_rpow_of_nonpos hx hy.1.le (by linarith)⟩

def approx (s : ℝ) (n : ℕ) := (∑ i ∈ range n, (i:ℝ)^(-s)) + tail s n

lemma approx_tendsto (hs : 1 < s) : Tendsto (approx s) atTop (𝓝 (ζr s)) := by
  have h := (((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).div_const
    (s-1))
  rw [zero_div] at h
  have H := (zeta_series hs).tendsto_sum_nat.add h
  rw [add_zero] at H
  exact H

def refineZ (s : ℝ) (n : ℕ) := approx s n + (n:ℝ)^(-s)/2

lemma trapezoid (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    let v := (x^(-s)+(x+1)^(-s))/2 - (tail s x-tail s (x+1))
    0 ≤ v ∧ v ≤ s*(x^(-s-1)-(x+1)^(-s-1))/2 := by
  let g (u : ℝ) := tail s u + (u-x)*(x^(-s)+u^(-s))/2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((x^(-s)-t^(-s)-(t-x)*(s*t^(-s-1)))/2) t := by
    have h := ((Real.hasDerivAt_rpow_const (p:=-(s-1)) (Or.inl ht.ne')).div_const (s-1))
    rw [show -(s-1)-1 = -s by ring,neg_mul,neg_div,mul_div_cancel_left₀ _ (by linarith)] at h
    have h' := (Real.hasDerivAt_rpow_const (p:=-s) (Or.inl ht.ne')).const_add (x^(-s))
    convert h.add ((((hasDerivAt_id' t).sub_const x).mul h').div_const 2) using 1
    · rfl
    · ring
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope' g (show x < x+1 by linarith)
    (fun t ht => (hd _ (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hd _ (hx.trans ht.1)).differentiableAt.differentiableWithinAt)
  rw [(hd _ (hx.trans hy.1)).deriv,slope_def_field,add_sub_cancel_left,div_one] at he
  have hf (t : ℝ) (ht : 0 < t) := Real.hasDerivAt_rpow_const (p:=-s) (Or.inl ht.ne')
  obtain ⟨z,hz,he'⟩ := exists_deriv_eq_slope' (fun t : ℝ => t^(-s)) hy.1
    (fun t ht => (hf _ (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hf _ (hx.trans ht.1)).differentiableAt.differentiableWithinAt)
  rw [(hf _ (hx.trans hz.1)).deriv,slope_def_field,eq_div_iff (by linarith [hy.1])] at he'
  have hp : 0 < s := by linarith
  have h₁ := rpow_le_rpow_of_nonpos (hx.trans hz.1) hz.2.le (show -s-1 ≤ 0 by linarith)
  have h₂ := rpow_le_rpow_of_nonpos hx hz.1.le (show -s-1 ≤ 0 by linarith)
  have h₃ := rpow_le_rpow_of_nonpos (hx.trans hy.1) hy.2.le (show -s-1 ≤ 0 by linarith)
  have hb := mul_le_of_le_one_left (sub_nonneg.mpr h₁) (show y-x ≤ 1 by linarith [hy.2])
  have h₄ := hb.trans (sub_le_sub h₂ h₃)
  unfold g at he
  dsimp only
  constructor
  · linarith only [he,he',mul_nonneg hp.le
      (mul_nonneg (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr h₁))]
  · linarith only [he,he',mul_le_mul_of_nonneg_left h₄ hp.le]

lemma approx_bounds (hs : 1 < s) {n : ℕ} (hn : 0 < n) :
    refineZ s n ≤ ζr s ∧ ζr s ≤ refineZ s n + s*(n:ℝ)^(-s-1)/2 := by
  have hw (j : ℕ) (hj : n ≤ j) :
      refineZ s n ≤ refineZ s j ∧ refineZ s j + s*(j:ℝ)^(-s-1)/2 ≤
        refineZ s n + s*(n:ℝ)^(-s-1)/2 := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      obtain ⟨hl,hr⟩ := trapezoid hs (show 0 < (j:ℝ) by exact_mod_cast hn.trans_le hj)
      unfold refineZ approx at *
      rw [sum_range_succ,Nat.cast_succ]
      constructor <;> linarith [ih.1,ih.2]
  have hv := (tendsto_rpow_neg_atTop (show 0 < s by linarith)).comp tendsto_natCast_atTop_atTop
  have h := (approx_tendsto hs).add (hv.div_const 2)
  rw [zero_div,add_zero] at h
  have hv' := (tendsto_rpow_neg_atTop (show 0 < s+1 by linarith)).comp tendsto_natCast_atTop_atTop
  rw [show -(s+1)=-s-1 by ring] at hv'
  have hu := h.add ((hv'.const_mul s).div_const 2)
  rw [mul_zero,zero_div,add_zero] at hu
  exact ⟨ge_of_tendsto h (eventually_atTop.mpr ⟨n,fun j hj => (hw j hj).1⟩),
    le_of_tendsto hu (eventually_atTop.mpr ⟨n,fun j hj => (hw j hj).2⟩)⟩

end Polygonal456.Calc
end
end

section
/-! Outward rounding of fourth roots and zeta values at quarter integers. -/

namespace Polygonal456.Calc
open Real Finset

def unit : ℕ := 10000000000000000

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

def approxTerm (k m : ℕ) := ((unit^4/m^k).sqrt).sqrt

lemma fourth_bounds (k m : ℕ) (hm : 0 < m) :
    (approxTerm k m:ℝ)/unit ≤ (m:ℝ)^(-((k:ℝ)/4)) ∧
      (m:ℝ)^(-((k:ℝ)/4)) ≤ ((approxTerm k m:ℝ)+1)/unit := by
  let a := approxTerm k m
  have h (j : ℕ) : j ≤ a ↔ j^4*m^k ≤ unit^4 := by
    unfold a approxTerm
    rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul,Nat.le_div_iff_mul_le (by positivity)]
  have h₁ : (a:ℝ)^4 * (m:ℝ)^k ≤ (unit:ℝ)^4 := by exact_mod_cast (h a).mp le_rfl
  have h₂ : (unit:ℝ)^4 ≤ ((a:ℝ)+1)^4 * (m:ℝ)^k := by
    exact_mod_cast (le_of_not_ge (fun he => (Nat.not_succ_le_self a) ((h (a+1)).mpr he)))
  have he : ((m:ℝ)^(-((k:ℝ)/4)))^4 = 1/(m:ℝ)^k := by
    rw [← rpow_mul_natCast (by positivity),show -((k:ℝ)/4)*(↑(4:ℕ)) = -k by push_cast; ring,
      rpow_neg (by positivity),rpow_natCast,one_div]
  have hu := unit_pos
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
    rw [div_pow,he,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h₁
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
    rw [div_pow,he,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h₂

def block (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block k n + approxTerm k n

lemma block_eq (k n : ℕ) : (block k n:ℝ) = ∑ i ∈ range n, (approxTerm k i:ℝ) := by
  induction n with
  | zero => simp [block]
  | succ n h => rw [block,Nat.cast_add,h,sum_range_succ]

def low (k m : ℕ) : ℚ :=
  ((block k m:ℚ) + (m:ℚ)*approxTerm k m / ((k:ℚ)/4-1) + (approxTerm k m:ℚ)/2)/unit

def high (k m : ℕ) : ℚ :=
  ((block k m:ℚ) + m + (m:ℚ)*(approxTerm k m+1) / ((k:ℚ)/4-1) +
    (approxTerm k m+1)/2 + (k:ℚ)/4*(approxTerm (k+4) m+1)/2)/unit

lemma zeta_bounds (k m : ℕ) (hk : 4 < k) (hm : 0 < m) :
    (low k m:ℝ) ≤ ζr ((k:ℝ)/4) ∧ ζr ((k:ℝ)/4) ≤ (high k m:ℝ) := by
  let s := (k:ℝ)/4
  have hs : 1 < s := by unfold s; linarith [(show (4:ℝ) < k by exact_mod_cast hk)]
  let f (i : ℕ) := (i:ℝ)^(-s)
  have hr (i : ℕ) : (approxTerm k i:ℝ) ≤ unit*f i ∧ unit*f i ≤ (approxTerm k i:ℝ)+1 := by
    rcases i.eq_zero_or_pos with rfl|h
    · have ht : approxTerm k 0 = 0 := by simp [approxTerm,zero_pow (show k ≠ 0 by omega)]
      rw [ht]
      simp [f,zero_rpow (show -s ≠ 0 by linarith)]
    obtain ⟨hl,hu⟩ := fourth_bounds k i h
    rw [div_le_iff₀ unit_pos] at hl
    rw [le_div_iff₀ unit_pos] at hu
    rw [mul_comm]
    exact ⟨hl,hu⟩
  have hz := approx_bounds hs hm
  have ht : tail s ↑m = (m:ℝ)*f m/(s-1) := by
    unfold tail f
    rw [show -(s-1) = 1+(-s) by ring, rpow_add (by positivity),rpow_one]
  unfold refineZ approx at hz
  rw [ht] at hz
  have h₁ := sum_le_sum (s:=range m) (fun i _ => (hr i).1)
  have h₂ := sum_le_sum (s:=range m) (fun i _ => (hr i).2)
  rw [← block_eq,← mul_sum] at h₁
  rw [sum_add_distrib,← block_eq,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum] at h₂
  have hu := unit_pos
  have hp := sub_pos.mpr hs
  have hl := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hr m).1 (Nat.cast_nonneg m)) hp.le
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hr m).2 (Nat.cast_nonneg m)) hp.le
  have h₀ : (unit:ℝ)*(m:ℝ)^(-s-1) ≤ (approxTerm (k+4) m:ℝ)+1 := by
    have h := (fourth_bounds (k+4) m hm).2
    rw [le_div_iff₀ unit_pos, mul_comm] at h
    rwa [show -s-1 = -(((k+4:ℕ):ℝ)/4) by unfold s;push_cast;ring]
  have hg := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ s by linarith)
  unfold low high
  push_cast
  rw [div_le_iff₀ hu,le_div_iff₀ hu]
  have he := mul_le_mul_of_nonneg_left hz.1 hu.le
  have he' := mul_le_mul_of_nonneg_left hz.2 hu.le
  simp only [f,s,div_eq_mul_inv] at *
  constructor <;> linarith only [h₁,h₂,hl,hh,he,he',hg,hr m]

end Polygonal456.Calc
end

section
/-! An upper bound for the logarithmic zeta contribution. -/

noncomputable section
namespace Polygonal456.Calc
open Real Ideals


lemma loglo (k m j : ℕ) (a b : ℚ) (hk : 4 < k) (hm : 0 < m)
    (hv : 2^j ≤ a) (hu : a ≤ low k m) (hl : b ≤ lo a j) :
    (b:ℝ) ≤ Real.log (ζr ((k:ℝ)/4)) := by
  have h₀ : 0 < (a:ℝ) := by
    have hp : 0 < a := lt_of_lt_of_le (by positivity) hv
    exact_mod_cast hp
  exact (lower _ _ _ hv hl).trans
    (log_le_log h₀ ((Rat.cast_le.mpr hu).trans (zeta_bounds _ _ hk hm).1))

lemma loghi (k m j : ℕ) (a b : ℚ) (hk : 4 < k) (hm : 0 < m)
    (hv : 2^j ≤ a) (hu : high k m ≤ a) (h₀ : 0 < low k m) (hl : hi a j ≤ b) :
    Real.log (ζr ((k:ℝ)/4)) ≤ (b:ℝ) := by
  have h := zeta_bounds _ _ hk hm
  exact (log_le_log (lt_of_lt_of_le (Rat.cast_pos.mpr h₀) h.1)
    (h.2.trans (Rat.cast_le.mpr hu))).trans (upper _ _ _ hv hl)

set_option maxRecDepth 10000 in
theorem zeta_mix : mix (fun u => Real.log (ζr (1+u))) ≤ 21442015245162753242675596 := by
  have h3 := loghi 7 512 0 (1962320125294/1000000000000) (674127510576/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := loglo 8 512 0 (1644934065606/1000000000000) (497700301712/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := loghi 9 384 0 (1460211869899/1000000000000) (378581541565/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := loglo 10 320 0 (1341487256895/1000000000000) (293778891688/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := loghi 11 256 0 (1260194264573/1000000000000) (231265887315/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := loglo 12 192 0 (1202056902975/1000000000000) (184034175234/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := loghi 13 144 0 (1159151986589/1000000000000) (147688691733/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 := loglo 14 100 0 (1126733867025/1000000000000) (119323064333/1000000000000) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold mix
  norm_num at *
  linarith

end Polygonal456.Calc
end
end

section
/-! Positive contributions from every prime power to a lower bound at one. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum DirichletCharacter Real Filter Calc
open ArithmeticFunction hiding log
open scoped Topology

variable {N : ℕ} [NeZero N] {s : ℝ}

def factor (n : ℕ) := Λ n / log n

def weight (n : ℕ) := mix (fun x => (n:ℝ)^(-(1+x)))

def bonus (N n : ℕ) := ((symbol N n:ℝ)+1) * factor n * weight n

lemma trich (N n : ℕ) : symbol N n = 0 ∨ symbol N n = 1 ∨ symbol N n = -1 := by
  unfold symbol
  split
  · exact jacobiSym.trichotomy _ _
  · exact Or.inl rfl

lemma factor_range (n : ℕ) : 0 ≤ factor n ∧ factor n ≤ 1 := by
  obtain _|n := n
  · simp [factor]
  have hp := log_nonneg (show (1:ℝ) ≤ ↑(n+1:ℕ) by exact_mod_cast Nat.succ_pos n)
  have hq := vonMangoldt_nonneg (n:=n+1)
  refine ⟨div_nonneg hq hp,?_⟩
  rcases hp.eq_or_lt with he|ht
  · rw [factor,← he,div_zero];norm_num
  rw [factor,div_le_iff₀ ht,one_mul]
  exact vonMangoldt_le_log

lemma factor_sum (hs : 1 < s) : HasSum (fun n : ℕ => factor n * (n:ℝ)^(-s)) (log (ζr s)) := by
  have h : Summable (fun n : ℕ => factor n * (n:ℝ)^(-s)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (factor_range n).1 (by positivity))
      (fun n => mul_le_of_le_one_left (by positivity) (factor_range n).2) (zeta_series hs).summable
  rw [h.hasSum_iff,ζr,log_riemannZeta_eq hs]
  apply tsum_congr
  intro n
  rw [factor,rpow_neg (by positivity),div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

lemma L_exp (N : ℕ) [NeZero N] (hs : 1 < s) :
    (character N).LFunction s =
      ((exp (∑' n : ℕ, (symbol N n:ℝ) * (factor n * (n:ℝ)^(-s))):ℝ):ℂ) := by
  have h₁ : 1 < (s:ℂ).re := hs
  rw [LFunction_eq_LSeries _ h₁, ← LSeries_eq_exp_LSeries _ h₁,
    LSeries_def₀ (by simp),Complex.ofReal_exp,Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  rw [character_nat,factor,rpow_neg (by positivity),Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast,Complex.ofReal_intCast]
  ring

lemma L_norm (ho : Odd N) : ‖(character N).LFunction 1‖ = L N := by
  have hl := ((character N).differentiableAt_LFunction 1
    (Or.inr (nontrivial_char _ ho))).continuousAt.tendsto.comp (to_one.mono_right nhdsWithin_le_nhds)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hl
  apply tendsto_nhds_unique_of_eventuallyEq hl.norm hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,L_exp N (s:=t) ht,Complex.ofReal_re,Complex.norm_real,norm_eq_abs,
    abs_of_pos (exp_pos _)]

lemma L_pos (ho : Odd N) : 0 < L N := by
  rw [← L_norm ho]
  exact norm_pos_iff.mpr ((character N).LFunction_ne_zero_of_one_le_re
    (Or.inl (nontrivial_char _ ho)) le_rfl)

lemma bonus_sum (N : ℕ) [NeZero N] :
    HasSum (bonus N) (mix (fun x => log ‖(character N).LFunction ((1+x:ℝ):ℂ)‖ + log (ζr (1+x)))) := by
  let f (n : ℕ) (x : ℝ) := (symbol N n:ℝ) * (factor n * (n:ℝ)^(-(1+x))) +
    factor n * (n:ℝ)^(-(1+x))
  have he : bonus N = fun i => mix (f i) := by
    funext i
    unfold bonus weight f mix
    ring
  rw [he]
  refine mixed_sum fun u hu _ => ?_
  have hs : 1 < 1+u := by linarith
  have hf := factor_sum hs
  have hh : Summable (fun n : ℕ => (symbol N n:ℝ) * (factor n * (n:ℝ)^(-(1+u)))) := by
    refine Summable.of_norm_bounded hf.summable fun n => ?_
    have hp := (factor_range n).1
    have ht : 0 ≤ factor n * (n:ℝ)^(-(1+u)) := by positivity
    rw [norm_mul,norm_eq_abs,norm_eq_abs,abs_of_nonneg ht]
    apply mul_le_of_le_one_left ht
    rcases trich N n with h|h|h <;> norm_num [h]
  rw [L_exp _ hs,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _),log_exp]
  exact hh.hasSum.add hf

lemma budget (ho : Odd N) (hs : Squarefree N) : ∑' m, bonus N m ≤
    8713509707750570526720000 * log (L N) + 38782698916973560146986*log (((8*N:ℕ):ℝ)/π) + 21442015245162753242675596 := by
  rw [(bonus_sum N).tsum_eq]
  have h := completed ho hs
  have ha := gamma_nonneg
  have hz := zeta_mix
  rw [show F N 0 = log (L N) by simp [F,L_norm ho]] at h
  unfold mix F at h
  unfold mix at ha hz ⊢
  linarith only [h,ha,hz]

end Polygonal456.Ideals
end
end

section
/-! Positivity and rational evaluation of the weight at a prime power. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Real Filter Calc
open ArithmeticFunction hiding log

def polyW (y : ℝ) := 2117034318595078615171891200*y^0 - 13893952634299517221970841600*y^1 + 
    41580712748763352087663346600*y^2 - 71791757996170784014599861760*y^3 + 
    76211523058569681408320606808*y^4 - 49344200026414453415307624448*y^5 + 
    17949220052286632745106329600*y^6 - 2819866011622239633857126400*y^7

lemma weight_eq {n : ℕ} (hn : 0 < n) :
    let y := (n:ℝ)^(-(1/4):ℝ)
    weight n = y^7 * polyW y := by
  let y := (n:ℝ)^(-(1/4):ℝ)
  have h (x : ℝ) (k : ℕ) (h : -(1+x) = -(1/4:ℝ)*k) : (n:ℝ)^(-(1+x)) = y^k := by
    rw [h,rpow_mul_natCast (by positivity)]
  dsimp only [weight,mix]
  rw [h (3/4) 7 (by norm_num),
    h (1) 8 (by norm_num),
    h (5/4) 9 (by norm_num),
    h (3/2) 10 (by norm_num),
    h (7/4) 11 (by norm_num),
    h (2) 12 (by norm_num),
    h (9/4) 13 (by norm_num),
    h (5/2) 14 (by norm_num)]
  change _ = y^7 * polyW y
  unfold polyW
  ring

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · norm_num [weight,mix,zero_rpow]
  rw [weight_eq hn]
  let y := (n:ℝ)^(-(1/4):ℝ)
  have hp : 0 ≤ y := by unfold y;positivity
  have hh : 0 ≤ 1-y := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn) (by norm_num))
  have he : polyW y = 2117034318595078615171891200*(y)^0*(1-y)^7 + 925287595866033084232396800*(y)^1*(1-y)^6 + 
    2674717633462899674448012200*(y)^2*(1-y)^5 + 1798717383980969625170439240*(y)^3*(1-y)^4 + 
    1068767026357473318153985768*(y)^4*(1-y)^3 + 395379835907300187735582616*(y)^5*(1-y)^2 + 
    87445358668841493748375888*(y)^6*(1-y)^1 + 8713509707750570526720000*(y)^7*(1-y)^0 := by
    unfold polyW;ring
  change 0 ≤ y^7*polyW y
  rw [he]
  positivity

lemma bonus_nonneg (N n : ℕ) : 0 ≤ bonus N n := by
  have h : 0 ≤ (symbol N n:ℝ)+1 := by
    rcases trich N n with h|h|h <;> norm_num [h]
  exact mul_nonneg (mul_nonneg h (factor_range n).1) (weight_nonneg n)

def raw (n : ℕ) : ℚ :=
  (2117034318595078615171891200*(approxTerm 7 n:ℚ) - 13893952634299517221970841600*(approxTerm 8 n+1:ℚ) + 
    41580712748763352087663346600*(approxTerm 9 n:ℚ) - 71791757996170784014599861760*(approxTerm 10 n+1:ℚ) + 
    76211523058569681408320606808*(approxTerm 11 n:ℚ) - 49344200026414453415307624448*(approxTerm 12 n+1:ℚ) + 
    17949220052286632745106329600*(approxTerm 13 n:ℚ) - 2819866011622239633857126400*(approxTerm 14 n+1:ℚ))/Calc.unit

lemma raw_le {n : ℕ} (hn : 0 < n) : (raw n:ℝ) ≤ weight n := by
  have h3 := (fourth_bounds 7 n hn).1
  rw [div_le_iff₀ unit_pos] at h3
  have h4 := (fourth_bounds 8 n hn).2
  rw [le_div_iff₀ unit_pos] at h4
  have h5 := (fourth_bounds 9 n hn).1
  rw [div_le_iff₀ unit_pos] at h5
  have h6 := (fourth_bounds 10 n hn).2
  rw [le_div_iff₀ unit_pos] at h6
  have h7 := (fourth_bounds 11 n hn).1
  rw [div_le_iff₀ unit_pos] at h7
  have h8 := (fourth_bounds 12 n hn).2
  rw [le_div_iff₀ unit_pos] at h8
  have h9 := (fourth_bounds 13 n hn).1
  rw [div_le_iff₀ unit_pos] at h9
  have h10 := (fourth_bounds 14 n hn).2
  rw [le_div_iff₀ unit_pos] at h10
  unfold weight mix raw
  push_cast
  rw [div_le_iff₀ unit_pos]
  norm_num at *
  linarith

lemma at_power (N : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    bonus N (p^k) = ((symbol N p:ℝ)^k+1) * weight (p^k) / k := by
  have ht : symbol N (p^k) = symbol N p ^ k := by
    induction k with
    | zero => simp [symbol,jacobiSym.one_right]
    | succ k ih =>
      rw [pow_succ,symbol_mul,pow_succ]
      rcases k.eq_zero_or_pos with rfl|h
      · simp [symbol,jacobiSym.one_right]
      rw [ih h]
  have hlog := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  rw [bonus,ht,Int.cast_pow,factor,vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp,
    Nat.cast_pow,log_pow]
  field_simp

end Polygonal456.Ideals
end
end

section
/-! The powers of 2 and 3 and a few unavoidable prime square terms. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Real Filter Calc Finset

def reserve (p : ℕ) := (453102504803029667389440000:ℝ)/(100*p^2)
def saved (N p : ℕ) : ℝ :=
  if p.Prime ∧ 5 ≤ p then
    if symbol N p = 0 then max 0 (bonus N p - reserve p) else bonus N p
  else 0

def gain (N p : ℕ) := saved N p / 8713509707750570526720000

def spent (N m : ℕ) := bonus N m - saved N m

lemma spent_pos (N m : ℕ) : 0 ≤ spent N m ∧ 0 ≤ saved N m := by
  have h := bonus_nonneg N m
  have h₀ : 0 ≤ reserve m := by unfold reserve;positivity
  unfold spent saved
  split_ifs <;> rw [sub_nonneg]
  · exact ⟨max_le h (sub_le_self _ h₀),le_max_left _ _⟩
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

lemma gain_nonneg (N p : ℕ) : 0 ≤ gain N p := div_nonneg (spent_pos _ _).2 (by norm_num)

lemma power_spent (N : ℕ) {p k : ℕ} (hp : p.Prime) (h : p < 5 ∨ 2 ≤ k) (hk : 0 < k) :
    spent N (p^k) = ((symbol N p:ℝ)^k+1)*weight (p^k)/k := by
  have h₀ : ¬ ((p^k).Prime ∧ 5 ≤ p^k) := by
    rcases eq_or_ne k 1 with rfl|he
    · rw [pow_one]; omega
    exact fun hh => Nat.Prime.not_prime_pow (by omega) hh.1
  rw [spent,saved,ite_eq_right h₀,sub_zero,at_power N hp hk]

lemma three_value (n : ℕ) : symbol (6*n+1) 3 = 1 := by
  rw [symbol,ite_eq_left (by decide : Odd 3)]
  apply Eq.trans _ (jacobiSym.one_left 3)
  apply jacobiSym.mod_left'
  omega

lemma power_two (N k : ℕ) (hk : 0 < k) : ((raw (2^k) / k:ℚ):ℝ) ≤ spent N (2^k) := by
  have h : symbol N 2 = 0 := by rw [symbol,ite_eq_right (by decide : ¬ Odd 2)]
  rw [Rat.cast_div,Rat.cast_natCast,power_spent N Nat.prime_two (Or.inl (by decide)) hk,h,
    Int.cast_zero,zero_pow hk.ne',zero_add,one_mul]
  exact div_le_div_of_nonneg_right (raw_le (by positivity)) (by positivity)

lemma power_three (n k : ℕ) (hk : 0 < k) :
    ((2*raw (3^k) / k:ℚ):ℝ) ≤ spent (6*n+1) (3^k) := by
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
    power_spent _ Nat.prime_three (Or.inl (by decide)) hk,three_value,Int.cast_one,
    one_pow,one_add_one_eq_two]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (raw_le (by positivity))
    (by norm_num)) (by positivity)

lemma power_pair (N p : ℕ) (hp : p.Prime) (h₁ : 5 ≤ p)
    (h₂ : raw (p^2) ≤ 2*raw p) (h₃ : raw (p^2) ≤ 906205009606059334778880000/(100*(p:ℚ)^2)) :
    (raw (p^2):ℝ) ≤ spent N p + spent N (p^2) := by
  have hv := raw_le (n:=p^2) (by positivity)
  rw [power_spent _ hp (Or.inr le_rfl) (by decide)]
  rcases trich N p with h|h|h
  · have hh : (raw (p^2):ℝ) ≤ 2*(raw p:ℝ) := by exact_mod_cast h₂
    have hk : (raw (p^2):ℝ) ≤ 2*reserve p := by
      have hh := Rat.cast_le (K:=ℝ) |>.mpr h₃
      push_cast at hh
      unfold reserve
      rw [← mul_div_assoc]
      norm_num
      exact hh
    have ht := at_power N hp (k:=1) (by decide)
    norm_num [h] at ht
    unfold spent saved
    rw [ite_eq_left ⟨hp,h₁⟩,ite_eq_left h]
    rw [ht]
    norm_num [h]
    rcases le_total 0 (weight p - reserve p) with hj|hj
    · rw [max_eq_right hj]
      linarith
    · rw [max_eq_left hj]
      linarith [raw_le hp.pos]
  · norm_num [h]
    linarith [(spent_pos N p).1]
  · norm_num [h]
    linarith [(spent_pos N p).1]

def Covers (N : ℕ) (x : ℚ) (T : Finset ℕ) := (x:ℝ) ≤ ∑ m ∈ T, spent N m

lemma Covers.add {N : ℕ} {x y : ℚ} {T : Finset ℕ} {m : ℕ}
    (h : Covers N x T) (hy : (y:ℝ) ≤ spent N m) (hm : m ∉ T) :
    Covers N (y+x) (insert m T) := by
  unfold Covers at *
  rw [sum_insert hm,Rat.cast_add]
  exact add_le_add hy h

lemma Covers.pair {N : ℕ} {x y : ℚ} {T : Finset ℕ} {m : ℕ}
    (h : Covers N x T) (hy : (y:ℝ) ≤ spent N m + spent N (m^2))
    (hm : m ∉ insert (m^2) T) (hm' : m^2 ∉ T) : Covers N (y+x) (insert m (insert (m^2) T)) := by
  unfold Covers at *
  rw [sum_insert hm,sum_insert hm',← add_assoc,Rat.cast_add]
  exact add_le_add hy h

lemma Covers.finish {N : ℕ} [NeZero N] {x : ℚ} {T : Finset ℕ}
    (h : Covers N x T) (hx : 13890100413968785421665486 ≤ x) (S : Finset ℕ) :
    13890100413968785421665486 + ∑ p ∈ S, saved N p ≤ ∑' j, bonus N j := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁:=T) (s₂:=S))
    (fun i _ _ => (spent_pos N i).1)
  have h₂ := sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁:=T) (s₂:=S))
    (fun i _ _ => (spent_pos N i).2)
  have ht : (13890100413968785421665486:ℝ) ≤ x := by exact_mod_cast hx
  have hu := add_le_add ((ht.trans h).trans h₁) h₂
  rw [← sum_add_distrib] at hu
  simp only [spent,sub_add_cancel] at hu
  exact hu.trans ((bonus_sum N).summable.sum_le_tsum _ (fun i _ => bonus_nonneg N i))

lemma guaranteed (n : ℕ) (S : Finset ℕ) :
    13890100413968785421665486 + ∑ p ∈ S, saved (6*n+1) p ≤ ∑' j, bonus (6*n+1) j := by
  have h : Covers (6*n+1) 0 ∅ := by simp [Covers]
  have h := h.add (power_two _ 1 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 2 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 3 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 4 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 5 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 6 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 7 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 8 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 9 (by decide)) (by decide +kernel)
  have h := h.add (power_two _ 10 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 1 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 2 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 3 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 4 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 5 (by decide)) (by decide +kernel)
  have h := h.add (power_three n 6 (by decide)) (by decide +kernel)
  have h := h.pair (power_pair _ 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have h := h.pair (power_pair _ 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have h := h.pair (power_pair _ 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have h := h.pair (power_pair _ 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have h := h.pair (power_pair _ 17 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have h := h.pair (power_pair _ 19 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact h.finish (by decide +kernel) S

end Polygonal456.Ideals
end
end

section
/-! Explicit point supply under the merged Dirichlet zero theorem. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Real Calc Finset

variable {n : ℕ}

def supply (x : ℝ) := 471/1250 * x ^ (-(1/224):ℝ)

lemma supply_pos {x : ℝ} (hx : 0 < x) : 0 < supply x := by unfold supply;positivity

lemma log_constants :
    log (471/1250) + (21442015245162753242675596-13890100413968785421665486)/8713509707750570526720000 ≤
      (3/2-3*38782698916973560146986/8713509707750570526720000)*log 2 -
      (1-38782698916973560146986/8713509707750570526720000)*log π := by
  have h₁ := Calc.lower (1250/471) 0.97604 1 (by decide +kernel) (by decide +kernel)
  have h₂ := Calc.upper (31416/10000) 1.14474 1 (by decide +kernel) (by decide +kernel)
  norm_num at h₁ h₂
  rw [show (471:ℝ)/1250 = (1250/471:ℝ)⁻¹ by norm_num,log_inv]
  have h₃ := log_le_log pi_pos pi_lt_d4.le
  norm_num at h₃
  linarith [log_two_gt_d9]

lemma exponent {M D S : ℝ} (h₁ : 1 ≤ M) (hD : 0 < D)
    (h : 13890100413968785421665486+S ≤ 8713509707750570526720000*log D +
      38782698916973560146986*log (8*M/π) + 21442015245162753242675596) :
    supply M * √M * exp (S/8713509707750570526720000) ≤ 2*√(2*M)/π*D := by
  have hM := zero_lt_one.trans_le h₁
  unfold supply
  rw [log_div (by positivity) pi_pos.ne',log_mul (by norm_num) hM.ne',
    show log 8 = 3*log 2 by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num] at h
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_sqrt hM.le,
    log_mul (by positivity) (by positivity),log_rpow hM,log_exp,
    log_mul (by positivity) hD.ne',log_div (by positivity) pi_pos.ne',
    log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_mul (by norm_num) hM.ne']
  linarith only [h,log_constants,log_nonneg h₁]

theorem effective_saved (hs : Squarefree (6*n+1)) (S : Finset ℕ) :
    supply ((6*n+1:ℕ):ℝ) * √((6*n+1:ℕ):ℝ) * exp (∑ p ∈ S, gain (6*n+1) p) ≤
      (points n).card := by
  have ho := Nat.odd_iff.mpr (show (6*n+1) % 2=1 by omega)
  have h := (guaranteed n S).trans (budget ho hs)
  rw [Nat.cast_mul (α:=ℝ) 8, Nat.cast_ofNat] at h
  simp only [gain,← sum_div]
  exact (exponent (by exact_mod_cast (show 1 ≤ 6*n+1 by omega)) (L_pos ho) h).trans (class_count hs)

theorem effective (hs : Squarefree (6*n+1)) :
    supply ((6*n+1:ℕ):ℝ) * √((6*n+1:ℕ):ℝ) ≤ (points n).card := by
  simpa only [sum_empty,exp_zero,mul_one] using effective_saved hs ∅

end Polygonal456.Ideals
end
end

section
/-! For a sufficiently long common word, two points in the same state
coincide. Each point supplies two distinct ordered pairs of labels. -/

noncomputable section
namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire Finset Ideals Real

variable {n k h j : ℕ} {c : Circuit} {v w : V}

lemma unique_point (hk : 6*n+1 ≤ 6*3^k) (h : Match n k v w) : v = w := by
  by_contra hv
  obtain ⟨hl,hr⟩ := Frame.inner_small h.left h.right hv
  have hd := Int.le_of_dvd hr h.multiple
  have hx : 6*(n:ℤ)+1 ≤ 6*3^k := by exact_mod_cast hk
  omega

lemma take_two (hc : c.Sound n) (hv : Point n v) (k : ℕ) :
    ∃ f : Bool → Sample, Function.Injective f ∧ ∀ b, f b ∈ c.samples n k ∧
      residue v (f b).s ∧ Walk n v (f b).l := by
  obtain ⟨l,hl,hw⟩ := Walk.exists hv k
  obtain ⟨s,hs⟩ := initial hv
  obtain ⟨i,j,hi⟩ := hc.link hv
  refine ⟨fun b => if b then ⟨s,l,i,j⟩ else ⟨s,l,j,i⟩,?_,?_⟩
  · intro b₁ b₂ he
    have h := hi.diff
    cases b₁ <;> cases b₂ <;> simp [h,h.symm] at he ⊢
  · intro b
    cases b
    · exact ⟨in_samples.mpr ⟨hl,v,hw,hs,hi.swap⟩,hs,hw⟩
    · exact ⟨in_samples.mpr ⟨hl,v,hw,hs,hi⟩,hs,hw⟩

lemma population (hc : c.Sound n) (hk : 6*n+1 ≤ 6*3^k) :
    (points n).card*2 ≤ (c.samples n k).card := by
  classical
  choose f hf hv using fun z : ↥(points n) => take_two hc (points_mem.mp z.property) k
  let g : ↥(points n) × Bool → ↥(c.samples n k) :=
    fun z => ⟨f z.1 z.2,(hv z.1 z.2).1⟩
  have hi : Function.Injective g := by
    rintro ⟨v,b⟩ ⟨w,d⟩ he
    have he' : f v b = f w d := congrArg Subtype.val he
    obtain ⟨hm,hs,hw⟩ := hv v b
    obtain ⟨_,hs',hw'⟩ := hv w d
    rw [he'] at hm hs hw
    have h : v = w := Subtype.ext (unique_point hk
      ⟨⟨_,hs,hs'⟩,_,(in_samples.mp hm).1,hw,hw'⟩)
    subst w
    rw [hf v he']
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] using
    Fintype.card_le_of_injective g hi

lemma scale_index (N : ℕ) (hN : 605773825 ≤ N) :
    ∃ j : ℕ, 605773825*243^j ≤ N ∧ N ≤ 6*3^(22+5*j) := by
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near
    ((Nat.le_div_iff_mul_le (by decide : 0 < 605773825)).mpr (by rwa [one_mul]) :
      1 ≤ N/605773825) (by decide : 1 < (243:ℕ))
  rw [Nat.le_div_iff_mul_le (by decide),mul_comm] at hl
  rw [Nat.div_lt_iff_lt_mul (by decide),pow_succ,mul_assoc,mul_comm] at hu
  refine ⟨j,hl,hu.le.trans ?_⟩
  rw [pow_add,pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right (243^j) (by decide : 243*605773825 ≤ 6*3^22)

set_option maxRecDepth 4096 in
lemma supply_bound {N : ℝ} (hN : (605773825:ℝ)*243^j ≤ N) :
    (8100:ℝ)*14^j < Ideals.supply N * √N := by
  have h : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hx (a : ℝ) (ha : 0 ≤ a) :
      (a^((111:ℝ)/224))^224 = a^(111:ℕ) := by
    rw [← rpow_mul_natCast ha]
    norm_num
  have hb : 22000 < (605773825:ℝ)^((111:ℝ)/224) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (224:ℕ) ≠ 0)).mp
    rw [hx _ (by norm_num)]
    exact_mod_cast (by decide +kernel : (22000:ℕ)^224 < 605773825^111)
  have hr : 14 < (243:ℝ)^((111:ℝ)/224) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (224:ℕ) ≠ 0)).mp
    rw [hx _ (by norm_num)]
    exact_mod_cast (by decide +kernel : (14:ℕ)^224 < 243^111)
  rw [Ideals.supply,mul_assoc,sqrt_eq_rpow,← rpow_add h,show -(1/224:ℝ)+1/2 = 111/224 by norm_num]
  have hh := rpow_le_rpow (by positivity) hN (by norm_num : 0 ≤ (111:ℝ)/224)
  rw [mul_rpow (by norm_num) (by positivity),← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 243),
    mul_comm (j:ℝ),rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 243)] at hh
  have hl := (mul_le_mul hb.le (pow_le_pow_left₀ (by norm_num) hr.le j)
    (by positivity) (by positivity)).trans hh
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 471/1250))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

lemma impossible (hc : c.Sound n) (hb : c.Sparse n) (hs : Squarefree (6*n+1))
    (hl : 100962304 ≤ n) : False := by
  obtain ⟨j,hj,hk⟩ := scale_index (6*n+1) (by omega)
  have hu := (population hc hk).trans (hb j)
  have hq : (points n).card ≤ 8100*14^j := by omega
  have hr : (points n).card ≤ (8100:ℝ)*14^j := by exact_mod_cast hq
  exact (supply_bound (j:=j) (N:=((6*n+1:ℕ):ℝ)) (by exact_mod_cast hj)).not_ge
    ((effective hs).trans hr)

end Polygonal456.PlaneTest.Circuit
end
end

section
namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

variable {c : Circuit} {n h t m : ℕ} {u : Net}

theorem no_split_short (ha : c.complete u h t m = true) (hd : h = 4 ∨ h = 5)
    (hp : c.g.p.Prime) (hg : 3 < c.g.p) (hs : Squarefree (6*n+1))
    (hl : 100962304 ≤ n) (hn : ¬Has n) : Sieve.NoSplit (6*n+1) c.g.p := by
  by_contra hx
  have hb := complete_sparse ha hd hp hg hx hn
  simp only [complete,fastWiring_eq,Bool.and_eq_true] at ha
  exact impossible (sound ha.1.1.1 ha.1.1.2 hp hg hx) hb hs hl

end Polygonal456.PlaneTest.Circuit
end

section
namespace Polygonal456.PlaneTest
open Wire Sieve
namespace Packet

theorem excludes {l : List Packet} {n p : ℕ} (hg : Good l)
    (hp : p ∈ l.map prime) (hs : Squarefree (6*n+1)) (hl : 100962304 ≤ n) (hn : ¬Has n) :
    NoSplit (6*n+1) p := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have ht := List.all_eq_true.mp hg _ hr
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact Circuit.no_split_short ht.2 ht.1.1 ht.1.2.1 ht.1.2.2 hs hl hn

def includes (l : List Packet) := (List.range 163).all fun p =>
  decide (p.Prime ∧ 3 < p → p ∈ l.map prime)

theorem limited {l : List Packet} {n : ℕ} (hg : Good l) (hi : includes l = true)
    (hs : Squarefree (6*n+1)) (hl : 100962304 ≤ n) (hn : ¬Has n) :
    Limited (6*n+1) 162 := by
  intro p hp ht hu
  have h := List.all_eq_true.mp hi p (List.mem_range.mpr (by omega))
  exact excludes hg (of_decide_eq_true h ⟨hp,ht⟩) hs hl hn

lemma join {l r : List Packet} (hl : Good l) (hr : Good r) : Good (l ++ r) := by
  rw [Good,List.all_append,Bool.and_eq_true]
  exact ⟨hl,hr⟩

end Packet
end Polygonal456.PlaneTest
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list11 : List Packet := [
  ⟨⟨⟨11,1,3,0x0705020809040a0704064b050907005f97f5fd819f6805ee7f60805070501010b040506044b070005095f980e037e9f6806127f6080609050a0a00000b080ae106050007605802048020b801e88020504000109020808020103e10407090560581a02831ff7f1f4831f90b0a0205000102080b091e0a0b06039f97f603819f67fe1280e0809060907040203040705e109030a0ba05801fc8020b80218802050a0b0602060505090a081e0b0a03069f980dfd7e9f67fdee80e0808030801080a0b010200e108060b0aa05819fe831ff8120c7d1f900040607000601060507e1000201082057e9fe7d1ff7f20c831f902010900080706030002b4010804021f981a007d1f9802008020b01020203090307000301b4020408011f97ea00831f9802008020b030801000409090a090be1030102042057ea027d1ff811f47d1f9⟩, [⟨1,0x511⟩,⟨2,0x301⟩,⟨4,0xd⟩,⟨8,0xb⟩,⟨4,0x7⟩,⟨2,0x122⟩,⟨1,0x511⟩], [⟨1,0x545⟩,⟨2,0x333⟩,⟨4,0xf⟩,⟨8,0xf⟩,⟨4,0xf⟩,⟨2,0x120⟩,⟨1,0x10⟩],
    (fun | .Z => [⟨1,0x555⟩,⟨2,0x333⟩] | .U => [⟨1,0x555⟩] | .W => [⟨2,0x333⟩])⟩,[⟨1,0x444⟩,⟨2,0x333⟩,⟨4,0xf⟩,⟨8,0xf⟩,⟨4,0xf⟩,⟨2,0x112⟩,⟨1,0x444⟩],5,16,0⟩,
  ⟨⟨⟨43,1,16,0x25270b29252b2b2526244e2a0e25092077c5f187a227de5a79610272518020c23242724264e2b09270e20783e0f78a227dda679610240e2624291b0a0c0f0d4e2827092521f7de0b8aa0a7be069161026090e0301001b0b080a4e29250e2721f856017ba0a85e42736102a2b0027090110292a281b252a060120783df178a228265a86e10280617180004220407051b24012b2a21f855ff7ba0a7a5be8ce102b2a140d182006282b291b272b01062077c60f87a22825a686e10290115261a2a050300021b26062a2b21f7ddf58aa0a845fa6ee10201a0210051c2a181b19e42022211d21f7d1f67a2137b23c8f207222115251b2603232022e4211d1a2220787a0071207802008022b2122141b0a1a01202321e4221a1d2120778a008f207802008022b231d171f2417251f1c1ee42321221a21f7d20a7a213851c4712071b1e001c140f171c1f1d1b19201f145d7825ff7b9da8260686e28191f0e2a0515081d1e1c4e1b141e205d77ddff849da7de06796281a2026180a0218222123e41a1e141f61f8320a862137b1c48f20718141805091423161517b1181f201e5fb83210862257e1a0861f51f1926271828291b181a4e1e1b23139d7826017b9da7ddfa796281d231623000521212220e41d13191ba1f831f6862138523c712071e1b22211a110e191a181b1f1913239d77de01849da825fa86e281c131b05191d00111210b11c231b199fb831f086225822607a1f510101907271f20121113b110030a1c22b80200801f57a200921f5120a210f0c0809080b09b1111c10031fb879fe772018525483219110305020f101e010200b112101c0a1fb7b9f28f2017f20c71219131c1f0613121c1e1d1fb1130a03101fb7d2107a225821a07a1f5141827052a0b111a191bb1140f05171fb7d1f07a2257e260861f51605160b010914070406b11517180f1fb87a02772017b1ac7d219150f12212013190d0e0cb1161817051fb7ba0e8f201811f48f21917171d27192715151614b117050f1822b80200801f5862006e1f50311012203071f131012b10a0729049fb84a0e712017f1f471219012923130919042b282a1b09041107a1f8260b75a0a846066ee1002072326210c02050604e40b1104299d77ea0483207861e8921fb000401061f060d0605074e082907119d780dfb7ea2283e1e8b5e007021d241c0a13000301e40d2816005d7819fc7d20786218921fb0516121501290b141715b10f0002285fb789fe892017b2547d219062816261116122a292b1b0e02001661f7ae0184a0a7a6428ce1004002728071e160201034e0c1628025d77f60581a2283de28b5e00b0d1f1c28030f0f0c0ee40212260c9d781a047d2077a1e86e1fb0926051c20250c2427254e010c0d12a1f7adff84a0a85dbe736100a12211407241a101311b1030d0c269fb78a0289201851ac83219080c19101e0e260e0d0f1b0026120d9d77f5fb81a227c61e74de00f151b0a142207171416b105240b085fb849f2712018120c8f2190d0b2212290d1d090a08e4070815245d77e9fc832077a2186e1fb0e2416041f21272625274e0615080b61f825f575a0a7bdfa916100c08260e0618280a090b1b040b24155d780e057ea227c5e274de0⟩, [⟨1,0x41041550051⟩,⟨2,0x33310001301⟩,⟨4,0x70d020703⟩,⟨8,0xf00fe006a⟩,⟨16,0xe73⟩,⟨32,0x1ec⟩,⟨16,0x9672⟩,⟨8,0x800f8001d⟩,⟨4,0x70b0c0b0f⟩,⟨2,0x21013331133⟩,⟨1,0x14514005504⟩], [⟨1,0x55554554545⟩,⟨2,0x33333333333⟩,⟨4,0xf0f0f0f0f⟩,⟨8,0xf00ff00ff⟩,⟨16,0xfff⟩,⟨16,0xfff⟩,⟨8,0xf00ff00ff⟩,⟨4,0xf00000000⟩,⟨2,0x30012002121⟩,⟨1,0x5001001010⟩],
    (fun | .Z => [⟨1,0x55555555555⟩,⟨2,0x33333333333⟩] | .U => [⟨1,0x55555555555⟩] | .W => [⟨2,0x33333333333⟩])⟩,[⟨1,0x44444444444⟩,⟨2,0x33333333333⟩,⟨4,0xf0f0f0f0f⟩,⟨8,0xf00ff00ff⟩,⟨16,0xfff⟩,⟨16,0xfff⟩,⟨8,0xff0000⟩,⟨4,0xf00000000⟩,⟨2,0x12211221111⟩,⟨1,0x11444444444⟩],5,13,0⟩,
  ⟨⟨⟨73,0,27,0x461d0b473101471f1c1e1b48221d2223d855f572a3a7ce1e8e64047222a480c48482023211b491d221d23d796058aa3a84dbe7664048112d203549341310124e4611161623d795fb8aa3a7b64289e4049163b100a00401417154e4716111123d8560b72a3a835e271e404409311c372e170b080ab14406060923d81a10832437c1a08c23745062b450a1b07040705b14509090623d819f0832438426074237372b0603423127292a281b3d390a125dd74e038d9f288d828e628350a162411033f080b094e3f122b395f57de1d8d9c27f6968fe103639480021180d3b383ae43e2b120a61975a0e95225831ac8923d34122c1412460e101311b13c0a392b5f58621a981ef8323c9b1e33b071b101942310506044e422636179f586e197b9c2856ae7de1039362a10063413343735e441170726a198a9f26b225832548923d3a2631412907242427251b430717369dd86deb699f284e129a62838171525061522151614b1403626079f58c20a8c1ef8929c891e33f0b1e4201171c090a081b3541291f5f586de77b9c27ad52826103d292a3943362f2b282a4e371f0b415dd86e15699f27b5ee65e283e41020133322b434042e4360b1f296198aa0e6b2257d1ac7723d3c1f430208131a1d1e1cb13429410b5f58c1f68c1ef77164771e34327351d1925142526244e3a053e219dd74dfd8d9f27767e71e28413e462224023a3c3f3de439212705a19759f2952257d2547723d42051d361524120704061b3b27213e9f57dde38d9c280d6a706104021232b1e473e232022b1383e05279f5861e6981ef7d1c4651e32c2d1c26040a302f2c2ee4312c15131b9819fa7d225892249b1dd2e15413b3b1639171416e430132d2c219879ea891c57b1647d1dd2d2c25121f3f432e2d2fe4332d13151b97ea0683225891dc9b1dd2f13022b3b330a111210e432152c2d219849e68f1c57f17c711dd30232635083a1f212220e42e331e3121984a1a8f1c5812848f1dd321e22273522451c1f1de42f31233321987a16891c58529c831dd31330f262a0f21313230e42c23311e1b97e9fa8322577224651dd33311a153c2704333032e42d1e33231b981a067d225771dc651dd274304391f39194142404e263a251a9dd8b603729f27758271e2825253a2b1d2900272426e4251a433aa4980200801e98a200621e9263a00233e102a383b391b27431a259dd79615969f284dee9a628241a0923002001181b19b124253a439dd7b9e8772437e290861d72b37470c24432c3536341b292a3d0f5dd8b5fd729f288e7e8e628293d3f3f420c093f3c3e4e2b0f372a5dd795eb969f27b61265e282a2a29100d0637282b29e42a370f3d64980200801e9762009e1e9280f483a423d350d0e0cb1283d2a375dd7ba1877243821707a1d7132f3429421c0b2d2e2ce41e34480ca197ba1a711c57f284711dd1148282b103c2e4948494e1d0c2f34a3d86e0575a3a7b5be89e4012342705112d03363537b11f2f0c489f57a1e6681ef831c49b1e3100c081b260d280e0d0f1b1c48342f9f589e1399a0a80dfa945c817381804002f023a393bb121492e185f5741f6741ef89164891e3152e0c001f0e1b2c2f2de42318384961978a16771c57b29c7d1dd16493c3c1f1a064849484e2238182e63d7adf58da3a8361e71e4014183846413b231a191b1b202e49385f58cdff93a0a86e72825c80d1b1f2a2c1e44191a18e40d10281c619801e480249802a8802190f281a1d08381d2a292bb10f1c1b105dd849e889243822907a1d70c102d383b2b081211131b0e1b1c285f5765ed66a0a80e06945c80e1c312a1f11411e1d1f4e0c28101b5f5735ff6ca0a796727ddc81f3c1f403b453b3e3d3fb11232460e9f57420a741ef7729c771e31d462d153712324647471b110e3c32a3d7ae0b8da3a7cde28e6401e32242a1b043c303331e4133c0e46a19789ea771c585164831dd1c0e47411537100c0f0d4e1046323c9f58ce0193a0a7958e7ddc823301911243e38323133e4154740196197b9e6711c58117c8f1dd21403c16043516424143b1171930475f57a21a681ef7d23c651e322471538080b184746461b1630194063d86dfb75a3a84e42766402019123a0314291b181a4e144047305f589ded99a0a7f6066bdc81a2423402e082d262527b11a0d14209dd84a18892437e170861d71814270b01401e1615171b1920240d9f5736016ca0a86d8e825c81b0d463d0541200f0c0ee41b242014a198021c80249801588021919202e3b2909262221234e18140d249f57661366a0a7f5fa6bdc8073b3424062311393a384e054542005f5795e7849c2855527de10054206252330334043411b07003b455f58261d729c280e96706100645033d44260c444445b1063b004263d7ea107d243841a0742370400232547190f020103e40442453b6198c204981e97e1e8861b90b3f192108443d3d3e3c1b0a3544039f579619849c27aeae8261009440040421d25454544b109033f35a3d7e9f07d2437c2608c2370a35412f1105053734364e0b3f03449f5825e3729c27f56a8fe1008032c21462c15010200e40844353fa198c1fc981e9822187a1b90004093e0a2142060507e400020108219741fc681e97e218861b90201133a3a1f36030002e4010804021b9832007a1b98020080249010222073d2849000301e4020408011b97d200861b980200802490308440e182a460a090be40301020421974204681e9821e87a1b9⟩, [⟨1,0x1041401440551105404⟩,⟨2,0x332322013200102323⟩,⟨4,0xf0f080309070b050b⟩,⟨8,0x300bf00bf00d3003f⟩,⟨16,0xfde70000f535⟩,⟨32,0x290⟩,⟨64,0x3ff⟩,⟨32,0x80dccc92⟩,⟨16,0xcec40000f751⟩,⟨8,0x100f800f000870079⟩,⟨4,0x90b0c070d010d030e⟩,⟨2,0x332322013200102321⟩,⟨1,0x1041401440551105404⟩], [⟨1,0x1554545545455454545⟩,⟨2,0x333333333333333333⟩,⟨4,0xf000f0f000f0f000f⟩,⟨8,0x300ff00ff00f000ff⟩,⟨16,0xffff0000f0ff⟩,⟨32,0x3ff⟩,⟨64,0xf0⟩,⟨32,0xf0003ff⟩,⟨16,0xffff0000f00f⟩,⟨8,0x300f0000f00f000f0⟩,⟨4,0xf000f0f000f00000f⟩,⟨2,0x312120321211212120⟩,⟨1,0x1015010100101010⟩],
    (fun | .Z => [⟨1,0x1455555555555555555⟩,⟨2,0x33333333333333333⟩] | .U => [⟨1,0x555555555555555555⟩] | .W => [⟨1,0x1100000000000000000⟩,⟨2,0x33333333333333333⟩])⟩,[⟨1,0x1544444444444444444⟩,⟨2,0x333333333333333333⟩,⟨4,0xf0f000f0000000f00⟩,⟨8,0x3000f00f000f000f0⟩,⟨16,0xffff0000fff0⟩,⟨32,0x3ff⟩,⟨64,0xf0⟩,⟨32,0xf03ff⟩,⟨16,0xf0ff0000f0f0⟩,⟨8,0xf000000000000⟩,⟨4,0xf00000f0000000f00⟩,⟨2,0x311112211111112112⟩,⟨1,0x44444444441441444⟩],5,22,0⟩]

set_option maxRecDepth 65535 in
theorem good11 : Good list11 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list61 : List Packet := [
  ⟨⟨⟨61,0,11,0x3a26160e1f013b242725e43c2d262d20d849ea6b2017e1f4982193b2d0b070f3c3c2f2c2ee43d262d2620d759fe892018817c7a2193c320f292d3d28303331e43a32353520d75a028920178284862193d352633080023373436e43b35323220d84a166b2018220c68219380233322f3218000301e4380d0d0220d862148c2257b1888f1f5390d2a01180b2d0f0c0ee43902020d20d861ec8c22585278711f5270716321817270506041b313a12205d17de0f8d9e685e129761c2512352a1b080a1013114e3320073a5e977e0d939e68061e8ce34263a231f1926343a3b3be43207201260d7ba16952017e20c9821924200409183501222123b130123a075e97d21692213841c4982072f11223a1c28241310124e360a3b219e989e056f9e68464e80e342d3b013c211d393b3a3ae43521110aa0d8aa0277201882847a2192e0a0b0c3c152e080b091b3711213b9d186e037b9e687e5a9161c2c211b0d32200f232022b1343b0a119e9891f67a213882848c207331d361219050c1f1c1e1b253c05295e989dfb6f9e67bdb27f63431053a2129311b0704064e27291d3c5d186dfd7b9e6785a66ee1c323c0f383338043d3c3de4261d290560d8a9fe772017817c8621930292c0e270c1f2b282ab124053c1d5e98920a7a2137817c7420720243439241f1e262527b1292c282a1e9831ea6e2138423c9820722282a153602072a292bb1282a242c219861ee741e37a19492207212c093c321e202e2d2fb12b242a281e97720a862138817c8c207232a3917383b33282b29b12a282c242197a1ee8c1e3861946e207370b102a023715090a084e2e1e3d2b9d17ddf18d9e67a5ee68e1c353d2923050a353c3d3ce42d2b0b1ea0d7b9ea95201821f468219361e14170a06101c1f1d1b2f0b2b3d9e977df3939e67fde273634342b2a1f283314292a28b12c3d1e0b9e97d1ea922137c23c682072822002a243a09202321b1223023342197a2128c1e37a26c922072a233535291402212220b12334223021986212741e38626c6e2072930320d200311323133b1202234231e9771f68621378284742072b340a1d362930363537b1212330221e9832166e2137c1c46820710140821032c2b1615174e1c2f25162197c5eb6c9fe7c61298dec12252108112b292724264e1d16142f1e9885f36c9e6805e28ce34112f1f083411322d2e2c4e1e1416251e9765fb909e6845b280e341316330c2312131417154e1f252f1421976603789fe8858274dec16133139352e001112104e1a01100f21989dfd879fe8867e74dec1410212f24040b1211134e1b0f130121983e15939fe7c5ee98dec17010b01080f160300024e18130f101e986e1181a2e7a5767adec150f0b202c39120d0e0c4e191001131e980de98da2e7e6666edec190e1f0f0516370c0f0d1b15031c1f1e986def81a2e85e8a855ec1b1c27130a19171e1d1f1b141f0e0321989e03879fe77d828b5ec180319371e27310102001b170e1f1c1e980e178da2e81d9a915ec1a1f2f162a24221d1e1c1b161c030e21983deb939fe83e12675ec1c1b2718021c05191a181b1033361a219765fd789fe77e7e8b5ec1e36042c0e181c3437351b111a1b331e98860d6c9e67fe1e736341d332f0b30211d3132301b121b1a361e976605909e67be4e7f6341f1a000a232506181b191b1336331b2197c6156c9fe83dee675ec031825362730191a191b1b013817045e97f5e972a2e81e66915ec0117062c190e0e1516144e030418385e9795ef7ea2e7a68a7adec02382929320d0d393938e40218041760d7a1ec742257b2788f1f5000410163c2f2c060507b1001738185d17b9f4772377f248831cb0727320b3a1a382526241b050631005d1825f1729e685dee9761c053128340a36263330324e070027065d179603849e67865a6ee1c060635153c2303040705e40627003163d8020080225792009522504003404190736020103b1043106275d184a0c892377f1b8831cb0b370a111b2a083536344e0a2e090c9d18260f729e67a61268e1c090920283710250b080ae4090c372ea3d8020080225872006b2250a2e361918132f2c2f2d1b0b370c099d1795fd849e687da69161c080c1216092d1a0e0d0fb108092e379d1849f489237812487d1cb0f151b012409211714164e0e1939089e97f61772a2e7e59a6edec0d3918200b222a383839e40d081519a0d7a2147422585188711f50e1901112e343d1b181a1b0f1508399e9796117ea2e85d76855ec0c0802221e1b3a0a090bb10c3919159d17ba0c77237811b87d1cb⟩, [⟨1,0x1554114414001005⟩,⟨2,0x112213023120221⟩,⟨4,0x30d0a00020b0d01⟩,⟨8,0x3f006c007b004c⟩,⟨16,0x3fff0000f6cf⟩,⟨32,0x2d009e4⟩,⟨16,0xfbc0000f853⟩,⟨8,0xbe008800b3⟩,⟨4,0xd060303060d01⟩,⟨2,0x221123003010112⟩,⟨1,0x1441141554550⟩], [⟨1,0x1554554555555544⟩,⟨2,0x333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f⟩,⟨8,0x3f00ff00ff00ff⟩,⟨16,0x3fff0000ffff⟩,⟨16,0x3fff0000ffff⟩,⟨8,0x3f00f000ff0000⟩,⟨4,0x3000f0f0f0f0000⟩,⟨2,0x312102303001122⟩,⟨1,0x1051000500011⟩],
    (fun | .Z => [⟨1,0x1455555555555555⟩,⟨2,0x33333333333333⟩] | .U => [⟨1,0x555555555555555⟩] | .W => [⟨1,0x1100000000000000⟩,⟨2,0x33333333333333⟩])⟩,[⟨1,0x1544444444444444⟩,⟨2,0x333333333333333⟩,⟨4,0x30f0f000f0f0f0f⟩,⟨8,0x3f003000ff00ff⟩,⟨16,0x3fff0000ffff⟩,⟨16,0x3f0000ffff⟩,⟨8,0x3f00cf00000000⟩,⟨4,0xf00000000⟩,⟨2,0x311121222121111⟩,⟨1,0x44444441144444⟩],4,16,0⟩,
  ⟨⟨⟨67,1,20,0x3d3f420a1e39423d3e3c4e42113d1a21f7adeb8aa3a7de7e796283f3d1e083d433e3f3c3e4e431a3f1121f8561575a3a7dd82796283c112e3829002b1310124e403f1a3d2377c60d8da2279dfa976283e1a001b0f2f06181b194e413d113f23786dff78a2287e4e6d6284243370d3d1f114142401b3d42212621f855eb75a3a8267e86e284021291b1042302320221b3c26434223786e0178a22785b292e284342411a0501204043411b3f43262121f7ae158aa3a8258286e2841262b1322363b2427251b3e2142432377c5f38da228660668e28381701413c3c17151614e4383a391d2377d1f27a22b792549521f3a39363d222e253b383ae4391d173a21f8aa006b21f8020080243393a1a3b2b1043383b39e43a171d3921f75a009521f80200802433b1d36140830231f1c1ee43b393a172377d20e7a22b871ac6b21f2b32011f1b0c1a3033311b2d3107125ef74e05969f2825e286e4029072b290c163c0506044e2f1232315d7826158d9da85e5a976102a314117080327333032e42e3212075ef78a148f21f86188922132812291c0f2702101311b12c0731326137ea1a951e97d23c9b2012f053718321b1d0704061b293537235d786df1849da785826ee102d37003d3026093536344e2b2305355ef8b605699f27dde2796402e352e1a04250f373436e42a0523375ef87a147121f7a1886e2132c231e3c093e38212220b1283735056138a9f67d1e97716489201330a0733371940080b094e362b2a1b9d786e0f849da87e7e91610312a280400233a282b29e4351b0a2b9ef879ec7121f8627892213322b1f3d192c05292a281b370a1b2a9ef8b5fb699f28261e86e40301b383c2f082d191a18b1342a2b0aa138aa0a7d1e98929c77201372d293e1f41042f2c2e4e320b2e259ef74dfb969f27de1e79640352e3b050c0b142c2f2de431252d0b9ef789ec8f21f7a2786e213360b211638060c090a081b332d252e9d7825eb8d9da7a5a668e103425103f0f221b272426b1302e0b2da137e9e6951e9831c4652011322032d0d3534202321e422283c14a1f7ea18831bf7e290861e3113c2536120f323e3d3f4e21142228a3783df372a2279e069762812281220403a312a292bb12322143ca13819e66b1e97d1c49b201101441273d180e1615171b203c2822a1f8860f939da806368cdc81b301b3026382e323133b1253e271c613759f6831e98916477201192708350a1728252624e4271c303e61f81a187d1bf822907a1e31a3e2d250f20083c3f3d4e26301c276377960187a2287db26d628181c1807163d211e1d1f1b24273e3061f89e09909da8465a80dc816023506311e3f000301b116381020a13892109220d7a1a0921dd1410311b1f151f1211131b15200238a1f77df16c9da805ca8cdc81738222831331c3a393be417022010a378320e8622b791ac9521f15201c362d1d192221234e14103802a1f766096f9da7be5a7f5c8232c25052028332e2d2fb112134015a1375a0a831e97729c89201214031063e37134241431b11152c13a37795ff87a227864e92e2822132f30011c2f111210e4132c1540a1f819e87d1bf7e170861e320152c3d0105241714164e1040132ca1f89df7909da7bda67f5c81d3b2c25193b22393a38e41d180d24637831f28622b872546b21f1f0d2f0a2707360f0c0eb11f243b18613891f09220d862606e1dd1c18311c28131e1a191b1b1e3b240d61f765f76f9da845a680dc81e24252f392a002625274e1c0d183b61f77e0f6c9da7fe36735c827191c1d031a151b181ae41941341e61f7e9e8831bf821707a1e325342226331110363537b11b1e194161381a1a6b1e98323c6520126413102383f124340421b1a191e3463783e0d72a22865fa68e28241e35370012391c1f1d4e1834411961f885f1939da7fdca735c8030e18293731260c0f0d4e01160f045ef83de778a3a83e968b5f8010f2d383f24070d0e0c1b03040e165ef7c5e787a3a7c69674df80216080c330d0d141715b1020e040f613771f06e20d7a260921dd00041b3e182937060507e4000f160e5d7771fa6e22b7f224831bf0729410b16022a2b282a4e05062f005d77ddeb729da85da697610052f12100d04032d2e2c1b070029065d77960f7b9da7867e6ee1006062531173201040705b10629002f643802008023d7c2008c23d0400033307212c020103e4042f06295d7892069222b7f1dc831bf0b36102b230e163437351b0a33090c9d77de15729da7a65a68e10090921113d40290b080ab1090c3633a43802008023d842007423d0a333b252f2d183132304e0b360c099d7795f17b9da87d8291610080c2912082b0a0e0d0fe4080933369d7891fa9222b812247d1bf0f01381b0d0a350300021b0e031f089ef83e1978a3a7c56a74df80d1f1f3125340b1d1e1cb10d080103a13772106e20d861a06e1dd0e03284106093d0102004e0f01081f9ef7c61987a3a83d6a8b5f80c0807022514410a090be40c1f03019d7772066e22b811dc7d1bf⟩, [⟨1,0x41510500015114411⟩,⟨2,0x33213100211003322⟩,⟨4,0xf0b0d040300040d⟩,⟨8,0xfe00f60048007f⟩,⟨16,0xffff0000cfdf⟩,⟨32,0x6⟩,⟨64,0xf⟩,⟨32,0x112322c3⟩,⟨16,0xf8f700000fde⟩,⟨8,0xfb00c700b700b2⟩,⟨4,0xf0402080300080d⟩,⟨2,0x21131200022023311⟩,⟨1,0x14045055540441144⟩], [⟨1,0x55555444544555544⟩,⟨2,0x33333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f⟩,⟨8,0xff000000ff00ff⟩,⟨16,0xffff0000ffff⟩,⟨32,0xf⟩,⟨32,0xf⟩,⟨16,0xff0000ffff⟩,⟨8,0xff000000000000⟩,⟨4,0xf0f0f000f0f0000⟩,⟨2,0x30011222122111122⟩,⟨1,0x5000111011000011⟩],
    (fun | .Z => [⟨1,0x55555555555555555⟩,⟨2,0x33333333333333333⟩] | .U => [⟨1,0x55555555555555555⟩] | .W => [⟨2,0x33333333333333333⟩])⟩,[⟨1,0x44444444444444444⟩,⟨2,0x33333333333333333⟩,⟨4,0xf0f0f0f000f0f0f⟩,⟨8,0xff0000000f00ff⟩,⟨16,0xffff0000ff00⟩,⟨32,0xf⟩,⟨64,0xf⟩,⟨32,0xff000f⟩,⟨16,0xff0000ff00⟩,⟨8,0xff000000f00000⟩,⟨4,0xf0000000f000000⟩,⟨2,0x12211111121111111⟩,⟨1,0x11444444414144444⟩],4,28,0⟩,
  ⟨⟨⟨71,4,14,0x373d462e0636283f3c3ee1420a41389f98c208681ff7d1d07724135412a102f132e4340421e41383d0aa358560f759ea88e5a65dfc360a0622183818080b09e1433d38419c981a128f1f3882249e2053438402f1a2e223a393b1e40410a3d9d580de972a3284e6695de43f03093c1c263f010200e1454637395c987a06831f38a26c982053d3735110a2a25353634e1473903465f9741f8981ff7d230772413e4621152131024447454b460339376357ae0f8a9ea7765a9a5fc3c393606021c3a3b383a4b443746035d57961181a32875768e5e4431f082912430a1d1e1ce1364735339c9879fa831f37619468205413515421e2d343734361e35331f47a357adf18a9ea88da665dfc424718052c2939454644e1371f33359f974208981ff831d08924140332b141d123b3132301e3435471f9d5795ef81a3278e8a71de43211352e153c121310124b3a401a4421d8b605879ea89696765e4301a421f254030181b191e3b44114021d83e19969ea7ce1e9bde433401f0f223d264241431e3811441a1d586e117ea3278d7671de4314443383e0d454645474b391a40111d57f5e98da327b6666a5e44742242e11080e404341e13d3e15315f98c1f8681ff8323089241451523361b0747171416e13f31423e5c9819ee8f1f3781dc62205463e403d140a073c3f3d4b3e423115635855f1759ea775a69a5fc443134303e3e173330324b3c153e425d580e1772a327b59a6a5e4393c0532240b293e3d3f4b31340e051d586def7ea328768a8e5e43b0e240945191c0c0f0d1e30053c3421d8b5fb879ea76d6a89de438340b451011413635371e333c050e1d57f6178da3284d9a95de43a050b382c3a000704064b320e343c21d83de7969ea835e2645e42824190d1c1f05262527b4240b210f235831ee7a1c97a194921db2a210f25094644232022e1250f240b1c9861f4741ff892489b211290b042614013e090a08e126240f211f97d1e4921cf811886b2112b0f452531101f0d0e0cb427210b241d57720a7a2298817c8c1db2c13140d45000b111210b4201725231d5771f67a22978284741db2e253d381c2042272426e1212313171c98620c741ff771b8652112d173c131a333d151614e1221323251f97d21c921cf7f278952112f230f0935470d212220b423251713235832127a1c98626c6e1db20061e2e282313040705b42c2a012f1d57d1ea6e2298423c981db22011a37453943030002e12d2f062a1f9891ec7a1cf7915883211212a1827454223282b29e12e062f011c97a20c8c1ff891b89b211232f1a1b36021b2d2e2cb42f012a062357d1ee861c9861946e1db24283d2e0925272a292bb4282e1e192357d212861c97a26c921db261e0f2a3044031c1f1de12919282e1f9892147a1cf872a87d211252e28033d18082c2f2de12a28191e1c97a1f48c1ff7724865211271905380d172a1b181ab42b1e2e281d57d2166e2297c1c4681db033f1403312c2f3d3e3ce1151622045c9789fa7d1f38a1949820501221c25080e15202321e117043f165f977214861cf792a88321102160d260b051a1417154b163f042263577e0390a327d61288644000407250132400605074b1422163f5d58860d93a1a8561e945cc070d0b3209240f0f0c0eb412203a00a1d87a14712357d1887722f053a0b403c1d16383b394b11000d20a1d7c619699ea8361e645e4062011450a1632222123b4130d003a9d58321692229841c4981db040013393245210201034b103a200d9d577df36ca1a855e2945cc0b2905302834202b282ae11e361d0c9f98321c6e1cf812786b211091d340c3d1a191f1c1e1e1d0c2936a35886036fa3282e1277e440a36022e241e0c343735e11f290c1d9c97e9ee711f3881dc9e205080c2f10060f100e0d0f1e1c1d36299d589e0590a1a86e4e8fdcc0f2b282e0d2746292a28b4193b07085d5891f686229882848c1db0d07120e263b3c050604b41b082b3b61d789ec8f2357d2787722f0e3b1b2f450631393a381e1a2b080761d74e05789ea76e9689de40c080c0a37142c0a090b1e18073b2b5d5765fb6fa1a86db28fdcc132c422c341b142e2d2fb4061b32149d58920a862297817c741db1132413302371e3033314b05142c1ba1d74dfb789ea8956a765e4121b1505292838191a18b4072c1432a1d78a148f235831888922f1014200c3a15011615174b04321b2c9d5766056fa1a7964e705cc172d231c422b332f2c2ee1010245105f9831e46e1cf7f1889521115452106173f35474446e103102d025c97ea12711f37822462205160226152609090003014b022d1045635885fd6fa327d5ee88644141024111b21371211134b0045022d5d589dfb90a1a795b2705cc1b12103c233536101311b40d30271c61d879ec71235832788922f19273e18160311252624b40f1c12305d5831ea922297c23c681db1a300631412f1d3231331e0e121c2761d7c5e7699ea7cde29bde4181c1f0a1204041e1d1f1e0c2730125d577e0d6ca1a7ae1e6bdcc1f43250e3b2206414240e10a2609189c978a067d1f37626c682051d092c243341240b080a1e09184326a3577dfd90a3282dee77e441e262c0e180c2d242725e10b4318099f9771ec861cf871587d2111c181f0e41302b1a191b1e080926439d5885f393a1a7ade26bdcc⟩, [⟨1,0x454151551505114010⟩,⟨2,0x331331110022202101⟩,⟨4,0xf09010f090f030b00⟩,⟨8,0xfe00ef00cf0055⟩,⟨16,0xffef0000f7e3⟩,⟨32,0xe7⟩,⟨64,0xbd⟩,⟨32,0xda5633e5⟩,⟨16,0xedef00006906⟩,⟨8,0x9700500030006e⟩,⟨4,0xb0d00030109020f⟩,⟨2,0x212332312211013003⟩,⟨1,0x101404004050441545⟩], [⟨1,0x454555555554454554⟩,⟨2,0x333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f0f⟩,⟨8,0xff00ff00ff00ff⟩,⟨16,0xffff0000ffff⟩,⟨32,0xff⟩,⟨32,0xff⟩,⟨16,0xffff0000ffff⟩,⟨8,0xf0000000000000⟩,⟨4,0xf0f0f0f0f0f0f0f⟩,⟨2,0x212310000012212112⟩,⟨1,0x101005000001101001⟩],
    (fun | .Z => [⟨1,0x555555555555555555⟩,⟨2,0x333333333333333333⟩] | .U => [⟨1,0x555555555555555555⟩] | .W => [⟨2,0x333333333333333333⟩])⟩,[⟨1,0x444444444444444444⟩,⟨2,0x333333333333333333⟩,⟨4,0xf0f000f0f0f0f0f0f⟩,⟨8,0xf00ff00ff00ff⟩,⟨16,0xffff0000ffff⟩,⟨32,0xff⟩,⟨64,0xff⟩,⟨32,0xff⟩,⟨16,0xffff00000000⟩,⟨8,0xf000ff00000000⟩,⟨4,0xf000000000000⟩,⟨2,0x111211222211111111⟩,⟨1,0x444141444444444444⟩],4,46,0⟩]

set_option maxRecDepth 65535 in
theorem good61 : Good list61 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

