import Conjectures.Goldbach.FctCube9.MordellComplete
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenIntegral.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- Norm -/
section
namespace LargeFifteen
open Zsqrtd FctCube9.Quad

private def eps : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)

private def Case (a b : ℤ) : Prop :=
  (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b= -1) ∨ (a=7 ∧ b=4) ∨ (a=7 ∧ b= -4)

private theorem fund : Pell.IsFundamental eps := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 2 ≤ b.x
  omega

private theorem small_cases {k : ℤ} (hk : -2 ≤ k) (hk' : k ≤ 2) :
    Case (eps^k).x (eps^k).y := by
  interval_cases k <;> unfold Case <;> decide +kernel

private theorem pell_mod_five (u : Pell.Solution₁ 3) :
    ∃ p q : Pell.Solution₁ 3, Case p.x p.y ∧ u=p*q^5 := by
  obtain ⟨n,hn⟩ := fund.eq_zpow_or_neg_zpow u
  let m := (n+2)/5
  let k := n - m*5
  have hk : Case (eps^k).x (eps^k).y := small_cases (by unfold k m; omega) (by unfold k m; omega)
  have split : eps ^ n = eps ^ k * (eps ^ m)^5 := by
    rw [← zpow_ofNat, ← zpow_mul, ← zpow_add]
    congr 1
    unfold k
    omega
  rcases hn with h|h
  · exact ⟨_, _, hk, h.trans split⟩
  · refine ⟨_, -(eps ^ m), hk, ?_⟩
    rw [h,split, (by decide : Odd (5:ℕ)).neg_pow,mul_neg]

private theorem pos_norm (u : R) (hu : IsUnit u) : u.norm=1 := by
  have h := Int.natAbs_eq_iff.mp (norm_eq_one_iff.mpr hu)
  norm_num at h
  refine h.resolve_right ?_
  rw [norm_def, mul_assoc 3, ← sq]
  intro he
  by_cases hz : u.re % 3 = 0
  · have hq : u.re^2 % 3 = 0 := by rw [sq,Int.mul_emod,hz]; decide
    omega
  · have := sq_mod3 _ hz
    omega

private theorem unit_mod_five (u : R) (hu : IsUnit u) :
    ∃ p q : R, Case p.re p.im ∧ u=p*q^5 := by
  let u' : Pell.Solution₁ 3 := ⟨u, norm_eq_one_iff_mem_unitary.mp (pos_norm u hu)⟩
  obtain ⟨p,q,hp,h⟩ := pell_mod_five u'
  refine ⟨(p : R), (q : R), hp, ?_⟩
  exact congrArg (fun r : Pell.Solution₁ 3 => (r : R)) h

private theorem fifth_of_norm {x : R} {Y : ℤ} (hn : x.norm = Y^5) (hp : IsCoprime x (star x)) :
    ∃ p z : R, Case p.re p.im ∧ x=p*z^5 ∧ Y=z.norm := by
  let : IsDomain R := domain
  let : IsPrincipalIdealRing R := principal
  have hc : x * star x = (Y:R)^5 := by rw [← norm_eq_mul_conj,hn,Int.cast_pow]
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hp hc
  obtain ⟨p,q,hp',he⟩ := unit_mod_five _ u.isUnit
  have heq : x=p*(d*q)^5 := by rw [← hu,he,mul_pow]; ring
  refine ⟨p,d*q,hp',heq,?_⟩
  have hpn : p.norm=1 := by
    rw [norm_def]
    rcases hp' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  apply (by decide : Odd (5:ℕ)).pow_injective
  change Y^5 = (d*q).norm^5
  rw [← hn,heq,norm_mul,hpn,one_mul]
  simp only [pow_succ,pow_zero,one_mul,norm_mul]

def G (v w : ℤ) := v^4+30*v^2*w^2+45*w^4

def H (v w : ℤ) := 5*v^4+30*v^2*w^2+9*w^4

private theorem coords (z : R) :
    (z^5).re = z.re*G z.re z.im ∧ (z^5).im = z.im*H z.re z.im := by
  have h := coordinates_cube z
  rw [show z^5=z^3*z*z by ring]
  simp only [re_mul,im_mul,h.1,h.2,G,H]
  constructor <;> ring

private theorem good_factors {x p z : R} (hz : x=p*z^5)
    (hc : IsCoprime x.re x.im) (hn : IsCoprime x.norm 12) :
    IsCoprime z.re z.im ∧ z.re % 2 ≠ z.im % 2 ∧ ¬(3:ℤ) ∣ z.re := by
  have hd : z ∣ x := by
    rw [hz]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)) _
  have h : IsCoprime z.norm 12 := hn.of_isCoprime_of_dvd_left (by
    rw [hz]
    simp only [pow_succ,pow_zero,one_mul,norm_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  refine ⟨isCoprime_of_dvd_isCoprime hc hd, ?_, ?_⟩
  · have nh : ¬(2:ℤ) ∣ z.norm := Int.prime_two.coprime_iff_not_dvd.mp
      (h.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 12)).symm
    have no := norm_odd z
    omega
  · have nh : ¬(3:ℤ) ∣ z.norm := Int.prime_three.coprime_iff_not_dvd.mp
      (h.of_isCoprime_of_dvd_right (by decide : (3:ℤ) ∣ 12)).symm
    intro hv
    apply nh
    rw [norm_def]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem norm_fifth (s t σ h Y : ℤ) (hst : IsCoprime s t)
    (hs : ¬(3:ℤ) ∣ s) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*σ*s^2*t^2-3*t^4=h^2*Y^5) :
    ∃ v w a b : ℤ, IsCoprime v w ∧ v % 2 ≠ w % 2 ∧ ¬(3:ℤ) ∣ v ∧ Y=v^2-3*w^2 ∧
      ((a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b= -1) ∨ (a=7 ∧ b=4) ∨ (a=7 ∧ b= -4)) ∧
      s^2+3*σ*t^2=h*(a*(v*G v w)+3*b*(w*H v w)) ∧ 2*t^2=h*(b*(v*G v w)+a*(w*H v w)) := by
  obtain ⟨x,hx,hi,hc,ho,h3⟩ := make_quad s t σ h hst (by omega) hσ (by omega)
  have he : x.norm=Y^5 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show h ≠ 0 by omega))
    rw [←hy,norm_def]
    have hs' := congrArg (fun a => a^2) hx
    have ht' := congrArg (fun a => a^2) hi
    rcases hσ with rfl|rfl <;> linear_combination hs' - 3*ht'
  have hn := norm_cop x ho h3
  obtain ⟨p,z,hp,hz,hnz⟩ := fifth_of_norm he (coprime_conj hc hn)
  obtain ⟨hc',ho',h3'⟩ := good_factors hz hc hn
  refine ⟨z.re,z.im,p.re,p.im,hc',ho',h3',?_,hp,?_,?_⟩
  · rw [hnz,norm_def]; ring
  · rw [←hx,hz,re_mul,(coords z).1,(coords z).2]
  · rw [←hi,hz,im_mul,(coords z).1,(coords z).2,add_comm]

end LargeFifteen
end

/- Squares -/
section
namespace LargeFifteen

private theorem pow_rem (z k : ℤ) (n : ℕ) : z^n % k = (z % k)^n % k :=
  (show z ≡ z % k [ZMOD k] from (Int.emod_emod z k).symm).pow n

private theorem fourth_eight (z : ℤ) : z^4 % 8 = z % 2 := by
  rw [pow_rem]
  have h : z % 2 = z % 8 % 2 := by omega
  rw [h]
  have h₀ := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
  interval_cases z % 8 <;> decide

private theorem sq_eight (z : ℤ) : z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
  rw [pow_rem]
  have h₀ := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
  interval_cases z % 8 <;> decide

private theorem sq_three (z : ℤ) : z^2 % 3 = 0 ∨ z^2 % 3 = 1 := by
  rw [pow_rem]
  have h₀ := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
  interval_cases z % 3 <;> decide

theorem modGH {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) :
    (v^4+30*v^2*w^2+45*w^4) % 3 = 1 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 3 = 2 ∧
    (v % 2 = 0 → (v^4+30*v^2*w^2+45*w^4) % 8 = 5 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 8 = 1) ∧
    (v % 2 = 1 → (v^4+30*v^2*w^2+45*w^4) % 8 = 1 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 8 = 5) := by
  have h₁ : v^4 % 3 = 1 := by
    rw [pow_rem]
    rcases (show v % 3 = 1 ∨ v % 3 = 2 by omega) with h|h <;> rw [h] <;> decide
  have h₂ : (2:ℤ) ∣ v*w := by
    rcases (show (2:ℤ) ∣ v ∨ (2:ℤ) ∣ w by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h₄ : (4:ℤ) ∣ v^2*w^2 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd h₂ 2
  have hv := fourth_eight v
  have hw := fourth_eight w
  have mv : v^4 ≡ v % 2 [ZMOD 8] := by unfold Int.ModEq; rw [hv]; omega
  have mw : w^4 ≡ w % 2 [ZMOD 8] := by unfold Int.ModEq; rw [hw]; omega
  have mm : 30*(v^2*w^2) ≡ 0 [ZMOD 8] := by
    obtain ⟨u,hu⟩ := h₄
    rw [hu]
    unfold Int.ModEq
    omega
  have mg := (mv.add mm).add (mw.mul_left 45)
  have mh := ((mv.mul_left 5).add mm).add (mw.mul_left 9)
  unfold Int.ModEq at mg mh
  rw [mul_assoc 30, mg, mh]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    rw [h,show w % 2 = 1 by omega]
    decide
  · intro h
    rw [h,show w % 2 = 0 by omega]
    decide

private theorem nonneg_square {F b z : ℤ} (hF : 0 ≤ F) (hc : IsCoprime b F)
    (he : F*b=z^2) : ∃ r : ℤ, F = r^2 := by
  obtain ⟨r,h|h⟩ := Int.sq_of_isCoprime hc.symm he
  · exact ⟨r,h⟩
  · exact ⟨r, by nlinarith [sq_nonneg r]⟩

private theorem split_five {x A B F k s : ℤ} (hc : IsCoprime x A)
    (hk : IsCoprime k F) (hF : 0 ≤ F) (e : F=5*A+x^2*B) (hs : k*s^2=x*F) :
    ∃ r : ℤ, F = r^2 ∨ F = 5*r^2 := by
  have he : F*(k*x)=(k*s)^2 := by linear_combination -k*hs
  by_cases h : (5:ℤ) ∣ x
  · obtain ⟨u,hu⟩ := h
    let D := A+x*(u*B)
    have hd : F=5*D := by dsimp [D]; rw [e,hu]; ring
    have hx : IsCoprime x D := hc.add_mul_left_right _
    have h5 : IsCoprime 5 D := hx.of_isCoprime_of_dvd_left ⟨u,hu⟩
    have hkd : IsCoprime k D := hk.of_isCoprime_of_dvd_right (hd.symm ▸ dvd_mul_left D 5)
    obtain ⟨r,hr⟩ := nonneg_square (by omega : 0 ≤ D)
      (h5.mul_left (hkd.mul_left hx)) (show D*(5*(k*x))=(k*s)^2 by rw [← he,hd]; ring)
    exact ⟨r,.inr (by rw [hd,hr])⟩
  · have h5 : IsCoprime x 5 :=
      ((show Prime (5:ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_five).coprime_iff_not_dvd.mpr h).symm
    have hx : IsCoprime x F := by
      rw [e,sq,mul_assoc x]
      exact (h5.mul_right hc).add_mul_left_right _
    obtain ⟨r,hr⟩ := nonneg_square hF (hk.mul_left hx) he
    exact ⟨r,.inl hr⟩

theorem splitG {v w k s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hk : k=1 ∨ k=2) (hs : k*s^2 = v*(v^4+30*v^2*w^2+45*w^4)) :
    ∃ r : ℤ, v^4+30*v^2*w^2+45*w^4 = r^2 ∨ v^4+30*v^2*w^2+45*w^4 = 5*r^2 := by
  have h9 : IsCoprime v 9 :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right (n := 2)
  refine split_five (B:=v^2+30*w^2) (h9.mul_right (hc.pow_right (n := 4))) ?_
    (by positivity) (by ring) hs
  rcases hk with rfl|rfl
  · exact isCoprime_one_left
  · have ⟨_,_,he,ho⟩ := modGH h3 hp
    exact Int.prime_two.coprime_iff_not_dvd.mpr (by omega)

theorem splitH {v w k s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hk : k=1 ∨ k=2) (hs : k*s^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) :
    ∃ r : ℤ, 5*v^4+30*v^2*w^2+9*w^4 = r^2 ∨ 5*v^4+30*v^2*w^2+9*w^4 = 5*r^2 := by
  refine split_five (B:=30*v^2+9*w^2) (hc.symm.pow_right (n := 4)) ?_
    (by positivity) (by ring) hs
  rcases hk with rfl|rfl
  · exact isCoprime_one_left
  · have ⟨_,_,he,ho⟩ := modGH h3 hp
    exact Int.prime_two.coprime_iff_not_dvd.mpr (by omega)

theorem excludeG {v w s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hv : v % 2 = 0) (hw : w % 2 = 1) (hs : 2*s^2 = v*(v^4+30*v^2*w^2+45*w^4)) : False := by
  have hp : v % 2 ≠ w % 2 := by omega
  have ⟨hg,_,he,_⟩ := modGH h3 hp
  have hg' := (he hv).1
  obtain ⟨r,h|h⟩ := splitG hc h3 hp (.inr rfl) hs
  · have := sq_eight r; omega
  · have := sq_three r; omega

theorem excludeH {v w t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hv : v % 2 = 0) (hw : w % 2 = 1) (ht : t^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) : False := by
  have hp : v % 2 ≠ w % 2 := by omega
  have ⟨_,hh,he,_⟩ := modGH h3 hp
  have hh' := (he hv).2
  obtain ⟨r,h|h⟩ := splitH hc h3 hp (.inl rfl) ((one_mul _).trans ht)
  · have := sq_three r; omega
  · have := sq_eight r; omega

theorem residualG {v w s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hs : s^2 = v*(v^4+30*v^2*w^2+45*w^4)) :
    ∃ m r : ℤ, v=m^2 ∧ v^4+30*v^2*w^2+45*w^4 = r^2 := by
  have hg := (modGH h3 hp).1
  obtain ⟨r,hr|hr⟩ := splitG hc h3 hp (.inl rfl) ((one_mul _).trans hs)
  · rw [hr] at hs hg
    have hs' : IsSquare (v*r^2) := (isSquare_iff_exists_sq _).mpr ⟨s,hs.symm⟩
    obtain ⟨m,hm⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_mul_right (by omega : r^2 ≠ 0) hs' (IsSquare.sq r))
    exact ⟨m,r,hm,hr⟩
  · have := sq_three r; omega

theorem residualH {v w t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (ht : 2*t^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) :
    ∃ m r : ℤ, w=10*m^2 ∧ 5*v^4+30*v^2*w^2+9*w^4 = 5*r^2 := by
  have hh := (modGH h3 hp).2.1
  obtain ⟨r,hr|hr⟩ := splitH hc h3 hp (.inr rfl) ht
  · have := sq_three r; omega
  · rw [hr] at ht hh
    have ht' : IsSquare (10*w*r^2) :=
      (isSquare_iff_exists_sq _).mpr ⟨2*t, by linear_combination -2*ht⟩
    obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_mul_right (by omega : r^2 ≠ 0) ht' (IsSquare.sq r))
    have hp5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
    have hd2 : (2:ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow (by omega : (2:ℤ) ∣ a^2)
    have hd5 : (5:ℤ) ∣ a := hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ a^2)
    obtain ⟨m,hm⟩ := (show (10:ℤ) ∣ a by omega)
    rw [hm,mul_pow] at ha
    norm_num at ha
    exact ⟨m,r,by omega,hr⟩

end LargeFifteen
end

/- Halves -/
section
namespace LargeFifteen

theorem halves {A x D n : ℤ} (hc : IsCoprime A (D*n)) (ho : A % 2 = 1)
    (he : A^2 - x^2 = 4*D*n^8) : ∃ u v : ℤ, IsCoprime u v ∧ u*v = D*n^8 ∧ u+v=A := by
  rw [mul_assoc] at he
  have ha : A^2 % 2 = 1 := by rw [sq, Int.mul_emod, ho]; decide
  have hx : x % 2 = 1 := by
    by_contra h
    have hz : x^2 % 2 = 0 := by rw [sq, Int.mul_emod, show x % 2 = 0 by omega]; decide
    omega
  let u := (A+x)/2
  let v := (A-x)/2
  have hu : 2*u = A+x := by unfold u; omega
  have hv : 2*v = A-x := by unfold v; omega
  have hs : u+v = A := by omega
  have hm : u*v = D*n^8 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    rw [show 4*(u*v) = (2*u)*(2*v) by ring, hu, hv, ← he]
    ring
  refine ⟨u,v,?_,hm,hs⟩
  have huv : IsCoprime (u+v) (u*v) := by
    rw [hs,hm]
    exact hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  exact IsCoprime.of_add_mul_right_left (z:=1) (by simpa using huv.of_mul_right_right)

private theorem copShiftBase {a b K : ℤ} (hc : IsCoprime a b)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) (hK : (15:ℤ) ∣ K) :
    IsCoprime (a^4+K*b^4) (1125*b) := by
  have h : IsCoprime a 15 := by
    rw [show (15:ℤ) = 3*5 by decide]
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr h3).mul_left
      ((Int.prime_iff_natAbs_prime.mpr (by decide : (5:ℤ).natAbs.Prime)).coprime_iff_not_dvd.mpr h5)).symm
  have hkb : (15:ℤ)*b ∣ K*b^4 :=
    mul_dvd_mul hK (dvd_pow_self _ (by decide : (4:ℕ) ≠ 0))
  obtain ⟨z,hz⟩ := hkb
  rw [hz]
  have hs : IsCoprime (a^4+15*b*z) (15*b) := (h.mul_right hc).pow_left.add_mul_left_left _
  refine (IsCoprime.of_isCoprime_of_dvd_right (hs.of_mul_right_left.pow_right (n:=3))
    (by decide : (1125:ℤ) ∣ 15^3)).mul_right hs.of_mul_right_right

theorem copShift {a b K D : ℤ} (hc : IsCoprime a b) (ha : a % 2=1)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) (hD : D=1125 ∨ D=18000) (hK : (30:ℤ) ∣ K) :
    IsCoprime (a^4+K*b^4) (D*b) := by
  have h := copShiftBase hc h3 h5 (dvd_trans (by decide : (15:ℤ) ∣ 30) hK)
  rcases hD with rfl|rfl
  · exact h
  rw [show (18000:ℤ) = 2^4 * 1125 by decide, mul_assoc]
  refine IsCoprime.mul_right (IsCoprime.pow_right ?_) h
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left (dvd_trans (by decide : (2:ℤ) ∣ 30) hK) (b^4)
  rw [hz]
  exact (Int.prime_two.coprime_iff_not_dvd.mpr (show ¬ (2:ℤ) ∣ a by omega)).symm.pow_left.add_mul_left_left _

theorem copShift75 {a b : ℤ} (hc : IsCoprime a b)
    (h3 : ¬ (3:ℤ) ∣ a) (h5 : ¬ (5:ℤ) ∣ a) :
    IsCoprime (a^4+75*b^4) (1125*b) :=
  copShiftBase hc h3 h5 (by decide)

end LargeFifteen
end

/- Jacobi -/
section
namespace LargeFifteen

theorem no_norm {s t q a : ℤ} (hc : IsCoprime s t)
    (hj : jacobiSym a q.natAbs = -1) (hd : q ∣ s ^ 2 - a * t ^ 2) : False := by
  obtain ⟨p, hp, hpq, hpa⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have : Fact p.Prime := ⟨hp⟩
  have hdq : (p : ℤ) ∣ q := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast hpq
  obtain ⟨hs, ht⟩ := jacobiSym.prime_dvd_of_eq_neg_one hpa (hdq.trans hd)
  have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd' hs ht)
  have := hp.two_le
  omega

theorem no_plus_two {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (hd : q ∣ s ^ 2 + 2 * t ^ 2) : False := by
  refine no_norm (q := q) (a := -2) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-2) (q.natAbs % 8) = -1
  rw [show q.natAbs % 8 = 5 by omega]
  norm_num

theorem no_plus_six {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (h3 : q % 3 = 1) (hd : q ∣ s ^ 2 + 6 * t ^ 2) : False := by
  refine no_norm (q := q) (a := -6) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-6) (q.natAbs % 24) = -1
  rw [show q.natAbs % 24 = 13 by omega]
  norm_num

theorem no_minus_six {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h8 : q % 8 = 5)
    (h3 : q % 3 = 1) (hd : q ∣ s ^ 2 - 6 * t ^ 2) : False := by
  refine no_norm hc ?_ hd
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym 6 (q.natAbs % 24) = -1
  rw [show q.natAbs % 24 = 13 by omega]
  norm_num

theorem no_plus_one {s t q : ℤ} (hc : IsCoprime s t) (hq : 0 < q) (h4 : q % 4 = 3)
    (hd : q ∣ s ^ 2 + t ^ 2) : False := by
  refine no_norm (q := q) (a := -1) hc ?_ (by simpa using hd)
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd q.natAbs)]
  change jacobiSym (-1) (q.natAbs % 4) = -1
  rw [show q.natAbs % 4 = 3 by omega]
  norm_num

end LargeFifteen
end

/- Orientations -/
section
namespace LargeFifteen

open FctCube9.Mordell

def ABCandidate (s t σ h u : ℤ) : Prop :=
  IsCoprime s t ∧ ¬(3:ℤ) ∣ s ∧ (σ=1 ∨ σ= -1) ∧
    ((h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1)) ∧
    1 < u.natAbs ∧ s^4 + 6*σ*s^2*t^2 - 3*t^4 = h^2*u^5

def CDCandidate (s t u : ℤ) : Prop :=
  IsCoprime s t ∧ s % 2 = 1 ∧ ¬(3:ℤ) ∣ s-t ∧ 1 < u.natAbs ∧
    (C s t = u^5 ∨ D s t = u^5)

private theorem prime3_cd {s t : ℤ} (hc : IsCoprime (C s t) (D s t)) :
    ¬(3:ℤ) ∣ s-t := by
  rintro ⟨k,hk⟩
  rw [show s=t+3*k by omega] at hc
  apply no_common hc Int.prime_three
  · unfold C
    exact ⟨(t+3*k)*(3*t^3+3*t^2*k+9*t*k^2+9*k^3),by ring⟩
  · unfold D
    exact ⟨-4*t*(3*t^2*k+9*t*k^2+9*k^3),by ring⟩

private theorem even_B {s t u : ℤ} (hs : s % 2 = 1) (ht : t % 2 = 1)
    (he : 2^2*u^5 = B s t) : False := by
  have H : ∀ a b : ZMod 16, a.val % 2=1 → b.val % 2=1 →
      -a^4+6*a^2*b^2+3*b^4=8 := by decide +kernel
  have hcast (a : ℤ) (ha : a % 2 = 1) : (a:ZMod 16).val % 2 = 1 := by
    have h : ((a:ZMod 16).val:ℤ)=a % 16 := by rw [ZMod.val_intCast]; omega
    omega
  unfold B at he
  have e := congrArg (fun a : ℤ => (a : ZMod 16)) he
  push_cast at e
  rw [H _ _ (hcast s hs) (hcast t ht)] at e
  exact (show ∀ c : ZMod 16, 2^2*c^5 ≠ 8 by decide +kernel) u e

theorem classify {a u x : ℤ} (hc : IsCoprime a u) (hx : x ≠ 0)
    (hu : 1 < u.natAbs) (he : a^3+u^15=x^2) :
    (∃ s t σ h y : ℤ, ABCandidate s t σ h y) ∨ (∃ s t : ℤ, CDCandidate s t u) := by
  have hc' : IsCoprime a (u^5) := hc.pow_right
  have he' : a^3+(u^5)^3=x^2 := by rw [← pow_mul]; exact he
  rcases parametrize hc' hx he' with ⟨s,t,h,hc0,hh,hab⟩|⟨s,t,hc0,ho,hcd⟩
  · left
    rcases hab with ⟨ha,hb⟩|⟨ha,hb⟩
    · have h3 := three_not_s hc' hh ha hb
      rcases hh with hh|⟨rfl,hs,ht⟩
      · refine ⟨s,t,-1,h,-u,hc0,h3,.inr rfl,.inl hh,by simpa using hu,?_⟩
        unfold B at hb
        linear_combination hb
      · exact False.elim (even_B hs ht hb)
    · refine ⟨s,t,1,h,u,hc0,three_not_s hc'.symm hh ha hb,.inl rfl,?_,hu,?_⟩
      · omega
      · unfold A at ha
        linear_combination -ha
  · right
    refine ⟨s,t,hc0,ho,?_,hu,?_⟩
    · apply prime3_cd
      rcases hcd with ⟨ha,hb⟩|⟨ha,hb⟩
      · rwa [← ha, ← hb]
      · rw [← ha, ← hb]
        exact hc'.symm
    · rcases hcd with ⟨_,hb⟩|⟨ha,_⟩
      · exact .inr hb.symm
      · exact .inl ha.symm

theorem signed {x y z : ℕ} (hx : 1 < x) (hz : 1 < z) (hc : y.Coprime z)
    (he : x^2+y^3=z^15 ∨ x^2+z^15=y^3 ∨ y^3+z^15=x^2) :
    (∃ s t σ h u : ℤ, ABCandidate s t σ h u) ∨ (∃ s t u : ℤ, CDCandidate s t u) := by
  have hn : (x : ℤ) ≠ 0 := by omega
  have hc' : IsCoprime (y:ℤ) (z:ℤ) := Int.isCoprime_iff_nat_coprime.mpr hc
  suffices ∃ a u : ℤ, IsCoprime a u ∧ 1 < u.natAbs ∧ a^3+u^15=(x:ℤ)^2 by
    obtain ⟨a,u,hc0,hu,eq⟩ := this
    rcases classify hc0 hn hu eq with h|⟨s,t,h⟩
    · exact .inl h
    · exact .inr ⟨s,t,u,h⟩
  rcases he with e|e|e
  · have h : (x:ℤ)^2+(y:ℤ)^3=(z:ℤ)^15 := by exact_mod_cast e
    exact ⟨-y,z,hc'.neg_left,hz,by linear_combination -h⟩
  · have h : (x:ℤ)^2+(z:ℤ)^15=(y:ℤ)^3 := by exact_mod_cast e
    exact ⟨y,-z,hc'.neg_right,by simpa using hz,by linear_combination -h⟩
  · exact ⟨y,z,hc',hz,by exact_mod_cast e⟩

end LargeFifteen
end

/- Minus -/
section
namespace LargeFifteen

private theorem avoid_five {t v w : ℤ} (hvw : IsCoprime v w)
    (ht : t^2 = -(v*(v^4+30*v^2*w^2+45*w^4))+2*(w*(5*v^4+30*v^2*w^2+9*w^4))) :
    ¬ (5:ℤ) ∣ v-3*w ∧ IsCoprime 5 t := by
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hx : ¬ (5:ℤ) ∣ v-3*w := by
    rintro ⟨k, hk⟩
    have he : t^2 = 180*w^5 + 25*(-125*k^5-125*k^4*w+60*k^2*w^3+36*k*w^4) := by
      rw [ht, show v = 5*k+3*w by omega]
      ring
    obtain ⟨j,hj⟩ := hp.dvd_of_dvd_pow (show (5:ℤ) ∣ t^2 by omega)
    rw [hj,mul_pow] at he
    norm_num at he
    have hw : (5:ℤ) ∣ w := hp.dvd_of_dvd_pow (show (5:ℤ) ∣ w^5 by omega)
    exact hp.not_isUnit (hvw.isUnit_of_dvd' (by omega) hw)
  refine ⟨hx, hp.coprime_iff_not_dvd.mpr ?_⟩
  rintro ⟨j,hj⟩
  apply hx
  apply hp.dvd_of_dvd_pow (n := 5)
  refine ⟨-v^4*w+12*v^3*w^2-42*v^2*w^3+72*v*w^4-45*w^5-5*j^2, ?_⟩
  rw [hj] at ht
  linear_combination ht

private theorem quartic_character {v w : ℤ} (hp : v % 2 ≠ w % 2) (h3 : ¬ (3:ℤ) ∣ v)
    (h5 : ¬ (5:ℤ) ∣ v-3*w) :
    jacobiSym 15 (19*v^4-108*v^3*w+246*v^2*w^2-252*v*w^3+99*w^4).natAbs = -1 := by
  let r := 19*v^4-108*v^3*w+246*v^2*w^2-252*v*w^3+99*w^4
  have hid : 4*r = (v-3*w)^4 + 5*(6*(v-3*w)^2*(v-w)^2 + 9*(v-w)^4) := by
    unfold r
    ring
  have hpos : 0 ≤ r := by
    have h : 0 ≤ 4*r := by rw [hid]; positivity
    omega
  have hr5 : r % 5 = 4 := by
    have h : (v-3*w)^4 % 5 = 1 := by
      rw [← ((Int.mod_modEq (v-3*w) 5).pow 4).eq]
      rcases (show (v-3*w) % 5 = 1 ∨ (v-3*w) % 5 = 2 ∨
          (v-3*w) % 5 = 3 ∨ (v-3*w) % 5 = 4 by omega) with a|a|a|a <;> rw [a] <;> decide
    omega
  have hr3 : r % 3 = 1 := by
    have h : v^4 % 3 = 1 := by
      rw [← ((Int.mod_modEq v 3).pow 4).eq]
      rcases (show v % 3 = 1 ∨ v % 3 = 2 by omega) with a|a <;> rw [a] <;> decide
    have he : r = v^4 + 3*(6*v^4-36*v^3*w+82*v^2*w^2-84*v*w^3+33*w^4) := by
      unfold r
      ring
    omega
  have hr4 : r % 4 = 3 := by
    have h : (v^2+w^2)^2 % 4 = 1 := by
      have he : (v^2+w^2) % 2 = 1 := by
        rw [Int.add_emod,sq,sq,Int.mul_emod,Int.mul_emod w w]
        rcases (show v % 2 = 1 ∧ w % 2 = 0 ∨ v % 2 = 0 ∧ w % 2 = 1 by omega)
          with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
      rw [sq, Int.mul_emod]
      rcases (show (v^2+w^2) % 4 = 1 ∨ (v^2+w^2) % 4 = 3 by omega) with a|a <;>
        rw [a] <;> decide
    have he : r = 19*(v^2+w^2)^2 + 4*(-27*v^3*w+52*v^2*w^2-63*v*w^3+20*w^4) := by
      unfold r
      ring
    omega
  change jacobiSym 15 r.natAbs = -1
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
  change jacobiSym 15 (r.natAbs % 60) = -1
  rw [show r.natAbs % 60 = 19 by omega]
  norm_num

theorem no_neg_one {s t v w : ℤ} (hc : IsCoprime s t) (hvw : IsCoprime v w)
    (hp : v % 2 ≠ w % 2) (h3 : ¬ (3:ℤ) ∣ v)
    (hs : s^2 = 7*(v*(v^4+30*v^2*w^2+45*w^4))-12*(w*(5*v^4+30*v^2*w^2+9*w^4)))
    (ht : t^2 = -(v*(v^4+30*v^2*w^2+45*w^4))+2*(w*(5*v^4+30*v^2*w^2+9*w^4))) : False := by
  obtain ⟨hx,ht5⟩ := avoid_five hvw ht
  refine no_norm (ht5.mul_left hc) (quartic_character hp h3 hx) ⟨10*(v-3*w), ?_⟩
  rw [mul_pow, hs, ht]
  ring

end LargeFifteen
end

/- Two -/
section
namespace LargeFifteen

private theorem odd_sq8 {x : ℤ} (hx : x % 2 = 1) : ∃ m : ℤ, x^2 = 8*m+1 := by
  have h : x^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with e|e|e|e <;>
      rw [e] <;> decide
  exact ⟨x^2/8,by omega⟩

theorem odd_gh {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    G x y % 16 = 12 ∧ H x y % 16 = 12 := by
  obtain ⟨m,hm⟩ := odd_sq8 hx
  obtain ⟨n,hn⟩ := odd_sq8 hy
  have hg : G x y = 16*(4*m^2+120*m*n+16*m+180*n^2+60*n+4)+12 := by
    unfold G
    rw [show x^4=(x^2)^2 by ring, show y^4=(y^2)^2 by ring,hm,hn]
    ring
  have hh : H x y = 16*(20*m^2+120*m*n+20*m+36*n^2+24*n+2)+12 := by
    unfold H
    rw [show x^4=(x^2)^2 by ring, show y^4=(y^2)^2 by ring,hm,hn]
    ring
  omega

private theorem no_four_norm {s t q u : ℤ} (hc : IsCoprime s t)
    (hq : 0 ≤ q) (h16 : q % 16 = 12) (he : 4*(s^2+t^2) = u*q) : False := by
  apply no_plus_one (q := q/4) hc (by omega) (by omega)
  refine ⟨u, ?_⟩
  have eq : q = 4*(q/4) := by omega
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [he]
  linear_combination u*eq

theorem no_two {s t v w h b : ℤ} (hc : IsCoprime s t) (h3 : ¬ (3:ℤ) ∣ s)
    (hp : v % 2 ≠ w % 2) (hb : b=4 ∨ b= -4)
    (hs : s^2+3*1*t^2=h*(7*(v*G v w)+3*b*(w*H v w)))
    (ht : 2*t^2=h*(b*(v*G v w)+7*(w*H v w))) : False := by
  rcases hb with rfl|rfl
  · have hc' : IsCoprime s (3*t) :=
      (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right hc
    apply no_four_norm (u:=h*(v+3*w)) hc' (by unfold G; positivity)
      (odd_gh (x:=v+3*w) (y:=v+w) (by omega) (by omega)).1
    unfold G H at *
    linear_combination 4*hs + 12*ht
  · apply no_four_norm (u:=h*(v-w)) hc (by unfold H; positivity)
      (odd_gh (x:=v-3*w) (y:=v-w) (by omega) (by omega)).2
    unfold G H at *
    linear_combination 4*hs - 4*ht

end LargeFifteen
end

/- Obstructions -/
section
namespace LargeFifteen

private theorem parity {v w : ℤ} (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) :
    (v*G v w) % 2 = v % 2 ∧ (w*H v w) % 2 = w % 2 := by
  obtain ⟨_,_,h0,h1⟩ := modGH h3 hp
  have hh : G v w % 2 = 1 ∧ H v w % 2 = 1 := by unfold G H; omega
  rw [Int.mul_emod v,Int.mul_emod w,hh.1,hh.2]
  simp

theorem odd_v_of_even_wH {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : (2:ℤ) ∣ w*H v w) : v % 2 = 1 := by
  have := (parity h3 hp).2
  omega

theorem even_v_of_even_vG {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : (2:ℤ) ∣ v*G v w) : v % 2 = 0 := by
  have := (parity h3 hp).1
  omega

private theorem odd_cancel {d a : ℤ} (hd : d % 8 = 5) (h : d ∣ 2*a) : d ∣ a :=
  (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ d)).symm.dvd_of_dvd_mul_left h

theorem no_six {s t v w σ : ℤ} (hc : IsCoprime s t)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) (hσ : σ=1 ∨ σ= -1)
    (he : 2*(s^2+6*σ*t^2) = v*G v w) : False := by
  have hv := even_v_of_even_vG h3 hp ⟨_,he.symm⟩
  have h8 : G v w % 8 = 5 := ((modGH h3 hp).2.2.1 hv).1
  have h3' : G v w % 3 = 1 := (modGH h3 hp).1
  have hn : 0 < G v w := by have : 0 ≤ G v w := by unfold G; positivity
                            omega
  have hd := odd_cancel h8 (show G v w ∣ 2*(s^2+6*σ*t^2) from ⟨v,he.trans (mul_comm ..)⟩)
  rcases hσ with rfl|rfl
  · exact no_plus_six hc hn h8 h3' (by simpa using hd)
  · apply no_minus_six hc hn h8 h3'
    rwa [show s^2-6*t^2=s^2+6*(-1)*t^2 by ring]

theorem no_minus_two {s t v w : ℤ} (hc : IsCoprime s t)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (hs : s^2+3*(-1)*t^2=1*(7*(v*G v w)+3*(-4)*(w*H v w)))
    (ht : 2*t^2=1*((-4)*(v*G v w)+7*(w*H v w))) : False := by
  have he : 2*(t^2+2*s^2)=w*H v w := by linear_combination 4*hs + 7*ht
  have hv := odd_v_of_even_wH h3 hp ⟨_,he.symm⟩
  have h8 : H v w % 8 = 5 := ((modGH h3 hp).2.2.2 hv).2
  have hn : 0 < H v w := by have : 0 ≤ H v w := by unfold H; positivity
                            omega
  exact no_plus_two hc.symm hn h8 (odd_cancel h8 ⟨w,he.trans (mul_comm ..)⟩)

end LargeFifteen
end
