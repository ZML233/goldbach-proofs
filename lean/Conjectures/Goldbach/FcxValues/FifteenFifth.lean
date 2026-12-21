import Mathlib
import Conjectures.Goldbach.FctCube9.MordellComplete
import Conjectures.Goldbach.FcxValues.FifteenIntegral
import Conjectures.Goldbach.FctCube9.AP3Strict

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenFifth.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- CDFifth -/
section
namespace LargeFifteen.CD

open Polynomial

noncomputable def A : ℚ[X] := 125 + 50*X + 10*X^2

noncomputable def F : ℚ[X] := A^2 + 4*X^5

def PolyHalf (U V : ℚ[X]) : Prop :=
  ∃ L G H : ℚ[X], (L ≠ 0 ∨ G ≠ 0 ∨ H ≠ 0) ∧
    L.natDegree ≤ 3 ∧ G.natDegree ≤ 1 ∧ H.natDegree ≤ 2 ∧
    L.coeff 0 = 125 * G.coeff 0 ∧ U ∣ L + V*G ∧
    L^2 - A*L*G - X^5*G^2 = -X*U*H^2

end LargeFifteen.CD
end

/- CDHalving -/
section
namespace LargeFifteen.CD

open Polynomial Module

noncomputable section

theorem degA : A.natDegree ≤ 2 := by
  unfold A
  compute_degree!

theorem degF : F.natDegree = 5 := by
  have h : (A^2).natDegree ≤ 4 := by
    rw [natDegree_pow]
    have := degA
    omega
  have hf : (4*X^5 : ℚ[X]).natDegree = 5 := by compute_degree!
  unfold F
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hf]

private abbrev P (n : ℕ) := ↥(degreeLT ℚ n)

private theorem prank (n : ℕ) : finrank ℚ (P n) = n := by
  rw [(degreeLTEquiv ℚ n).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem pbound {n : ℕ} (x : P (n+1)) :
    (x : ℚ[X]).natDegree ≤ n := by
  by_cases h : (x : ℚ[X]) = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp x.property))

private noncomputable def remLin (q : ℚ[X]) (hq : q ≠ 0) (n : ℕ) (hd : q.natDegree = n) :
    ℚ[X] →ₗ[ℚ] P n :=
  (modByMonicHom (q * C q.leadingCoeff⁻¹)).codRestrict (degreeLT ℚ n) (by
    intro p
    rw [mem_degreeLT, modByMonicHom_apply]
    have h := degree_modByMonic_lt p (monic_mul_leadingCoeff_inv hq)
    rwa [degree_eq_natDegree (monic_mul_leadingCoeff_inv hq).ne_zero,
      natDegree_mul_leadingCoeff_inv q hq, hd] at h)

private theorem remLin_dvd {q : ℚ[X]} {hq : q ≠ 0} {n : ℕ} {hd : q.natDegree = n}
    {p : ℚ[X]} (he : remLin q hq n hd p = 0) : q ∣ p := by
  have h : p %ₘ (q * C q.leadingCoeff⁻¹) = 0 := congrArg Subtype.val he
  exact dvd_trans (dvd_mul_right _ _) ((modByMonic_eq_zero_iff_dvd
    (monic_mul_leadingCoeff_inv hq)).mp h)

private abbrev Input := P 4 × P 2 × P 3
private abbrev Output := ℚ × P 2 × P 5

private def linearConditions (U V B : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2) :
    Input →ₗ[ℚ] Output where
  toFun t :=
    let L : ℚ[X] := t.1.val
    let G : ℚ[X] := t.2.1.val
    let H : ℚ[X] := t.2.2.val
    (L.coeff 0 - 125 * G.coeff 0, remLin U hu.ne_zero 2 hdeg (L + V*G),
      remLin F (by intro h; have := degF; simp [h] at this) 5 degF
        (X^2*(2*L - A*G) - A*B*H))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, coeff_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; ring
    · dsimp; rw [mul_add, add_add_add_comm, map_add]
    · dsimp
      rw [mul_add, mul_add, add_sub_add_comm, mul_add, mul_add, add_sub_add_comm, map_add]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; ring
    · dsimp; rw [mul_smul_comm, ← smul_add, map_smul]
    · dsimp
      rw [mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm,
        mul_smul_comm, ← smul_sub, map_smul]

private theorem linear_solution (U V B : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2) :
    ∃ L G H : ℚ[X], (L ≠ 0 ∨ G ≠ 0 ∨ H ≠ 0) ∧
    L.natDegree ≤ 3 ∧ G.natDegree ≤ 1 ∧ H.natDegree ≤ 2 ∧
    L.coeff 0 = 125 * G.coeff 0 ∧ U ∣ L + V*G ∧
    F ∣ X^2*(2*L - A*G) - A*B*H := by
  let f := linearConditions U V B hu hdeg
  have hn : ¬ Function.Injective f := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Input, Output, finrank_prod, prank, finrank_self] at h
    omega
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨⟨l,g,h⟩, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  rw [LinearMap.mem_ker] at hz
  refine ⟨l.val,g.val,h.val,?_,pbound l,pbound g,pbound h,?_,?_,?_⟩
  · contrapose! hne
    exact Prod.ext (Subtype.ext hne.1) (Prod.ext (Subtype.ext hne.2.1) (Subtype.ext hne.2.2))
  · exact sub_eq_zero.mp (congrArg Prod.fst hz)
  · exact remLin_dvd (congrArg (fun t => t.2.1) hz)
  · exact remLin_dvd (congrArg (fun t => t.2.2) hz)

private def identityPoly (U L G H : ℚ[X]) := L^2 - A*L*G - X^5*G^2 + X*U*H^2

private theorem dvdF {U L G H B : ℚ[X]} (hi : Irreducible F) (hs : F ∣ B^2-U)
    (h : F ∣ X^2*(2*L - A*G) - A*B*H) : F ∣ identityPoly U L G H := by
  have hx : IsCoprime F (4*X^4 : ℚ[X]) := hi.coprime_iff_not_dvd.mpr (by
    intro hd
    have h4 : (4*X^4 : ℚ[X]).natDegree = 4 := by compute_degree!
    have h' := natDegree_le_of_dvd hd (by simp)
    rw [degF, h4] at h'
    omega)
  apply hx.dvd_of_dvd_mul_left
  rw [show 4*X^4*identityPoly U L G H =
      (X^2*(2*L - A*G) - A*B*H)*(X^2*(2*L - A*G) + A*B*H) +
      (B^2 - U)*(A^2*H^2) + F*(U*H^2-X^4*G^2) by unfold F identityPoly; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hs _))
    (dvd_mul_right _ _)

private theorem dvdXU {U V L G H : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree=2)
    (he : U ∣ V^2 + A*V - X^5) (h0 : U.coeff 0=0 → V.coeff 0=0) (hne : U ≠ X^2)
    (hl : L.coeff 0 = 125 * G.coeff 0) (hg : U ∣ L + V*G) :
    X*U ∣ identityPoly U L G H := by
  have hud : U ∣ identityPoly U L G H := by
    rw [show identityPoly U L G H = (L+V*G)*(L-V*G-A*G) +
        (V^2+A*V-X^5)*G^2 + U*(X*H^2) by unfold identityPoly; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left he _))
      (dvd_mul_right _ _)
  by_cases hxu : X ∣ U
  · have hV := X_dvd_iff.mpr (h0 (X_dvd_iff.mp hxu))
    have hL : X ∣ L := by
      simpa using dvd_sub (dvd_trans hxu hg) (dvd_mul_of_dvd_left hV G)
    have hG : X ∣ G := by
      rw [X_dvd_iff]
      have hh := (X_dvd_iff.mp hL).symm.trans hl
      linarith
    have h2 : X^2 ∣ identityPoly U L G H := by
      obtain ⟨l,el⟩ := hL
      obtain ⟨g,eg⟩ := hG
      obtain ⟨u,eu⟩ := hxu
      refine ⟨l^2 - A*l*g - X^5*g^2 + u*H^2, ?_⟩
      unfold identityPoly
      rw [el,eg,eu]; ring
    obtain ⟨q,hq⟩ := hxu
    have hcop : IsCoprime X q := irreducible_X.coprime_iff_not_dvd.mpr (by
      intro hd
      apply hne
      apply eq_of_monic_of_dvd_of_natDegree_le (monic_X_pow 2) hu
      · rw [sq, hq]
        exact mul_dvd_mul_left _ hd
      · rw [hdeg, natDegree_X_pow])
    have hq' := dvd_trans (show q ∣ U by rw [hq]; exact dvd_mul_left _ _) hud
    rw [show X*U = X^2*q by rw [hq]; ring]
    exact hcop.pow_left.mul_dvd h2 hq'
  · apply (irreducible_X.coprime_iff_not_dvd.mpr hxu).mul_dvd _ hud
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at hl
    simp [identityPoly, A, hl]
    ring

theorem polyHalf (U V : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2)
    (he : U ∣ V^2 + A*V - X^5) (h0 : U.coeff 0=0 → V.coeff 0=0)
    (hne : U ≠ X^2) (hi : Irreducible F) (hs : ∃ B : ℚ[X], F ∣ B^2-U) :
    PolyHalf U V := by
  obtain ⟨B, hB⟩ := hs
  obtain ⟨L,G,H,hn,hl,hg,hh,h₀,h₁,h₂⟩ := linear_solution U V B hu hdeg
  refine ⟨L,G,H,hn,hl,hg,hh,h₀,h₁,?_⟩
  have hxu : (X*U).natDegree=3 := by rw [natDegree_mul X_ne_zero hu.ne_zero, natDegree_X,hdeg]
  have hcop : IsCoprime F (X*U) := hi.coprime_iff_not_dvd.mpr (by
    intro hd
    have h := natDegree_le_of_dvd hd (mul_ne_zero X_ne_zero hu.ne_zero)
    rw [degF, hxu] at h
    omega)
  have hw : identityPoly U L G H = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (hcop.mul_dvd (dvdF hi hB h₂)
      (dvdXU hu hdeg he h0 hne h₀ h₁))
    rw [natDegree_mul hi.ne_zero (mul_ne_zero X_ne_zero hu.ne_zero), degF, hxu]
    unfold identityPoly
    have ha := degA
    compute_degree!
    omega
  unfold identityPoly at hw
  linear_combination hw

end
end LargeFifteen.CD
end

/- CD -/
section
namespace LargeFifteen

open FctCube9.Mordell

/- Siksek and Stoll, sections 3 and 4. The factors of each binary form
are coprime after the power of two is attached to the even factor. -/
namespace CD

def norm (s t : ℤ) := s^2 + s*t + t^2

private theorem odd5 : Odd (5 : ℕ) := by decide

theorem copTwo {s : ℤ} (ho : s % 2 = 1) : IsCoprime s 2 :=
  Int.isCoprime_two_right.mpr ⟨s/2, by omega⟩

theorem copNorm {s t : ℤ} (hc : IsCoprime s t) (hn : ¬ (3 : ℤ) ∣ s-t) :
    IsCoprime (s-t) (norm s t) := by
  have ht : IsCoprime (s-t) t := by
    simpa [sub_eq_add_neg] using hc.add_mul_left_left (-1)
  have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr hn).symm
  rw [show norm s t = 3*t^2 + (s-t)*(s+2*t) by unfold norm; ring]
  exact (h3.mul_right ht.pow_right).add_mul_left_right _

theorem extractC {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : C s t = z^5) :
    ∃ a b r : ℤ, s = a^5 ∧ norm s (-(2*t)) = b^5 ∧ s+2*t = r^5 := by
  have hc' : IsCoprime s (-(2*t)) := ((copTwo ho).mul_right hc).neg_right
  have hs : IsCoprime s (s- -(2*t)) := by
    simpa [sub_eq_add_neg, add_comm] using hc'.neg_right.add_mul_left_right 1
  have hq : IsCoprime s (norm s (-(2*t))) := by
    rw [show norm s (-(2*t)) = (-(2*t))^2 + s*(s-2*t) by unfold norm; ring]
    exact hc'.pow_right.add_mul_left_right _
  have hq' := copNorm hc' (by omega)
  have h : s*((s- -(2*t))*norm s (-(2*t))) = z^5 := by
    rw [← he]; unfold C norm; ring
  obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hs.mul_right hq) odd5 h
  rw [← mul_assoc] at h
  obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (hq.mul_left hq') odd5 h
  have hr : (s- -(2*t))*(s*norm s (-(2*t))) = z^5 := by rw [← h]; ring
  obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hs.symm.mul_right hq') odd5 hr
  exact ⟨a,b,r,ha,hb,by omega⟩

private theorem even_of_four {m a : ℤ} (he : 4*m = a^5) : ∃ k : ℤ, m = 8*k^5 := by
  have hd : (2 : ℤ) ∣ a^5 := by rw [← he]; omega
  obtain ⟨k,rfl⟩ := Int.prime_two.dvd_of_dvd_pow hd
  exact ⟨k, by linarith only [he]⟩

theorem extractD {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : D s t = z^5) :
    ∃ a b r : ℤ, norm s t = b^5 ∧
      ((t % 2 = 1 ∧ t = a^5 ∧ t-s = 8*r^5) ∨ (t = 8*a^5 ∧ t-s = r^5)) := by
  have hd : IsCoprime t (t-s) := by
    simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
  have hdq : IsCoprime (t-s) (norm s t) := by
    simpa only [neg_sub] using (copNorm hc hn).neg_left
  have htq : IsCoprime t (norm s t) := by
    rw [show norm s t = s^2 + t*(s+t) by unfold norm; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have h4q : IsCoprime 4 (norm s t) := by
    have hodd : norm s t % 2 = 1 := by
      unfold norm
      rw [Int.add_emod, Int.add_emod (s^2) (s*t), Int.mul_emod s t, sq s, sq t, Int.mul_emod s s, Int.mul_emod t t, ho]
      rcases show t % 2 = 0 ∨ t % 2 = 1 by omega with he'|he' <;> rw [he'] <;> decide
    convert (copTwo hodd).symm.pow_left (m := 2) using 1; norm_num
  have h : 4*t*(t-s)*norm s t = z^5 := by rw [← he]; unfold D norm; ring
  obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right
    ((h4q.mul_left htq).mul_left hdq) odd5 h
  by_cases htp : t % 2 = 1
  · have h4 : IsCoprime t 4 := by convert (copTwo htp).pow_right (n := 2) using 1; norm_num
    have he' : t*(4*(t-s)*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_right hd).mul_right htq) odd5 he'
    have hr : 4*(t-s)*(t*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.symm.mul_left hd.symm).mul_right (h4q.mul_left hdq)) odd5 hr
    obtain ⟨k,hk⟩ := even_of_four hr'
    exact ⟨a,b,k,hb,.inl ⟨htp,ha,hk⟩⟩
  · have h4 : IsCoprime 4 (t-s) := by
      have hs : (t-s) % 2 = 1 := by omega
      convert (copTwo hs).symm.pow_left (m := 2) using 1; norm_num
    rw [mul_assoc] at h
    obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_left hd).mul_right (h4q.mul_left htq)) odd5 h
    have hr : (t-s)*(4*t*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_left hd).symm.mul_right hdq) odd5 hr
    obtain ⟨k,hk⟩ := even_of_four ha
    exact ⟨k,b,r,hb,.inr ⟨hk,hr'⟩⟩

end CD

end LargeFifteen
end

/- CDBounds -/
section
namespace LargeFifteen.CD

open FctCube9
open NumberField Algebra IsCyclotomicExtension IsCyclotomicExtension.Rat

/- For ω² + ω + 1 = 0, these are the first coordinate and the sum
of the coordinates of the fifth power of u + vω in the basis 1, ω. -/
def first5 {K : Type*} [CommRing K] (u v : K) :=
  u^5 - 10*u^3*v^2 + 10*u^2*v^3 - v^5

def total5 {K : Type*} [CommRing K] (u v : K) :=
  first5 u v + 5*u^4*v - 10*u^3*v^2 + 5*u*v^4 - v^5

section
variable {K : Type*} [CommRing K]

theorem fifth_expand (w : K) (hw : w^2+w+1=0) (u v : K) :
    (u+v*w)^5 = first5 u v + (total5 u v - first5 u v)*w := by
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h4 : w^4 = w := by linear_combination w*h3
  have h5 : w^5 = w^2 := by linear_combination w^2*h3
  unfold total5 first5
  linear_combination (10*u^3*v^2 + v^5)*hw + 10*u^2*v^3*h3 + 5*u*v^4*h4 + v^5*h5

private theorem fifth_unit (w : K) (hw : w^2+w+1=0) (e : K)
    (he : e=1 ∨ e= -1 ∨ e=w ∨ e= -w ∨ e=w^2 ∨ e= -w^2) :
    (e^5)^5=e := by
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h6 : w^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul,h3, one_pow]
  have he6 : e^6 = 1 := by
    rcases he with h|h|h|h|h|h <;> rw [h] <;>
      norm_num [show (w^2)^6 = 1 by rw [← pow_mul, mul_comm, pow_mul,h6,one_pow], h6]
  rw [← pow_mul, show 5 * 5 = 6 * 4 + 1 by decide, pow_succ, pow_mul, he6, one_pow, one_mul]

private theorem fifth_factors (w : K) (hw : w^2+w+1=0) (a r : K)
    (hc : IsCoprime a r) (h3 : IsCoprime r 3) :
    IsCoprime (a+(r-a)*w) (a+(r-a)*w^2) := by
  let x := a+(r-a)*w
  let y := a+(r-a)*w^2
  have he : x*y = 3*a^2-3*a*r+r^2 := by
    dsimp [x,y]
    linear_combination a*(r-a)*hw + (r-a)^2*(w-1)*hw
  have ht : IsCoprime a (r-a) := by
    simpa [sub_eq_add_neg] using hc.add_mul_left_right (-1)
  have hb : IsCoprime (x*y) (r-a) := by
    rw [he,show 3*a^2-3*a*r+r^2 = a^2+(r-a)*(r-2*a) by ring]
    exact ht.pow_left.add_mul_left_left _
  have hd : IsCoprime (x*y) 3 := by
    rw [he,show 3*a^2-3*a*r+r^2 = r^2+3*(a^2-a*r) by ring]
    exact h3.pow_left.add_mul_left_left _
  have hw' : (1+2*w)^2 = -3 := by linear_combination 4*hw
  have hd' := hd.neg_right.of_isCoprime_of_dvd_right
    (show 1+2*w ∣ -3 by rw [← hw']; exact dvd_pow_self _ (by decide : 2 ≠ 0))
  have h : IsCoprime x (x-y) := by
    rw [show x-y = (r-a)*(1+2*w) by dsimp [x,y]; linear_combination -(r-a)*hw]
    exact (hb.mul_right hd').of_mul_left_left
  have hxy : IsCoprime x (-y+x*1) := by simpa [sub_eq_add_neg,add_comm] using h
  simpa using hxy.of_add_mul_left_right.neg_right

end

private theorem fifth_generic {K : Type*} [CommRing K] [CharZero K] [IsDomain K]
    [IsPrincipalIdealRing K] (w : K) (hw : w^2+w+1=0)
    (hs : Function.Surjective (fun p : ℤ × ℤ => (p.1 : K)+(p.2 : K)*w))
    (hu : ∀ e : Kˣ, (e : K)=1 ∨ (e : K)= -1 ∨ (e : K)=w ∨
      (e : K)= -w ∨ (e : K)=w^2 ∨ (e : K)= -w^2)
    {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    ∃ u v : ℤ, A = first5 u v ∧ R = total5 u v := by
  have hc' : IsCoprime (A : K) R := by simpa using hc.map (Int.castRingHom K)
  have h3' : IsCoprime (R : K) 3 := by
    simpa using (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.map (Int.castRingHom K)
  have hq' : 3*(A:K)^2-3*(A:K)*R+(R:K)^2=(c:K)^5 := by
    simpa using congrArg (Int.castRingHom K) hq
  have hn : ((A:K)+(R-A:K)*w)*((A:K)+(R-A:K)*w^2)=(c:K)^5 := by
    linear_combination hq' + (A:K)*(R-A:K)*hw + (R-A:K)^2*(w-1)*hw
  obtain ⟨b,⟨e,he⟩⟩ := exists_associated_pow_of_mul_eq_pow' (fifth_factors w hw _ _ hc' h3') hn
  obtain ⟨⟨u,v⟩,heq⟩ := hs (b*(e:K)^5)
  change (u:K)+(v:K)*w=b*(e:K)^5 at heq
  have h := congrArg (fun x : K => x^5) heq
  rw [mul_pow,fifth_unit w hw _ (hu e),he,fifth_expand w hw] at h
  have hv : ((A,R-A) : ℤ × ℤ) = (first5 u v,total5 u v-first5 u v) := by
    apply eisenstein_coord_inj w hw
    dsimp only
    unfold total5 first5 at h ⊢
    push_cast
    exact h.symm
  rw [Prod.mk.injEq] at hv
  refine ⟨u,v,?_⟩
  omega

theorem fifth_param {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    ∃ u v : ℤ, A = first5 u v ∧ R = total5 u v := by
  let F := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ F := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField F := IsCyclotomicExtension.numberField {3} ℚ _
  let _ : IsPrincipalIdealRing (𝓞 F) := three_pid F
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ F
  let η := (IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit
  have hw : (η:𝓞 F)^2+(η:𝓞 F)+1=0 := Three.eta_sq_add_eta_add_one hζ
  have hs := eisenstein_surj_integral (η:𝓞 F) hw (isIntegralClosure_adjoin_singleton_of_prime hζ)
  have hu := eisenstein_units η (fun e => Three.Units.mem hζ e)
  exact fifth_generic (η:𝓞 F) hw hs hu hc h3 hq

private theorem fifth_mod (a : ℤ) (k : ZMod 25) :
    (k*(a : ZMod 25)^5)^5=k^4*(k*(a : ZMod 25)^5) := by
  have h : ∀ x : ZMod 25, (x^5)^5=x^5 := by decide +kernel
  rw [mul_pow,h]
  ring

private theorem table : ∀ u v : ZMod 25,
    let A := first5 u v
    let R := total5 u v
    (A^5=A → R^5=R → A=0 ∨ A=R) ∧
    (A^5=A → R^5=8^4*R → A=0 ∧ R=0) ∧
    (A^5=8^4*A → R^5=R → A=0) := by decide +kernel

private theorem fifth_mod_one {a x : ℤ} (h : x=a^5) :
    (x:ZMod 25)^5=x := by simpa [h] using fifth_mod a 1

private theorem fifth_mod_eight {a x : ℤ} (h : x=8*a^5) :
    (x:ZMod 25)^5=8^4*x := by simpa [h] using fifth_mod a 8

theorem test25 {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    let x := (A : ZMod 25)
    let y := (R : ZMod 25)
    (x^5=x → y^5=y → x=0 ∨ x=y) ∧
    (x^5=x → y^5=8^4*y → x=0 ∧ y=0) ∧
    (x^5=8^4*x → y^5=y → x=0) := by
  obtain ⟨u,v,hA,hR⟩ := fifth_param hc h3 hq
  have hA' : (A : ZMod 25) = first5 (u : ZMod 25) v := by
    rw [hA]; unfold first5; push_cast; rfl
  have hR' : (R : ZMod 25) = total5 (u : ZMod 25) v := by
    rw [hR]; unfold total5 first5; push_cast; rfl
  rw [hA',hR']
  exact table _ _

open FctCube9.Mordell

theorem restrictC {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : C s t = z^5) :
    (25:ℤ) ∣ s ∨ (25:ℤ) ∣ t := by
  obtain ⟨a,b,r,ha,hb,hr⟩ := extractC hc ho hn he
  have hc' : IsCoprime s (s+2*t) := by
    simpa [add_comm] using ((copTwo ho).mul_right hc).add_mul_left_right 1
  have hq : 3*s^2-3*s*(s+2*t)+(s+2*t)^2=b^5 := by rw [← hb]; unfold norm; ring
  rcases (test25 hc' (by omega) hq).1 (fifth_mod_one ha) (fifth_mod_one hr) with h|h
  · exact .inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h)
  · have h' : ((s-(s+2*t) : ℤ) : ZMod 25) = 0 := by rw [Int.cast_sub,sub_eq_zero]; exact h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h'
    right
    omega

theorem restrictD {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : D s t = z^5) :
    (50:ℤ) ∣ t := by
  obtain ⟨a,b,r,hb,h⟩ := extractD hc ho hn he
  have hc' : IsCoprime t (t-s) := by
    simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
  have hq : 3*t^2-3*t*(t-s)+(t-s)^2=b^5 := by rw [← hb]; unfold norm; ring
  have ht := test25 hc' (by omega) hq
  rcases h with ⟨_,ha,hr⟩|⟨ha,hr⟩
  · obtain ⟨h1,h2⟩ := ht.2.1 (fifth_mod_one ha) (fifth_mod_eight hr)
    have hd1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h1
    have hd2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h2
    have hunit := hc'.isUnit_of_dvd' hd1 hd2
    norm_num [Int.isUnit_iff] at hunit
  · have h1 := ht.2.2 (fifth_mod_eight ha) (fifth_mod_one hr)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h1
    omega

end LargeFifteen.CD

namespace LargeFifteen

open FctCube9.Mordell

theorem cd5 {s t z : ℤ} (hcand : CDCandidate s t z) :
    (C s t = z^5 ∧ (5:ℤ) ∣ s*t) ∨ (D s t = z^5 ∧ (10:ℤ) ∣ t) := by
  obtain ⟨hc,ho,hn,_,he|he⟩ := hcand
  · refine .inl ⟨he,?_⟩
    rcases CD.restrictC hc ho hn he with h|h
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  · have := CD.restrictD hc ho hn he
    exact .inr ⟨he,by omega⟩

namespace CD

/- The trace and norm of the negative of the square of ω times the
Eisenstein root are u−2v and u²−uv+v². Their fifth-power identity
allows the two branches to share a single rational curve condition. -/
theorem trace_fifth (u v : ℤ) :
    let r := u-2*v
    let n := u^2-u*v+v^2
    5*r*(r^2-2*n)^2 = 4*total5 u v + r^5 := by
  dsimp only [total5,first5]
  ring

def TraceBound : Prop := ∀ r n b : ℤ, r % 2 = 1 → b % 2 = 1 →
  5*r*(r^2-2*n)^2 = 4*b^5 + r^5 → b=r

theorem trace_collapse (h5 : TraceBound)
    {A R c b : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) (hr : R = b^5) (ho : R % 2 = 1) :
    A = 0 ∨ A = R := by
  obtain ⟨u,v,hA,hR⟩ := fifth_param hc h3 hq
  let r := u-2*v
  let n := u^2-u*v+v^2
  have he : 5*r*(r^2-2*n)^2 = 4*b^5 + r^5 := by
    rw [← hr,hR]
    exact trace_fifth u v
  have hd : r ∣ R := by
    refine ⟨u^4+7*u^3*v-6*u^2*v^2-2*u*v^3+v^4,?_⟩
    rw [hR]
    unfold total5 first5 r
    ring
  have hd' : b ∣ R := by rw [hr]; exact dvd_pow_self _ (by decide : 5 ≠ 0)
  have odd_of_dvd : ∀ k : ℤ, k ∣ R → k % 2 = 1 := by
    intro k hk
    by_contra H
    have := dvd_trans (by omega : (2:ℤ) ∣ k) hk
    omega
  have hro := odd_of_dvd r hd
  have hne : r ≠ 0 := by omega
  have heq := h5 r n b hro (odd_of_dvd b hd') he
  rw [heq] at he
  have hn : n ≠ 0 := by
    have hnr : r^2 ≤ 4*n := by dsimp only [r,n]; nlinarith [sq_nonneg u]
    nlinarith [sq_pos_of_ne_zero hne]
  have hprod : r*n*(n-r^2)=0 := by linarith only [he]
  have hnorm : n = r^2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hne hn))
  dsimp only [n,r] at hnorm
  have hv : v*(u-v)=0 := by linarith only [hnorm]
  rcases mul_eq_zero.mp hv with hv|hu
  · right
    rw [hA,hR,hv]
    unfold total5 first5
    ring
  · left
    rw [hA,sub_eq_zero.mp hu]
    unfold first5
    ring

end CD

theorem excludeCDTrace (h5 : CD.TraceBound)
    {s t z : ℤ} (hcand : CDCandidate s t z) : False := by
  obtain ⟨hc,ho,hn,hz,he|he⟩ := hcand
  · obtain ⟨_,b,r,_,hb,hr⟩ := CD.extractC hc ho hn he
    have hc' : IsCoprime s (s+2*t) := by
      simpa [add_comm] using ((CD.copTwo ho).mul_right hc).add_mul_left_right 1
    have hq : 3*s^2-3*s*(s+2*t)+(s+2*t)^2=b^5 := by
      rw [← hb]; unfold CD.norm; ring
    have h := CD.trace_collapse h5 hc' (by omega) hq hr (by omega)
    have ht : t = 0 := by omega
    subst t
    have hunit := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero s))
    have e : z^5 = (1:ℤ)^5 := by
      rw [← he]
      rcases hunit with rfl|rfl <;> norm_num [C]
    have := (show Odd (5 : ℕ) by decide).pow_injective e
    simp [this] at hz
  · have ht := CD.restrictD hc ho hn he
    obtain ⟨_,b,r,hb,⟨ht',_,_⟩|⟨_,hr⟩⟩ := CD.extractD hc ho hn he
    · omega
    have hc' : IsCoprime t (t-s) := by
      simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
    have hq : 3*t^2-3*t*(t-s)+(t-s)^2=b^5 := by
      rw [← hb]; unfold CD.norm; ring
    have h := CD.trace_collapse h5 hc' (by omega) hq hr (by omega)
    have h0 : t = 0 := by omega
    have ez : z^5 = 0 := by rw [← he,h0]; simp [D]
    have hz0 := eq_zero_of_pow_eq_zero ez
    simp [hz0] at hz

end LargeFifteen
end

/- CDLocal -/
section
namespace LargeFifteen.CD

def EvenRat (x : ℚ) : Prop :=
  ∃ a b : ℤ, b % 2 = 1 ∧ x = 2*a/b

def LocalBound : Prop :=
  ∀ X V : ℚ, EvenRat X → EvenRat V →
    V^2+(125+50*X+10*X^2)*V=X^5 → X=0

private theorem local_model {x y : ℚ} (he : 5*y^2 = 4*x^5+1) :
    let X := 5*x-5
    let V := (125*y-(125+50*X+10*X^2))/2
    V^2+(125+50*X+10*X^2)*V=X^5 := by
  dsimp only
  linear_combination 3125/4 * he

theorem reduce_local (hl : LocalBound) : TraceBound := by
  intro r n b hr hb he
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  obtain ⟨m,hm⟩ : ∃ m : ℤ, (r^2+4*m)^2 = (r^2-2*n)^2 := by
    have hr2 : r^2 % 2 = 1 := by rw [sq,Int.mul_emod,hr]; decide
    by_cases H : 2 ∣ n
    · obtain ⟨k,hk⟩ := H
      exact ⟨-k,by rw [hk]; ring⟩
    · obtain ⟨k,hk⟩ : 2 ∣ n-r^2 := by omega
      refine ⟨k,?_⟩
      rw [show r^2+4*k = -(r^2-2*n) by omega, neg_sq]
  rw [← hm] at he
  have e : 5*(r:ℚ)*(r^2+4*(m:ℚ))^2=4*(b:ℚ)^5+(r:ℚ)^5 := by exact_mod_cast he
  let x := (b:ℚ)/r
  let y := ((r:ℚ)^2+4*m)/r^2
  let X := 5*x-5
  let V := (125*y-(125+50*X+10*X^2))/2
  have hxy : 5*y^2 = 4*x^5+1 := by
    unfold x y
    field_simp
    linear_combination e
  obtain ⟨d,hd⟩ : (2:ℤ) ∣ 5*b-5*r := by omega
  have hd' : 5*(b:ℚ)-5*r=2*d := by exact_mod_cast hd
  have hX : X = 2*d/r := by
    unfold X x
    field_simp
    linear_combination hd'
  have hV : EvenRat V := by
    refine ⟨125*m-25*d*r-10*d^2,r^2,?_,?_⟩
    · rw [sq,Int.mul_emod,hr]; decide
    · unfold V y
      rw [hX]
      push_cast
      field_simp
      ring
  have h0 := hl X V ⟨d,r,hr,hX⟩ hV (local_model hxy)
  have e' : x = 1 := by unfold X at h0; linarith
  exact_mod_cast (div_eq_one_iff_eq hr').mp e'

end LargeFifteen.CD

namespace LargeFifteen

theorem excludeCDLocal (h : CD.LocalBound)
    {s t z : ℤ} (hcand : CDCandidate s t z) : False :=
  excludeCDTrace (CD.reduce_local h) hcand

end LargeFifteen
end

/- CDPadic -/
section
namespace LargeFifteen.CD

open Polynomial

def Div2 (n : ℕ) (x : ℚ) : Prop := x = 0 ∨ (n:ℤ) ≤ padicValRat 2 x

def PD (n : ℕ) (p : ℚ[X]) : Prop := ∀ k, Div2 n (p.coeff k)

def Good (U V : ℚ[X]) : Prop :=
  U.Monic ∧ U.natDegree = 2 ∧ PD 1 (U-X^2) ∧ PD 1 V

def Step (U L G H D : ℚ[X]) : Prop :=
  H.Monic ∧ H.natDegree=2 ∧ PD 1 (H-X^2) ∧ L.natDegree ≤ 3 ∧ PD 1 L ∧
  G.natDegree ≤ 1 ∧ PD 1 (G-X) ∧ G.coeff 1=1 ∧ L.coeff 0=125*G.coeff 0 ∧
  D.natDegree ≤ 2 ∧ PD 1 (D-1) ∧ X*D=A*G-L ∧ U*H^2=X^4*G^2+L*D

namespace Div2

variable {x y : ℚ} {m n : ℕ}

theorem zero (n : ℕ) : Div2 n 0 := .inl rfl

theorem one : Div2 0 1 := .inr (by simp)

theorem int (a : ℤ) : Div2 0 a := .inr (by simp)

theorem nat (a : ℕ) : Div2 0 a := .inr (by simp)

theorem two : Div2 1 2 := by
  right
  simpa using (padicValRat.self (by decide : 1 < 2)).ge

theorem weaken (hx : Div2 n x) (h : m ≤ n) : Div2 m x :=
  hx.imp_right (fun hh => le_trans (Int.ofNat_le.mpr h) hh)

theorem integral (hx : Div2 n x) : Div2 0 x := hx.weaken (Nat.zero_le _)

theorem neg (hx : Div2 n x) : Div2 n (-x) := by simpa [Div2] using hx

theorem add (hx : Div2 n x) (hy : Div2 n y) : Div2 n (x+y) := by
  rcases hx with hx|hx
  · simpa [hx] using hy
  rcases hy with hy|hy
  · simpa [hy] using (show Div2 n x from .inr hx)
  by_cases he : x+y=0
  · exact .inl he
  exact .inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add he))

theorem sub (hx : Div2 n x) (hy : Div2 n y) : Div2 n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Div2 m x) (hy : Div2 n y) : Div2 (m+n) (x*y) := by
  by_cases hx' : x = 0
  · exact .inl (by rw [hx',zero_mul])
  by_cases hy' : y = 0
  · exact .inl (by rw [hy',mul_zero])
  right
  rw [padicValRat.mul hx' hy', Nat.cast_add]
  exact add_le_add (Or.resolve_left hx hx') (Or.resolve_left hy hy')

theorem left (hx : Div2 n x) (hy : Div2 0 y) : Div2 n (x*y) :=
  hx.mul hy

theorem right (hx : Div2 0 x) (hy : Div2 n y) : Div2 n (x*y) := by
  rw [mul_comm]
  exact hy.left hx

theorem odd (h : Div2 1 (x-1)) : x ≠ 0 ∧ Div2 0 x⁻¹ := by
  have hi : Div2 0 x := by simpa using h.integral.add one
  have hx : ¬ Div2 1 x := by
    intro hh
    have hx' : Div2 1 1 := by simpa using hh.sub h
    simp [Div2] at hx'
  have h0 : x ≠ 0 := fun e => hx (.inl e)
  have ht : padicValRat 2 x < 1 := by
    by_contra! hf
    exact hx (.inr (by simpa using hf))
  exact ⟨h0,.inr (by rw [padicValRat.inv]; omega)⟩

theorem even {x : ℚ} (h : EvenRat x) : Div2 1 x := by
  obtain ⟨a,b,hb,rfl⟩ := h
  rw [div_eq_mul_inv]
  have he : padicValInt 2 b = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
  exact (two.left (int a)).left (.inr (by rw [padicValRat.inv,padicValRat.of_int,he]; norm_num))

theorem all_eq_zero (h : ∀ n : ℕ, Div2 (n+1) x) : x=0 := by
  by_contra hx
  have H := Or.resolve_left (h (padicValRat 2 x).toNat) hx
  omega

end Div2

namespace PD

variable {p q : ℚ[X]} {x : ℚ} {m n : ℕ}

theorem zero (n : ℕ) : PD n 0 := by intro k; rw [coeff_zero]; exact Div2.zero _

theorem const (hx : Div2 n x) : PD n (C x) := by
  intro k
  rw [coeff_C]
  split
  · exact hx
  · exact Div2.zero _

theorem one : PD 0 1 := by simpa using const Div2.one

theorem xp (d : ℕ) : PD 0 (X^d) := by
  intro k
  rw [coeff_X_pow]
  split
  · exact Div2.one
  · exact Div2.zero _

theorem var : PD 0 X := by simpa using xp 1

theorem weaken (hp : PD n p) (h : m ≤ n) : PD m p := fun i => (hp i).weaken h

theorem integral (hp : PD n p) : PD 0 p := hp.weaken (Nat.zero_le _)

theorem neg (hp : PD n p) : PD n (-p) := by intro i; rw [coeff_neg]; exact (hp i).neg

theorem add (hp : PD n p) (hq : PD n q) : PD n (p+q) := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

theorem sub (hp : PD n p) (hq : PD n q) : PD n (p-q) := by
  intro i
  rw [coeff_sub]
  exact (hp i).sub (hq i)

theorem mul (hp : PD m p) (hq : PD n q) : PD (m+n) (p*q) := by
  intro i
  rw [coeff_mul]
  suffices ∀ s : Finset (ℕ × ℕ), Div2 (m+n) (∑ a ∈ s, p.coeff a.1 * q.coeff a.2) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Div2.zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hp _).mul (hq _)).add ih

theorem left (hp : PD n p) (hq : PD 0 q) : PD n (p*q) :=
  hp.mul hq

theorem right (hp : PD 0 p) (hq : PD n q) : PD n (p*q) := by
  rw [mul_comm]
  exact hq.left hp

end PD

end LargeFifteen.CD
end
