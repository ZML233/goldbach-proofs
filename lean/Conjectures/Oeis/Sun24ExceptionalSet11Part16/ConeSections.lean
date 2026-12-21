import Conjectures.Oeis.Sun24ExceptionalSet11Part16.ConeBase

/-!
# Plane sections of the quartic cone

By homogeneity a nonzero common linear value gives an equality of two
univariate polynomials. A pair of affine invariants bounds the number of
matches for every regular chart. Summing over a pencil of planes gives
the constant term. Character orthogonality then gives the local bounds.

Proof by allezgavin with Codex (GPT-6.3-Astra).
-/

section KQuartPart

/-!
A separated-variables criterion. For a monic quartic with nonzero linear
term after translating to eliminate the cubic term, a nontrivial
factorization against a polynomial of degree at most four can only come
from an affine change of variable. All statements are over the indicated
field, so they can also be applied over its algebraic closure.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace S24Cone
section Basic

variable {R : Type} [CommRing R]

def four (a b c d e : R) : R[X] :=
  C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e

def invT (a b c : R) := 8*a*c-3*b^2
def invV (a b c d : R) := 8*a^2*d-4*a*b*c+b^3

variable (a b c d e : R)

lemma four_eval (x : R) : (four a b c d e).eval x =
    a*x^4 + b*x^3 + c*x^2 + d*x + e := by simp [four]

lemma four_map {S : Type} [CommRing S] (f : R →+* S) :
    (four a b c d e).map f = four (f a) (f b) (f c) (f d) (f e) := by
  simp [four]

lemma four_coeff0 : (four a b c d e).coeff 0 = e := by simp [four]
lemma four_coeff1 : (four a b c d e).coeff 1 = d := by
  simp [four, coeff_C_mul, coeff_X_pow, coeff_C]
lemma four_coeff2 : (four a b c d e).coeff 2 = c := by
  simp [four, coeff_C_mul, coeff_X_pow]
lemma four_coeff3 : (four a b c d e).coeff 3 = b := by
  simp [four, coeff_C_mul, coeff_X_pow]
lemma four_coeff4 : (four a b c d e).coeff 4 = a := by
  simp [four, coeff_C_mul, coeff_X_pow]

lemma four_le : (four a b c d e).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [four, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ 4 by omega]

lemma four_deg (ha : a ≠ 0) : (four a b c d e).natDegree = 4 :=
  natDegree_eq_of_le_of_coeff_ne_zero (four_le ..) (by rw [four_coeff4]; exact ha)

lemma four_monic : (four 1 b c d e).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 4 (four_le ..) (four_coeff4 ..)

lemma four_eq {a' b' c' d' e' : R}
    (h : four a b c d e = four a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← four_coeff4 a b c d e, h, four_coeff4]
  · rw [← four_coeff3 a b c d e, h, four_coeff3]
  · rw [← four_coeff2 a b c d e, h, four_coeff2]
  · rw [← four_coeff1 a b c d e, h, four_coeff1]
  · rw [← four_coeff0 a b c d e, h, four_coeff0]

private lemma two_form {f : R[X]} (hm : f.Monic) (hf : f.natDegree = 2) :
    f = X^2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have h2 := hm.coeff_natDegree
  rw [hf] at h2
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hf]
  rw [sum_range_succ, sum_range_succ, sum_range_one, h2, C_1]
  ring

private lemma two_mul :
    (X^2 + C a * X + C b) * (X^2 + C c * X + C d) =
      four 1 (a+c) (a*c+b+d) (a*d+b*c) (b*d) := by
  simp only [four, map_one, map_add, map_mul]
  ring

lemma affine_change (t s : R) :
    (four a b c d e).comp (C t * X + C s) =
    four (a*t^4) ((4*a*s+b)*t^3) ((6*a*s^2+3*b*s+c)*t^2)
      ((4*a*s^3+3*b*s^2+2*c*s+d)*t) (a*s^4+b*s^3+c*s^2+d*s+e) := by
  simp only [four, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_add, map_mul,
    map_pow, map_ofNat]
  ring

end Basic

section Split
variable {K : Type} [Field K]

private lemma constant_product {p q : K[X]} {t : K}
    (h : p*q = C t) (ht : t ≠ 0) :
    p = C (p.eval 0) ∧ q = C (q.eval 0) := by
  have hn : p*q ≠ 0 := h ▸ (C_ne_zero.mpr ht)
  have d := congrArg Polynomial.natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), natDegree_C] at d
  have hp := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  have hq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  rw [hp, hq, eval_C, eval_C]
  exact ⟨rfl, rfl⟩

private lemma no_quadratic (h2 : (2 : K) ≠ 0) (u v w z : K) (Q a b c d : K[X])
    (hw : invV 1 u v w ≠ 0) (hQ : 0 < Q.natDegree)
    (e1 : a+c = C u) (e2 : a*c+b+d = C v) (e3 : a*d+b*c = C w)
    (e4 : b*d = C z - Q) : False := by
  have mv : (a-c)*(a^2-4*b-c^2+4*d) = C (invV 1 u v w) := by
    simp only [invV, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, ← e1, ← e2, ← e3]
    ring
  obtain ⟨hx,hy⟩ := constant_product mv hw
  have h2' : (2 : K[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h2
  have e1' := congrArg (fun r : K[X] => C (r.eval 0)) e1
  have e2' := congrArg (fun r : K[X] => C (r.eval 0)) e2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_C, map_ofNat, map_add,
    map_sub, map_mul, map_pow] at hx hy e1' e2'
  have ha : a = C (a.eval 0) := by
    apply mul_left_cancel₀ h2'
    linear_combination e1 - e1' + hx
  have hc : c = C (c.eval 0) := by
    linear_combination e1 - e1' - ha
  rw [ha,hc] at e2 hy
  simp only [eval_C] at hy
  have h8 : (8 : K[X]) ≠ 0 := by
    rw [show (8:K[X]) = 2^3 by ring]
    exact pow_ne_zero _ h2'
  have hb : b = C (b.eval 0) := by
    apply mul_left_cancel₀ h8
    linear_combination 4*e2 - 4*e2' - hy
  have hd : d = C (d.eval 0) := by
    linear_combination e2 - e2' - hb
  have eq : Q = C (z - b.eval 0 * d.eval 0) := by
    rw [map_sub, map_mul, ← hb, ← hd, e4]
    ring
  rw [eq, natDegree_C] at hQ
  omega

end Split


section Reduce

variable {K : Type} [Field K]

lemma affine_of_split (h2 : (2 : K) ≠ 0) {u v w z : K} {Q : K[X]}
    (hw : invV 1 u v w ≠ 0) (hd : 0 < Q.natDegree) (hu : Q.natDegree ≤ 4)
    (hs : ¬ Irreducible ((four 1 u v w z).map C - C Q)) :
    ∃ t s : K, t ≠ 0 ∧ (four 1 u v w z).comp (C t * X + C s) = Q := by
  have heq : (four 1 u v w z).map C - C Q =
      four 1 (C u) (C v) (C w) (C z-Q) := by
    rw [four_map]
    simp only [four, map_one, map_sub]
    ring
  rw [heq, (four_monic ..).irreducible_iff_natDegree'] at hs
  have h4 := four_deg 1 (C u) (C v) (C w) (C z-Q) one_ne_zero
  have hne : four 1 (C u) (C v) (C w) (C z-Q) ≠ 1 := by
    intro e
    rw [e, natDegree_one] at h4
    omega
  rw [and_iff_right hne] at hs
  push Not at hs
  obtain ⟨f,g,hf,hg,hfg,hg'⟩ := hs
  rw [mem_Ioc,h4] at hg'
  have de := h4
  rw [← hfg,hf.natDegree_mul hg] at de
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with dg|dg
  · let H := -g.coeff 0
    have hx : eval H g = 0 := by
      conv_lhs => arg 2; rw [hg.eq_X_add_C dg]
      simp [H]
    have eq := congrArg (eval H) hfg
    simp only [eval_mul, hx, mul_zero, four_eval, one_mul] at eq
    have ec : (four 1 u v w z).comp H = Q := by
      simp only [four, add_comp, mul_comp, pow_comp, X_comp, C_comp, map_one, one_mul]
      linear_combination -eq
    have dc := congrArg Polynomial.natDegree ec
    rw [natDegree_comp, four_deg _ _ _ _ _ one_ne_zero] at dc
    have dH : H.natDegree = 1 := by omega
    have dH' : H.degree = 1 := by
      rw [degree_eq_natDegree (by intro e; rw [e,natDegree_zero] at dH; omega), dH]
      rfl
    refine ⟨H.leadingCoeff,H.coeff 0, leadingCoeff_ne_zero.mpr ?_, ?_⟩
    · intro e
      rw [e,natDegree_zero] at dH
      omega
    · rwa [← eq_X_add_C_of_degree_eq_one dH']
  have df : f.natDegree = 2 := by omega
  rw [two_form hf df, two_form hg dg, two_mul] at hfg
  obtain ⟨-,h1,h2',h3,h4'⟩ := four_eq _ _ _ _ _ hfg
  exact (no_quadratic h2 u v w z Q _ _ _ _ hw hd h1 h2' h3 h4').elim

end Reduce

end S24Cone
end

end KQuartPart

section KChartPart

/-!
Two affine invariants control the exceptional sections. The cubic and
quadratic covariants have weights 9 and 6 under changes of variable.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace S24Cone

structure Block (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K

namespace Block
variable {K : Type} [Field K]

def pol (F : Block K) := four F.a F.b F.c F.d F.e
def T (F : Block K) := invT F.a F.b F.c
def V (F : Block K) := invV F.a F.b F.c F.d
def Regular (F : Block K) := F.a ≠ 0 ∧ F.V ≠ 0
def Related (F G : Block K) : Prop :=
  F.Regular ∧ G.Regular ∧
  F.T^3 * G.V^2 = G.T^3 * F.V^2 ∧ F.a^9 * G.V^4 = G.a^9 * F.V^4

lemma Related.symm {F G : Block K} (h : F.Related G) : G.Related F :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

def act (F : Block K) (t s : K) : Block K :=
  ⟨F.a*t^4, (4*F.a*s+F.b)*t^3, (6*F.a*s^2+3*F.b*s+F.c)*t^2,
    (4*F.a*s^3+3*F.b*s^2+2*F.c*s+F.d)*t,
    F.a*s^4+F.b*s^3+F.c*s^2+F.d*s+F.e⟩

lemma act_pol (F : Block K) (t s : K) :
    F.pol.comp (C t * X + C s) = (F.act t s).pol := affine_change ..

lemma act_T (F : Block K) (t s : K) : (F.act t s).T = F.T * t^6 := by
  simp only [T, invT, act]
  ring

lemma act_V (F : Block K) (t s : K) : (F.act t s).V = F.V * t^9 := by
  simp only [V, invV, act]
  ring

lemma injective_pol : Function.Injective (pol (K := K)) := by
  rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := four_eq a b c d e (a':=a') (b':=b') (c':=c') (d':=d') (e':=e') h
  rfl

lemma related_of_comp {F G : Block K} {t s : K} (hF : F.Regular) (ht : t ≠ 0)
    (h : F.pol.comp (C t * X + C s) = G.pol) : F.Related G := by
  rw [act_pol] at h
  rw [← injective_pol h]
  have ha : (F.act t s).a = F.a * t^4 := rfl
  refine ⟨hF, ⟨mul_ne_zero hF.1 (pow_ne_zero _ ht), ?_⟩, ?_, ?_⟩
  · rw [act_V]
    exact mul_ne_zero hF.2 (pow_ne_zero _ ht)
  · rw [act_V,act_T]
    ring
  · rw [ha, act_V]
    ring

variable {L : Type} [Field L] (f : K →+* L)

def change (F : Block K) : Block L := ⟨f F.a, f F.b, f F.c, f F.d, f F.e⟩

lemma change_pol (F : Block K) : (F.change f).pol = F.pol.map f :=
  (four_map ..).symm

lemma change_T (F : Block K) : (F.change f).T = f F.T := by
  simp [change,T,invT,map_ofNat]

lemma change_V (F : Block K) : (F.change f).V = f F.V := by
  simp [change,V,invV,map_ofNat]

lemma change_regular (F : Block K) : (F.change f).Regular ↔ F.Regular := by
  simp only [Regular,change_V,show (F.change f).a = f F.a from rfl,map_ne_zero_iff f f.injective]

lemma change_related (F G : Block K) : (F.change f).Related (G.change f) ↔ F.Related G := by
  simp only [Related,change_regular,change_T,change_V,show (F.change f).a = f F.a from rfl,
    show (G.change f).a = f G.a from rfl,← map_pow,← map_mul,f.injective.eq_iff]

def scale (F : Block K) (s : K) : K[X] := C s * F.pol

lemma scale_one (F : Block K) (h : F.a ≠ 0) :
    F.scale F.a⁻¹ = four 1 (F.a⁻¹*F.b) (F.a⁻¹*F.c) (F.a⁻¹*F.d) (F.a⁻¹*F.e) := by
  simp only [scale,pol,four,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ h]

lemma scale_monic (F : Block K) (h : F.a ≠ 0) : (F.scale F.a⁻¹).Monic := by
  rw [scale_one F h]
  apply four_monic

lemma scale_deg (F : Block K) (h : F.a ≠ 0) : (F.scale F.a⁻¹).natDegree = 4 := by
  rw [scale_one F h]
  exact four_deg _ _ _ _ _ one_ne_zero

lemma scale_deg' (F : Block K) {s : K} (hs : s ≠ 0) :
    (F.scale s).natDegree = F.pol.natDegree := by
  simp only [scale,natDegree_C_mul hs]

lemma change_scale (F : Block K) (s : K) :
    (F.scale s).map f = (F.change f).scale (f s) := by
  rw [scale,Polynomial.map_mul,Polynomial.map_C,← change_pol,scale]

lemma scale_v (F : Block K) (h : F.Regular) :
    invV 1 (F.a⁻¹*F.b) (F.a⁻¹*F.c) (F.a⁻¹*F.d) ≠ 0 := by
  have ha := h.1
  have e : invV 1 (F.a⁻¹*F.b) (F.a⁻¹*F.c) (F.a⁻¹*F.d) = F.a⁻¹^3 * F.V := by
    simp only [invV,V]
    field_simp
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) h.2


lemma separated (h2 : (2 : K) ≠ 0) {F G : Block K}
    (hf : F.Regular) (hg : 0 < G.pol.natDegree)
    (hn : ¬ F.Related G) :
    Irreducible ((F.scale F.a⁻¹).map C - C (G.scale F.a⁻¹)) := by
  by_contra hs
  rw [scale_one F hf.1] at hs
  have ha := inv_ne_zero hf.1
  obtain ⟨t,s,ht,he⟩ := affine_of_split h2 (F.scale_v hf)
    ((G.scale_deg' ha).symm ▸ hg) ((G.scale_deg' ha).symm ▸ show G.pol.natDegree ≤ 4 from four_le ..) hs
  rw [← scale_one F hf.1,scale,scale,mul_comp,C_comp] at he
  exact hn (related_of_comp hf ht (mul_left_cancel₀ (C_ne_zero.mpr ha) he))

lemma separated_over (h2 : (2 : K) ≠ 0) {F G : Block K}
    (hf : F.Regular) (hg : 0 < G.pol.natDegree)
    (hn : ¬ F.Related G) :
    Irreducible (((F.scale F.a⁻¹).map f).map C - C ((G.scale F.a⁻¹).map f)) := by
  rw [change_scale,change_scale,map_inv₀]
  have h2' : (2 : L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff f f.injective).mpr h2
  have hd : 0 < (G.change f).pol.natDegree := by
    rw [change_pol,natDegree_map_eq_of_injective f.injective]
    exact hg
  exact separated h2' ((change_regular f F).mpr hf) hd (mt (change_related f F G).mp hn)

end Block

end S24Cone
end

end KChartPart

section KLocusPart

/-! Sections of the cone in the chart where the value of a linear form is one. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace S24Cone
section Param
variable {K : Type} [Field K]

def F₀ (x : K × K) := form x.1 x.2
def lin (h x : K × K) := h.1 * x.1 + h.2 * x.2
def parametr (h : K × K) (z t : K) : K × K :=
  if h.2 = 0 then (z / h.1,t) else (t,z / h.2 - h.1 / h.2 * t)
def readOff (h x : K × K) : K := if h.2 = 0 then x.2 else x.1

lemma readOff_parametr (h : K × K) (z t : K) :
    readOff h (parametr h z t) = t := by
  unfold readOff parametr
  split <;> rfl

lemma lin_parametr {h : K × K} (hh : h ≠ 0) (z t : K) :
    lin h (parametr h z t) = z := by
  unfold lin parametr
  split
  next h0 =>
    have h1 : h.1 ≠ 0 := by
      intro he
      exact hh (Prod.ext he h0)
    simp [h0]
    field_simp
  next h0 =>
    dsimp
    field_simp
    ring

lemma parametr_readOff {h : K × K} (hh : h ≠ 0) (x : K × K) :
    parametr h (lin h x) (readOff h x) = x := by
  unfold readOff parametr lin
  split
  next h0 =>
    have h1 : h.1 ≠ 0 := by
      intro he
      exact hh (Prod.ext he h0)
    simp [h0,h1]
  next h0 =>
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring

def lead (r : K) := r^4 - 2*r^2 + 577
def cubicInv (r : K) := 18432 * r * (r^4 - 577)
def quadInv (r : K) := -16 * (r^4 - 1730*r^2 + 577)
def tilted (r s : K) : Block K :=
  ⟨lead r, 4*r*(1-r^2)*s, (6*r^2-2)*s^2, -4*r*s^3, s^4⟩
def chart (h : K × K) : Block K :=
  if h.2 = 0 then ⟨1,0,-2*(1/h.1)^2,0,577*(1/h.1)^4⟩
  else tilted (h.1/h.2) (1/h.2)

lemma tilted_T (r s : K) : (tilted r s).T = quadInv r * s^2 := by
  simp only [tilted, Block.T, invT, quadInv, lead]
  ring

lemma tilted_V (r s : K) : (tilted r s).V = cubicInv r * s^3 := by
  simp only [tilted, Block.V, invV, cubicInv, lead]
  ring

lemma parametr_eval (h : K × K) (t : K) :
    F₀ (parametr h 1 t) = (chart h).pol.eval t := by
  unfold F₀ form parametr chart Block.pol
  rw [four_eval]
  split <;> simp only [tilted,lead] <;> ring

lemma parametr_origin (h : K × K) (t : K) :
    F₀ (parametr h 0 t) = (chart h).a * t^4 := by
  unfold F₀ form parametr chart
  split <;> simp only [tilted, lead, zero_div] <;> ring

lemma chart_positive (h : K × K) (h2 : (2 : K) ≠ 0) (h577 : (577 : K) ≠ 0) :
    0 < (chart h).pol.natDegree := by
  unfold chart
  split
  · rw [Block.pol, four_deg _ _ _ _ _ one_ne_zero]
    decide
  next hs =>
    by_cases h0 : h.1/h.2 = 0
    · rw [h0,Block.pol, four_deg]
      · decide
      · simpa [tilted,lead] using h577
    · have h4 : (4 : K) ≠ 0 := by
        rw [show (4:K) = 2^2 by ring]
        exact pow_ne_zero _ h2
      apply le_natDegree_of_ne_zero (n := 1)
      rw [Block.pol,four_coeff1]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) h0)
        (pow_ne_zero _ (div_ne_zero one_ne_zero hs))

lemma chart_regular_iff {h : K × K} :
    (chart h).Regular ↔ h.2 ≠ 0 ∧ lead (h.1/h.2) ≠ 0 ∧ cubicInv (h.1/h.2) ≠ 0 := by
  by_cases hz : h.2 = 0
  · simp [chart,hz,Block.Regular,Block.V,invV]
  have he : chart h = tilted (h.1/h.2) (1/h.2) := by simp [chart,hz]
  rw [he, Block.Regular, tilted_V]
  simp [hz,tilted]

end Param

section Dirs
variable {K : Type} [Field K]

/-- A nonzero univariate equation cuts out a bounded set even in finite fields. -/
lemma small_roots (p : K[X]) {d : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ d) :
    ∃ s : Finset K, s.card ≤ d ∧ ∀ x : K, p.eval x = 0 → x ∈ s := by
  classical
  refine ⟨p.roots.toFinset, ?_, fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)⟩
  exact (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hd)

lemma bad_slopes (h184 : (18432 : K) ≠ 0) :
    ∃ s : Finset K, s.card ≤ 9 ∧ ∀ r, lead r = 0 ∨ cubicInv r = 0 → r ∈ s := by
  let g : K[X] := four 1 0 (-2) 0 577
  let h : K[X] := X^4 - C (577 : K)
  have hg : g.natDegree = 4 := four_deg _ _ _ _ _ one_ne_zero
  have hh : h.natDegree = 4 := by
    rw [show h = X^4 + C (-(577 : K)) by simp [h,sub_eq_add_neg],natDegree_X_pow_add_C]
  have hp : (g * (X*h)).natDegree = 9 := by
    have h1 : g ≠ 0 := fun e => by rw [e,natDegree_zero] at hg; omega
    have h2 : h ≠ 0 := fun e => by rw [e,natDegree_zero] at hh; omega
    rw [natDegree_mul h1 (mul_ne_zero X_ne_zero h2),natDegree_mul X_ne_zero h2,hg,hh,natDegree_X]
  obtain ⟨s,hs,he⟩ := small_roots (g * (X*h)) (by intro e; rw [e,natDegree_zero] at hp; omega) hp.le
  refine ⟨s,hs, fun r hr => he r ?_⟩
  rw [eval_mul,mul_eq_zero]
  rcases hr with hl|hv
  · left
    rw [show g = four 1 0 (-2) 0 577 from rfl,four_eval]
    unfold lead at hl
    linear_combination hl
  right
  unfold cubicInv at hv
  rw [mul_assoc] at hv
  simpa [h] using (mul_eq_zero.mp hv).resolve_left h184

end Dirs


section Coord
variable {K : Type} [Field K]
lemma bad_seconds (h184 : (18432 : K) ≠ 0) {a : K} (ha : a ≠ 0) :
    ∃ s : Finset K, s.card ≤ 10 ∧ ∀ b : K, ¬ (chart (a,b)).Regular → b ∈ s := by
  classical
  obtain ⟨d, hd, he⟩ := bad_slopes h184
  refine ⟨insert 0 (d.image (fun r => a/r)), ?_, ?_⟩
  · exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans hd) 1)
  intro b hb
  by_cases h0 : b = 0
  · exact mem_insert.mpr (Or.inl h0)
  have hbad : lead (a/b) = 0 ∨ cubicInv (a/b) = 0 := by
    rw [chart_regular_iff] at hb
    dsimp only at hb
    tauto
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨a/b,he _ hbad,by field_simp⟩))

lemma bad_firsts (h184 : (18432 : K) ≠ 0) :
    ∃ s : Finset K, s.card ≤ 9 ∧ ∀ a : K, ¬ (chart (a,1)).Regular → a ∈ s := by
  obtain ⟨d, hd, he⟩ := bad_slopes h184
  refine ⟨d,hd, fun a ha => he _ ?_⟩
  simp only [chart_regular_iff, one_ne_zero, ne_eq, not_false_eq_true, true_and, div_one] at ha
  tauto

end Coord

end S24Cone
end

end KLocusPart

section KExceptionsPart

/-! The affine invariants leave at most twelve directions and twelve scales per direction. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace S24Cone
section Bound
variable {K : Type} [Field K]

private lemma slope_roots (h2 : (2 : K) ≠ 0) (h577 : (577 : K) ≠ 0)
    (F : Block K) (hf : F.Regular) :
    ∃ s : Finset K, s.card ≤ 12 ∧ ∀ r,
      F.T^3 * cubicInv r ^ 2 = quadInv r ^ 3 * F.V^2 → r ∈ s := by
  let t : K[X] := C (-16) * (X^4 - C 1730 * X^2 + C 577)
  let v : K[X] := C 18432 * X * (X^4 - C 577)
  let q := t^3 * C (F.V^2) - C (F.T^3) * v^2
  have hn : q ≠ 0 := by
    intro he
    have h16 : (16:K) ≠ 0 := by
      rw [show (16 : K) = 2^4 by ring]
      exact pow_ne_zero _ h2
    have hz := congrArg (Polynomial.eval 0) he
    simp [q,v,t,h16,h577,hf.2] at hz
  have hd : q.natDegree ≤ 12 := by
    unfold q t v
    compute_degree!
  obtain ⟨s,hs,h⟩ := small_roots q hn hd
  refine ⟨s,hs,fun r hr => h r ?_⟩
  simp only [q,t,v,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  exact sub_eq_zero.mpr hr.symm

private lemma scale_roots (F : Block K) (hf : F.Regular) (r : K) :
    ∃ l : Finset K, l.card ≤ 12 ∧ ∀ s, cubicInv r ≠ 0 →
      F.a^9 * (cubicInv r * s^3)^4 = lead r ^9 * F.V^4 → s ∈ l := by
  by_cases h : cubicInv r = 0
  · exact ⟨∅,by simp,fun _ h' => (h' h).elim⟩
  let d := (lead r ^9 * F.V^4)/(F.a^9 * cubicInv r ^4)
  let q : K[X] := X ^ 12 + C (-d)
  have hd : q.natDegree = 12 := natDegree_X_pow_add_C
  have hq : q ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  obtain ⟨s,hs,he⟩ := small_roots q hq hd.le
  refine ⟨s,hs,fun u _ hu => he u ?_⟩
  simp only [q,eval_add,eval_pow,eval_C,eval_X,← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hf.1) (pow_ne_zero _ h))).mpr
  linear_combination hu

lemma related_charts (h2 : (2 : K) ≠ 0) (h577 : (577 : K) ≠ 0)
    (F : Block K) :
    ∃ s : Finset (K × K), s.card ≤ 144 ∧ ∀ h, F.Related (chart h) → h ∈ s := by
  classical
  by_cases hf : F.Regular
  case neg => exact ⟨∅,by simp,fun _ h => (hf h.1).elim⟩
  obtain ⟨d,hd,he⟩ := slope_roots h2 h577 F hf
  choose L hL hE using scale_roots F hf
  let S (r : K) := (L r).image (fun s => (r/s,1/s))
  refine ⟨d.biUnion S, ?_, ?_⟩
  · calc
      _ ≤ ∑ r ∈ d, (S r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ d, 12 := sum_le_sum fun r _ => card_image_le.trans (hL r)
      _ = d.card * 12 := by simp
      _ ≤ 144 := by omega
  intro h hr
  obtain ⟨-,hg,ht,hv⟩ := hr
  obtain ⟨hy,-,hk⟩ := chart_regular_iff.mp hg
  let r := h.1/h.2
  let s := 1/h.2
  have e : chart h = tilted r s := by simp [chart,r,s,hy]
  rw [e,tilted_T,tilted_V] at ht
  rw [e,tilted_V] at hv
  have hs : s ≠ 0 := div_ne_zero one_ne_zero hy
  refine mem_biUnion.mpr ⟨r,he r ?_,mem_image.mpr ⟨s,hE r s hk hv,?_⟩⟩
  · apply mul_right_cancel₀ (pow_ne_zero 6 hs)
    linear_combination ht
  · apply Prod.ext <;> dsimp [r,s] <;> field_simp

end Bound
end S24Cone
end

end KExceptionsPart

section KSparsePart

/-! Exceptional frequencies in triangular form, with two controlled coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace S24Cone

def front {K : Type} (v : Vec K) := (v 0,v 1)
def back {K : Type} (v : Vec K) := (v 2,v 3)
def pairVec {K : Type} (x y : K × K) : Vec K := ![x.1,x.2,y.1,y.2]

lemma pairVec_eta {K : Type} (v : Vec K) : pairVec (front v) (back v) = v := by
  funext i
  fin_cases i <;> rfl

def bad {K : Type} [Field K] (i j : Fin 4) (v : Vec K) : Prop :=
  match i,j with
  | 0,1 => front v = 0
  | 2,3 => back v = 0 ∨ (chart (front v)).Related (chart (back v))
  | _,_ =>
    (if i = 0 then v 0 = 0 else v 0 ≠ 0 ∧ ¬ (chart (front v)).Regular) ∧
    (if j = 2 then v 2 = 0 else v 2 ≠ 0 ∧ ¬ (chart (back v)).Regular)

lemma good_pair {K : Type} [Field K] {v : Vec K}
    (hv : ∀ i j : Fin 4, i < j → ¬bad i j v) :
    front v ≠ 0 ∧ back v ≠ 0 ∧ ¬ (chart (front v)).Related (chart (back v)) ∧
    ((chart (front v)).Regular ∨ (chart (back v)).Regular) := by
  have h23 : ¬ (back v = 0 ∨ (chart (front v)).Related (chart (back v))) := hv 2 3 (by decide)
  refine ⟨hv 0 1 (by decide),(not_or.mp h23).1,(not_or.mp h23).2,?_⟩
  by_contra! hn
  by_cases hx : v 0 = 0
  · by_cases hy : v 2 = 0
    · exact hv 0 2 (by decide) ⟨hx,hy⟩
    · exact hv 0 3 (by decide) ⟨hx,hy,hn.2⟩
  · by_cases hy : v 2 = 0
    · exact hv 1 2 (by decide) ⟨⟨hx,hn.1⟩,hy⟩
    · exact hv 1 3 (by decide) ⟨⟨hx,hn.1⟩,hy,hn.2⟩

section
variable {p D : ℕ} [Fact p.Prime]

private lemma sparse_by {i : Fin 4} {B : Vec (ZMod p) → Prop}
    (f : ∀ w : Vec (ZMod p), ∃ s : Finset (ZMod p), s.card ≤ D ∧
      ∀ v : Vec (ZMod p), B v → (∀ k, k < i → v k = w k) → v i ∈ s) :
    Sparse p D B i := by
  intro w
  obtain ⟨s,hs,hf⟩ := f w
  refine (card_le_card ?_).trans hs
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact hf v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2

private lemma sparse_zero {i : Fin 4} {B : Vec (ZMod p) → Prop} (hd : 1 ≤ D)
    (f : ∀ v : Vec (ZMod p), B v → v i = 0) : Sparse p D B i :=
  sparse_by fun _ => ⟨{0}, by simpa only [card_singleton] using hd,
    fun v hv _ => mem_singleton.mpr (f v hv)⟩

private lemma sparse_second {i j : Fin 4} (hij : i < j) {B : Vec (ZMod p) → Prop}
    (hd : 10 ≤ D) (h184 : (18432 : ZMod p) ≠ 0)
    (f : ∀ v : Vec (ZMod p), B v → v i ≠ 0 ∧ ¬ (chart (v i,v j)).Regular) :
    Sparse p D B j := by
  apply sparse_by
  intro w
  by_cases he : w i = 0
  · refine ⟨∅,by simp,fun v hv h => ?_⟩
    exact ((f v hv).1 ((h i hij).trans he)).elim
  obtain ⟨s,hs,h⟩ := bad_seconds h184 he
  refine ⟨s,hs.trans hd,fun v hv hw => h (v j) ?_⟩
  rw [← hw i hij]
  exact (f v hv).2

private lemma sparse_last (hd : 145 ≤ D)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    (i : Fin 4) (hi : 2 ≤ i) (f : ZMod p × ZMod p → ZMod p)
    (e : ∀ v : Vec (ZMod p), f (back v) = v i) :
    Sparse p D (bad 2 3) i := by
  classical
  apply sparse_by
  intro w
  obtain ⟨s,hs,h⟩ := related_charts h2 h577 (chart (front w))
  refine ⟨(insert 0 s).image f,card_image_le.trans ((card_insert_le ..).trans
    ((Nat.add_le_add_right hs 1).trans hd)),fun v hv hw => ?_⟩
  refine mem_image.mpr ⟨back v,mem_insert.mpr ?_,e v⟩
  have he : front v = front w := Prod.ext (hw 0 (by omega)) (hw 1 (by omega))
  change back v = 0 ∨ (chart (front v)).Related (chart (back v)) at hv
  rw [he] at hv
  exact hv.imp_right (h _)

lemma bad_sparse (hd : 145 ≤ D)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0) (h184 : (18432 : ZMod p) ≠ 0)
    (i j : Fin 4) (hij : i < j) : Sparse p D (bad i j) i ∧ Sparse p D (bad i j) j := by
  have h1 : 1 ≤ D := by omega
  have h10 : 10 ≤ D := by omega
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ⟨sparse_zero h1 fun _ h => congrArg Prod.fst (show front _ = 0 from h),
      sparse_zero h1 fun _ h => congrArg Prod.snd (show front _ = 0 from h)⟩
  · exact ⟨sparse_zero h1 fun _ h => h.1, sparse_zero h1 fun _ h => h.2⟩
  · exact ⟨sparse_zero h1 fun _ h => h.1, sparse_second (i:=2) (by decide) h10 h184 fun _ h => h.2⟩
  · exact ⟨sparse_second (i:=0) (by decide) h10 h184 fun _ h => h.1,
      sparse_zero h1 fun _ h => h.2⟩
  · exact ⟨sparse_second (i:=0) (by decide) h10 h184 fun _ h => h.1,
      sparse_second (i:=2) (by decide) h10 h184 fun _ h => h.2⟩
  · exact ⟨sparse_last hd h2 h577 2 (by decide) Prod.fst fun _ => rfl,
      sparse_last hd h2 h577 3 (by decide) Prod.snd fun _ => rfl⟩

end
end S24Cone
end

end KSparsePart

section KCountPart

/-! Elementary counting on affine sections of the cone. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace S24Cone

section Tally
variable {α β : Type} [Fintype α] [Fintype β]

def tally (P : α → Prop) : ℕ := (univ.filter P).card

lemma tally_le (P : α → Prop) : tally P ≤ Fintype.card α :=
  (card_filter_le univ P).trans (card_univ.le)

lemma tally_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    tally P ≤ tally Q := by
  apply card_le_card
  intro x
  simp only [mem_filter,mem_univ,true_and]
  exact h x

lemma tally_ext {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    tally P = tally Q := by
  rw [show P = Q from funext fun x => propext (h x)]

lemma tally_bij {P : α → Prop} {Q : β → Prop} (f : α → β) (g : β → α)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → P (g y))
    (hl : ∀ x, P x → g (f x) = x) (hr : ∀ y, Q y → f (g y) = y) :
    tally P = tally Q := by
  unfold tally
  apply card_bij' (fun x _ => f x) (fun y _ => g y)
  · simpa only [mem_filter,mem_univ,true_and] using hf
  · simpa only [mem_filter,mem_univ,true_and] using hg
  · simpa only [mem_filter,mem_univ,true_and] using hl
  · simpa only [mem_filter,mem_univ,true_and] using hr

lemma tally_swap (P : α × β → Prop) :
    tally P = tally (fun y : β × α => P y.swap) :=
  tally_bij Prod.swap Prod.swap (fun _ => id) (fun _ => id)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma tally_and (P Q : α → Prop) [DecidablePred Q] :
    tally (fun x => P x ∧ Q x) = ((univ.filter P).filter Q).card := by
  unfold tally
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]

lemma tally_split (P Q : α → Prop) :
    tally P = tally (fun x => P x ∧ Q x) + tally (fun x => P x ∧ ¬ Q x) := by
  rw [tally_and P Q, tally_and P (fun x => ¬ Q x)]
  exact (card_filter_add_card_filter_not (s:=univ.filter P) Q).symm

lemma tally_by (P : α → Prop) (f : α → β) :
    tally P = ∑ z : β, tally (fun x => P x ∧ f x = z) := by
  have he : ∀ z, tally (fun x => P x ∧ f x = z) =
      ((univ.filter P).filter (fun x => f x = z)).card :=
    fun z => tally_and P (fun x => f x = z)
  simp_rw [he]
  exact card_eq_sum_card_fiberwise (s:=univ.filter P) (t:=univ) (f:=f) (fun x _ => mem_univ _)

lemma tally_prod (P : α × β → Prop) :
    tally P = ∑ x, tally (fun y => P (x,y)) := by
  simp only [tally,card_filter,Fintype.sum_prod_type]

lemma tally_fibre {P : α × β → Prop} {m : ℕ}
    (h : ∀ x, tally (fun y => P (x,y)) ≤ m) :
    tally P ≤ Fintype.card α * m := by
  rw [tally_prod P]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s:=univ) fun x _ => h x)

lemma tally_in {P : α → Prop} {s : Finset α} {m : ℕ} (hs : s.card ≤ m)
    (h : ∀ x, P x → x ∈ s) : tally P ≤ m :=
  (card_le_card (fun x hx => h x (mem_filter.mp hx).2)).trans hs

end Tally

section Sections
variable {K : Type} [Field K] [Fintype K]

lemma pol_fibre (P : K[X]) (hp : 0 < P.natDegree) (hd : P.natDegree ≤ 4) (z : K) :
    tally (fun x => P.eval x = z) ≤ 4 := by
  have he : (P - C z).natDegree = P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; exact hp)
  have hn : P-C z ≠ 0 := by intro h; rw [h,natDegree_zero] at he; omega
  obtain ⟨s,hs,hh⟩ := small_roots (P-C z) hn (he.le.trans hd)
  exact tally_in hs fun x hx => hh x (by rw [eval_sub,eval_C,hx,sub_self])

lemma val_bound (z : K) : tally (fun x : K × K => F₀ x = z) ≤ Fintype.card K * 4 := by
  apply tally_fibre
  intro x
  let P : K[X] := four 1 0 (-2*x^2) 0 (577*x^4)
  have hd : P.natDegree = 4 := four_deg _ _ _ _ _ one_ne_zero
  refine (tally_mono ?_).trans (pol_fibre P (by omega) hd.le z)
  intro y hy
  rw [show P = four 1 0 (-2*x^2) 0 (577*x^4) from rfl,four_eval,← hy]
  unfold F₀ form
  dsimp
  ring

def secCount (h k : K × K) :=
  tally (fun q : K × K => (chart h).pol.eval q.2 = (chart k).pol.eval q.1)

lemma sec_swap (h k : K × K) : secCount h k = secCount k h := by
  unfold secCount
  rw [tally_swap]
  exact tally_ext fun _ => eq_comm

lemma sec_bound (h k : K × K) (h2 : (2 : K) ≠ 0) (h577 : (577 : K) ≠ 0) :
    secCount h k ≤ Fintype.card K * 4 :=
  tally_fibre fun x => pol_fibre _ (chart_positive h h2 h577) (four_le ..) ((chart k).pol.eval x)

end Sections
end S24Cone
end

end KCountPart

section KLevelPart

/-! Splitting a plane section according to the common value of its two linear forms. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace S24Cone

section
variable {K : Type} [Field K]

lemma scaled_parametr (h : K × K) (z t : K) :
    F₀ (parametr h z (z*t)) = z^4 * (chart h).pol.eval t := by
  rw [← parametr_eval]
  unfold F₀ parametr form
  split <;> dsimp <;> simp only [div_eq_mul_inv] <;> ring

variable [Fintype K]

def plane (h k : K × K) :=
  tally (fun v : Vec K => hit v ∧ lin h (front v) + lin k (back v) = 0)

def level (h k : K × K) (z : K) :=
  tally (fun q : K × K => F₀ (parametr h z q.2) = F₀ (parametr k (-z) q.1))

lemma plane_sum {h k : K × K} (hh : h ≠ 0) (hk : k ≠ 0) :
    plane h k = ∑ z : K, level h k z := by
  unfold plane
  rw [tally_by _ (fun v => lin h (front v))]
  apply sum_congr rfl
  intro z _
  refine tally_bij
    (fun v => (readOff k (back v), readOff h (front v)))
    (fun q => pairVec (parametr h z q.2) (parametr k (-z) q.1)) ?_ ?_ ?_ ?_
  · rintro v ⟨⟨hv,he⟩,hz⟩
    have hz' : lin k (back v) = -z := by linear_combination he - hz
    change F₀ (parametr h z (readOff h (front v))) = F₀ (parametr k (-z) (readOff k (back v)))
    rw [← hz',← hz,parametr_readOff hh,parametr_readOff hk]
    exact hv
  · intro q hq
    refine ⟨⟨hq,?_⟩,lin_parametr hh _ _⟩
    change lin h (parametr h z q.2) + lin k (parametr k (-z) q.1) = 0
    rw [lin_parametr hh,lin_parametr hk,add_neg_cancel]
  · rintro v ⟨⟨_,he⟩,hz⟩
    have hz' : lin k (back v) = -z := by linear_combination he - hz
    dsimp only
    rw [← hz',← hz,parametr_readOff hh,parametr_readOff hk,pairVec_eta]
  · intro q _
    change (readOff k (parametr k (-z) q.1), readOff h (parametr h z q.2)) = q
    rw [readOff_parametr,readOff_parametr]

lemma level_eq (h k : K × K) {z : K} (hz : z ≠ 0) : level h k z = secCount h k := by
  symm
  refine tally_bij (fun q => (-z*q.1,z*q.2)) (fun q => (q.1/(-z),q.2/z)) ?_ ?_ ?_ ?_
  · intro q hq
    dsimp only
    rw [scaled_parametr,scaled_parametr,hq]
    ring
  · intro q hq
    dsimp only
    apply mul_left_cancel₀ (pow_ne_zero 4 hz)
    conv_rhs => lhs; rw [show z^4 = (-z)^4 by ring]
    rw [← scaled_parametr,← scaled_parametr,mul_div_cancel₀ _ hz,
      mul_div_cancel₀ _ (neg_ne_zero.mpr hz)]
    exact hq
  · intro q _
    apply Prod.ext <;> dsimp <;> field_simp
  · intro q _
    apply Prod.ext <;> dsimp <;> field_simp

lemma plane_eq {h k : K × K} (hh : h ≠ 0) (hk : k ≠ 0) :
    plane h k = level h k 0 + (Fintype.card K - 1) * secCount h k := by
  classical
  rw [plane_sum hh hk, ← add_sum_erase _ _ (mem_univ (0 : K))]
  congr 1
  calc
    _ = ∑ _z ∈ (univ : Finset K).erase 0, secCount h k :=
      sum_congr rfl fun z hz => level_eq h k (mem_erase.mp hz).1
    _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]

lemma level_zero_le (h k : K × K) : level h k 0 ≤ Fintype.card K ^ 2 := by
  refine (tally_le _).trans ?_
  rw [Fintype.card_prod,sq]

lemma level_zero_swap (h k : K × K) : level h k 0 = level k h 0 := by
  unfold level
  rw [tally_swap, neg_zero]
  exact tally_ext fun _ => eq_comm

lemma level_zero_regular_left {h k : K × K} (hh : (chart h).Regular) :
    level h k 0 ≤ Fintype.card K * 4 := by
  apply tally_fibre
  intro x
  let q : K[X] := four (chart h).a 0 0 0 0
  have hd : q.natDegree = 4 := four_deg _ _ _ _ _ hh.1
  refine (tally_mono ?_).trans (pol_fibre q (by omega) hd.le (F₀ (parametr k (-0) x)))
  intro y he
  change F₀ (parametr h 0 y) = F₀ (parametr k (-0) x) at he
  rw [← he,parametr_origin]
  simp [q,four_eval]

lemma level_zero_regular {h k : K × K} (hg : (chart h).Regular ∨ (chart k).Regular) :
    level h k 0 ≤ Fintype.card K * 4 := by
  rcases hg with hh|hk
  · exact level_zero_regular_left hh
  rw [level_zero_swap]
  exact level_zero_regular_left hk

end
end S24Cone
end

end KLevelPart

section KTrivialPart

/-! Coarse bounds for the cone, for planes and for the base of the pencil. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace S24Cone

lemma tally_inj {α β : Type} [Fintype α] [Fintype β] {P : α → Prop} {Q : β → Prop}
    (f : α → β) (g : β → α)
    (hf : ∀ x, P x → Q (f x)) (hl : ∀ x, P x → g (f x) = x) :
    tally P ≤ tally Q := by
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hf x (mem_filter.mp hx).2⟩
  intro x hx y hy e
  rw [← hl x (mem_filter.mp hx).2,← hl y (mem_filter.mp hy).2,e]

section
variable {K : Type} [Field K] [Fintype K]
def totalHits (K : Type) [Field K] [Fintype K] := tally (α:=Vec K) hit

lemma total_bound : totalHits K ≤ Fintype.card K ^ 2 * (Fintype.card K * 4) := by
  let Q := fun q : (K × K) × K × K => F₀ q.2 = F₀ q.1
  have hd : tally Q ≤ Fintype.card (K × K) * (Fintype.card K * 4) :=
    tally_fibre fun x => val_bound (F₀ x)
  rw [Fintype.card_prod, ← sq] at hd
  exact (tally_inj (P:=hit) (Q:=Q) (fun v => (front v, back v)) (fun q => pairVec q.1 q.2)
    (fun _ hv => Eq.symm hv) (fun _ _ => pairVec_eta _)).trans hd

lemma cut_bound_front {h : K × K} (hh : h ≠ 0) (z : K) :
    tally (fun v : Vec K => hit v ∧ lin h (front v) = z) ≤
      Fintype.card K * (Fintype.card K * 4) := by
  let Q := fun q : K × K × K => F₀ q.2 = F₀ (parametr h z q.1)
  have hd : tally Q ≤ Fintype.card K * (Fintype.card K * 4) :=
    tally_fibre fun x => val_bound (F₀ (parametr h z x))
  refine (tally_inj (fun v => (readOff h (front v),back v))
      (fun q => pairVec (parametr h z q.1) q.2) ?_ ?_).trans hd
  · rintro v ⟨hv,hz⟩
    unfold Q
    dsimp only
    rw [← hz,parametr_readOff hh]
    exact Eq.symm hv
  · rintro v ⟨_,hz⟩
    dsimp only
    rw [← hz,parametr_readOff hh,pairVec_eta]

lemma cut_bound_back {h : K × K} (hh : h ≠ 0) (z : K) :
    tally (fun v : Vec K => hit v ∧ lin h (back v) = z) ≤
      Fintype.card K * (Fintype.card K * 4) := by
  refine (tally_inj (fun v => pairVec (back v) (front v))
    (fun v => pairVec (back v) (front v)) ?_ ?_).trans (cut_bound_front hh z)
  · rintro v ⟨hv,hz⟩
    exact ⟨Eq.symm hv,hz⟩
  · intro v _
    exact pairVec_eta v

lemma plane_bound (h k : K × K) (h2 : (2 : K) ≠ 0) (h577 : (577 : K) ≠ 0)
    (hne : h ≠ 0 ∨ k ≠ 0) : plane h k ≤ 5 * Fintype.card K ^ 2 := by
  by_cases hh : h = 0
  · have hk := hne.resolve_left (not_not.mpr hh)
    refine le_trans ((tally_mono ?_).trans (cut_bound_back hk 0)) (by nlinarith)
    rintro v ⟨hv,e⟩
    exact ⟨hv,by simpa [lin,hh] using e⟩
  by_cases hk : k = 0
  · refine le_trans ((tally_mono ?_).trans (cut_bound_front hh 0)) (by nlinarith)
    rintro v ⟨hv,e⟩
    exact ⟨hv,by simpa [lin,hk] using e⟩
  rw [plane_eq hh hk]
  refine (Nat.add_le_add (level_zero_le h k)
    (Nat.mul_le_mul (Nat.sub_le _ 1) (sec_bound h k h2 h577))).trans ?_
  exact le_of_eq (by ring)

lemma pencil_edge :
    tally (fun v : Vec K => hit v ∧ v 2 = 0) ≤ Fintype.card K * (Fintype.card K * 4) := by
  have hn : ((1,0) : K × K) ≠ 0 := by simp
  refine (tally_mono ?_).trans (cut_bound_back hn 0)
  rintro v ⟨hv,he⟩
  exact ⟨hv, by simp [lin,back,he]⟩

lemma pencil_base (h : (577 : K) ≠ 0) :
    tally (fun v : Vec K => hit v ∧ v 2 = 0 ∧ v 1 + v 3 = 0) ≤ Fintype.card K * 4 := by
  let Q := fun q : K × K => F₀ q = (-(q.2))^4
  have hd : tally Q ≤ Fintype.card K * 4 := by
    rw [tally_swap]
    apply tally_fibre
    intro x
    let P : K[X] := four 577 0 (-2*x^2) 0 (x^4)
    have hd : P.natDegree = 4 := four_deg _ _ _ _ _ h
    refine (tally_mono ?_).trans (pol_fibre P (by omega) hd.le ((-x)^4))
    intro y hy
    rw [← show F₀ (y,x) = (-x)^4 from hy]
    simp only [P,four_eval,F₀,form]
    ring
  refine (tally_inj front (fun q => pairVec q (0,-q.2)) ?_ ?_).trans hd
  · rintro v ⟨hv,h2,h3⟩
    change F₀ (front v) = (-(v 1))^4
    change F₀ (front v) = form (v 2) (v 3) at hv
    rw [hv,h2,show v 3 = -v 1 by linear_combination h3]
    simp [form]
  · rintro v ⟨_,h2,h3⟩
    have hb : back v = (0,-(front v).2) := Prod.ext h2 (by
      change v 3 = -v 1
      linear_combination h3)
    rw [← hb,pairVec_eta]
end


section Pencil
variable {K : Type} [Field K] [Fintype K]

lemma pencil_point (v : Vec K) :
    (∑ t : K, if hit v ∧ lin (0,1) (front v) + lin (t,1) (back v) = 0 then 1 else 0) +
      (if hit v ∧ v 2 = 0 then 1 else 0) =
    (if hit v then 1 else 0) +
      Fintype.card K * (if hit v ∧ v 2 = 0 ∧ v 1 + v 3 = 0 then 1 else 0) := by
  classical
  by_cases hv : hit v
  case neg => simp [hv]
  by_cases h : v 2 = 0
  · by_cases he : v 1 + v 3 = 0 <;> simp [hv,lin,front,back,h,he,add_comm]
  have he : ∀ t : K, lin (0,1) (front v) + lin (t,1) (back v) = 0 ↔
      t = -(v 1 + v 3)/v 2 := by
    intro t
    simp only [lin,front,back,zero_mul,one_mul,zero_add,eq_div_iff h]
    constructor <;> intro e <;> linear_combination e
  simp [hv,he,h]

lemma pencil_eq (K : Type) [Field K] [Fintype K] :
    (∑ t : K, plane (0,1) (t,1)) +
      tally (fun v : Vec K => hit v ∧ v 2 = 0) =
    totalHits K + Fintype.card K *
      tally (fun v : Vec K => hit v ∧ v 2 = 0 ∧ v 1 + v 3 = 0) := by
  simp only [plane,totalHits,tally,card_filter,mul_sum]
  rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  convert pencil_point v using 1 <;> congr!

end Pencil

end S24Cone
end

end KTrivialPart

section KPlanePart

/-! From separated polynomials over the algebraic closure to plane counts. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace S24Cone

def Geometric (M : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P Q : Polynomial (ZMod p)),
    P.Monic → P.natDegree = 4 → 1 ≤ Q.natDegree → Q.natDegree ≤ 4 →
    Irreducible (((P.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).map C) -
      C (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) →
    |(((univ : Finset (ZMod p × ZMod p)).filter
      fun u => P.eval u.2 = Q.eval u.1).card : ℝ) - p| ≤ M * Real.sqrt p

variable {p : ℕ} [Fact p.Prime] {M : ℝ}

private lemma sec_good_left (geo : Geometric M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    {h k : ZMod p × ZMod p} (hh : (chart h).Regular)
    (hn : ¬(chart h).Related (chart k)) :
    |(secCount h k : ℝ) - p| ≤ M * Real.sqrt p := by
  let t := (chart h).a⁻¹
  have ht : t ≠ 0 := inv_ne_zero hh.1
  let P := (chart h).scale t
  let Q := (chart k).scale t
  have hq : Q.natDegree = (chart k).pol.natDegree := Block.scale_deg' _ ht
  have hq1 := chart_positive k h2 h577
  have hq4 : (chart k).pol.natDegree ≤ 4 := four_le ..
  have g := geo p P Q ((chart h).scale_monic hh.1) ((chart h).scale_deg hh.1)
    (hq.symm ▸ hq1) (hq.symm ▸ hq4) (Block.separated_over _ h2 hh hq1 hn)
  have he : secCount h k = ((univ : Finset (ZMod p × ZMod p)).filter
      fun u => P.eval u.2 = Q.eval u.1).card := by
    unfold secCount tally
    congr 1
    ext u
    simp only [mem_filter,mem_univ,true_and,P,Q,Block.scale,eval_mul,eval_C,mul_right_inj' ht]
  rw [he]
  exact g

lemma sec_good (geo : Geometric M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    {h k : ZMod p × ZMod p} (hr : (chart h).Regular ∨ (chart k).Regular)
    (hn : ¬(chart h).Related (chart k)) :
    |(secCount h k : ℝ) - p| ≤ M * Real.sqrt p := by
  rcases hr with hh|hk
  · exact sec_good_left geo h2 h577 hh hn
  rw [sec_swap]
  exact sec_good_left geo h2 h577 hk (fun e => hn e.symm)

lemma p_real_ge (p : ℕ) [Fact p.Prime] : 2 ≤ (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).two_le

lemma p_sqrt_ge (p : ℕ) [Fact p.Prime] : 1 ≤ Real.sqrt (p:ℝ) := by
  rw [Real.one_le_sqrt]
  linarith [p_real_ge p]

lemma plane_good (geo : Geometric M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    {h k : ZMod p × ZMod p} (hh : h ≠ 0) (hk : k ≠ 0)
    (hr : (chart h).Regular ∨ (chart k).Regular)
    (hn : ¬(chart h).Related (chart k)) :
    |(plane h k : ℝ) - (p : ℝ)^2| ≤ (M+4) * p * Real.sqrt p := by
  have hz := level_zero_regular hr
  rw [ZMod.card] at hz
  have hz' : (level h k 0 : ℝ) ≤ (p : ℝ)*4 := by exact_mod_cast hz
  have hq := sec_good geo h2 h577 hr hn
  have hp : 1 ≤ (p : ℝ) := by linarith [p_real_ge p]
  have he : 1 ≤ p := (Fact.out : p.Prime).pos
  have hq' : |((p:ℝ)-1) * ((secCount h k : ℝ) - p)| ≤ (p:ℝ) * (M * Real.sqrt p) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp)]
    exact mul_le_mul (by linarith) hq (abs_nonneg _) (by positivity)
  have h0 : |(level h k 0 : ℝ) - p| ≤ 4 * (p:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (level h k 0)]
  have hx := mul_le_mul_of_nonneg_left (p_sqrt_ge p) (show (0:ℝ) ≤ p by positivity)
  rw [plane_eq hh hk,ZMod.card,Nat.cast_add,Nat.cast_mul,Nat.cast_sub he,Nat.cast_one]
  rw [abs_le] at hq' h0 ⊢
  constructor <;> linarith


lemma plane_coarse {h k : ZMod p × ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    (hn : h ≠ 0 ∨ k ≠ 0) :
    (plane h k : ℝ) ≤ 5 * (p : ℝ)^2 := by
  have b := plane_bound h k h2 h577 hn
  rw [ZMod.card] at b
  exact_mod_cast b

lemma pencil_bound (geo : Geometric M) (hM : 1 ≤ M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0) (h184 : (18432 : ZMod p) ≠ 0) :
    |(∑ t : ZMod p, (plane (0,1) (t,1) : ℝ)) - (p : ℝ)^3| ≤
      (M+49) * (p:ℝ)^2 * Real.sqrt p := by
  classical
  obtain ⟨s,hs,he⟩ := bad_firsts h184
  have h0 : ((0,1) : ZMod p × ZMod p) ≠ 0 := by simp
  have hm : ¬ (chart ((0,1) : ZMod p × ZMod p)).Regular := by
    simp [chart_regular_iff,cubicInv]
  let w := (M+4) * p * Real.sqrt p
  have hw : 0 ≤ w := by unfold w; positivity
  have ht (t : ZMod p) :
      |(plane (0,1) (t,1) : ℝ) - (p:ℝ)^2| ≤ w + if t ∈ s then 5 * (p:ℝ)^2 else 0 := by
    by_cases hd : t ∈ s
    · simp only [hd,ite_true]
      have hp := plane_coarse (k:=(t,1)) h2 h577 (Or.inl h0)
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (plane (0,1) (t,1))]
    have hk : (chart (t,1)).Regular := by by_contra hh;exact hd (he t hh)
    simp only [hd,ite_false,add_zero]
    exact plane_good geo h2 h577 h0 (by simp) (Or.inr hk) (fun e => hm e.1)
  have hz : (∑ _ : ZMod p, (p:ℝ)^2) = (p:ℝ)^3 := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  calc
    _ = |∑ t : ZMod p, ((plane (0,1) (t,1) : ℝ) - (p:ℝ)^2)| := by
      rw [sum_sub_distrib,hz]
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : ZMod p, (w + if t ∈ s then 5 * (p:ℝ)^2 else 0) :=
      sum_le_sum fun t _ => ht t
    _ = p * w + s.card * (5 * (p:ℝ)^2) := by
      rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have h' : (s.card : ℝ) ≤ 9 := by exact_mod_cast hs
      have hs' := mul_le_mul_of_nonneg_right h' (sq_nonneg (p:ℝ))
      have hl := mul_le_mul_of_nonneg_left (p_sqrt_ge p) (sq_nonneg (p:ℝ))
      unfold w
      linarith

lemma total_near (geo : Geometric M) (hM : 1 ≤ M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0) (h184 : (18432 : ZMod p) ≠ 0) :
    |(totalHits (ZMod p) : ℝ) - (p:ℝ)^3| ≤ (M+53) * (p:ℝ)^2 * Real.sqrt p := by
  have ht := pencil_bound geo hM h2 h577 h184
  have hx := pencil_eq (ZMod p)
  have he := pencil_edge (K:=ZMod p)
  have hb := pencil_base h577
  rw [ZMod.card] at hx hb he
  let E := tally (fun v : Vec (ZMod p) => hit v ∧ v 2 = 0)
  let B := tally (fun v : Vec (ZMod p) => hit v ∧ v 2 = 0 ∧ v 1 + v 3 = 0)
  have he' : (E:ℝ) ≤ (p:ℝ) * (p * 4) := by exact_mod_cast he
  have hb' : (B:ℝ) ≤ (p:ℝ)*4 := by exact_mod_cast hb
  have eq : (∑ t : ZMod p, (plane (0,1) (t,1) : ℝ)) + E =
      totalHits (ZMod p) + (p:ℝ)*B := by exact_mod_cast hx
  have hp := mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ p by positivity)
  have hb0 : 0 ≤ (p:ℝ)*B := by positivity
  have he0 : 0 ≤ (E:ℝ) := by positivity
  have hl := mul_le_mul_of_nonneg_left (p_sqrt_ge p) (sq_nonneg (p:ℝ))
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht.1,ht.2,eq,hp,he',hb0,he0,hl]

end S24Cone
end

end KPlanePart

section KFourierPart

/-! Complete sums on the homogeneous cone by character orthogonality. -/
open Finset
open scoped Classical
noncomputable section
namespace S24Cone

variable {p : ℕ} [Fact p.Prime]

lemma form_scale {K : Type} [Field K] (x y z : K) :
    form (z*x) (z*y) = z^4 * form x y := by
  unfold form
  ring

lemma hit_scale {K : Type} [Field K] (v : Vec K) {z : K} (hz : z ≠ 0) :
    hit (fun i => z*v i) ↔ hit v := by
  unfold hit
  rw [form_scale,form_scale,mul_right_inj' (pow_ne_zero 4 hz)]

def radial (h : Vec (ZMod p)) (z : ZMod p) : ℂ :=
  ∑ x : Vec (ZMod p), if hit x then ZMod.stdAddChar (z * ∑ i, h i * x i) else 0

lemma radial_zero (h : Vec (ZMod p)) :
    radial h 0 = (totalHits (ZMod p) : ℂ) := by
  simp only [radial,zero_mul,AddChar.map_zero_eq_one,totalHits,tally,sum_boole]

lemma radial_nonzero (h : Vec (ZMod p)) {z : ZMod p} (hz : z ≠ 0) :
    radial h z = kernel p h := by
  let e : Vec (ZMod p) ≃ Vec (ZMod p) :=
    ⟨(fun x i => z*x i),(fun x i => x i/z),
      fun x => by funext i; dsimp; field_simp,
      fun x => by funext i; dsimp; field_simp⟩
  unfold radial kernel
  apply Fintype.sum_equiv e
  intro x
  have he : e x = fun i => z*x i := rfl
  have hd : z * (∑ i, h i * x i) = ∑ i, h i * (z*x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [he, hit_scale x hz, hd]

lemma dot_lin {K : Type} [Field K] (h v : Vec K) :
    ∑ i, h i * v i = lin (front h) (front v) + lin (back h) (back v) := by
  rw [Fin.sum_univ_four]
  unfold lin front back
  dsimp
  ring

lemma radial_sum (h : Vec (ZMod p)) :
    ∑ z, radial h z = (p:ℂ) * plane (front h) (back h) := by
  unfold radial plane tally
  rw [sum_comm,card_filter,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases hv : hit v
  · simp only [hv,ite_true,true_and]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,dot_lin]
    split <;> simp
  simp [hv]

lemma kernel_identity (h : Vec (ZMod p)) :
    ((p:ℂ)-1) * kernel p h =
      (p:ℂ) * plane (front h) (back h) - totalHits (ZMod p) := by
  have hs := radial_sum h
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),radial_zero] at hs
  have he : ∑ z ∈ (univ : Finset (ZMod p)).erase 0, radial h z =
      ((p:ℂ)-1) * kernel p h := by
    calc
      _ = ∑ _z ∈ (univ : Finset (ZMod p)).erase 0, kernel p h :=
        sum_congr rfl fun _ hz => radial_nonzero h (mem_erase.mp hz).1
      _ = _ := by
        rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
          Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  rw [he] at hs
  linear_combination hs

lemma kernel_norm (h : Vec (ZMod p)) :
    ((p:ℝ)-1) * ‖kernel p h‖ =
      |(p:ℝ) * plane (front h) (back h) - totalHits (ZMod p)| := by
  have he : ((p:ℂ)-1) * kernel p h =
      (((p:ℝ) * plane (front h) (back h) - totalHits (ZMod p) : ℝ) : ℂ) := by
    rw [kernel_identity]
    push_cast
    rfl
  have hn := congrArg norm he
  rw [norm_mul,← Complex.ofReal_natCast, ← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show (0:ℝ) ≤ p-1 by linarith [p_real_ge p])] at hn
  exact hn

lemma kernel_trivial (h : Vec (ZMod p)) :
    ‖kernel p h‖ ≤ 4 * (p:ℝ)^3 := by
  unfold kernel
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ x : Vec (ZMod p), if hit x then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : hit x <;> simp [hx,ZMod.stdAddChar_apply]
    _ = (totalHits (ZMod p) : ℝ) := by rw [sum_boole]; rfl
    _ ≤ _ := by
      have ht := total_bound (K:=ZMod p)
      rw [ZMod.card,show p^2*(p*4) = 4*p^3 by ring] at ht
      exact_mod_cast ht

end S24Cone
end

end KFourierPart

section KLocalPart

/-! Local Fourier bounds with uniform constants for all primes. -/
open Finset
open scoped Classical
noncomputable section
namespace S24Cone

variable {p : ℕ} [Fact p.Prime] {M : ℝ}

private lemma kernel_transfer {h : Vec (ZMod p)} {B : ℝ}
    (e : |(p:ℝ) * plane (front h) (back h) - totalHits (ZMod p)| ≤ p * B) :
    ‖kernel p h‖ ≤ 2 * B := by
  rw [← kernel_norm] at e
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by linarith [p_real_ge p])
  have hn := mul_le_mul_of_nonneg_right (p_real_ge p) (norm_nonneg (kernel p h))
  linarith

lemma kernel_coarse (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    (h : Vec (ZMod p)) (hne : h ≠ 0) : ‖kernel p h‖ ≤ 18 * (p:ℝ)^2 := by
  have hn : front h ≠ 0 ∨ back h ≠ 0 := by
    by_contra! ha
    apply hne
    rw [← pairVec_eta h,ha.1,ha.2]
    funext i
    fin_cases i <;> rfl
  have hs := plane_coarse h2 h577 hn
  have ht : (totalHits (ZMod p):ℝ) ≤ 4 * (p:ℝ)^3 := by
    have h' := total_bound (K:=ZMod p)
    rw [ZMod.card,show p^2*(p*4) = 4*p^3 by ring] at h'
    exact_mod_cast h'
  rw [show (18:ℝ) * (p:ℝ)^2 = 2 * (9 * (p:ℝ)^2) by ring]
  apply kernel_transfer
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)
  have hs0 : 0 ≤ (p:ℝ) * plane (front h) (back h) := by positivity
  have ht0 : 0 ≤ (totalHits (ZMod p) : ℝ) := by positivity
  have hp0 : 0 ≤ (p:ℝ)^3 := by positivity
  rw [abs_le]
  constructor <;> linarith only [hs',ht,hs0,ht0,hp0]

lemma kernel_fine (geo : Geometric M) (hM : 1 ≤ M)
    (h2 : (2 : ZMod p) ≠ 0) (h577 : (577 : ZMod p) ≠ 0)
    (h184 : (18432 : ZMod p) ≠ 0) (h : Vec (ZMod p))
    (hg : ∀ i j : Fin 4, i < j → ¬ bad i j h) :
    ‖kernel p h‖ ≤ (4*M+114) * p * Real.sqrt p := by
  obtain ⟨hh,hk,hn,hr⟩ := good_pair hg
  have hs := plane_good geo h2 h577 hh hk hr hn
  have ht := total_near geo hM h2 h577 h184
  have hx := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)
  rw [show (4*M+114) * p * Real.sqrt p =
    2 * ((2*M+57) * p * Real.sqrt p) by ring]
  apply kernel_transfer
  rw [abs_le] at ht ⊢
  rw [← abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p), ← abs_mul] at hx
  rw [abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)] at hx
  rw [abs_le] at hx
  constructor <;> linarith only [hx.1,hx.2,ht.1,ht.2]

private lemma small_prime_bounds (h : Vec (ZMod p)) (hp : p ≤ 20000) {D : ℕ}
    (hD : 1600000000 ≤ (D:ℝ)) :
    ‖kernel p h‖ ≤ (D:ℝ) * (p:ℝ)^2 ∧
    ‖kernel p h‖ ≤ (D:ℝ) * p * Real.sqrt p := by
  have hp' : (p:ℝ) ≤ 20000 := by exact_mod_cast hp
  have hp1 : 1 ≤ (p:ℝ) := by linarith [p_real_ge p]
  have ht : ‖kernel p h‖ ≤ (D:ℝ)*p := by
    refine (kernel_trivial h).trans ?_
    rw [show 4 * (p:ℝ)^3 = 4 * (p:ℝ)^2 * p by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  constructor
  · rw [sq, ← mul_assoc]
    exact ht.trans (le_mul_of_one_le_right (by positivity) hp1)
  · exact ht.trans (le_mul_of_one_le_right (by positivity) (p_sqrt_ge p))

private lemma nz_small (hp : 20000 < p) {n : ℕ} (hn : 0 < n) (hs : n ≤ 20000) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn (lt_of_le_of_lt hs hp)

lemma local_of_geo (hM : 1 ≤ M) (geo : Geometric M) : Local := by
  obtain ⟨D,hD⟩ := exists_nat_ge (4*M+1600000000)
  have hd : 1600000000 ≤ (D:ℝ) := by linarith
  have h145 : 145 ≤ D := by exact_mod_cast (show (145:ℝ) ≤ D by linarith)
  refine ⟨D,by omega,?_⟩
  intro p hp
  constructor
  · intro h
    exact (kernel_trivial h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  by_cases hl : 20000 < p
  · have h2 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast nz_small hl (n:=2) (by decide) (by decide)
    have h577 : (577 : ZMod p) ≠ 0 := by
      exact_mod_cast nz_small hl (n:=577) (by decide) (by decide)
    have h184 : (18432 : ZMod p) ≠ 0 := by
      exact_mod_cast nz_small hl (n:=18432) (by decide) (by decide)
    refine ⟨?_,bad,bad_sparse h145 h2 h577 h184,?_⟩
    · intro h hn
      exact (kernel_coarse h2 h577 h hn).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · intro h _ hh
      exact (kernel_fine geo hM h2 h577 h184 h hh).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith) (by positivity)) (by positivity))
  have hle := le_of_not_gt hl
  refine ⟨fun h _ => (small_prime_bounds h hle hd).1,
    fun _ _ _ => False, ?_, fun h _ _ => (small_prime_bounds h hle hd).2⟩
  intro i j _
  simp [Sparse]

end S24Cone
end

end KLocalPart
