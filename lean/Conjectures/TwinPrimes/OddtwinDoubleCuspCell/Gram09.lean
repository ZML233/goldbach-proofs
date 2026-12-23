import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram08
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram03
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram07
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram06
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram04

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGBadLocal
section
/-! A two-variable covariance estimate. Discrepancy is used only
on one variable. The singular mass stays linear in the final bound. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

namespace PairMix
variable {D : F[X]} {z B : ℕ} {q b X Y : ℝ}
variable {r s u l t : M F z → ℝ}

set_option maxHeartbeats 750000 in
def prod (D : F[X]) (u v : M F z → ℝ) : ℝ :=
  ∑ p ∈ allPairs z D, u p.1*v p.2

set_option maxHeartbeats 750000 in
def mass (D : F[X]) (u : M F z → ℝ) : ℝ :=
  ∑ P : M F z, if IsCoprime P.val D then u P else 0

set_option maxHeartbeats 750000 in
theorem comm (D : F[X]) (u v : M F z → ℝ) : prod D u v=prod D v u := by
  rw [prod,prod,allPairs,sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm]
  exact sum_congr rfl fun R _ => sum_congr rfl fun P _ =>
    if_congr ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
      (mul_comm _ _) rfl

set_option maxHeartbeats 750000 in
theorem prod_bound (D : F[X]) (hu : ∀ P, 0 ≤ u P) (hv : ∀ P, 0 ≤ r P) :
    prod D u r ≤ mass D u*mass D r := by
  rw [prod,allPairs,sum_filter,Fintype.sum_prod_type,mass,mass,sum_mul]
  apply sum_le_sum
  intro P _
  rw [mul_sum]
  exact sum_le_sum fun R _ => by
    by_cases p : IsCoprime P.val D
    · by_cases v : IsCoprime R.val D
      · simp only [p,v,true_and,↓reduceIte]
        split
        · exact le_rfl
        exact mul_nonneg (hu _) (hv _)
      simp [v]
    simp [p]

set_option maxHeartbeats 750000 in
theorem mass_nonneg (D : F[X]) (hu : ∀ P, 0 ≤ u P) : 0 ≤ mass D u :=
  sum_nonneg fun P _ => by split; exact hu _;exact le_rfl

set_option maxHeartbeats 750000 in
theorem mass_le (D : F[X]) (hu : ∀ P, 0 ≤ u P) : mass D u ≤ ∑ P, u P :=
  sum_le_sum fun P _ => by split;exact le_rfl;exact hu _

set_option maxHeartbeats 750000 in
theorem signed (hs : Scale F n B) (hz : z ≤ n) (hr : ∀ P, 0 ≤ r P) (hu : ∀ P, 0 ≤ u P)
    (hY : 0 ≤ Y)
    (hf : ∀ G : F[X], G.Monic → G.natDegree ≤ z → |divTest D G (fun P => r P-u P)| ≤ Y) :
    prod D r r-prod D u u ≤ (B:ℝ)*Y*(mass D r+mass D u) := by
  have e : prod D (fun P => r P-u P) (fun P => r P+u P)=
      prod D r r-prod D u u := by
    simp only [prod,sub_mul,mul_add,sum_sub_distrib,sum_add_distrib]
    have t := comm D u r
    unfold prod at t
    linarith only [t]
  have m : (∑ P : M F z, if IsCoprime P.val D then |r P+u P| else 0)=
      mass D r+mass D u := by
    rw [mass,mass,←sum_add_distrib]
    exact sum_congr rfl fun P _ => by rw [abs_of_nonneg (add_nonneg (hr _) (hu _))];split <;> simp
  rw [←e,←m]
  exact (le_abs_self _).trans (mu_transport hs hz _ _ hY hf)

omit [Field F] [Fintype F] in
set_option maxHeartbeats 750000 in
theorem scalar {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*b-x*y ≤ |x-a| * b+a*|y-b| := by
  have u : a*(b-y) ≤ a*|y-b| :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm];exact le_abs_self _) ha
  have v : (a-x)*b ≤ |x-a| * b :=
    mul_le_mul_of_nonneg_right (by rw [abs_sub_comm];exact le_abs_self _) hb
  by_cases h : a ≤ x
  · exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h hy] : a*b-x*y ≤ a*(b-y))
      (u.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hb)))
  have w := mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg (y-b))
  have m : x*(b-y) ≤ x*|y-b| :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm];exact le_abs_self _) hx
  linarith only [m,w,v]

set_option maxHeartbeats 750000 in
theorem side (hu : ∀ P, 0 ≤ u P) (ht : ∀ P, 0 ≤ t P)
    (hu' : mass D u ≤ 1) (hw : mass D (fun P => |t P-u P|) ≤ X) :
    prod D u u-prod D t t ≤ 2*X := by
  let w := fun P => |t P-u P|
  have h : prod D u u-prod D t t ≤ prod D w u+prod D u w := by
    simp only [prod,←sum_sub_distrib,←sum_add_distrib]
    exact sum_le_sum fun i _ => scalar (hu _) (hu _) (ht _) (ht _)
  have wn (P) : 0 ≤ w P := abs_nonneg _
  have m := (prod_bound D wn hu).trans
    ((mul_le_of_le_one_right (mass_nonneg D wn) hu').trans hw)
  rw [comm D u w,←two_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left m (by norm_num))

set_option maxHeartbeats 750000 in
theorem singular_bound (hr : ∀ P, 0 ≤ r P) (hs : ∀ P, 0 ≤ s P)
    (hr' : mass D r ≤ b^2) (hs' : (∑ P, s P) ≤ b^3*X)
    (hb : 20 ≤ b) (hx : 0 ≤ X) :
    prod D (fun P => r P+s P) (fun P => r P+s P)-prod D r r ≤ 
      b^6*(1+X)*(∑ P, s P) := by
  have e : prod D (fun P => r P+s P) (fun P => r P+s P)-prod D r r=
      prod D s r+prod D s r+prod D s s := by
    simp only [prod,add_mul,mul_add,sum_add_distrib]
    have t := comm D r s
    unfold prod at t
    linarith only [t]
  have a := prod_bound D hs hr
  have m := prod_bound D hs hs
  have p := mass_nonneg D hs
  have n := mass_le D hs
  have w : 2*mass D r+mass D s ≤ b^6*(1+X) := by
    have v : 2*b^2 ≤ b^6 := by
      calc
        _  ≤  b*b^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = b^3 := by ring
        _  ≤  b^6 := pow_le_pow_right₀ (by linarith) (by decide)
    have h := mul_le_mul_of_nonneg_right
      (show b^3 ≤ b^6 from pow_le_pow_right₀ (by linarith) (by decide)) hx
    linarith only [v,h,hr',n,hs']
  rw [e]
  refine le_trans (b:=(2*mass D r+mass D s)*mass D s) ?_
    (mul_le_mul w n p (mul_nonneg (by positivity) (add_nonneg zero_le_one hx)))
  linarith only [a,m]

omit [Field F] [Fintype F] in
set_option maxHeartbeats 750000 in
theorem compress (hb : 20 ≤ b) (hy : 0 ≤ Y) :
    b*(b^40*Y)*(b^2+1)+2*(b^2*2*Y)+2*(b^2*2*Y) ≤ b^48*Y := by
  have t : 1 ≤ b := by linarith
  have a := pow_le_pow_right₀ t (show 41 ≤ 43 by decide)
  have c := pow_le_pow_right₀ t (show 2 ≤ 43 by decide)
  have d : 10*b^43 ≤ b^48 := calc
    _  ≤  b*b^43 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    _ = b^44 := by ring
    _  ≤  b^48 := pow_le_pow_right₀ t (by decide)
  have v := mul_le_mul_of_nonneg_right (show b^43+b^41+8*b^2 ≤ b^48 by linarith only [a,c,d]) hy
  linarith only [v]

set_option maxHeartbeats 750000 in
theorem combine (hs : Scale F n B) (hz : z ≤ n)
    (hr : ∀ P, 0 ≤ r P) (hu : ∀ P, 0 ≤ u P) (hl : ∀ P, 0 ≤ l P)
    (ht : ∀ P, 0 ≤ t P) (hv : ∀ P, 0 ≤ s P)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hr' : mass D r ≤ (B:ℝ)^2) (hu' : mass D u ≤ 1)
    (hv' : (∑ P, s P) ≤ (B:ℝ)^3*X)
    (hl' : mass D (fun P => |l P-u P|) ≤ (B:ℝ)^2*2*Y)
    (ht' : mass D (fun P => |t P-u P|) ≤ (B:ℝ)^2*2*Y)
    (hf : ∀ G : F[X], G.Monic → G.natDegree ≤ z →
      |divTest D G (fun P => r P-u P)| ≤ (B:ℝ)^40*Y) :
    (∑ p ∈ allPairs z D, ((r p.1+s p.1)*(r p.2+s p.2)-
      l p.1*l p.2-t p.1*t p.2+u p.1*u p.2)) ≤ 
      (B:ℝ)^48*Y+(B:ℝ)^6*(1+X)*(∑ P, s P) := by
  have a := singular_bound hr hv hr' hv' hs.large hx
  have b := signed hs hz hr hu (by positivity : 0 ≤ (B:ℝ)^40*Y) hf
  have c := side hu hl hu' hl'
  have d := side hu ht hu' ht'
  have e := (b.trans (mul_le_mul_of_nonneg_left (add_le_add hr' hu') (by positivity)))
  have h := compress hs.large hy
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  unfold prod at a c d e
  dsimp only at a
  linarith only [a,c,d,e,h]

end PairMix
end FruitG1.LeftGain


/-! Application of the signed pair transfer to a prepared short box.
The remaining input is exactly the one-variable discrepancy assertion. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

namespace Box
variable {W : Box F} {z d h m s r B : ℕ}

set_option maxHeartbeats 1500000 in
def exceptional (W : Box F) (d : ℕ) (P : F[X]) :=
  singular W.S W.E W.A W.a W.a' W.D P W.β W.γ d

set_option maxHeartbeats 1500000 in
theorem small_nonneg (W : Box F) (P : F[X]) (d : ℕ) : 0 ≤ W.small P d := by
  rw [small,regular]
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

set_option maxHeartbeats 1500000 in
theorem coeff_nonneg (W : Box F) (P : F[X]) (d j : ℕ) : 0 ≤ W.coeff P d j := by
  rw [coeff,boxNu]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)

set_option maxHeartbeats 1500000 in
theorem exceptional_nonneg (hw : W.S≠0) (P : F[X]) (d : ℕ) : 0 ≤ W.exceptional d P := by
  rw [exceptional,singular_identity hw]
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

set_option maxHeartbeats 1500000 in
theorem full_mass (hw : W.S≠0) (z : ℕ) :
    PairMix.mass W.D (fun P : M F z => W.coeff P.val z z)  ≤  1 := by
  let q := (Fintype.card F:ℝ)
  have hq : 0<q := by unfold q;positivity
  have b (P : M F z) :
      (if IsCoprime P.val W.D then W.coeff P.val z z else 0) ≤ q^z/q^(2*z) := by
    split
    · rename_i h
      rw [coeff,full_box _ _ _ _ _ _ _ P.property.1 P.property.2 h]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have t := lifts_le hw P.property.1 W.E W.A
      have e := t.trans_eq (congrArg (fun i => Fintype.card F^i) P.property.2)
      unfold q
      exact_mod_cast e
    positivity
  apply (sum_le_sum (s:=univ) (fun P _ => b P)).trans
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,two_mul,pow_add]
  change q^z*(q^z/(q^z*q^z)) ≤ 1
  field_simp
  exact le_rfl

set_option maxHeartbeats 1500000 in
theorem small_mass (hs : Scale F n B) (hw : W.Ready n z d m h s r) :
    PairMix.mass W.D (fun P : M F z => W.small P.val d)  ≤  (B:ℝ)^2 := by
  have hma := hw.hma
  have hn := hw.cut.zn
  have ht := hw.cut.short
  have hl := hw.cut.hz
  apply regular_mass hs.loss hw.hs hw.ha (by omega) (by omega)
  intro x y
  have u := mem_degreeLT.mp (hw.high _ x.property _ y.property)
  change (W.Y x.val y.val).natDegree ≤ 20*n
  by_cases e : W.Y x.val y.val=0
  · rw [e,natDegree_zero];omega
  have t := (natDegree_lt_iff_degree_lt e).mpr u
  omega

set_option maxHeartbeats 1500000 in
theorem exceptional_mass (hs : Scale F n B) (hw : W.Ready n z d m h s r) :
    (∑ P : M F z, W.exceptional d P.val)  ≤ 
      (B:ℝ)^3*((Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d)) := by
  have hd : (W.a*W.a').natDegree ≤ 20*n := by
    rw [natDegree_mul hw.ha hw.hb]
    have t := hw.hma
    have u := hw.hmb
    have p := hw.cut.align
    have q := hw.cut.zn
    omega
  apply (singular_mass hs.loss hw.hs hw.ha hw.hb hd hw.hd.ne_zero z d W.E W.A W.β W.γ).trans
  have b := mul_le_mul_of_nonneg_left hs.qle (sq_nonneg (B:ℝ))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity))
    (by positivity)).trans_eq ?_
  ring

set_option maxHeartbeats 1500000 in
theorem width_loss (hw : W.Ready n z d m h s r) (A : ℝ) (ha : 0 ≤ A) :
    A/(Fintype.card F:ℝ)^d  ≤  A*((Fintype.card F:ℝ)^(W.penalty r+W.deltaDeg m)/
      (Fintype.card F:ℝ)^h) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have t := hw.cut.width
  rw [←mul_div_assoc]
  apply (div_le_div_of_nonneg_left ha (by positivity)
    (pow_le_pow_right₀ hq (show h ≤ d by omega))).trans
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right ha (one_le_pow₀ hq)) (by positivity)

set_option maxHeartbeats 1500000 in
theorem pair_mix (hs : Scale F n B) (hd : Discrepancy F n B)
    (hw : W.Ready n z d m h s r) :
    (∑ p ∈ allPairs z W.D, localCorr W.S W.E W.A W.a W.a' W.D
        p.1.val p.2.val W.β W.γ z d)  ≤ 
      (B:ℝ)^48 * (Fintype.card F:ℝ)^(W.penalty r + W.deltaDeg m) / (Fintype.card F:ℝ)^h +
      (B:ℝ)^6 * (1+(Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d)) *
        (∑ P : M F z, singular W.S W.E W.A W.a W.a' W.D P.val W.β W.γ d) := by
  let q := (Fintype.card F:ℝ)
  let X := q^z/q^(2*d)
  let Y := q^(W.penalty r+W.deltaDeg m)/q^h
  have zn := hw.cut.zn
  have hz := hw.cut.hz
  have ma := hw.hma
  have mb := hw.hmb
  have hm := hw.cut.align
  have l := side_left hs.loss hw.hs hw.he hw.ha (by omega) zn hz.le W.a' W.D W.β W.γ
  have t := side_right hs.loss hw.hs hw.he hw.hb (by omega) zn hz.le W.a W.D W.β W.γ
  have p := width_loss hw ((B:ℝ)^2*2) (by positivity)
  have f (G : F[X]) (gm : G.Monic) (gz : G.natDegree ≤ z) :
      |W.disc z d G| ≤ (B:ℝ)^40*Y := by
    unfold Y q
    rw [←mul_div_assoc]
    exact hd hw G gm gz
  have a := PairMix.combine (D:=W.D) (z:=z) (X:=X) (Y:=Y)
    (r:=fun P => W.small P.val d) (u:=fun P => W.coeff P.val z z)
    (l:=fun P => W.coeff P.val d z) (t:=fun P => W.coeff P.val z d)
    (s:=fun P => W.exceptional d P.val) hs zn (fun _ => small_nonneg _ _ _)
    (fun _ => coeff_nonneg _ _ _ _) (fun _ => coeff_nonneg _ _ _ _)
    (fun _ => coeff_nonneg _ _ _ _) (fun _ => exceptional_nonneg hw.hs _ _)
    (by unfold X q;positivity) (by unfold Y q;positivity)
    (small_mass hs hw) (full_mass hw.hs z) (exceptional_mass hs hw)
    (l.trans p) (t.trans p) f
  have e (P : F[X]) : W.small P d+W.exceptional d P=W.coeff P d d := by
    rw [small,exceptional,singular,coeff]
    ring
  simp only [e] at a
  rw [mul_div_assoc]
  exact a

end Box
end FruitG1.LeftGain
end
end
end

-- LGMassLayer
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

open FruitG1.LeftGram
variable {k N f m h : ℕ}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem layer_le (hs : Scale F n B) (hd : Box.Discrepancy F n B)
    (hc : Cut n z d m h S.natDegree r) (hD : D ∈ M F r) (hS : S ≠ 0)
    {a a' : V F m} (ha : a ∈ frequencies F m) (ha' : a' ∈ frequencies F m)
    {e : F[X]} (hk : k+N=f) (ht : ∃ v, Tail f N e v) (helu : e ∈ V F k)
    (hm : m=k+(d+r+S.natDegree)+1) :
    localLayer S D z d r a.val a'.val (plusShift f N e a.val) (minusShift f N e a'.val) ≤
      (Fintype.card F:ℝ)^((content a.val a'.val).natDegree+(content S a.val).natDegree+
        (m-1-a.val.natDegree)) *
        ((B:ℝ)^48*(Fintype.card F:ℝ)^(S.natDegree+4*r)/(Fintype.card F:ℝ)^h +
          (B:ℝ)^9*(1+(Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d))*
            (Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d)) := by
  exact layer_of_mix hs (fun hw => Box.pair_mix hs hd hw) hc hD hS ha ha' hk ht helu hm

end FruitG1.LeftGain
end
end

-- LGLocalExpand
section
/-! Enlarge to all coprime pairs using the nonnegative Gram form.
A zero level on forbidden pairs deletes their entire off-diagonal contribution. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

variable {z H b f r n B : ℕ} {ψ : AddChar F ℂ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma covariance_at_zero (hQ : Q ≠ 0) (w : (Fin f → F) → ℂ) :
    covariance 0 Q w = 0 := by
  unfold covariance
  refine sum_eq_zero fun S hS => ?_
  have hh := mul_ne_zero hQ (mem_filter.mp hS).2
  simp [hh]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma modPairs_unit {p : M F z × M F z} {h : F[X]} (hp : p ∈ modPairs z h)
    (D : M F r) (hr : r < z) : IsCoprime p.1.val D.val ∧ IsCoprime p.2.val D.val := by
  have hu {P : M F z} (hP : P ∈ primes z h) : IsCoprime P.val D.val := by
    apply (mem_filter.mp hP).2.1.coprime_iff_not_dvd.mpr
    intro hd
    have ht := natDegree_le_of_dvd hd D.property.1.ne_zero
    rw [P.property.2,D.property.2] at ht
    exact hr.not_ge ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ⟨hu h₁,hu h₂⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem expand_cov (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hz : H ≤ z) (hn : z ≤ n) (hb : b < z) (hr : r < b) (hf : f+2*r+1 = z+H+b)
    (h : F[X]) (J : M F r → F[X]) :
    (∑ p ∈ modPairs z h, ∑ D : M F r, ‖leftGram (p.1.val*p.2.val*J D)
      (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
    (Fintype.card F:ℝ)^(2*z) * (16*(B:ℝ)^2*(Fintype.card F:ℝ)^(f+2*H+b-r+1)) +
      2*(∑ D : M F r, ∑ p ∈ allPairs z D.val,
        covariance (p.1.val*p.2.val*J D) (p.1.val*p.2.val)
          (centered ψ p.1.val p.2.val D.val H b f)) := by
  let good := fun (D : M F r) (p : M F z × M F z) =>
    IsCoprime p.1.val D.val ∧ IsCoprime p.2.val D.val
  let T := (univ : Finset (M F z × M F z)).filter fun p => IsCoprime p.1.val p.2.val
  let L := fun (p : M F z × M F z) (D : M F r) =>
    if good D p then p.1.val*p.2.val*J D else 0
  have hT : modPairs z h ⊆ T := fun _ hp => mem_filter.mpr ⟨mem_univ _,coprime_modPairs hp⟩
  have hL (p : M F z × M F z) (D : M F r) : p.1.val*p.2.val ∣ L p D := by
    unfold L
    split
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  have hu : (T.card : ℝ) ≤ (Fintype.card F:ℝ)^(2*z) := by
    have ht := card_le_univ T
    rw [Fintype.card_prod,card_M,← pow_add,← two_mul] at ht
    exact_mod_cast ht
  have he (D : M F r) : allPairs z D.val = T.filter (good D) := by
    ext p
    simp only [allPairs,T,good,mem_filter,mem_univ,true_and]
    tauto
  refine le_trans ?_ ((enlarge_pairs budget hψ hz hn hb.le hr.le hf L hL hT
    (fun p hp => (mem_filter.mp hp).2)).trans ?_)
  · apply le_of_eq
    refine sum_congr rfl fun p hp => sum_congr rfl fun D _ => ?_
    have hg : good D p := modPairs_unit hp D (hr.trans hb)
    rw [show L p D = p.1.val*p.2.val*J D from ite_eq_left hg]
  · refine add_le_add (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
    apply le_of_eq
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    conv_rhs => rw [he D,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold L
    by_cases hg : good D p
    · rw [ite_eq_left hg,ite_eq_left hg]
    · rw [ite_eq_right hg,ite_eq_right hg]
      exact covariance_at_zero (mul_ne_zero p.1.property.1.ne_zero p.2.property.1.ne_zero) _


end FruitG1.LeftGain
end
end

-- LGLocalAbsorb
section
/-! Both the original left Gram estimate and the enlarged covariance fit
the same real exponent. The finite bound for the widened interval is explicit. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

variable {n B : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem absorb_window {e : ℝ} (he : 1 ≤ e) (hs : Scale F n B)
    (hb : (B:ℝ) ≤ (Fintype.card F : ℝ)^e) (hw : Widened F n B)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : LeftBound ψ n e := by
  intro z H b f r hz hH hHz hbz hr hf hwin h J
  have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  by_cases ho : 2*b ≤ z+H
  · refine (FruitG1.LeftGram.left_bound (scale_budget he hs hb) hz hH hHz hbz hr hf ho hψ h
      (fun p D => p.1.val*p.2.val*J D) (fun _ _ _ => dvd_mul_right _ _)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hq
    linarith only [he]
  obtain ⟨h₁,h₂⟩ := hwin.resolve_left ho
  have hc := hw hψ hz hH hHz hbz hr hf (lt_of_not_ge ho) h₁ h₂ J
  refine (expand_cov hs.loss hψ hHz.le hz hbz hr hf h J).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  have heq : 2*z+(f+2*H+b-r) = 2*z+f+2*H+b-r := by omega
  calc
    _ = 16*(B:ℝ)^2*(Fintype.card F : ℝ)*(Fintype.card F : ℝ)^(2*z+f+2*H+b-r) + 2*((B:ℝ)^53*(Fintype.card F : ℝ)^(2*z+f+2*H+b-r)) := by
      rw [pow_succ (Fintype.card F : ℝ) (f+2*H+b-r),← heq,pow_add (Fintype.card F : ℝ) (2*z) (f+2*H+b-r)]
      ring
    _ ≤ _ := local_cost_power hq hs.qle hs.large he hb (Nat.le_add_right _ _)


end FruitG1.LeftGain
end
end

-- LGFinal
section
/-! A widened left Gram estimate for all finite fields. The level has
the shape P R J(D) occurring in Cusp.levelMod. -/
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open FruitG1.Collapse

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {n B : ℕ}

theorem all_layers (hs : Scale F n B) : LayerEstimate F n B := by
  intro S D z d m h r k N f hc hD hS a a' ha ha' e hk ht he hm
  exact layer_le hs (Box.discrepancy hs) hc hD hS ha ha' hk ht he hm

theorem wide_covariance (hs : Scale F n B) : Widened F n B :=
  widened hs (all_layers hs)

theorem left_bound {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, LeftBound ψ n (η*n) := by
  filter_upwards [eventual_scale F hη, eventually_budget F hη] with n hscale hbudget
  obtain ⟨B,hs,hb⟩ := hscale
  obtain ⟨_,hw⟩ := hbudget
  exact absorb_window hw.unit hs hb (wide_covariance hs) hψ


end FruitG1.LeftGain
end
end
