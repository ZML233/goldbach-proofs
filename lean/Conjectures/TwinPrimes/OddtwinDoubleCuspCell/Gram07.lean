import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram06
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram03

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGMassSparse
section
/-! Singular occurrences are counted by the first nonzero factor, its
leading coefficient, and an upper bound for the remaining fibre. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem factor_count {ι : Type} (I : Finset ι) (U W : ι → F[X])
    (budget : lossAt F (20*n) B) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (haa : (a*a').natDegree ≤ 20*n) {K : ℕ}
    (hc : ∀ w : F[X],
      (I.filter fun i => U i * W i = a*a' ∧ U i = w).card ≤ K) :
    (∑ i ∈ I, if U i*W i = a*a' then (1:ℕ) else 0) ≤ B*Fintype.card F*K := by
  have hn := mul_ne_zero ha ha'
  let J := monicDivisors (a*a') ×ˢ (univ : Finset F)
  let decode := fun p : F[X] × F => C p.2 * p.1
  calc
    _ ≤ ∑ i ∈ I, ∑ p ∈ J, if U i * W i = a*a' ∧ U i = decode p then (1:ℕ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : U i * W i = a*a'
      · have hu : U i ≠ 0 := by
          intro he
          exact hn (by rw [← h,he,zero_mul])
        have hp : (normalize (U i),(U i).leadingCoeff) ∈ J := by
          exact mem_product.mpr ⟨(mem_monicDivisors_iff hn).mpr
            ⟨monic_normalize hu, (normalize_associated _).dvd.trans
              ⟨_,h.symm⟩⟩,mem_univ _⟩
        refine le_trans ?_ (single_le_sum (f := fun p =>
          if U i * W i = a*a' ∧ U i = decode p then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) hp)
        simp only [h,decode,leadingCoeff_mul_normalize,ite_true,true_and,le_refl]
      · rw [ite_eq_right h]
        exact Nat.zero_le _
    _ ≤ ∑ _p ∈ J, K := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact hc (decode p)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      unfold J
      rw [card_product,card_univ]
      exact Nat.mul_le_mul_right _ (budget _ hn haa)

/- The actual affine factor of the determinant in one variable. -/
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def affineFactor (S E a D β : F[X]) (x : F[X]) : F[X] :=
  a*E+S*(β+D*x)

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem affineFactor_inj (hS : S ≠ 0) (hD : D ≠ 0) (E a β : F[X]) :
    Function.Injective (affineFactor S E a D β) := by
  intro x y h
  unfold affineFactor at h
  exact mul_left_cancel₀ hD (add_left_cancel (mul_left_cancel₀ hS (add_left_cancel h)))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem singular_identity (hS : S ≠ 0) (E A a a' D P β γ : F[X]) (d : ℕ) :
    singular S E A a a' D P β γ d =
      (∑ x : V F d, ∑ y : V F d,
      if affineFactor S E a D β x.val * affineFactor S A a' D γ y.val = a*a'
        then (nu S E A a a' P (β+D*x.val) (γ+D*y.val) : ℝ) else 0) /
        (Fintype.card F:ℝ)^(2*d) := by
  unfold singular boxNu regular
  rw [← two_mul,← sub_div]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hn : nu S E A a a' P (β+D*x.val) (γ+D*y.val) = 0
  · simp [hn]
  have hdet := (nu_det_exact hS hn).2
  have hiff : affineFactor S E a D β x.val * affineFactor S A a' D γ y.val = a*a' ↔
      detQ S E A a a' (β+D*x.val) (γ+D*y.val) = 0 := by
    unfold affineFactor
    rw [← sub_eq_zero,← hdet,mul_eq_zero,or_iff_left hS]
  by_cases hh : detQ S E A a a' (β+D*x.val) (γ+D*y.val) = 0 <;> simp [hiff,hh]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def singularCount (S E A a a' D β γ : F[X]) (d : ℕ) : ℕ :=
  ∑ x : V F d, ∑ y : V F d, if
    affineFactor S E a D β x.val * affineFactor S A a' D γ y.val = a*a'
    then 1 else 0

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem singular_charge (budget : lossAt F (20*n) B) (hS : S ≠ 0) (ha : a ≠ 0)
    (ha0 : a.natDegree ≤ 20*n) (z d : ℕ) (E A a' D β γ : F[X]) :
    (∑ P : M F z, singular S E A a a' D P.val β γ d) ≤
      (singularCount S E A a a' D β γ d : ℝ)*((B:ℝ)*(Fintype.card F:ℝ)^z) /
      (Fintype.card F:ℝ)^(2*d) := by
  simp_rw [singular_identity hS]
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold singularCount
  simp only [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  by_cases h : affineFactor S E a D β x.val * affineFactor S A a' D γ y.val = a*a'
  · simp only [h,ite_true,Nat.cast_one,one_mul]
    exact nu_mass budget hS ha ha0 z E A a' _ _
  · simp [h]

end FruitG1.LeftGain
end
end

-- LGMassSingular
section
/-! The singular determinant stratum in one short box. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem singular_count (budget : lossAt F (20*n) B)
    (hS : S ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (haa : (a*a').natDegree ≤ 20*n)
    (hD : D ≠ 0) (d : ℕ) (E A β γ : F[X]) :
    singularCount S E A a a' D β γ d ≤ B*Fintype.card F := by
  let U := fun p : V F d × V F d => affineFactor S E a D β p.1.val
  let W := fun p : V F d × V F d => affineFactor S A a' D γ p.2.val
  let I := (univ ×ˢ univ : Finset (V F d × V F d))
  have he : singularCount S E A a a' D β γ d =
      ∑ p ∈ I, if U p * W p = a*a' then (1:ℕ) else 0 := by
    unfold I
    rw [sum_product]
    rfl
  rw [he]
  refine (factor_count I U W budget ha ha' haa (K:=1) ?_).trans_eq (mul_one _)
  intro w
  refine card_le_one.mpr fun p hp q hq => ?_
  obtain ⟨_,hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨_,hq,hq'⟩ := mem_filter.mp hq
  have hu := hp'.trans hq'.symm
  have hne : U p ≠ 0 := by
    intro hh
    exact mul_ne_zero ha ha' (by rw [← hp,hh,zero_mul])
  have hW : W p = W q := mul_left_cancel₀ hne (by rw [hp,hu,hq])
  exact Prod.ext (Subtype.ext (affineFactor_inj hS hD E a β hu))
    (Subtype.ext (affineFactor_inj hS hD A a' γ hW))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem singular_mass (budget : lossAt F (20*n) B)
    (hS : S ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (haa : (a*a').natDegree ≤ 20*n)
    (hD : D ≠ 0) (z d : ℕ) (E A β γ : F[X]) :
    (∑ P : M F z, singular S E A a a' D P.val β γ d) ≤
      (B:ℝ)^2 * Fintype.card F * (Fintype.card F:ℝ)^z /
      (Fintype.card F:ℝ)^(2*d) := by
  have ha0 := (natDegree_le_of_dvd (dvd_mul_right a a') (mul_ne_zero ha ha')).trans haa
  refine (singular_charge budget hS ha ha0 z d E A a' D β γ).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc : (singularCount S E A a a' D β γ d : ℝ) ≤ (B:ℝ)*Fintype.card F := by
    exact_mod_cast singular_count budget hS ha ha' haa hD d E A β γ
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (B:ℝ)*(Fintype.card F:ℝ)^z)).trans_eq ?_
  ring

end FruitG1.LeftGain
end
end

-- LGMassUnits
section
/-! Support of the zero determinant over simultaneous shifts.
The congruence class modulo S need not be a prime or a monic polynomial. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem residue_count {ι : Type} (I : Finset ι) (hS : S ≠ 0) (a w : F[X])
    (E : ι → V F S.natDegree) (hinj : Set.InjOn E I)
    (he : ∀ i ∈ I, S ∣ a * (E i).val - w) :
    I.card ≤ Fintype.card F ^ (content S a).natDegree := by
  rcases I.eq_empty_or_nonempty with hi|⟨i,hi⟩
  · rw [hi,card_empty]
    exact Nat.zero_le _
  have hm := monic_normalize hS
  obtain ⟨hG,ha,u,v,huv⟩ := content_spec hm a
  obtain ⟨hg,hgs⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hG
  have hd : content (normalize S) a ∣ content S a :=
    (EuclideanDomain.dvd_gcd ha (hgs.trans (normalize_associated S).dvd)).trans
      (normalize_associated _).symm.dvd
  have hc : content S a ≠ 0 := by
    intro h
    have hgs : content S a ∣ S :=
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right a S)
    exact hS (zero_dvd_iff.mp (h ▸ hgs))
  have hle := natDegree_le_of_dvd hd hc
  obtain ⟨hr,heq,_⟩ := div_monic_of_mem_monicDivisors hm hG
  have hdeg := congrArg natDegree heq
  rw [hg.natDegree_mul hr,natDegree_normalize] at hdeg
  refine le_trans ?_ ((card_V_dvd_sub_le hr.ne_zero (E i).val S.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card_of_injOn E ?_ hinj
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hx : normalize S ∣ a*((E j).val - (E i).val) := by
    apply (normalize_associated S).dvd.trans
    rw [mul_sub]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (he j hj) (he i hi)
  apply (mul_dvd_mul_iff_left hg.ne_zero).mp
  rw [heq,huv,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hx u)
    (dvd_mul_of_dvd_right (dvd_mul_right (normalize S) _) v)

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem shifted_box_inj (hS : S ≠ 0) (hD : D.Monic) (hr : D.natDegree = r)
    {t t' : V F r} {x x' : V F d} (E a U : F[X])
    (he : affineFactor S E a D (U+t.val) x.val = affineFactor S E a D (U+t'.val) x'.val) :
    t = t' ∧ x = x' := by
  unfold affineFactor at he
  have h := mul_left_cancel₀ hS (add_left_cancel he)
  have ht : D ∣ t.val-t'.val := by
    exact ⟨x'.val-x.val,by linear_combination h⟩
  have ht' := low_eq ht hr
  subst t'
  exact ⟨rfl,Subtype.ext (mul_left_cancel₀ hD.ne_zero (add_left_cancel h))⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem unit_pair_inj {p q : V F S.natDegree × V F S.natDegree}
    (hp : p ∈ unitsAt S) (hq : q ∈ unitsAt S) (he : p.1 = q.1) : p = q := by
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  rw [he] at h₁
  refine Prod.ext he (low_eq ?_ rfl)
  apply (inverse_unit h₂).symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
abbrev UnitTuple (F : Type) [Field F] (S : F[X]) (r d : ℕ) :=
  (V F S.natDegree × V F S.natDegree) × V F r × V F r × V F d × V F d

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def allTuples (S : F[X]) (r d : ℕ) : Finset (UnitTuple F S r d) :=
  unitsAt S ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def firstFactor (a D b : F[X]) (i : UnitTuple F S r d) : F[X] :=
  affineFactor S i.1.1.val a D (baseL S i.1.1.val a b d r i.2.1.val) i.2.2.2.1.val

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def lastFactor (a' D b' : F[X]) (i : UnitTuple F S r d) : F[X] :=
  affineFactor S i.1.2.val a' D (baseR S i.1.2.val a' b' d r i.2.2.1.val) i.2.2.2.2.val

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem tuple_inj (hS : S ≠ 0) (hD : D.Monic) (hr : D.natDegree = r)
    {i j : UnitTuple F S r d} (hi : i ∈ allTuples S r d) (hj : j ∈ allTuples S r d)
    (b b' : F[X]) (he : i.1.1 = j.1.1)
    (hu : firstFactor a D b i = firstFactor a D b j)
    (hw : lastFactor a' D b' i = lastFactor a' D b' j) : i = j := by
  have hp := unit_pair_inj (mem_product.mp hi).1 (mem_product.mp hj).1 he
  unfold firstFactor at hu
  unfold lastFactor at hw
  rw [hp] at hu hw
  obtain ⟨ht,hx⟩ := shifted_box_inj hS hD hr _ _ _ hu
  obtain ⟨ht',hy⟩ := shifted_box_inj hS hD hr _ _ _ hw
  exact Prod.ext hp (Prod.ext ht (Prod.ext ht' (Prod.ext hx hy)))

end FruitG1.LeftGain
end
end

-- LGMassTotal
section
/-! Summing the exceptional factorization over all inverse classes and
the two shifts costs only the content of a with S. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem tuple_count (budget : lossAt F (20*n) B) (hS : S ≠ 0)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (haa : (a*a').natDegree ≤ 20*n)
    (hD : D.Monic) (hr : D.natDegree = r) (d : ℕ) (b₁ b₂ : F[X]) :
    (∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r,
      singularCount S p.1.val p.2.val a a' D (baseL S p.1.val a b₁ d r t.val)
        (baseR S p.2.val a' b₂ d r t'.val) d) ≤
      B*Fintype.card F*Fintype.card F^(content S a).natDegree := by
  let I := allTuples S r d
  let U : UnitTuple F S r d → F[X] := firstFactor a D b₁
  let W : UnitTuple F S r d → F[X] := lastFactor a' D b₂
  refine le_trans (b := ∑ i ∈ I, if U i * W i = a*a' then (1:ℕ) else 0) ?_ ?_
  · unfold I allTuples
    simp only [sum_product,singularCount,U,W,firstFactor,lastFactor,le_refl]
  refine factor_count I U W budget ha ha' haa fun w => ?_
  refine residue_count _ hS a w (fun i => i.1.1) ?_ ?_
  · intro i hi j hj he
    obtain ⟨hi,hi',hiw⟩ := mem_filter.mp hi
    obtain ⟨hj,hj',hjw⟩ := mem_filter.mp hj
    have hu := hiw.trans hjw.symm
    have hne : U i ≠ 0 := by
      intro hz
      exact mul_ne_zero ha ha' (by rw [← hi',hz,zero_mul])
    have hw : W i = W j := mul_left_cancel₀ hne (by rw [hi',hu,hj'])
    exact tuple_inj hS hD hr hi hj b₁ b₂ he hu hw
  · intro i hi
    rw [← (mem_filter.mp hi).2.2]
    unfold U firstFactor affineFactor
    rw [sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem singular_total (budget : lossAt F (20*n) B) (hS : S ≠ 0)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (haa : (a*a').natDegree ≤ 20*n)
    (hD : D.Monic) (hr : D.natDegree = r) (z d : ℕ) (b₁ b₂ : F[X]) :
    (∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r, ∑ P : M F z,
       singular S p.1.val p.2.val a a' D P.val (baseL S p.1.val a b₁ d r t.val)
        (baseR S p.2.val a' b₂ d r t'.val) d) ≤
      (B:ℝ)^2*Fintype.card F*(Fintype.card F:ℝ)^(z+(content S a).natDegree) /
        (Fintype.card F:ℝ)^(2*d) := by
  let q : ℝ := Fintype.card F
  have hq : 0 ≤ q := Nat.cast_nonneg _
  let C := fun (p : V F S.natDegree × V F S.natDegree) (t t' : V F r) =>
    singularCount S p.1.val p.2.val a a' D (baseL S p.1.val a b₁ d r t.val)
        (baseR S p.2.val a' b₂ d r t'.val) d
  have hc : (∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r, (C p t t':ℝ)) ≤
      (B:ℝ)*q*q^(content S a).natDegree := by
    unfold C q
    exact_mod_cast tuple_count budget hS ha ha' haa hD hr d b₁ b₂
  have ha0 := (natDegree_le_of_dvd (dvd_mul_right a a') (mul_ne_zero ha ha')).trans haa
  refine le_trans (b := ∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r,
    (C p t t':ℝ)*((B:ℝ)*q^z)/q^(2*d)) ?_ ?_
  · refine sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
    exact singular_charge budget hS ha ha0 z d p.1.val p.2.val a' D _ _
  simp only [← sum_div,← sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (B:ℝ)*q^z)).trans_eq ?_
  unfold q
  rw [pow_add]
  ring

end FruitG1.LeftGain
end
end

-- LGMassShift
section
/-! Degree control for the two high corrections before opening residue boxes.
The cancellation of the product uses the full inverse-tail relation. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

open CGU FruitG1.LeftGram

variable {k N f ℓ m : ℕ} {e : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem shift_deg (hk : k+N=f) (ht : ∃ v, Tail f N e v) (he : e ∈ V F k)
    (hm : m=k+ℓ+1) (ha : a ∈ V F m) (ha' : a' ∈ V F m) :
    plusShift f N e a ∈ V F m ∧ minusShift f N e a' ∈ V F m ∧
    plusShift f N e a-a ∈ V F a.natDegree ∧
    plusShift f N e a*minusShift f N e a'-a*a' ∈ V F (m+ℓ) := by
  have hp := (shift_degs ha he hk).1
  refine ⟨hp,(shift_degs ha' he hk).2,?_,?_⟩
  · have h₁ : a ∈ degreeLT F (a.natDegree+1) := by
      by_cases hn : a = 0
      · simp [hn]
      · rw [mem_lt_iff hn]
        omega
    have h₂ : e*X^N ∈ degreeLT F f := hk ▸ X_pow_mul_LT e k N he
    rw [plusShift,add_sub_cancel_left]
    exact high_lt (mul_mem_LT _ _ _ _ h₁ h₂)
  · obtain ⟨v,hv⟩ := ht
    have hmate := tail_mate hv
    obtain ⟨u,_,hv,hu,huv⟩ := hv
    have e₁ := shift_err (l := ℓ) (f := f) ha hu (by omega)
    have e₂ := shift_err (l := ℓ) (f := f) ha' hmate (by omega)
    have hv' : X^f-v ∈ degreeLT F (f+1) :=
      (degreeLT F _).sub_mem (by rw [mem_degreeLT, degree_X_pow,Nat.cast_lt]; omega)
        (LT_mono (Nat.le_succ f) hv)
    have hm₁ : a ∈ degreeLT F (m-1+1) := LT_mono (by omega) ha
    have hm₂ : a' ∈ degreeLT F (m-1+1) := LT_mono (by omega) ha'
    have h₁ : a*(a'*((u-v)*X^f-u*v)) ∈ V F (m+ℓ+(f+f)) := by
      exact LT_mono (by omega) (mul_mem_LT _ _ _ _ hm₁ (mul_mem_LT _ _ _ _ hm₂ huv))
    have e₁' : a*u-a*(e*X^N) /ₘ X^f * X^f ∈ degreeLT F (ℓ+f+1) := by
      simpa only [Nat.add_right_comm ℓ 1 f] using e₁
    have e₂' : a'*v-a'*mate f N e /ₘ X^f * X^f ∈ degreeLT F (ℓ+f+1) := by
      simpa only [Nat.add_right_comm ℓ 1 f] using e₂
    have h₂ := mul_mem_LT _ _ _ _ e₁' (mul_mem_LT _ _ _ _ hm₂ hv')
    have h₃ := mul_mem_LT _ _ _ _ e₂' (X_pow_mul_LT _ _ f hp)
    apply LT_of_X_pow_mul _ _ (f+f)
    convert (V F (m+ℓ+(f+f))).add_mem
      ((V F _).sub_mem h₁ (LT_mono (by omega) h₂)) (LT_mono (by omega) h₃) using 1
    rw [pow_add,plusShift,minusShift]
    ring

end FruitG1.LeftGain
end
end

-- LGMassReady
section
/-! Actual short boxes obtained from the two inverse-tail shifts. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

open CGU FruitG1.LeftGram

variable {ℓ k N f m h : ℕ} {e : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem base_err (hS : S ≠ 0) (hD : D ∈ M F r) (t : V F r)
    {x : F[X]} (hx : x ∈ V F d)
    (E a b w : F[X]) (hw : w ∈ V F (d+r+S.natDegree+1)) :
    a*E + S*((b-a*E-w)/S+t.val+D*x)-b ∈ V F (d+r+S.natDegree+1) := by
  let U := b-a*E-w
  have hrem : U % S ∈ V F S.natDegree := by
    rw [mem_degreeLT,← degree_eq_natDegree hS]
    exact degree_mod_lt U hS
  have hs : S ∈ degreeLT F (S.natDegree+1) := (mem_lt_iff hS).mpr (by omega)
  have hd : D ∈ degreeLT F (r+1) :=
    (mem_lt_iff hD.1.ne_zero).mpr (by rw [hD.2]; omega)
  have h₁ := mul_mem_LT _ _ _ _ hs t.property
  have h₂ := mul_mem_LT _ _ _ _ hs (mul_mem_LT _ _ _ _ hd hx)
  have hu := EuclideanDomain.mod_add_div U S
  convert (V F (d+r+S.natDegree+1)).sub_mem
    ((V F _).add_mem (LT_mono (by omega) h₁) (LT_mono (by omega) h₂))
    ((V F _).add_mem (LT_mono (by omega) hrem) hw) using 1
  unfold U at *
  linear_combination hu

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem adjust_boxes (hc : Cut n z d m h S.natDegree r) (hD : D ∈ M F r) (hS : S ≠ 0)
    (he : S ∣ E*A-1) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hma : a.natDegree < m) (hmb : a'.natDegree < m)
    (t t' : V F r) {b b' : F[X]} (hb : b ∈ V F m) (hb' : b' ∈ V F m)
    (htop : b-a ∈ V F a.natDegree)
    (hpair : b*b'-a*a' ∈ V F (m+(d+r+S.natDegree))) :
    (Box.mk S E A a a' D (baseL S E a b d r t.val)
      (baseR S A a' b' d r t'.val)).Ready n z d m h S.natDegree r := by
  let W := Box.mk S E A a a' D (baseL S E a b d r t.val) (baseR S A a' b' d r t'.val)
  let ℓ := d+r+S.natDegree
  have hℓ : ℓ+1 < m := hc.room
  let J : F[X] := C S.leadingCoeff * X^ℓ
  have hj : J ∈ V F (ℓ+1) := by
    rw [add_comm]
    refine X_pow_mul_LT (C S.leadingCoeff) 1 ℓ ?_
    rw [mem_degreeLT]
    exact (degree_C_le.trans_lt (by simp))
  have hL (x) (hx : x ∈ V F d) : W.U x-b ∈ V F (ℓ+1) := base_err hS hD t hx E a b J hj
  have hR (y) (hy : y ∈ V F d) : W.Vv y-b' ∈ V F (ℓ+1) := by
    have hy' := base_err hS hD t' hy A a' b' (-J) ((V F _).neg_mem hj)
    rw [sub_neg_eq_add] at hy'
    exact hy'
  have hu (x) (hx : x ∈ V F d) : W.U x ∈ V F m := by
    simpa only [sub_add_cancel] using (V F m).add_mem (LT_mono hℓ.le (hL x hx)) hb
  have hv (y) (hy : y ∈ V F d) : W.Vv y ∈ V F m := by
    simpa only [sub_add_cancel] using (V F m).add_mem (LT_mono hℓ.le (hR y hy)) hb'
  refine ⟨hc,hS,rfl,he,ha,ha',hma,hmb,hD.1,hD.2,hu,hv,?_,?_⟩
  · change ℓ < a.natDegree → ∀ x ∈ V F d, (W.U x).natDegree = a.natDegree
    intro hdeg x hx
    have hsmall : W.U x-a ∈ V F a.natDegree := by
      simpa only [sub_add_sub_cancel] using
        (V F _).add_mem (LT_mono hdeg (hL x hx)) htop
    have hlt : (W.U x-a).degree < a.degree := by
      rw [degree_eq_natDegree ha]
      exact mem_degreeLT.mp hsmall
    simpa only [add_sub_cancel] using natDegree_add_eq_left_of_degree_lt hlt
  · intro x hx y hy
    change detQ S E A a a' (W.lx x) (W.ry y) ∈ V F (z+(d-h))
    apply (mul_lt_iff hS _ _).mp
    have hnum : S ∣ (a*E+S*W.lx x)*(a'*A+S*W.ry y)-a*a' := by
      obtain ⟨i,hi⟩ := he
      exact ⟨a*a'*i+a*E*W.ry y+a'*A*W.lx x+S*W.lx x*W.ry y,by linear_combination a*a'*hi⟩
    rw [detQ,EuclideanDomain.mul_div_cancel' hS hnum]
    change W.U x * W.Vv y - a*a' ∈ V F (z+(d-h)+S.natDegree)
    have hp : z+(d-h)+S.natDegree = ℓ+m := by
      have h₁ := hc.align
      have h₂ := hc.width
      unfold ℓ
      omega
    rw [hp]
    have hq : b*b'-a*a' ∈ V F (ℓ+m) := by rw [add_comm]; exact hpair
    convert (V F (ℓ+m)).add_mem ((V F _).add_mem
      (mul_mem_LT _ _ _ _ (hL x hx) (hv y hy))
      (mul_mem_LT _ _ _ _ (hR y hy) hb)) hq using 1
    ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem prepared (hc : Cut n z d m h S.natDegree r) (hD : D ∈ M F r)
    (hS : S ≠ 0) (he : S ∣ E*A-1) {a a' : V F m}
    (ha : a ∈ frequencies F m) (ha' : a' ∈ frequencies F m)
    (t t' : V F r) {e : F[X]} (hk : k+N=f) (ht : ∃ v, Tail f N e v)
    (helu : e ∈ V F k) (hm : m=k+(d+r+S.natDegree)+1) :
    let β := baseL S E a.val (plusShift f N e a.val) d r t.val
    let γ := baseR S A a'.val (minusShift f N e a'.val) d r t'.val
    (Box.mk S E A a.val a'.val D β γ).Ready n z d m h S.natDegree r := by
  obtain ⟨hb,hb',htop,hpair⟩ := shift_deg hk ht helu hm a.property a'.property
  have ha₀ := (mem_filter.mp ha).2
  have ha₁ := (mem_filter.mp ha').2
  exact adjust_boxes hc hD hS he ha₀ ha₁ (degree_nonzero ha₀) (degree_nonzero ha₁)
    t t' hb hb' htop hpair

end FruitG1.LeftGain
end
end

-- LGLocalUnits
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma unitsAt_card (_hs : S ≠ 0) :
    (unitsAt S).card ≤ Fintype.card F ^ S.natDegree := by
  rw [← card_V F S.natDegree, ← card_univ]
  refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
  rintro ⟨x,y⟩ hxy ⟨v,w⟩ hvw h
  change x=v at h
  subst v
  have hy : S ∣ x.val*y.val-1 := (mem_filter.mp hxy).2
  have hw : S ∣ x.val*w.val-1 := (mem_filter.mp hvw).2
  have d := dvd_sub hy hw
  rw [sub_sub_sub_cancel_right, ← mul_sub] at d
  have hd := (LocalArith.isUnit_left hy).dvd_of_dvd_mul_left d
  refine Prod.ext rfl (Subtype.ext (sub_eq_zero.mp ?_))
  change y.val-w.val = 0
  by_contra h
  have hdeg := (V F S.natDegree).sub_mem y.property w.property
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h] at hdeg
  exact (not_lt_of_ge (natDegree_le_of_dvd hd h)) hdeg


end FruitG1.LeftGain
end
end

-- LGMassReduction
section
/-! A complete fixed-frequency layer, including the singular determinant.
The regular estimate uses Box.Discrepancy with precisely the fixed input
box produced by the two inverse-tail corrections. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

open FruitG1.LeftGram

variable {k N f m h : ℕ} {e : F[X]}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem layer_algebra {q C M : ℝ} (hq : 1 ≤ q) (hC : q ≤ C)
    (_hM : 0 ≤ M) (s r z d h i j l : ℕ) (hcard : M ≤ q^s) :
    M*(q^r*(q^r*(C^48*q^(i+j+2*r+l)/q^h))) +
      C^6*(1+q^z/q^(2*d))*(C^2*q*q^(z+j)/q^(2*d)) ≤
    q^(i+j+l)*(C^48*q^(s+4*r)/q^h + C^9*(1+q^z/q^(2*d))*q^z/q^(2*d)) := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hc : 0 < C := hp.trans_le hC
  rw [mul_add (q^(i+j+l))]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hcard (by positivity :
        0 ≤ q^r*(q^r*(C^48*q^(i+j+2*r+l)/q^h)))).trans_eq ?_
    rw [show s+4*r = s+r+r+r+r by omega,show 2*r = r+r by omega]
    simp only [pow_add]
    ring
  · have hpow := pow_le_pow_right₀ hq (show z+j ≤ z+(i+j+l) by omega)
    have hle := mul_le_mul hC hpow (by positivity) hc.le
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C^2)
    have hs := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm
      (by positivity : 0 ≤ q^(2*d))) (by positivity : 0 ≤ C^6*(1+q^z/q^(2*d)))
    rw [pow_add q z (i+j+l)] at hs
    refine le_trans (le_of_eq ?_) (hs.trans_eq ?_) <;> ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem layer_of_mix (hs : Scale F n B)
    (hpair : ∀ {W : Box F}, W.Ready n z d m h S.natDegree r →
     (∑ p ∈ allPairs z W.D, localCorr W.S W.E W.A W.a W.a' W.D
        p.1.val p.2.val W.β W.γ z d) ≤
      (B:ℝ)^48 * (Fintype.card F:ℝ)^(W.penalty r + W.deltaDeg m) / (Fintype.card F:ℝ)^h +
      (B:ℝ)^6 * (1+(Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d)) *
        (∑ P : M F z, singular W.S W.E W.A W.a W.a' W.D P.val W.β W.γ d))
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
  let q := (Fintype.card F:ℝ)
  let i := (content a.val a'.val).natDegree
  let j := (content S a.val).natDegree
  let l := m-1-a.val.natDegree
  let b₁ := plusShift f N e a.val
  let b₂ := minusShift f N e a'.val
  let L := (B:ℝ)^48*q^(i+j+2*r+l)/q^h
  let R := (B:ℝ)^6*(1+q^z/q^(2*d))
  let err := fun (p : V F S.natDegree × V F S.natDegree) (t t' : V F r) =>
      ∑ P : M F z, singular S p.1.val p.2.val a.val a'.val D P.val
        (baseL S p.1.val a.val b₁ d r t.val) (baseR S p.2.val a'.val b₂ d r t'.val) d
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ := zero_lt_one.trans_le hq
  have hr : 0 ≤ R := by unfold R; positivity
  have ha₀ := (mem_filter.mp ha).2
  have ha₁ := (mem_filter.mp ha').2
  have haa : (a.val*a'.val).natDegree ≤ 20*n := by
    rw [natDegree_mul ha₀ ha₁]
    have hz := hc.zn
    have hcut := hc.align
    have h₀ := degree_nonzero ha₀
    have h₁ := degree_nonzero ha₁
    omega
  have hex : (∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r, err p t t') ≤
      (B:ℝ)^2*q*q^(z+j)/q^(2*d) :=
    singular_total hs.loss hS ha₀ ha₁ haa hD.1 hD.2 z d b₁ b₂
  unfold localLayer
  refine le_trans (b := ∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r, (L+R*err p t t')) ?_ ?_
  · refine sum_le_sum fun p hp => sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
    have hw := prepared hc hD hS (mem_filter.mp hp).2 ha ha' t t' hk ht helu hm
    have hx := hpair hw
    simp only [Box.penalty,Box.common,Box.overlap,Box.deltaDeg] at hx
    exact hx
  · simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]
    have hu : ((unitsAt S).card:ℝ) ≤ q^S.natDegree := by unfold q; exact_mod_cast unitsAt_card hS
    refine le_trans ?_ (layer_algebra hq hs.qle (Nat.cast_nonneg _) S.natDegree r z d h i j l hu)
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hex hr)
    unfold L q
    exact le_of_eq (by ac_rfl)

end FruitG1.LeftGain
end
end

-- LGBadCount
section
/-! Uniform support bound at the exceptional primes.
Use the parameter-uniform smooth polynomial estimate from the verified
reflection engine. The polynomial K need not be monic. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 750000 in
theorem mu_coprime (hP : P.Monic) (R : F[X]) :
    (∑ G ∈ monicDivisors P, if G ∣ R then (moebius F G : ℝ) else 0)=
      if IsCoprime P R then 1 else 0 :=
  (coprime_indicator_eq_sum_monicDivisors hP R).symm.trans
    (if_congr ⟨IsCoprime.symm,IsCoprime.symm⟩ rfl rfl)

set_option maxHeartbeats 750000 in
theorem bad_count_le (hK : K≠0) (N : ℕ) :
    (bad K N).card ≤ ∑ i ∈ range (N+1), smoothCount K i := by
  let s (i : ℕ) := (univ.filter (fun x : M F i => isSmooth K x.val)).image Subtype.val
  have e : bad K N ⊆ (range (N+1)).biUnion s := by
    intro A hA
    obtain ⟨h,u⟩ := mem_filter.mp hA
    obtain ⟨m,v⟩ := (mem_monicDivisors_iff (pow_ne_zero N hK)).mp h
    have t : isSmooth K A := by
      refine ⟨m,?_⟩
      intro p hp
      obtain ⟨a,_,b⟩ := (AsymmetricRough.mem_factorSet m.ne_zero).mp hp
      exact a.prime.dvd_of_dvd_pow (b.trans v)
    exact mem_biUnion.mpr ⟨A.natDegree,mem_range.mpr (Nat.lt_succ_of_le u),
      mem_image.mpr ⟨⟨A,m,rfl⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩⟩
  exact (card_le_card e).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

set_option maxHeartbeats 750000 in
theorem bad_card_eventually (F : Type) [Field F] [Fintype F] {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : F[X], K≠0 → K.natDegree≤20*n →
      ((bad K (20*n)).card:ℝ) ≤ (Fintype.card F:ℝ)^(ε*(n:ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  obtain ⟨C,hC,h⟩ := smoothCount_le_rpow (F:=F) (show 0<ε/80 by positivity)
  filter_upwards [FruitG1.Reduction.eventually_linear hq (half_pos he) (21*C),
    eventually_ge_atTop (1:ℕ)] with n hn hl
  intro K hK hkn
  have hl' : (1:ℝ)≤n := by exact_mod_cast hl
  have hkn' : (K.natDegree:ℝ)≤20*(n:ℝ) := by exact_mod_cast hkn
  have u (i : ℕ) (hi : i ∈ range (20*n+1)) :
      (smoothCount K i:ℝ)≤C*q^(ε/2*(n:ℝ)) := by
    have hi' : (i:ℝ)≤20*(n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    apply (h K hK i).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    rw [Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left hkn' he.le,mul_le_mul_of_nonneg_left hi' he.le]
  have m : ((20*n+1:ℕ):ℝ)*C ≤ q^(ε/2*(n:ℝ)) := by
    refine le_trans ?_ hn.le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hl' hC.le]
  apply (Nat.cast_le.mpr (bad_count_le hK (20*n))).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum u).trans
  rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right m (by positivity : 0≤q^(ε/2*(n:ℝ)))).trans_eq
  rw [←Real.rpow_add hp,show ε/2*(n:ℝ)+ε/2*(n:ℝ)=ε*(n:ℝ) by ring]

end FruitG1.LeftGain
end
end
