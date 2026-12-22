import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part01Sheet
-- SPDX-License-Identifier: Apache-2.0

-- TwinLocal
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

structure Tests (H : K[X]) (I J : Finset (K[X])) (a d r : ℕ) : Prop where
  prime : PrimeSet I
  sub : J ⊆ I
  unit : ∀ P ∈ J, ¬P ∣ H
  big : ∀ P ∈ J, 4 ≤ normP P
  small : ∀ P ∈ I, P.natDegree ≤ d
  fits : (2*r+1)*d ≤ a

def penalty (J : Finset (K[X])) (P : K[X]) :=
  if P ∈ J then 2/(normP P-2) else 1/(normP P-1)

def accept (H : K[X]) (J : Finset (K[X])) (P : K[X]) (x : AdjoinRoot P) :=
  x ≠ 0 ∧ (P ∈ J → x ≠ AdjoinRoot.mk P H)

def localVal (H : K[X]) (J : Finset (K[X])) (P x : K[X]) :=
  whiten (penalty J P) (accept H J P (AdjoinRoot.mk P x))

omit [DecidableEq K] in
lemma Tests.base (box : Tests H I J a d r) (hp : P ∈ I) : 2 ≤ normP P := by
  have ht : 1 ≤ P.natDegree := (box.prime _ hp).2.natDegree_pos
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  exact hq.trans (le_self_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.mp ht))

lemma Tests.rate (box : Tests H I J a d r) (hp : P ∈ I) :
    0 ≤ penalty J P ∧ penalty J P ≤ 4*(1/normP P) := by
  have hb := box.base hp
  have hq : 0 < normP P := by linarith
  rw [penalty,←mul_div_assoc,mul_one]
  split
  · rename_i h
    have := box.big P h
    exact ⟨by positivity,(div_le_div_iff₀ (by linarith) hq).mpr (by linarith)⟩
  exact ⟨div_nonneg zero_le_one (by linarith),(div_le_div_iff₀ (by linarith) hq).mpr (by linarith)⟩

lemma Tests.count (box : Tests H I J a d r) (hp : P ∈ I) [Fintype (AdjoinRoot P)] :
    ((univ.filter (accept H J P)).card:ℝ) * (penalty J P+1) = Fintype.card (AdjoinRoot P) := by
  have hq := box.base hp
  have he := normP_eq (box.prime P hp)
  have hp' : (0:AdjoinRoot P) ∈ (univ : Finset (AdjoinRoot P)) := mem_univ _
  by_cases hj : P ∈ J
  · have h0 := box.big P hj
    have hx : AdjoinRoot.mk P H ≠ 0 := fun h => box.unit P hj (AdjoinRoot.mk_eq_zero.mp h)
    have hs : univ.filter (accept H J P) =
        (univ.erase (0:AdjoinRoot P)).erase (AdjoinRoot.mk P H) := by
      ext x; simp [accept,hj,and_comm]
    have hc : (univ.filter (accept H J P)).card+1+1 = Fintype.card (AdjoinRoot P) := by
      rw [hs,card_erase_add_one (mem_erase.mpr ⟨hx,mem_univ _⟩),card_erase_add_one hp',card_univ]
    have hc' : ((univ.filter (accept H J P)).card:ℝ)+1+1 = normP P := by rw [he];exact_mod_cast hc
    rw [penalty,ite_eq_left hj,←he,show ((univ.filter (accept H J P)).card:ℝ)=normP P-2 by linarith]
    rw [mul_add,mul_div_cancel₀ _ (by linarith),mul_one];ring
  have hs : univ.filter (accept H J P) = univ.erase (0:AdjoinRoot P) := by
    ext x; simp [accept,hj]
  have hc : (univ.filter (accept H J P)).card+1=Fintype.card (AdjoinRoot P) := by
    rw [hs,card_erase_add_one hp',card_univ]
  have hc' : ((univ.filter (accept H J P)).card:ℝ)+1 = normP P := by rw [he];exact_mod_cast hc
  rw [penalty,ite_eq_right hj,←he,show ((univ.filter (accept H J P)).card:ℝ)=normP P-1 by linarith]
  rw [mul_add,mul_div_cancel₀ _ (by linarith),mul_one];ring

end
end ShiftFactor.Twin

-- TwinEuler
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

omit [DecidableEq K] in
lemma norm_large (hp : primeP P) : 2 ≤ normP P := by
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  exact hq.trans (le_self_pow₀ (by linarith) hp.2.natDegree_pos.ne')

lemma euler_step {x y q : ℝ} (hq : 2 ≤ q) (h : x ≤ 1/q*x+y) :
    x ≤ q/(q-1)*y := by
  have h0 : 0<q := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  rw [div_mul_eq_mul_div,one_mul,←sub_le_iff_le_add,le_div_iff₀ h0] at h
  nlinarith

theorem euler_product (hi : PrimeSet I) (a : ℕ) :
    softMass I a (1/(Fintype.card K:ℝ)) ≤ ∏ P ∈ I, normP P/(normP P-1) := by
  induction I using Finset.induction_on with
  | empty => simp [softMass_empty]
  | @insert P I hn ih =>
    have hp := hi _ (mem_insert_self _ _)
    have hq := norm_large hp
    have he := softMass_step hp (by positivity : (0:ℝ) ≤ 1/Fintype.card K) I a
    rw [div_pow,one_pow] at he
    rw [prod_insert hn]
    refine (euler_step hq he).trans ?_
    exact mul_le_mul_of_nonneg_left (ih (hi.sub (subset_insert _ _)))
      (div_nonneg (by linarith) (by linarith))

lemma small_complete (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    softMass (smallPrimes K d) d (1/(Fintype.card K:ℝ)) = d+1 := by
  have hm (F : K[X]) (hf : F ∈ soft (smallPrimes K d) d) :
      F.natDegree ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_iff.mpr (mem_soft.mp hf).2.1)
  rw [softMass,←sum_fiberwise_of_maps_to hm]
  have he (i : ℕ) (hi : i ∈ range (d+1)) :
      (soft (smallPrimes K d) d).filter (fun F => F.natDegree=i) = monics K i := by
    ext F
    rw [mem_filter,mem_soft,mem_monics]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ?_⟩
    have hd := h.2.le.trans (Nat.le_of_lt_succ (mem_range.mp hi))
    exact ⟨⟨h.1,hd,fun _ hp hdv => mem_smallPrimes.mpr
      ⟨hp,(natDegree_le_of_dvd hdv h.1.ne_zero).trans hd⟩⟩,h.2⟩
  calc
    _ = ∑ _ ∈ range (d+1), (1:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi]
      have hx (F : K[X]) (hf : F ∈ monics K i) :
          (1/(Fintype.card K:ℝ))^F.natDegree = (1/(Fintype.card K:ℝ))^i := by rw [(mem_monics.mp hf).2]
      rw [sum_congr rfl hx,sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,div_pow,one_pow,
        mul_div_cancel₀ _ (by positivity)]
    _ = _ := by simp

end
end ShiftFactor.Twin

-- TwinFactor
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

lemma bonus {q : ℝ} (hq : 4 ≤ q) :
    q/(q-1) * Real.exp (1/q) ≤ 2/(q-2)+1 := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q-2 := by linarith
  have hb := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hl : 1/q ≤ 1-(q-2)/(q-1) := by
    field_simp;linarith
  have he : Real.exp (1/q) ≤ (q-1)/(q-2) := by
    rw [←Real.log_le_log_iff (Real.exp_pos _) (div_pos h1 h2),Real.log_exp,
      ←inv_div (q-2) (q-1),Real.log_inv]
    linarith only [hb,hl]
  refine (mul_le_mul_of_nonneg_left he (div_pos h0 h1).le).trans_eq ?_
  field_simp
  ring

lemma Tests.factor (box : Tests H I J a d r) :
    (∏ P ∈ I, normP P/(normP P-1)) * Real.exp (primeMass J) ≤
      ∏ P ∈ I, (penalty J P+1) := by
  have hs : I.filter (· ∈ J) = J := by ext x;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => box.sub h
  rw [primeMass,←hs,sum_filter,Real.exp_sum,←prod_mul_distrib,hs]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro P hp
    have := box.base hp
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  intro P hp
  rw [penalty]
  by_cases hj : P ∈ J
  · rw [ite_eq_left hj,ite_eq_left hj];exact bonus (box.big P hj)
  rw [ite_eq_right hj,ite_eq_right hj,Real.exp_zero,mul_one]
  have h : 0 < normP P-1 := by linarith [box.base hp]
  exact le_of_eq (by field_simp;ring)

end
end ShiftFactor.Twin

-- TwinMotion
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

lemma local_shift (H : K[X]) (J : Finset (K[X])) (Q : K[X]) {z : K[X]} (hz : Q ∣ z) (x : K[X]) :
    localVal H J Q (x+z) = localVal H J Q x := by
  rw [localVal,map_add,AdjoinRoot.mk_eq_zero.mpr hz,add_zero];rfl

theorem Tests.mobile (box : Tests H I J a d r) (hp : P ∈ I)
    (hs : S ∈ support I r) (ht : T ∈ support I r) (hps : P ∉ S) (hpt : P ∉ T) :
    Mobile (monics K a) (AdjoinRoot.mk P)
      (fun x => component (localVal H J) S x*component (localVal H J) T x) := by
  obtain ⟨h1,h2⟩ := mem_support.mp hs
  obtain ⟨h3,h4⟩ := mem_support.mp ht
  have hI := union_subset h1 h3
  let D := ∏ Q ∈ S ∪ T, Q
  have hc : IsCoprime D P := by
    apply IsCoprime.prod_left
    intro Q hq
    apply (box.prime _ (hI hq)).coprime (box.prime _ hp)
    rintro rfl
    exact (mem_union.mp hq).elim hps hpt
  have hd : D.natDegree ≤ (2*r)*d := by
    unfold D
    rw [natDegree_prod _ (fun x => x) (fun _ h => (box.prime _ (hI h)).2.ne_zero)]
    refine (sum_le_sum fun _ h => box.small _ (hI h)).trans ?_
    rw [sum_const,smul_eq_mul,two_mul]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add h2 h4))
  have he : D.natDegree + P.natDegree ≤ a :=
    (Nat.add_le_add hd (box.small P hp)).trans (by rw [←Nat.succ_mul];exact box.fits)
  intro t
  obtain ⟨z,hz,hdz,hw⟩ := lift_one (box.prime _ hp) hc t
  refine ⟨Equiv.addRight z,fun x => (monics_add (hz.trans_le he)).symm,
    fun x => (map_add (AdjoinRoot.mk P) x z).trans (by rw [hw]),?_⟩
  intro x
  have h (U : Finset (K[X])) (hu : U ⊆ S ∪ T) :
      component (localVal H J) U (x+z) = component (localVal H J) U x :=
    prod_congr rfl fun Q hq => local_shift H J Q ((dvd_prod_of_mem _ (hu hq)).trans hdz) x
  exact congrArg₂ (·*·) (h S subset_union_left) (h T subset_union_right)

theorem Tests.independent (box : Tests H I J a d r) :
    Independent (monics K a) I r (localVal H J) (penalty J) := by
  intro P hp S hs T ht hps hpt
  have hm := box.mobile hp hs ht hps hpt
  let _ := adjoinFinite (box.prime _ hp).1
  have hw := box.count hp
  let U := fun y => whiten (penalty J P) (accept H J P y)
  have h0 : ∑ y, U y = (Fintype.card (AdjoinRoot P):ℝ)*0 := whiten_mean hw
  have h2 : ∑ y, U y * U y = (Fintype.card (AdjoinRoot P):ℝ)*penalty J P := whiten_second hw
  exact ⟨(hm.average h0).trans (zero_mul _),hm.average (U:=fun y => U y * U y) h2⟩

end
end ShiftFactor.Twin

-- TwinSieve
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

def spared (H : K[X]) (I J : Finset (K[X])) (a : ℕ) :=
  (hard I a).filter (fun F => Rough J (F-H))

lemma Tests.sift (box : Tests H I J a d r) (hr : 8*primeMass I ≤ r) :
    ((spared H I J a).card:ℝ) * ∏ P ∈ I, (penalty J P+1) ≤
      2*(Fintype.card K:ℝ)^a := by
  rw [←Nat.cast_pow,←monics_card]
  apply sieve box.independent.moments (fun _ h => (box.rate h).1) _
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
  · intro x hx P hP
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    have h0 : AdjoinRoot.mk P x ≠ 0 :=
      fun he => (mem_hard.mp hm).2.2 P hP (AdjoinRoot.mk_eq_zero.mp he)
    have ha : accept H J P (AdjoinRoot.mk P x) :=
      ⟨h0,fun hP he => hr P hP (AdjoinRoot.mk_eq_mk.mp he)⟩
    rw [localVal,whiten,ite_eq_left ha]
  have hh : ∑ P ∈ I, penalty J P ≤ 4*primeMass I := by
    rw [primeMass,mul_sum]
    exact sum_le_sum fun _ h => (box.rate h).2
  linarith

lemma mass_small (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    primeMass (smallPrimes K d) ≤ 1+Real.log d := by
  simpa only [primeMass,normP,div_pow,one_pow,one_mul] using
    small_prime_bound K (le_refl (1:ℝ)) d

theorem Tests.saving (box : Tests H (smallPrimes K d) J a d r)
    (hr : 8*(1+Real.log d) ≤ r) :
    ((spared H (smallPrimes K d) J a).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^a / ((d:ℝ)+1) * Real.exp (-primeMass J) := by
  have he := euler_product (small_primeSet K d) d
  rw [small_complete] at he
  have hl := (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans box.factor
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),le_div_iff₀ (by positivity),
    mul_assoc,mul_comm (Real.exp _)]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (box.sift ((mul_le_mul_of_nonneg_left (mass_small K d) (by norm_num)).trans hr))

end
end ShiftFactor.Twin

-- TwinGap
namespace ShiftFactor.Twin
open Polynomial Finset Sieve Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a d r : ℕ}
  {H P Q F : K[X]} {I S J T : Finset (K[X])}

open ExtractAux
variable {m b k : ℕ} {η L : ℝ} {B : Fin m → Finset (K[X])}

def missed (H : K[X]) (d a : ℕ) (B : Fin m → Finset (K[X])) (k : ℕ) :=
  (hard (smallPrimes K d) a).filter (fun F => (hits B (F-H)).card < k)

lemma witness (hf : F ∈ missed H d a B k) :
    ∃ V : Finset (Fin m), (m:ℝ)-k ≤ V.card ∧
      F ∈ spared H (smallPrimes K d) (V.biUnion B) a := by
  obtain ⟨hx,hk⟩ := mem_filter.mp hf
  let W := hits B (F-H)
  refine ⟨univ \ W,?_,mem_filter.mpr ⟨hx,?_⟩⟩
  · change W.card < k at hk
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m-W.card+k by omega)
  intro P hP hd
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  exact (mem_sdiff.mp hi).2 (hit_of_prime hp hd)

lemma group_save {x y : ℕ} (cov : Coverage H B x y η L)
    (box : Tests H (smallPrimes K d) (univ.biUnion B) a d r)
    (hr : 8*(1+Real.log d) ≤ r) {V : Finset (Fin m)} (hj : (m:ℝ)-k ≤ V.card) :
    ((spared H (smallPrimes K d) (V.biUnion B) a).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^a / ((d:ℝ)+1) * Real.exp (-((m:ℝ)-k)*L) := by
  have hs := biUnion_subset_biUnion_of_subset_left B (subset_univ V)
  have ht : Tests H (smallPrimes K d) (V.biUnion B) a d r :=
    ⟨box.prime,hs.trans box.sub,fun P hp => box.unit P (hs hp),
      fun P hp => box.big P (hs hp),box.small,box.fits⟩
  refine (ht.saving hr).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [neg_mul,neg_le_neg_iff,primeMass_union cov.separated]
  have h0 := sum_le_sum (s:=V) (fun i _ => cov.supply i)
  rw [sum_const,nsmul_eq_mul] at h0
  exact (mul_le_mul_of_nonneg_right hj cov.nonneg).trans h0

theorem all_missed {x y : ℕ} (cov : Coverage H B x y η L)
    (box : Tests H (smallPrimes K d) (univ.biUnion B) a d r)
    (hr : 8*(1+Real.log d) ≤ r) (k : ℕ) :
    ((missed H d a B k).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^a / ((d:ℝ)+1) * ((2:ℝ)^m * Real.exp (-((m:ℝ)-k)*L)) := by
  let D := (univ : Finset (Finset (Fin m))).filter fun V => (m:ℝ)-k ≤ V.card
  let G (V : Finset (Fin m)) := spared H (smallPrimes K d) (V.biUnion B) a
  have hs : missed H d a B k ⊆ D.biUnion G := by
    intro x hx
    obtain ⟨V,hv,hx⟩ := witness hx
    exact mem_biUnion.mpr ⟨V,mem_filter.mpr ⟨mem_univ _,hv⟩,hx⟩
  have hcnt : ((missed H d a B k).card:ℝ) ≤ ∑ V ∈ D, ((G V).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine hcnt.trans ((sum_le_sum (fun V hV => group_save (k:=k) (V:=V) cov box hr
    (mem_filter.mp (show V ∈ D from hV)).2)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  have hd : D.card ≤ 2^m := (card_filter_le _ _).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
    (Real.exp_pos _).le) (by positivity)

end
end ShiftFactor.Twin

-- TwinDecay
namespace ShiftFactor.Plan
open Real
open scoped Classical ComplexConjugate
noncomputable section

variable (p : Plan) {m k n : ℕ}

lemma extra_cost :
    log 2 ≤ p.ε*log p.base := by
  have hc : (p.C:ℝ) ≤ p.base := by exact_mod_cast (show p.C ≤ p.base by unfold base;omega)
  have hp : 0 < (p.C:ℝ) := by exact_mod_cast p.cpos
  have h := p.loglarge.trans (mul_le_mul_of_nonneg_left (log_le_log hp hc) p.epos.le)
  linarith only [h,log_le_self (by norm_num : (0:ℝ)≤2)]

lemma saved_one (hk : (k:ℝ) ≤ p.η*m) :
    (4-p.ε)*log p.base*m+(m:ℝ)*log 2 ≤ 4*((m:ℝ)-k)*p.gain := by
  have he : (4-p.η)*((m:ℝ)-4*k) ≤ 4*((m:ℝ)-k) := by
    have hu : 4*(k:ℝ) ≤ m := by
      have hz : 4*p.η ≤ 1 := by linarith [p.hsmall,p.esmall]
      linarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) m)]
    linarith only [mul_nonneg p.hpos.le (sub_nonneg.mpr hu),Nat.cast_nonneg (α:=ℝ) k]
  exact (p.gain_many hk).trans (mul_le_mul_of_nonneg_right he p.gain_nonneg)

lemma pay_log (hn : 0 < n) :
    (p.count (p.level n):ℝ)*log p.base ≤ log n := by
  have hh : p.base ^ p.count (p.level n) ≤ n := by
    rw [count,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_right (p.width_pos _) (by unfold sizePow;omega : p.t ≤ p.sizePow)).trans
      (p.lower hn)
  have he := log_le_log (by have := p.base_pos;positivity)
    (show (p.base:ℝ)^p.count (p.level n) ≤ n by exact_mod_cast hh)
  rwa [log_pow] at he

theorem decay_one (hn : 0<n) (hm : m=p.count (p.level n)) (hk : (k:ℝ) ≤ p.η*m) :
    (2:ℝ)^m * exp (-((m:ℝ)-k)*p.gain) ≤
      (p.unit:ℝ)^2 * (n:ℝ)^(-(1:ℝ)/2+p.ε) := by
  subst m
  have hu : 0 < p.unit := lt_trans Nat.zero_lt_one p.unit_large
  rw [Real.rpow_def_of_pos (by positivity),←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_exp]
  have h0 : 0 ≤ log p.unit := log_nonneg (by exact_mod_cast p.unit_large.le)
  have h1 : (p.count (p.level n):ℝ)*log 2 ≤ p.ε*log n := (mul_le_mul_of_nonneg_left p.extra_cost (Nat.cast_nonneg (α:=ℝ) (p.count (p.level n)))).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (p.pay_log hn) p.epos.le)
  norm_num
  linarith only [p.log_decay hn,p.saved_one hk,h0,h1]

end
end ShiftFactor.Plan
