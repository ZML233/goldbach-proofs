import Conjectures.Goldbach.DswStepPerturbedSawinSum.Signs
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Lattice
import Conjectures.Goldbach.TgfqtShort.Counting
import Mathlib.RingTheory.MvPowerSeries.Basic

/- FiberAffineCycle -/
section
noncomputable section
namespace Fruit.Fiber

open Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open Descent Fruit.Silent
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I) {Q : ℕ} {w e : I → ℕ}

/-- Exponent of the parameter at i on a single Frobenius cycle. -/
def orbitExponent (Q : ℕ) (w : I → ℕ) (i : I) : ℕ :=
  ∑ n ∈ range (Fintype.card I), Q ^ n * w ((π ^ n) i)

lemma orbitExponent_eq (hc : reaches π) (he : ∀ i, w i + e i = Q * e (π i)) (i : I) :
    orbitExponent π Q w i = (Q ^ Fintype.card I - 1) * e i := by
  have h (s : ℕ) : (∑ n ∈ range s, Q ^ n * w ((π ^ n) i)) + e i =
      Q ^ s * e ((π ^ s) i) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_right_comm,ih,← mul_add,add_comm (e _),he,
        pow_succ Q,pow_succ' π,Equiv.Perm.mul_apply,mul_assoc]
  have ht := h (Fintype.card I)
  rw [cycle_return π hc] at ht
  rw [Nat.sub_mul,one_mul,← ht,Nat.add_sub_cancel]
  rfl

lemma cycle_solution_iff (hc : reaches π) (hQ : 1 < Q) :
    (∃ e : I → ℕ, ∀ i, w i + e i = Q * e (π i)) ↔
      ∀ i, Q ^ Fintype.card I - 1 ∣ orbitExponent π Q w i := by
  constructor
  · rintro ⟨e,he⟩ i
    exact ⟨e i,orbitExponent_eq π hc he i⟩
  intro h
  choose e he using h
  refine ⟨e,fun i => ?_⟩
  have hn := one_lt_pow₀ hQ (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hs : Q * orbitExponent π Q w (π i) + w i =
      orbitExponent π Q w i + Q ^ Fintype.card I * w i := by
    have ht := sum_range_succ (fun n => Q ^ n * w ((π ^ n) i)) (Fintype.card I)
    rw [sum_range_succ'] at ht
    simp only [pow_zero,one_mul,Equiv.Perm.one_apply,cycle_return π hc,
      pow_succ π,Equiv.Perm.mul_apply,pow_succ' Q,mul_assoc] at ht
    rw [orbitExponent,mul_sum]
    exact ht
  have hmul : (Q ^ Fintype.card I - 1) * w i + w i = Q ^ Fintype.card I * w i := by
    rw [← add_one_mul,Nat.sub_add_cancel hn.le]
  rw [he,he,← hmul,← add_assoc,← mul_add,add_comm (e i),mul_left_comm Q] at hs
  exact (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hn) (Nat.add_right_cancel hs)).symm

omit [Fintype I] in
lemma zero_on_cycle (hc : reaches π) (he : ∀ i, w i + e i = Q * e (π i))
    {i : I} (hi : e i = 0) (j : I) : e j = 0 := by
  have h (n : ℕ) : e ((π ^ n) j) = 0 → e j = 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      intro hz
      have ha := he ((π ^ n) j)
      rw [hz,mul_zero] at ha
      exact ih (Nat.add_eq_zero_iff.mp ha).2
  obtain ⟨n,hn⟩ := hc j i
  exact h n (hn.symm ▸ hi)

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

section

variable {K : Type} [Field K] [Fintype K] (f : K →+* Bar p)

/-- Translation by a generator tests divisibility without division in the residue field. -/
lemma teich_sum_zero {a : ℕ} (ha : ¬ Fintype.card K - 1 ∣ a) :
    (∑ x : K, teichLift p (f x) ^ a) = 0 := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have ho : orderOf u = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu,Nat.card_eq_fintype_card,Fintype.card_units]
  have hn : teichLift p (f u.val) ^ a ≠ 1 := by
    intro h
    apply ha
    rw [← ho,orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    apply f.injective
    apply teichLift_injective (p := p)
    rwa [map_pow,map_one,teichLift_pow,teichLift_one]
  by_contra hsum
  apply hn
  apply mul_right_cancel₀ hsum
  rw [one_mul,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u.val u.ne_zero) _ _ fun x => ?_
  rw [Equiv.mulLeft₀_apply,map_mul,teichLift_mul,mul_pow]

lemma teich_sum_multiple {b : ℕ} (hb : b ≠ 0) :
    (∑ x : K, teichLift p (f x) ^ ((Fintype.card K - 1) * b)) =
      (Fintype.card K : ℂ_[p]) - 1 := by
  have hn : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have h (x : K) : teichLift p (f x) ^ ((Fintype.card K - 1) * b) =
      1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · rw [hx,map_zero,teichLift_zero,zero_pow (mul_ne_zero hn.ne' hb)]
      simp
    · rw [pow_mul,← teichLift_pow,← map_pow,FiniteField.pow_card_sub_one_eq_one x hx,
        map_one,teichLift_one,one_pow,ite_eq_right hx,sub_zero]
  simp_rw [h]
  simp [sum_sub_distrib]

end

/-- Parametrize the full affine cycle by a single finite field, including zero. -/
lemma affine_cycle_param [Nonempty I] (hc : reaches π) (o : I) (w : I → ℕ) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∑ y : Ext p (d * Fintype.card I) 1, teichLift p y.val ^ orbitExponent π (p^d) w o := by
  have hu : roundSet π o = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hc o i
    induction n with
    | zero => exact round_start π o
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact round_stable π o _ ih
  have hlen := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj π o),card_range,card_univ] at hlen
  refine Fintype.sum_equiv (atRow π hc o) _ _ fun x => ?_
  change (∏ i, teichLift p (x.val i) ^ w i) = teichLift p (x.val o) ^ _
  rw [← hu,roundSet,prod_image (round_inj π o),orbitExponent,← hlen,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun n _ => ?_
  rw [← Equiv.Perm.coe_pow,step_pow π x.property,teichLift_pow,pow_mul p,pow_mul]

theorem affine_cycle_zero (hc : reaches π)
    (h : ¬ ∃ e : I → ℕ, ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) = 0 := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  rw [cycle_solution_iff π hc hq] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  let _ : Nonempty I := ⟨i⟩
  rw [affine_cycle_param π hc i]
  apply teich_sum_zero (FqSubfield p (d * Fintype.card I) 1).subtype
  rwa [std_card p (NeZero.pos (d * Fintype.card I)),pow_mul]

theorem affine_cycle_sum [Nonempty I] (hc : reaches π)
    (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      if ∀ i, e i = 0 then ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card I
      else ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card I - 1 := by
  split
  · rename_i hz
    have hw (i : I) : w i = 0 := by simpa only [hz,add_zero,mul_zero] using he i
    simp [hw,card_V]
  · rename_i hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [affine_cycle_param π hc i,orbitExponent_eq π hc he]
    have h := teich_sum_multiple (FqSubfield p (d * Fintype.card I) 1).subtype hi
    rw [std_card p (NeZero.pos (d * Fintype.card I)),pow_mul,Nat.cast_pow] at h
    exact h

end Fruit.Fiber
end
end

/- FiberAffineSign -/
section
noncomputable section
namespace Fruit.Fiber

open Finset Fruit.Silent Equiv.Perm
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I)

def cycleUnion (S : Finset (Cycles π)) : Finset I :=
  univ.filter fun i => cycleId π i ∈ S

lemma mem_cycleUnion (S : Finset (Cycles π)) (i : I) :
    i ∈ cycleUnion π S ↔ cycleId π i ∈ S := by
  simp [cycleUnion]

lemma cycleUnion_stable (S : Finset (Cycles π)) (i : I) :
    π i ∈ cycleUnion π S ↔ i ∈ cycleUnion π S := by
  rw [mem_cycleUnion,mem_cycleUnion,cycleId_step]

lemma cycleUnion_image (B : Finset I) (hb : ∀ i, π i ∈ B ↔ i ∈ B) :
    cycleUnion π (B.image (cycleId π)) = B := by
  ext i
  rw [mem_cycleUnion]
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  obtain ⟨n,rfl⟩ := (Quotient.exact he : π.SameCycle j i).exists_nat_pow_eq
  clear h he
  induction n with
  | zero => exact hj
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hb]
    exact ih

lemma image_cycleUnion (S : Finset (Cycles π)) :
    (cycleUnion π S).image (cycleId π) = S := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_cycleUnion π S i).mp hi
  · intro h
    obtain ⟨⟨i,hi⟩⟩ := cycle_nonempty π z
    exact mem_image.mpr ⟨i,(mem_cycleUnion π S i).mpr (hi.symm ▸ h),hi⟩

lemma card_cycleUnion (S : Finset (Cycles π)) :
    (cycleUnion π S).card = ∑ z ∈ S, Fintype.card (Rows π z) := by
  rw [cycleUnion,← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun z _ => (Fintype.card_subtype (fun i => cycleId π i = z)).symm

variable [DecidableEq I]

/-- Extend the restriction to selected cycles by the identity on the other cycles. -/
def cycleMask (S : Finset (Cycles π)) : Equiv.Perm I :=
  ofSubtype (π.subtypePerm (p := fun i => i ∈ cycleUnion π S) (cycleUnion_stable π S))

lemma cycleMask_apply (S : Finset (Cycles π)) (i : I) :
    cycleMask π S i = if cycleId π i ∈ S then π i else i := by
  split
  · rename_i h
    exact ofSubtype_subtypePerm_of_mem (cycleUnion_stable π S) ((mem_cycleUnion π S i).mpr h)
  · rename_i h
    exact ofSubtype_subtypePerm_of_not_mem (cycleUnion_stable π S)
      (mt (mem_cycleUnion π S i).mp h)

lemma cycleMask_insert (S : Finset (Cycles π)) {i : I} (hi : cycleId π i ∉ S) :
    cycleMask π (insert (cycleId π i) S) = π.cycleOf i * cycleMask π S := by
  apply Equiv.ext
  intro j
  rw [cycleMask_apply,Equiv.Perm.mul_apply,cycleMask_apply]
  by_cases h : cycleId π j = cycleId π i
  · have hs : cycleId π j ∉ S := h.symm ▸ hi
    rw [ite_eq_left (mem_insert.mpr (Or.inl h)),ite_eq_right hs]
    exact (Quotient.exact h.symm : π.SameCycle i j).cycleOf_apply.symm
  · have hn : ¬ π.SameCycle i j := fun he => h (Quotient.sound he.symm)
    simp only [mem_insert,h,false_or]
    by_cases hs : cycleId π j ∈ S
    · rw [ite_eq_left hs,cycleOf_apply_of_not_sameCycle (mt sameCycle_apply_right.mp hn)]
    · rw [ite_eq_right hs,cycleOf_apply_of_not_sameCycle hn]

/-- The sign formula includes the singleton case where the support is empty. -/
lemma sign_one_cycle (i : I) :
    (sign (π.cycleOf i) : ℤ) = -(-1 : ℤ) ^ Fintype.card (Rows π (cycleId π i)) := by
  by_cases hi : π i = i
  · have hc : Fintype.card (Rows π (cycleId π i)) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨i,rfl⟩,fun j => Subtype.ext ?_⟩
      exact (Quotient.exact j.property : π.SameCycle j.val i).eq_of_right hi
    rw [hc,(cycleOf_eq_one_iff π).mpr hi,Equiv.Perm.sign_one,Units.val_one,pow_one,neg_neg]
  have hc : (π.cycleOf i).support.card = Fintype.card (Rows π (cycleId π i)) := by
    rw [Fintype.card_subtype (fun j => cycleId π j = cycleId π i)]
    congr 1
    ext j
    rw [mem_support_cycleOf_iff' hi,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun h => Quotient.sound h.symm,fun h => (Quotient.exact h : π.SameCycle j i).symm⟩
  rw [(isCycle_cycleOf π hi).sign,hc,Units.val_neg,Units.val_pow_eq_pow_val,
    Units.val_neg,Units.val_one]

lemma sign_cycleMask (S : Finset (Cycles π)) :
    (sign (cycleMask π S) : ℤ) = ∏ z ∈ S, -(-1 : ℤ) ^ Fintype.card (Rows π z) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : cycleMask π ∅ = 1 := Equiv.ext fun i => by simp [cycleMask_apply]
    rw [h,Equiv.Perm.sign_one,Units.val_one,prod_empty]
  | @insert z S hz ih =>
    obtain ⟨⟨i,rfl⟩⟩ := cycle_nonempty π z
    rw [cycleMask_insert π S hz,map_mul,Units.val_mul,sign_one_cycle,ih,prod_insert hz]

variable {R : Type*} [CommRing R]

lemma cycleMask_weight (q : R) (S : Finset (Cycles π)) :
    (-q) ^ (cycleUnion π S).card * ((sign (cycleMask π S) : ℤ) : R) =
      ∏ z ∈ S, -(q ^ Fintype.card (Rows π z)) := by
  rw [card_cycleUnion,sign_cycleMask,← prod_pow_eq_pow_sum,Int.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  rw [Int.cast_neg,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_neg,← mul_pow,neg_mul_neg,mul_one]

lemma restriction_weight (q : R) (S : Finset (Cycles π)) :
    (-q) ^ (cycleUnion π S).card *
      ((sign (π.subtypePerm (p := fun i => i ∈ cycleUnion π S)
        (cycleUnion_stable π S)) : ℤ) : R) =
      ∏ z ∈ S, -(q ^ Fintype.card (Rows π z)) := by
  have h := cycleMask_weight π q S
  rwa [cycleMask,sign_ofSubtype] at h

lemma affine_global_sign :
    (-1 : R) ^ Fintype.card I * ((sign π : ℤ) : R) = ∏ _ : Cycles π, (-1 : R) := by
  have h : cycleMask π univ = π := Equiv.ext fun i => by simp [cycleMask_apply]
  have hu : cycleUnion π univ = univ := by ext i; simp [mem_cycleUnion]
  simpa only [h,hu,card_univ,one_pow] using cycleMask_weight π (1 : R) univ

end Fruit.Fiber
end
end

/- FiberAffine -/
section
noncomputable section
namespace Fruit.Fiber

open Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open Descent Fruit.Silent
open scoped Classical BigOperators

variable {I : Type} [Fintype I] (π : Equiv.Perm I) {Q : ℕ} {w e : I → ℕ}
variable {p d : ℕ} [Fact p.Prime] [NeZero d]

def affineCycles : V π p d ≃ (∀ z : Cycles π, V (cyclePerm π z) p d) where
  toFun x z := ⟨fun i => x.val i.val,fun i => move π x i.val⟩
  invFun y := by
    let u (z : Cycles π) := (y z).val
    refine ⟨glue π u,fun i => ?_⟩
    let z := cycleId π i
    let j : Rows π z := ⟨i,rfl⟩
    exact (glue_on π u z (cyclePerm π z j)).trans (move _ (y z) j)
  left_inv x := rfl
  right_inv y := funext fun z => Subtype.ext (funext (glue_on π (fun t => (y t).val) z))

lemma affine_product (w : I → ℕ) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∏ z : Cycles π, ∑ x : V (cyclePerm π z) p d,
        ∏ i : Rows π z, teichLift p (x.val i) ^ w i.val := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (affineCycles π) _ _ fun x => ?_
  exact (Fintype.prod_fiberwise (cycleId π) (fun i => teichLift p (x.val i) ^ w i)).symm

omit [Fintype I] in
lemma solution_iff_cycles :
    (∃ e : I → ℕ, ∀ i, w i + e i = Q * e (π i)) ↔
      ∀ z : Cycles π, ∃ a : Rows π z → ℕ,
        ∀ i, w i.val + a i = Q * a (cyclePerm π z i) := by
  constructor
  · rintro ⟨e,he⟩ z
    exact ⟨fun i => e i.val,fun i => he i.val⟩
  intro h
  choose a ha using h
  refine ⟨glue π a,fun i => ?_⟩
  let z := cycleId π i
  let j : Rows π z := ⟨i,rfl⟩
  exact (ha z j).trans (congrArg (Q * ·) (glue_on π a z (cyclePerm π z j)).symm)

lemma affine_solution_unique (hQ : 1 < Q) {a : I → ℕ}
    (he : ∀ i, w i + e i = Q * e (π i)) (ha : ∀ i, w i + a i = Q * a (π i)) : e = a := by
  funext i
  let z := cycleId π i
  let j : Rows π z := ⟨i,rfl⟩
  have hn := one_lt_pow₀ hQ (Fintype.card_pos_iff.mpr (cycle_nonempty π z)).ne'
  have hs (b : I → ℕ) (hb : ∀ i, w i + b i = Q * b (π i)) :
      orbitExponent (cyclePerm π z) Q (fun k => w k.val) j =
        (Q ^ Fintype.card (Rows π z) - 1) * b i :=
    orbitExponent_eq (cyclePerm π z) (w := fun k => w k.val) (e := fun k => b k.val)
      (cycle_reaches π z) (fun k => hb k.val) j
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hn) ((hs e he).symm.trans (hs a ha))

/-- No diagonal input means that at least one cycle has zero character sum. -/
theorem affine_sum_zero (h : ¬ ∃ e : I → ℕ, ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) = 0 := by
  rw [affine_product]
  rw [solution_iff_cycles π] at h
  obtain ⟨z,hz⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ z) (affine_cycle_zero (cyclePerm π z)
    (w := fun i => w i.val) (cycle_reaches π z) hz)

/-- Exact affine sum, with the full field for each cycle on which the input vanishes. -/
theorem affine_sum (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) =
      ∏ z : Cycles π, if ∀ i : Rows π z, e i.val = 0
        then ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card (Rows π z)
        else ((p^d : ℕ) : ℂ_[p]) ^ Fintype.card (Rows π z) - 1 := by
  rw [affine_product]
  refine prod_congr rfl fun z _ => ?_
  let _ := cycle_nonempty π z
  exact affine_cycle_sum (cyclePerm π z) (w := fun i => w i.val) (e := fun i => e i.val)
    (cycle_reaches π z) (fun i => he i.val)

/-- The missing directions are stable and contain every zero of the input. -/
abbrev Missing (e : I → ℕ) :=
  {B : Finset I // (∀ i, π i ∈ B ↔ i ∈ B) ∧ ∀ i, e i = 0 → i ∈ B}

abbrev MissingCycles (e : I → ℕ) :=
  {S : Finset (Cycles π) // ∀ z, (∀ i : Rows π z, e i.val = 0) → z ∈ S}

def missingEquiv (he : ∀ i, w i + e i = Q * e (π i)) :
    MissingCycles π e ≃ Missing π e where
  toFun S := ⟨cycleUnion π S.val,cycleUnion_stable π S.val,by
    intro i hi
    apply (mem_cycleUnion π S.val i).mpr
    apply S.property
    let z := cycleId π i
    exact zero_on_cycle (cyclePerm π z) (w := fun j => w j.val) (e := fun j => e j.val)
      (cycle_reaches π z) (fun j => he j.val) (i := ⟨i,rfl⟩) hi⟩
  invFun B := ⟨B.val.image (cycleId π),by
    intro z hz
    obtain ⟨j⟩ := cycle_nonempty π z
    exact mem_image.mpr ⟨j.val,B.property.2 j.val (hz j),j.property⟩⟩
  left_inv S := Subtype.ext (image_cycleUnion π S.val)
  right_inv B := Subtype.ext (cycleUnion_image π B.val B.property.1)

variable {R : Type*} [CommRing R]

private lemma sum_required {J : Type} [Fintype J] [DecidableEq J]
    (Z : J → Prop) [DecidablePred Z] (f : J → R) :
    (∑ S : {S : Finset J // ∀ j, Z j → j ∈ S}, ∏ j ∈ S.val, f j) =
      ∏ j, (f j + if Z j then 0 else 1) := by
  let P (S : Finset J) := ∀ j, Z j → j ∈ S
  have h : (∑ S ∈ univ.filter P, ∏ j ∈ S, f j) =
      ∑ S : {S : Finset J // ∀ j, Z j → j ∈ S}, ∏ j ∈ S.val, f j :=
    Finset.sum_subtype (univ.filter P) (p := P) (by simp) (fun S => ∏ j ∈ S, f j)
  rw [Fintype.prod_add,← h,Finset.sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : P S
  · have hp : (∏ j ∈ Sᶜ, if Z j then (0 : R) else 1) = 1 :=
      prod_eq_one fun j hj => ite_eq_right (fun hz => mem_compl.mp hj (hs j hz))
    rw [ite_eq_left hs,hp,mul_one]
  · obtain ⟨j,hj⟩ := not_forall.mp hs
    obtain ⟨hz,hn⟩ := not_imp.mp hj
    have hp : (∏ j ∈ Sᶜ, if Z j then (0 : R) else 1) = 0 :=
      prod_eq_zero (mem_compl.mpr hn) (ite_eq_left hz)
    rw [ite_eq_right hs,hp,mul_zero]

variable [DecidableEq I]

omit [Fintype I] in
lemma stable_iff_image (B : Finset I) :
    (∀ i, π i ∈ B ↔ i ∈ B) ↔ B.image π = B := by
  constructor
  · intro h
    exact eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => (h i).mpr hi)
      (card_image_of_injective _ π.injective).ge
  intro h
  exact forward_set π (image_subset_iff.mp h.le)

set_option maxHeartbeats 1200000 in
/-- Cycle expansion of the exterior sign, valid over any commutative ring. -/
theorem alternating_product (q : R) (he : ∀ i, w i + e i = Q * e (π i)) :
    (∑ B : Missing π e, (-q) ^ B.val.card *
      ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ B.val) B.property.1) : ℤ) : R)) =
      (-1 : R) ^ Fintype.card I * ((Equiv.Perm.sign π : ℤ) : R) *
        ∏ z : Cycles π, if ∀ i : Rows π z, e i.val = 0
          then q ^ Fintype.card (Rows π z) else q ^ Fintype.card (Rows π z) - 1 := by
  let f (z : Cycles π) := -(q ^ Fintype.card (Rows π z))
  let Z (z : Cycles π) := ∀ i : Rows π z, e i.val = 0
  calc
    _ = ∑ S : MissingCycles π e, ∏ z ∈ S.val, f z := by
      symm
      refine Fintype.sum_equiv (missingEquiv π he) _ _ fun S => ?_
      exact (restriction_weight π q S.val).symm
    _ = ∏ z, (f z + if Z z then 0 else 1) := sum_required Z f
    _ = _ := by
      rw [affine_global_sign,← prod_mul_distrib]
      refine prod_congr rfl fun z _ => ?_
      dsimp only [f,Z]
      split_ifs
      · rw [add_zero,neg_one_mul]
      · rw [neg_one_mul,neg_sub,sub_eq_add_neg,add_comm]

/-- The alternating trace of missing directions is the signed affine fixed point sum. -/
theorem affine_alternating (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ B : Missing π e, (-((p^d : ℕ) : ℂ_[p])) ^ B.val.card *
      ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ B.val) B.property.1) : ℤ) : ℂ_[p])) =
      (-1 : ℂ_[p]) ^ Fintype.card I * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
        (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i) := by
  rw [affine_sum π he]
  exact alternating_product π _ he

end Fruit.Fiber
end
end

/- FiberAffineColumns -/
section
noncomputable section
namespace Fruit.Fiber

open Finset Fruit.Silent
open scoped Classical BigOperators

variable {J : Type} [Fintype J] (τ : Equiv.Perm J) {Q : ℕ} {a : J → ℕ}

/-- A column layer can only select complete cycles of maximal digits. -/
abbrev ColumnLayer (Q : ℕ) (a : J → ℕ) :=
  {I : Finset J // (∀ j, τ j ∈ I ↔ j ∈ I) ∧ ∀ j ∈ I, a j = Q - 1}

def fullCycles (Q : ℕ) (a : J → ℕ) : Finset (Cycles τ) :=
  univ.filter fun z => ∀ j : Rows τ z, a j.val = Q - 1

def NoFull (Q : ℕ) (a : J → ℕ) : Prop :=
  ¬ ∃ z : Cycles τ, ∀ j : Rows τ z, a j.val = Q - 1

lemma noFull_iff_empty : NoFull τ Q a ↔ fullCycles τ Q a = ∅ := by
  simp only [NoFull,fullCycles,← not_nonempty_iff_eq_empty,Finset.Nonempty,
    mem_filter,mem_univ,true_and]

lemma noFull_iff_iterate :
    NoFull τ Q a ↔ ∀ j, ∃ n : ℕ, a ((τ ^ n) j) ≠ Q - 1 := by
  constructor
  · intro h j
    by_contra! hn
    refine h ⟨cycleId τ j,fun i => ?_⟩
    obtain ⟨n,he⟩ := (Quotient.exact i.property.symm : τ.SameCycle j i.val).exists_nat_pow_eq
    rw [← he,hn]
  · rintro h ⟨z,hz⟩
    obtain ⟨i⟩ := cycle_nonempty τ z
    obtain ⟨n,hn⟩ := h i.val
    have he : cycleId τ ((τ ^ n) i.val) = cycleId τ i.val :=
      Quotient.sound (Equiv.Perm.SameCycle.refl τ i.val).pow_left
    exact hn (hz ⟨_,he.trans i.property⟩)

def columnEquiv (Q : ℕ) (a : J → ℕ) :
    {S : Finset (Cycles τ) // S ⊆ fullCycles τ Q a} ≃ ColumnLayer τ Q a where
  toFun S := ⟨cycleUnion τ S.val,cycleUnion_stable τ S.val,by
    intro j hj
    have hz := S.property ((mem_cycleUnion τ S.val j).mp hj)
    exact (mem_filter.mp hz).2 ⟨j,rfl⟩⟩
  invFun I := ⟨I.val.image (cycleId τ),by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun j => I.property.2 j.val ?_⟩
    rw [← cycleUnion_image τ I.val I.property.1,mem_cycleUnion,j.property]
    exact hz⟩
  left_inv S := Subtype.ext (image_cycleUnion τ S.val)
  right_inv I := Subtype.ext (cycleUnion_image τ I.val I.property.1)

variable {R : Type} [CommRing R] [DecidableEq J]

set_option maxHeartbeats 1200000 in
theorem column_cancel (Q : ℕ) (a : J → ℕ) :
    (∑ I : ColumnLayer τ Q a, (-1 : R) ^ I.val.card *
      ((Equiv.Perm.sign (τ.subtypePerm (p := fun j => j ∈ I.val) I.property.1) : ℤ) : R)) =
      if NoFull τ Q a then (1 : R) else 0 := by
  calc
    _ = ∑ S : {S : Finset (Cycles τ) // S ⊆ fullCycles τ Q a},
        ∏ _ ∈ S.val, (-1 : R) := by
      symm
      refine Fintype.sum_equiv (columnEquiv τ Q a) _ _ fun S => ?_
      have h := (restriction_weight τ (1 : R) S.val).symm
      simp only [one_pow] at h
      exact h
    _ = ∑ S ∈ (fullCycles τ Q a).powerset, ∏ _ ∈ S, (-1 : R) :=
      (Finset.sum_subtype (fullCycles τ Q a).powerset (p := fun S => S ⊆ fullCycles τ Q a)
        (F := inferInstance) (fun _ => mem_powerset) (fun S => ∏ _ ∈ S, (-1 : R))).symm
    _ = ∏ _ ∈ fullCycles τ Q a, (1 + (-1 : R)) :=
      (Finset.prod_one_add (f := fun _ => (-1 : R)) _).symm
    _ = _ := by
      split
      · rename_i h
        rw [(noFull_iff_empty τ).mp h,prod_empty]
      · rename_i h
        obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (mt (noFull_iff_empty τ).mpr h)
        exact prod_eq_zero hz (add_neg_cancel _)

def columnWeight (β : J → R) (I : ColumnLayer τ Q a) : R :=
  (-1 : R) ^ I.val.card *
    ((Equiv.Perm.sign (τ.subtypePerm (p := fun j => j ∈ I.val) I.property.1) : ℤ) : R) *
    ∏ j ∈ I.valᶜ, β j ^ a j

variable [IsDomain R] {β : J → R}

omit [Fintype J] in
/-- The product over selected columns is trivial, even for nontrivial Frobenius cycles. -/
theorem beta_selected (hQ : 1 ≤ Q) (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    (I : ColumnLayer τ Q a) : (∏ j ∈ I.val, β j ^ a j) = 1 := by
  have hn : (∏ j ∈ I.val, β j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hb j
  apply mul_right_cancel₀ hn
  rw [one_mul,← prod_mul_distrib]
  calc
    _ = ∏ j ∈ I.val, β (τ j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [I.property.2 j hj,← pow_succ,Nat.sub_add_cancel hQ,hβ]
    _ = ∏ j ∈ I.val, β j := by
      rw [← prod_image (f := β) (s := I.val) τ.injective.injOn,
        (stable_iff_image τ I.val).mp I.property.1]

theorem beta_complement (hQ : 1 ≤ Q) (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    (I : ColumnLayer τ Q a) : (∏ j ∈ I.valᶜ, β j ^ a j) = Word.betaWeight β a := by
  have h := prod_mul_prod_compl I.val (fun j => β j ^ a j)
  rw [beta_selected τ hQ hβ hb I,one_mul] at h
  exact h

omit [DecidableEq J] in
theorem beta_carry (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0)
    {h c : J → ℕ} (hc : ∀ j, h j + c j = Q * c (τ j) + a j) :
    Word.betaWeight β a = Word.betaWeight β h := by
  have hn : (∏ j, β j ^ c j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j)
  have hp : (∏ j, β j ^ h j * β j ^ c j) = ∏ j, β j ^ a j * β (τ j) ^ c (τ j) := by
    refine prod_congr rfl fun j _ => ?_
    rw [← pow_add,hc,add_comm,pow_add,hβ,pow_mul]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp τ (fun j => β j ^ c j)] at hp
  exact (mul_right_cancel₀ hn hp).symm

theorem weighted_column_cancel (a : J → ℕ) (hQ : 1 ≤ Q)
    (hβ : ∀ j, β (τ j) = β j ^ Q) (hb : ∀ j, β j ≠ 0) :
    (∑ I : ColumnLayer τ Q a, columnWeight τ β I) =
      if NoFull τ Q a then Word.betaWeight β a else 0 := by
  simp_rw [columnWeight,beta_complement τ hQ hβ hb]
  rw [← sum_mul,column_cancel]
  split
  · exact one_mul _
  · exact zero_mul _

open TgfqtShortProof TgfqtShortProof.Toric Dwork Descent

variable {Y : Type} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y) {w e : Y → ℕ}
variable {p d : ℕ} [Fact p.Prime] [NeZero d]

def missingWeight (q : R) (M : Missing π e) : R :=
  (-q) ^ M.val.card *
    ((Equiv.Perm.sign (π.subtypePerm (p := fun i => i ∈ M.val) M.property.1) : ℤ) : R)

/-- Column layers and affine missing directions for one diagonal input. -/
theorem unified_missing_trace (a : J → ℕ) {b : J → ℂ_[p]}
    (hβ : ∀ j, b (τ j) = b j ^ (p^d)) (hb : ∀ j, b j ≠ 0)
    (he : ∀ i, w i + e i = p^d * e (π i)) :
    (∑ I : ColumnLayer τ (p^d) a, ∑ M : Missing π e,
      columnWeight τ b I * missingWeight π ((p^d : ℕ) : ℂ_[p]) M) =
      if NoFull τ (p^d) a then Word.betaWeight b a *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  have hq : 1 ≤ p^d := pow_pos (Fact.out : p.Prime).pos _
  rw [← Fintype.sum_mul_sum,weighted_column_cancel τ a hq hβ hb]
  unfold missingWeight
  rw [affine_alternating π he]
  split
  · rfl
  · exact zero_mul _

/-- Sum the layer and exterior weights if the monomial has a diagonal input. -/
def directTrace (d : ℕ) (a : J → ℕ) (b : J → ℂ_[p]) (w : Y → ℕ) : ℂ_[p] :=
  if h : ∃ e : Y → ℕ, ∀ i, w i + e i = p^d * e (π i) then
    ∑ I : ColumnLayer τ (p^d) a, ∑ M : Missing π h.choose,
      columnWeight τ b I * missingWeight π ((p^d : ℕ) : ℂ_[p]) M
  else 0

theorem direct_trace (a : J → ℕ) (w : Y → ℕ) {b : J → ℂ_[p]}
    (hβ : ∀ j, b (τ j) = b j ^ (p^d)) (hb : ∀ j, b j ≠ 0) :
    directTrace τ π d a b w =
      if NoFull τ (p^d) a then Word.betaWeight b a *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  rw [directTrace]
  split
  · rename_i h
    exact unified_missing_trace τ π a hβ hb h.choose_spec
  · rename_i h
    simp [affine_sum_zero π h]

theorem direct_trace_teich (a : J → ℕ) (w : Y → ℕ) {b : J → Bar p}
    (hβ : invariant τ (p^d) b) (hb : ∀ j, b j ≠ 0) :
    directTrace τ π d a (fun j => teichLift p (b j)) w =
      if NoFull τ (p^d) a then teichLift p (Word.betaWeight b a) *
        ((-1 : ℂ_[p]) ^ Fintype.card Y * ((Equiv.Perm.sign π : ℤ) : ℂ_[p]) *
          (∑ x : V π p d, ∏ i, teichLift p (x.val i) ^ w i))
      else 0 := by
  have ht (j : J) : teichLift p (b (τ j)) = teichLift p (b j) ^ (p^d) := by
    rw [hβ j,teichLift_pow]
  have hn (j : J) : teichLift p (b j) ≠ 0 := fun h => hb j (teichLift_eq_zero_iff.mp h)
  rw [direct_trace τ π a w (b := fun j => teichLift p (b j)) ht hn]
  simp only [Word.betaWeight,teichLift_prod,teichLift_pow]

end Fruit.Fiber
end
end

/- SilentMonomialLattice -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Dwork Descent Fibre
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime]

namespace Monomial

variable {I J : Type} (π : Equiv.Perm I) (col : I → J) (q : ℕ)

/- The inverse permutation of basis vectors pulls an exponent back along π.
   The second summand consists of whole columns. -/
def relation : ((I → ℤ) × (J → ℤ)) →ₗ[ℤ] (I → ℤ) where
  toFun v i := (q : ℤ) * v.1 (π i) - v.1 i + v.2 (col i)
  map_add' v u := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' a v := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

abbrev Classes := (I → ℤ) ⧸ (relation π col q).range

abbrev project : (I → ℤ) →ₗ[ℤ] Classes π col q := (relation π col q).range.mkQ

theorem project_zero (m : I → ℤ) :
    project π col q m = 0 ↔ ∃ (e : I → ℤ) (h : J → ℤ),
      ∀ i, m i = (q : ℤ) * e (π i) - e i + h (col i) := by
  have he : project π col q m = 0 ↔ ∃ v, relation π col q v = m :=
    Submodule.Quotient.mk_eq_zero _
  rw [he]
  constructor
  · rintro ⟨⟨e,h⟩,rfl⟩
    exact ⟨e,h,fun _ => rfl⟩
  rintro ⟨e,h,hm⟩
  exact ⟨(e,h),(funext hm).symm⟩

theorem project_column (h : J → ℤ) : project π col q (h ∘ col) = 0 :=
  (project_zero π col q _).mpr ⟨0,h,fun i => by simp⟩

theorem project_shift (m : I → ℤ) :
    q • project π col q (m ∘ π) = project π col q m := by
  rw [← sub_eq_zero,← map_nsmul,← map_sub]
  refine (project_zero π col q _).mpr ⟨m,0,fun i => ?_⟩
  simp [nsmul_eq_mul]

theorem project_iterate (m : I → ℤ) (n : ℕ) :
    q^n • project π col q (fun i => m ((π ^ n) i)) = project π col q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ π,mul_smul]
    exact (congrArg (fun x : Classes π col q => q^n • x)
      (project_shift π col q (fun i => m ((π ^ n) i)))).trans ih

variable [Fintype I]

omit [Fact p.Prime] [Fintype I] in
theorem project_period (u : Classes π col (p^d)) :
    p^(d * orderOf π) • u = u := by
  obtain ⟨m,rfl⟩ := (show Function.Surjective (project π col (p^d)) from
    Submodule.Quotient.mk_surjective _) u
  have he := project_iterate π col (p^d) m (orderOf π)
  rw [pow_orderOf_eq_one] at he
  rw [pow_mul]
  exact he

theorem finite_classes (hd : 1 ≤ d) : Finite (Classes π col (p^d)) := by
  apply Module.finite_of_fg_torsion
  apply isAddTorsion_iff_isTorsion_int.mp
  intro u
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  have hk : 0 < d * orderOf π := Nat.mul_pos hd (orderOf_pos _)
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  refine ⟨p^(d * orderOf π) - 1,Nat.sub_pos_of_lt hq,?_⟩
  suffices he : (p^(d * orderOf π) - 1) • u + u = 0 + u from add_right_cancel he
  rw [← succ_nsmul,Nat.sub_add_cancel hq.le,project_period,zero_add]

/- A nonzero class gives a scalar on every coordinate. The relations force
   these scalars to be twisted and their product in each column to be one. -/
theorem separating_character (hd : 1 ≤ d) (m : I → ℤ)
    (hm : project π col (p^d) m ≠ 0) :
    ∃ z : AddChar (I → ℤ) (Bar p),
      (∀ i, z (singleZ (π i)) = z (singleZ i) ^ (p^d)) ∧
      (∀ h : J → ℤ, z (h ∘ col) = 1) ∧ teichLift p (z m) ≠ 1 := by
  let _ := finite_classes (p := p) π col hd
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hm
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  obtain ⟨χ,rfl⟩ := charComplex_surj ι (Nat.mul_pos hd (orderOf_pos π))
    (project_period (p := p) π col) ψ
  let P := project π col (p^d)
  let z := χ.compAddMonoidHom P.toAddMonoidHom
  refine ⟨z,?_,?_,?_⟩
  · intro i
    have he : singleZ (π i) ∘ π = singleZ i := by
      funext k
      simp [singleZ,Pi.single_apply,π.injective.eq_iff]
    have hu := project_shift π col (p^d) (singleZ (π i))
    rw [he] at hu
    change χ (P (singleZ (π i))) = χ (P (singleZ i)) ^ (p^d)
    rw [← AddChar.map_nsmul_eq_pow]
    exact congrArg χ hu.symm
  · intro h
    change χ (project π col (p^d) (h ∘ col)) = 1
    rw [project_column,AddChar.map_zero_eq_one]
  intro he
  apply hψ
  change ι (teichLift p (z m)) = 1
  rw [he,map_one]

end Monomial

variable {A J : Type} [Fintype A] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

def MonomialCloses (q : ℕ) (w : A → J → ℕ) : Prop :=
  ∃ (e : A → J → ℤ) (h : J → ℤ),
    ∀ i j, (w i j : ℤ) = (q : ℤ) * e (σ i) (τ j) - e i j + h j

omit [Fintype A] [Fintype J] in
theorem monomial_closes_iff (q : ℕ) (w : A → J → ℕ) :
    MonomialCloses σ τ q w ↔
      Monomial.project (Equiv.prodCongr σ τ) Prod.snd q
        (fun ij => (w ij.1 ij.2 : ℤ)) = 0 := by
  rw [Monomial.project_zero]
  constructor
  · rintro ⟨e,h,he⟩
    exact ⟨fun ij => e ij.1 ij.2,h,fun ij => he ij.1 ij.2⟩
  rintro ⟨e,h,he⟩
  exact ⟨fun i j => e (i,j),h,fun i j => he (i,j)⟩

theorem monomial_separator (hd : 1 ≤ d) (w : A → J → ℕ)
    (hn : ¬ MonomialCloses σ τ (p^d) w) :
    ∃ t : Pts σ τ d (fun _ => (1 : Bar p)),
      (∏ i, ∏ j, teichLift p (t.val i j) ^ w i j) ≠ 1 := by
  let m (ij : A × J) : ℤ := w ij.1 ij.2
  obtain ⟨z,hz,hcol,hm⟩ := Monomial.separating_character (p := p) (Equiv.prodCongr σ τ)
    Prod.snd hd m (mt (monomial_closes_iff σ τ (p^d) w).mpr hn)
  let t (i : A) (j : J) := z (singleZ (i,j))
  have ht (j : J) : (∏ i, t i j) = 1 := by
    have he : (∑ i : A, singleZ (i,j)) = (singleZ j) ∘ (Prod.snd : A × J → J) := by
      funext ij
      rcases ij with ⟨k,l⟩
      simp [singleZ,Pi.single_apply,Finset.sum_apply,ite_and]
    unfold t
    rw [← basis_sum,he,hcol]
  refine ⟨⟨t,⟨fun i j => hz (i,j),ht⟩⟩,?_⟩
  change (∏ i, ∏ j, teichLift p (z (singleZ (i,j))) ^ w i j) ≠ 1
  rw [char_expansion z m,Fintype.prod_prod_type] at hm
  simpa only [m,zpow_natCast,teichLift_prod,teichLift_pow] using hm

end Fruit.Silent
end
end

/- SilentMonomial -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Dwork Descent Fibre
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime]

variable {A J : Type} [Fintype A] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β : J → Bar p}

/- Multiplication by a point of the unit fibre preserves every fibre. -/
def monomialTranslation [NeZero d] (β : J → Bar p)
    (t : Pts σ τ d (fun _ => (1 : Bar p))) : Equiv.Perm (Pts σ τ d β) := by
  let f (x : Pts σ τ d β) : Pts σ τ d β :=
    ⟨fun i j => x.val i j * t.val i j,by
      constructor
      · intro i j
        dsimp only
        rw [x.property.move,t.property.move,mul_pow]
      intro j
      rw [prod_mul_distrib,x.property.prod,t.property.prod,mul_one]⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩)
  intro x y he
  apply Subtype.ext
  funext i j
  exact mul_right_cancel₀ (t.property.nz σ τ (fun _ => one_ne_zero) i j)
    (congrFun (congrFun (congrArg Subtype.val he) i) j)

/- Closed exponents telescope on each point. The twist on the right hand
   side of the closing equation uses the successor indices in both slots. -/
theorem monomial_at (hb : ∀ j, β j ≠ 0)
    (w : A → J → ℕ) (e : A → J → ℤ) (h : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j)
    (x : Pts σ τ d β) :
    (∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      ∏ j, teichLift p (β j) ^ h j := by
  let u (i : A) (j : J) := teichLift p (x.val i j)
  let f (i : A) (j : J) := u i j ^ e i j
  have hu (i j) : u i j ≠ 0 := mt teichLift_eq_zero_iff.mp (x.property.nz σ τ hb i j)
  have hturn (i j) : u (σ i) (τ j) = u i j ^ (p^d) := by
    unfold u
    rw [x.property.move,teichLift_pow]
  have hterm (i j) :
      u i j ^ w i j = f (σ i) (τ j) / f i j * u i j ^ h j := by
    unfold f
    rw [← zpow_natCast,hw i j,zpow_add₀ (hu i j),zpow_sub₀ (hu i j),
      zpow_mul,zpow_natCast,hturn]
  have hperm : (∏ i, ∏ j, f (σ i) (τ j)) = ∏ i, ∏ j, f i j := by
    rw [← Equiv.prod_comp σ (fun i => ∏ j, f i j)]
    exact prod_congr rfl fun i _ => Equiv.prod_comp τ (f (σ i))
  have hn : (∏ i, ∏ j, f i j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
      zpow_ne_zero _ (hu i j)
  change (∏ i, ∏ j, u i j ^ w i j) = _
  simp only [hterm,prod_mul_distrib,prod_div_distrib,hperm,div_self hn,one_mul]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  unfold u
  rw [prod_zpow,← teichLift_prod,x.property.prod]

variable [NeZero d]

theorem sum_monomial_of_closure (hb : ∀ j, β j ≠ 0)
    (w : A → J → ℕ) (e : A → J → ℤ) (h : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      (Fintype.card (Pts σ τ d β) : ℂ_[p]) * ∏ j, teichLift p (β j) ^ h j := by
  simp only [monomial_at σ τ hb w e h hw,sum_const,card_univ,nsmul_eq_mul]

theorem sum_monomial_of_no_closure (β : J → Bar p) (w : A → J → ℕ)
    (hn : ¬ ∃ (e : A → J → ℤ) (h : J → ℤ),
      ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) = 0 := by
  obtain ⟨t,ht⟩ := monomial_separator (p := p) σ τ (NeZero.pos d) w hn
  let T := monomialTranslation σ τ β t
  let F (x : Pts σ τ d β) := ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j
  let a := ∏ i, ∏ j, teichLift p (t.val i j) ^ w i j
  have hs : (∑ x, F x) = (∑ x, F x) * a := by
    rw [sum_mul]
    refine (Equiv.sum_comp T F).symm.trans (sum_congr rfl fun x _ => ?_)
    change (∏ i, ∏ j, teichLift p (x.val i j * t.val i j) ^ w i j) = F x * a
    simp only [teichLift_mul,mul_pow,prod_mul_distrib,F,a]
  have he : (∑ x, F x) * (a - 1) = 0 := by rw [mul_sub,mul_one,← hs,sub_self]
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht)

/- A single formula for use when a diagonal representative has not yet
   been chosen. Any specified closing pair can be used in the first branch. -/
theorem sum_monomial (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      if hw : MonomialCloses σ τ (p^d) w then
        (Fintype.card (Pts σ τ d β) : ℂ_[p]) *
          ∏ j, teichLift p (β j) ^ hw.choose_spec.choose j
      else 0 := by
  split
  · next hw =>
      exact sum_monomial_of_closure σ τ hb w hw.choose hw.choose_spec.choose
        hw.choose_spec.choose_spec
  next hn => exact sum_monomial_of_no_closure σ τ β w hn

theorem sum_monomial_ne_zero_iff [Nonempty A] (hβ : invariant τ (p^d) β)
    (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) ≠ 0 ↔
      MonomialCloses σ τ (p^d) w := by
  constructor
  · intro hn
    by_contra hw
    exact hn (sum_monomial_of_no_closure σ τ β w hw)
  rintro ⟨e,h,hw⟩
  rw [sum_monomial_of_closure σ τ hb w e h hw]
  have hp := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hp).ne')
    (prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (mt teichLift_eq_zero_iff.mp (hb j)))

theorem column_factor_unique [Nonempty A] (hβ : invariant τ (p^d) β)
    (hb : ∀ j, β j ≠ 0) (w : A → J → ℕ)
    (e e' : A → J → ℤ) (h h' : J → ℤ)
    (hw : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e (σ i) (τ j) - e i j + h j)
    (hw' : ∀ i j, (w i j : ℤ) = ((p^d : ℕ) : ℤ) * e' (σ i) (τ j) - e' i j + h' j) :
    (∏ j, teichLift p (β j) ^ h j) = ∏ j, teichLift p (β j) ^ h' j := by
  obtain ⟨x⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  exact (monomial_at σ τ hb w e h hw x).symm.trans (monomial_at σ τ hb w e' h' hw' x)

omit [Fintype A] [Fintype J] in
theorem closure_cast (q : ℕ) (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = q * e (σ i) (τ j) + h j) (i : A) (j : J) :
    (w i j : ℤ) = (q : ℤ) * e (σ i) (τ j) - e i j + h j := by
  have he := congrArg (fun n : ℕ => (n : ℤ)) (hw i j)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  omega

/- Subtract each column minimum. The minimum in the successor column
   is attained, so the new common exponent is nonnegative as well. -/
omit [Fintype J] in
theorem monomial_closes_nat_iff [Nonempty A] (q : ℕ) (w : A → J → ℕ) :
    MonomialCloses σ τ q w ↔ ∃ (e : A → J → ℕ) (h : J → ℕ),
      (∀ j, ∃ i, e i j = 0) ∧ ∀ i j, w i j + e i j = q * e (σ i) (τ j) + h j := by
  constructor
  · rintro ⟨e,h,hw⟩
    have hmin (j : J) : ∃ i, ∀ k, e i j ≤ e k j := by
      obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => e i j) univ_nonempty
      exact ⟨i,fun k => hi k (mem_univ _)⟩
    choose b hb using hmin
    let E (i : A) (j : J) := e i j - e (b j) j
    let H (j : J) := h j + (q : ℤ) * e (b (τ j)) (τ j) - e (b j) j
    have hE (i j) : 0 ≤ E i j := sub_nonneg.mpr (hb j i)
    have hz (j) : E (b j) j = 0 := sub_self _
    have he (i j) : (w i j : ℤ) + E i j = (q : ℤ) * E (σ i) (τ j) + H j := by
      unfold E H
      rw [hw]
      ring
    have hH (j) : 0 ≤ H j := by
      have hu := he (σ.symm (b (τ j))) j
      rw [Equiv.apply_symm_apply,hz,mul_zero,zero_add] at hu
      rw [← hu]
      exact add_nonneg (Nat.cast_nonneg _) (hE _ _)
    refine ⟨fun i j => (E i j).toNat,fun j => (H j).toNat,?_,?_⟩
    · exact fun j => ⟨b j,by simp [hz]⟩
    intro i j
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (hE _ _),
      Int.toNat_of_nonneg (hH _)]
    exact he i j
  rintro ⟨e,h,_,hw⟩
  exact ⟨fun i j => e i j,fun j => h j,closure_cast σ τ q w e h hw⟩

theorem sum_monomial_of_nat_closure (hb : ∀ j, β j ≠ 0)
    (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = p^d * e (σ i) (τ j) + h j) :
    (∑ x : Pts σ τ d β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j) =
      (Fintype.card (Pts σ τ d β) : ℂ_[p]) * ∏ j, teichLift p (β j) ^ h j := by
  simpa only [zpow_natCast] using sum_monomial_of_closure σ τ hb w
    (fun i j => e i j) (fun j => h j) (closure_cast σ τ (p^d) w e h hw)

end Fruit.Silent
end
end

/- SilentMonomialDet -/
section
noncomputable section
namespace Fruit.Silent

open Finset Equiv TgfqtShortProof TgfqtShortProof.Toric
open Descent Fibre
open scoped Classical BigOperators

variable {A J R : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

section
variable [CommRing R]

/- The matrix acts by v i ↦ v (σ i). Its two possible entries in row i
   occur in columns i and σ i. -/
omit [Fintype A] in
theorem binomial_entry (a b : R) (i j : A) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R) i j =
      (if i = j then a else 0) - (if σ i = j then b else 0) := by
  simp [Matrix.one_apply,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,smul_eq_mul,mul_ite]

omit [Fintype A] [DecidableEq A] in
theorem cycle_moved [Nontrivial A] (hs : reaches σ) (i : A) : σ i ≠ i := by
  intro he
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,rfl⟩ := hs i j
  apply hj
  clear hj
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Perm.mul_apply,he,ih]

/- A nonzero Leibniz term on a cycle must use all successor entries
   as soon as it uses one of them. -/
omit [Fintype A] [DecidableEq A] in
theorem cycle_choices [Nontrivial A] (hs : reaches σ) (ρ : Perm A)
    (hρ : ∀ i, ρ i = i ∨ ρ i = σ i) : ρ = 1 ∨ ρ = σ := by
  by_cases hid : ∀ i, ρ i = i
  · exact Or.inl (Equiv.ext hid)
  obtain ⟨i,hi⟩ := not_forall.mp hid
  have hu (n : ℕ) : ρ ((σ^n) i) = σ ((σ^n) i) := by
    induction n with
    | zero => exact (hρ i).resolve_left hi
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      refine (hρ _).resolve_left fun he => cycle_moved σ hs ((σ^n) i) ?_
      exact ρ.injective (he.trans ih.symm)
  right
  apply Equiv.ext
  intro j
  obtain ⟨n,rfl⟩ := hs i j
  exact hu n

theorem cycle_sign [Nontrivial A] (hs : reaches σ) :
    ((Perm.sign σ : ℤ) : R) = -(-1 : R)^Fintype.card A := by
  let o := Classical.arbitrary A
  have hc : σ.IsCycle := by
    refine ⟨o,cycle_moved σ hs o,?_⟩
    intro j _
    obtain ⟨n,hn⟩ := hs o j
    exact ⟨n,by rw [zpow_natCast,hn]⟩
  have hu : σ.support = univ := eq_univ_of_forall fun i =>
    Perm.mem_support.mpr (cycle_moved σ hs i)
  rw [hc.sign,hu,card_univ]
  simp

theorem det_one_cycle [Nonempty A] (hs : reaches σ) (a b : R) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R).det =
      a ^ Fintype.card A - b ^ Fintype.card A := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    let _ : Unique A := uniqueOfSubsingleton (Classical.arbitrary A)
    rw [Matrix.det_unique,binomial_entry]
    simp [Subsingleton.elim (σ default) default]
  | inr h =>
    let M := a • (1 : Matrix A A R) - b • σ.permMatrix R
    have hn : σ ≠ 1 := fun he => cycle_moved σ hs (Classical.arbitrary A)
      (congrArg (fun ρ : Perm A => ρ (Classical.arbitrary A)) he)
    have hz (ρ : Perm A) (hρ : ρ ∉ ({1,σ} : Finset (Perm A))) :
        ((Perm.sign ρ : ℤ) : R) * (∏ i, M i (ρ i)) = 0 := by
      have he : ¬ ∀ i, ρ i = i ∨ ρ i = σ i := fun hh =>
        hρ (by simpa only [mem_insert,mem_singleton] using cycle_choices σ hs ρ hh)
      obtain ⟨i,hi⟩ := not_forall.mp he
      obtain ⟨hi,hj⟩ := not_or.mp hi
      have hi0 : M i (ρ i) = 0 := by
        unfold M
        rw [binomial_entry,ite_eq_right (Ne.symm hi),
          ite_eq_right (Ne.symm hj),sub_zero]
      rw [prod_eq_zero (mem_univ i) hi0,mul_zero]
    change M.det = _
    rw [← Matrix.det_transpose,Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [← sum_subset (subset_univ ({1,σ} : Finset (Perm A))) (fun ρ _ hρ => hz ρ hρ),
      sum_pair hn.symm]
    have hdiag (i) : M i i = a := by
      unfold M
      rw [binomial_entry,ite_eq_left rfl,ite_eq_right (cycle_moved σ hs i),sub_zero]
    have hsucc (i) : M i (σ i) = -b := by
      unfold M
      rw [binomial_entry,ite_eq_right (cycle_moved σ hs i).symm,ite_eq_left rfl,zero_sub]
    simp only [Perm.one_apply,hdiag,hsucc,prod_const,card_univ,map_one,Units.val_one,
      Int.cast_one,one_mul,cycle_sign σ hs]
    rw [neg_mul,← mul_pow,neg_mul_neg,one_mul,sub_eq_add_neg]

theorem det_by_cycles (a b : R) :
    (a • (1 : Matrix A A R) - b • σ.permMatrix R).det =
      ∏ z : Cycles σ, (a ^ Fintype.card (Rows σ z) - b ^ Fintype.card (Rows σ z)) := by
  let M := a • (1 : Matrix A A R) - b • σ.permMatrix R
  let _ : LinearOrder (Cycles σ) := LinearOrder.lift' (Fintype.equivFin (Cycles σ))
    (Fintype.equivFin (Cycles σ)).injective
  have ht : M.BlockTriangular (cycleId σ) := by
    intro i j hij
    have hi : i ≠ j := fun he => hij.ne (congrArg (cycleId σ) he.symm)
    have hj : σ i ≠ j := fun he => hij.ne
      ((congrArg (cycleId σ) he.symm).trans (cycleId_step σ i))
    unfold M
    rw [binomial_entry,ite_eq_right hi,ite_eq_right hj,sub_zero]
  refine ht.det_fintype.trans (prod_congr rfl fun z _ => ?_)
  have hm : M.toSquareBlock (cycleId σ) z =
      a • (1 : Matrix (Rows σ z) (Rows σ z) R) - b • (cyclePerm σ z).permMatrix R := by
    ext i j
    change M i.val j.val = _
    unfold M
    simp only [binomial_entry,Subtype.ext_iff,cyclePerm,Perm.subtypePerm_apply]
  have hn := cycle_nonempty σ z
  rw [hm,det_one_cycle _ (cycle_reaches σ z)]

theorem det_one_sub_perm (b : R) :
    (1 - b • σ.permMatrix R).det =
      ∏ z : Cycles σ, (1 - b ^ Fintype.card (Rows σ z)) := by
  simpa only [one_smul,one_pow] using det_by_cycles σ (1 : R) b

theorem sign_cycles :
    (-1 : R) ^ Fintype.card A * ((Perm.sign σ : ℤ) : R) =
      ∏ _z : Cycles σ, (-1 : R) := by
  have he := det_by_cycles σ (0 : R) 1
  rw [zero_smul,one_smul,zero_sub,Matrix.det_neg,Matrix.det_permutation] at he
  refine he.trans (prod_congr rfl fun z _ => ?_)
  have hn := (Fintype.card_pos_iff.mpr (cycle_nonempty σ z)).ne'
  rw [zero_pow hn,one_pow,zero_sub]

theorem det_unitProduct {q : ℕ} (hq : 1 ≤ q) :
    (1 - (q : R) • σ.permMatrix R).det =
      (-1 : R) ^ Fintype.card A * ((Perm.sign σ : ℤ) : R) * (unitProduct σ q : ℕ) := by
  rw [det_one_sub_perm,sign_cycles,unitProduct,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  have hp : 1 ≤ q ^ Fintype.card (Rows σ z) := Nat.one_le_pow _ _ hq
  rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one,neg_one_mul,neg_sub]

end

theorem sign_prod :
    Perm.sign (Equiv.prodCongr σ τ) =
      Perm.sign σ ^ Fintype.card J * Perm.sign τ ^ Fintype.card A := by
  have he : Equiv.prodCongr σ τ =
      Equiv.prodCongrLeft (fun _ : J => σ) * Equiv.prodCongrRight (fun _ : A => τ) := by
    exact Equiv.ext fun _ => rfl
  rw [he,map_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,
    prod_const,prod_const,card_univ,card_univ]

section
variable {p d : ℕ} [Fact p.Prime] [NeZero d] {β : J → Bar p}

/- For nonempty rows every unit column vector occurs and all fibres
   have the same size. Reindexing by the columns counts each matrix once. -/
omit [DecidableEq A] [DecidableEq J] in
theorem unitProduct_fibres [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    unitProduct (Equiv.prodCongr σ τ) (p^d) =
      Fintype.card (Pts σ τ d β) * unitProduct τ (p^d) := by
  let o := Classical.arbitrary A
  obtain ⟨x⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
  have he (b : UnitsV τ p d) :
      Fintype.card (Pts σ τ d b.val.val) = Fintype.card (Pts σ τ d β) := by
    obtain ⟨y⟩ := points_ex σ τ o (NeZero.pos d) (b := b.val.val) b.val.property b.property
    exact Fintype.card_congr (fibreEquiv σ τ y x b.property hb)
  have hu := Fintype.card_congr (allFibres σ τ (p := p) (d := d))
  rw [Fintype.card_sigma] at hu
  simp_rw [he] at hu
  rw [sum_const,card_univ,smul_eq_mul,card_units,mul_comm] at hu
  exact (card_units (Equiv.prodCongr σ τ) (p := p) (d := d)).symm.trans hu.symm

def orientation (R : Type) [CommRing R] : R :=
  (-1 : R)^((Fintype.card A - 1) * Fintype.card J) *
    ((Perm.sign σ : ℤ) : R)^Fintype.card J * ((Perm.sign τ : ℤ) : R)^(Fintype.card A - 1)

theorem orientation_mul [CommRing R] [Nonempty A] :
    (-1 : R)^Fintype.card (A × J) * ((Perm.sign (Equiv.prodCongr σ τ) : ℤ) : R) =
      orientation σ τ R * ((-1 : R)^Fintype.card J * ((Perm.sign τ : ℤ) : R)) := by
  have hr : Fintype.card A - 1 + 1 = Fintype.card A := Nat.sub_add_cancel Fintype.card_pos
  rw [orientation,Fintype.card_prod,sign_prod,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,Int.cast_mul,Int.cast_pow,Int.cast_pow]
  conv_lhs => rw [← hr,Nat.add_mul,one_mul,pow_add,pow_succ]
  ring

theorem det_times_fibre [CommRing R] [Nonempty A]
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (1 - ((p^d : ℕ) : R) • Equiv.Perm.permMatrix R (Equiv.prodCongr σ τ)).det =
      orientation σ τ R * (Fintype.card (Pts σ τ d β) : R) *
        (1 - ((p^d : ℕ) : R) • τ.permMatrix R).det := by
  have hq : 1 ≤ p^d := pow_pos (Fact.out : p.Prime).pos _
  rw [det_unitProduct _ hq,det_unitProduct _ hq,unitProduct_fibres σ τ hβ hb,
    Nat.cast_mul,orientation_mul]
  ring

theorem det_perm_ne_zero [Field R] [CharZero R] {q : ℕ} (hq : 1 < q) :
    (1 - (q : R) • σ.permMatrix R).det ≠ 0 := by
  rw [det_one_sub_perm]
  refine prod_ne_zero_iff.mpr fun z _ => sub_ne_zero.mpr ?_
  have hl := (Fintype.card_pos_iff.mpr (cycle_nonempty σ z)).ne'
  exact_mod_cast (one_lt_pow₀ hq hl).ne

theorem det_ratio [Field R] [CharZero R] [Nonempty A]
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (1 - ((p^d : ℕ) : R) • Equiv.Perm.permMatrix R (Equiv.prodCongr σ τ)).det /
        (1 - ((p^d : ℕ) : R) • τ.permMatrix R).det =
      (-1 : R)^((Fintype.card A - 1) * Fintype.card J) *
        ((Perm.sign σ : ℤ) : R)^Fintype.card J *
        ((Perm.sign τ : ℤ) : R)^(Fintype.card A - 1) *
        Fintype.card (Pts σ τ d β) := by
  have hq : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  exact (div_eq_iff (det_perm_ne_zero τ hq)).mpr (det_times_fibre σ τ hβ hb)

end

section
variable {K : Type} [NormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem prod_at (i : A) (f : A → K) :
    (∏ j, f j) = f i * ∏ j : {j // j ≠ i}, f j.val := by
  rw [← mul_prod_erase univ f (mem_univ i)]
  exact congrArg (f i * ·) (prod_subtype (p := fun j => j ≠ i) _ (by simp) f)

theorem geometric_family {I : Type} [Fintype I] (u : I → K) (hu : ∀ i, ‖u i‖ < 1) :
    HasSum (fun n : I → ℕ => ∏ i, u i ^ n i) (∏ i, (1 - u i)⁻¹) ∧
      Summable (fun n : I → ℕ => ‖∏ i, u i ^ n i‖) := by
  suffices aux : ∀ N : ℕ, ∀ (T : Type) [Fintype T], Fintype.card T ≤ N →
      ∀ v : T → K, (∀ i, ‖v i‖ < 1) →
        HasSum (fun n : T → ℕ => ∏ i, v i ^ n i) (∏ i, (1 - v i)⁻¹) ∧
          Summable (fun n : T → ℕ => ‖∏ i, v i ^ n i‖) from
    aux _ I le_rfl u hu
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T inst hN v hv
    cases isEmpty_or_nonempty T with
    | inl h =>
      refine ⟨?_,(hasSum_fintype _).summable⟩
      simp
    | inr h =>
      let i := Classical.arbitrary T
      let U := {j : T // j ≠ i}
      have hU : Fintype.card U < N :=
        (Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)).trans_le hN
      obtain ⟨hs,hn⟩ := ih _ hU U le_rfl (fun j => v j.val) (fun j => hv j.val)
      let E := Equiv.funSplitAt i ℕ
      have ha := hasSum_geometric_of_norm_lt_one (hv i)
      have hb := (summable_norm_geometric_of_norm_lt_one (hv i)).mul_norm hn
      have he (n : T → ℕ) : (∏ j, v j ^ n j) =
          v i ^ (E n).1 * ∏ j : U, v j.val ^ (E n).2 j :=
        prod_at i (fun k => v k ^ n k)
      rw [prod_at i (fun j => (1 - v j)⁻¹)]
      refine ⟨(E.hasSum_iff.mpr (ha.mul hs hb.of_norm)).congr_fun he,?_⟩
      exact (E.summable_iff.mpr hb).congr (fun n => congrArg norm (he n).symm)

/- Only exponents fixed by the permutation contribute on the diagonal. -/
def seriesTerm (z : K) (m : A → ℕ) : K :=
  if ∀ i, m (σ i) = m i then z ^ (∑ i, m i) else 0

def repeatCycles (n : Cycles σ → ℕ) (i : A) := n (cycleId σ i)

omit [Fintype A] [DecidableEq A] in
theorem repeat_injective : Function.Injective (repeatCycles σ) := by
  intro n k he
  funext z
  obtain ⟨i,rfl⟩ := Quotient.exists_rep z
  exact congrFun he i

omit [DecidableEq A] in
theorem repeat_range (m : A → ℕ) (hm : ∀ i, m (σ i) = m i) :
    m ∈ Set.range (repeatCycles σ) := by
  let r (z : Cycles σ) := Classical.choice (cycle_nonempty σ z)
  refine ⟨fun z => m (r z).val,funext fun i => ?_⟩
  have hu : σ.SameCycle i (r (cycleId σ i)).val :=
    Quotient.exact (r (cycleId σ i)).property.symm
  obtain ⟨k,hk⟩ := hu.exists_nat_pow_eq
  change m (r (cycleId σ i)).val = m i
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply,hm,ih]

omit [CompleteSpace K] [DecidableEq A] in
theorem series_repeat (z : K) (n : Cycles σ → ℕ) :
    seriesTerm σ z (repeatCycles σ n) =
      ∏ c : Cycles σ, (z ^ Fintype.card (Rows σ c)) ^ n c := by
  have hf (i) : repeatCycles σ n (σ i) = repeatCycles σ n i := by
    simp [repeatCycles,cycleId_step]
  rw [seriesTerm,ite_eq_left hf]
  have he : (∑ i, repeatCycles σ n i) = ∑ c : Cycles σ, Fintype.card (Rows σ c) * n c := by
    have hfib := (Fintype.sum_fiberwise' (cycleId σ) n).symm
    simp only [sum_const,card_univ,smul_eq_mul] at hfib
    exact hfib
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun c _ => pow_mul _ _ _

theorem series_hasSum (z : K) (hz : ‖z‖ < 1) :
    HasSum (seriesTerm σ z) (1 - z • σ.permMatrix K).det⁻¹ := by
  let u (c : Cycles σ) := z ^ Fintype.card (Rows σ c)
  have hu (c : Cycles σ) : ‖u c‖ < 1 := by
    unfold u
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz
      (Fintype.card_pos_iff.mpr (cycle_nonempty σ c)).ne'
  have hz0 (m) (hm : m ∉ Set.range (repeatCycles σ)) : seriesTerm σ z m = 0 :=
    ite_eq_right (mt (repeat_range σ m) hm)
  rw [det_one_sub_perm,← prod_inv_distrib]
  exact ((repeat_injective σ).hasSum_iff hz0).mp
    ((geometric_family u hu).1.congr_fun (series_repeat σ z))

theorem series_finsupp (z : K) (hz : ‖z‖ < 1) :
    HasSum (fun m : A →₀ ℕ =>
      if ∀ i, m (σ i) = m i then z ^ (∑ i ∈ m.support, m i) else 0)
      (1 - z • σ.permMatrix K).det⁻¹ := by
  have hs := Finsupp.equivFunOnFinite.hasSum_iff.mpr (series_hasSum σ z hz)
  refine hs.congr_fun fun m => ?_
  have he : (∑ i ∈ m.support, m i) = ∑ i, m i :=
    Fintype.sum_subset (f := fun i => m i) fun i hi => Finsupp.mem_support_iff.mpr hi
  rw [he]
  rfl

end

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {β : J → Bar p}

theorem series_cp (p d : ℕ) [Fact p.Prime] [NeZero d] :
    HasSum (seriesTerm σ ((p^d : ℕ) : ℂ_[p]))
      (1 - ((p^d : ℕ) : ℂ_[p]) • σ.permMatrix ℂ_[p]).det⁻¹ := by
  apply series_hasSum
  rw [Nat.cast_pow]
  exact norm_p_power (NeZero.pos d)

theorem series_comparison [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    (∑' m, seriesTerm τ ((p^d : ℕ) : ℂ_[p]) m) =
      orientation σ τ ℂ_[p] * (Fintype.card (Pts σ τ d β) : ℂ_[p]) *
        ∑' m, seriesTerm (Equiv.prodCongr σ τ) ((p^d : ℕ) : ℂ_[p]) m := by
  have hq : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne d)
  have hdet := det_perm_ne_zero (R := ℂ_[p]) (Equiv.prodCongr σ τ) hq
  rw [(series_cp τ p d).tsum_eq,(series_cp (Equiv.prodCongr σ τ) p d).tsum_eq]
  have he := det_ratio (R := ℂ_[p]) σ τ hβ hb
  rw [orientation,← he,
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hdet,one_mul]

/- The full period equation in natural exponents is the torus component
   of a branch. Multiplying its column weight by the determinant ratio
   recovers the finite-field sum with the orientation sign. -/
theorem det_ratio_monomial [Nonempty A] (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (w e : A → J → ℕ) (h : J → ℕ)
    (hw : ∀ i j, w i j + e i j = p^d * e (σ i) (τ j) + h j) :
    (1 - ((p^d : ℕ) : ℂ_[p]) • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - ((p^d : ℕ) : ℂ_[p]) • τ.permMatrix ℂ_[p]).det *
        (∏ j, Dwork.teichLift p (β j) ^ h j) =
      orientation σ τ ℂ_[p] *
        ∑ x : Pts σ τ d β, ∏ i, ∏ j, Dwork.teichLift p (x.val i j) ^ w i j := by
  rw [det_ratio σ τ hβ hb,sum_monomial_of_nat_closure σ τ hb w e h hw,orientation]
  exact mul_assoc _ _ _

/- After translating a branch to the fixed point, the monomial with
   exponent m is sent to the exponent permuted by σ. A multiple of this
   monomial can return to m only if the permuted exponent equals m. -/
omit [DecidableEq A] in
theorem shifted_exponent_le (m : A →₀ ℕ) :
    Finsupp.equivMapDomain σ m ≤ m ↔ ∀ i, m (σ i) = m i := by
  constructor
  · intro h i
    have hl (k) : m (σ.symm k) ≤ m k := h k
    have he := (Finset.sum_eq_sum_iff_of_le (s := univ)
      (f := fun k => m (σ.symm k)) (g := fun k => m k) (fun k _ => hl k)).mp
        (Equiv.sum_comp σ.symm (fun k => m k)) (σ i) (mem_univ _)
    simpa only [Equiv.symm_apply_apply] using he.symm
  intro h i
  change m (σ.symm i) ≤ m i
  simpa only [Equiv.apply_symm_apply] using (h (σ.symm i)).symm.le

theorem series_weighted {K : Type} [NormedField K] [CompleteSpace K]
    (z : K) (hz : ‖z‖ < 1) (F : MvPowerSeries A K) :
    HasSum (fun m : A →₀ ℕ => MvPowerSeries.coeff m
      (F * MvPowerSeries.monomial (Finsupp.equivMapDomain σ m)
        (z ^ (∑ i ∈ m.support, m i))))
      (MvPowerSeries.constantCoeff F / (1 - z • σ.permMatrix K).det) := by
  rw [div_eq_mul_inv]
  refine ((series_finsupp σ z hz).mul_left (MvPowerSeries.constantCoeff F)).congr_fun
    (fun m => ?_)
  rw [MvPowerSeries.coeff_mul_monomial]
  by_cases hm : ∀ i, m (σ i) = m i
  · have he : Finsupp.equivMapDomain σ m = m := by
      ext i
      simpa only [Finsupp.equivMapDomain_apply,Equiv.apply_symm_apply] using
        (hm (σ.symm i)).symm
    rw [ite_eq_left ((shifted_exponent_le σ m).mpr hm),ite_eq_left hm,he,
      tsub_self,MvPowerSeries.coeff_zero_eq_constantCoeff]
  rw [ite_eq_right (mt (shifted_exponent_le σ m).mp hm),ite_eq_right hm,mul_zero]

end Fruit.Silent
end
end

/- NodeTrace -/
section
open Finset Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Grid
open Descent Fibre

variable {p b Q : ℕ} [Fact p.Prime] {A B J : Type} [Fintype J] [Fintype B] [Fintype A]
variable {σ : Perm A} {τ : Perm J} {w : A → J → ℕ} {a a' : J → Fin Q}

def diagonal (σ : Perm A) (τ : Perm J) (w : A → J → ℕ) (a : J → Fin Q) :=
  ∃ x : A → J → ℕ, ∀ i j, w i j + x i j = Q*x (σ i) (τ j) + (a j).val

def digits (a : J → Fin Q) := fun j => (a j).val

lemma full_iff {u : J → ℕ} : Fiber.NoFull τ Q u ↔ Word.NoFull Q τ u := by
  rw [Fiber.noFull_iff_iterate]
  constructor
  · intro h j
    obtain ⟨n,hn⟩ := h j
    exact ⟨_,(Perm.SameCycle.refl τ j).pow_right,hn⟩
  intro h j
  obtain ⟨k,hk,he⟩ := h j
  obtain ⟨n,hn⟩ := hk.exists_nat_pow_eq
  exact ⟨n,by rw [hn]; exact he⟩

lemma unique_digit [Nonempty A] (hQ : 1 < Q)
    (ha : diagonal σ τ w a) (hb : diagonal σ τ w a')
    (hx : Word.NoFull Q τ (digits a)) (hy : Word.NoFull Q τ (digits a')) : a = a' := by
  obtain ⟨x,hx'⟩ := ha
  obtain ⟨y,hy'⟩ := hb
  let H (j : J) := ∑ i, w i j
  let v (i : A) (j : J) := (Q-1)*H j
  let u (i : A) (j : J) := H j
  have hv : Word.RowBound w v := by
    intro i
    refine sum_le_sum fun j _ => ?_
    exact (single_le_sum (f:=fun i => w i j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have he (i : A) (j : J) : v i j + u i j = Q*u (σ i) j := by
    unfold v u
    rw [← Nat.succ_mul,show (Q-1).succ = Q by omega]
  have hx'' : Word.Branch Q σ τ w v x u (digits a) := ⟨fun j => (a j).isLt,hx',he⟩
  have hy'' : Word.Branch Q σ τ w v y u (digits a') := ⟨fun j => (a' j).isLt,hy',he⟩
  have hh := (Word.survivor_unique hQ hv hx'' hy'' hx hy).2.2
  exact funext fun j => Fin.ext (congrFun hh j)

lemma exists_digit [Nonempty A] (hQ : 1 < Q) :
    Silent.MonomialCloses σ τ Q w ↔
      ∃ a : J → Fin Q, diagonal σ τ w a ∧ Word.NoFull Q τ (digits a) := by
  constructor
  · intro h
    obtain ⟨x,v,_,he⟩ := (Silent.monomial_closes_nat_iff σ τ Q w).mp h
    obtain ⟨c,d,hd,hs,_⟩ := Word.maxCarry hQ τ v
    refine ⟨fun j => ⟨d j,hd.digit j⟩,⟨fun i j => x i j + c j,?_⟩,hs⟩
    intro i j
    rw [← add_assoc,he,add_assoc,hd.eqn,mul_add,add_assoc]
  rintro ⟨a,⟨x,hx⟩,_⟩
  exact ⟨fun i j => (x i j:ℤ),fun j => ((a j).val:ℤ),Silent.closure_cast σ τ Q w x (digits a) hx⟩

variable (σ τ) [DecidableEq J]

def columnTrace (Q : ℕ) (β : J → ℂ_[p]) (w : A → J → ℕ) :=
  ∑ a : J → Fin Q, if diagonal σ τ w a then
    ∑ I : Fiber.ColumnLayer τ Q (digits a), Fiber.columnWeight τ β I else 0

lemma columnTrace_eq (hQ : 1 < Q) {β : J → ℂ_[p]}
    (ht : ∀ j, β (τ j) = β j ^ Q) (hβ : ∀ j, β j ≠ 0) :
    columnTrace σ τ Q β w = ∑ a : J → Fin Q,
      if diagonal σ τ w a ∧ Word.NoFull Q τ (digits a) then Word.betaWeight β (digits a) else 0 := by
  unfold columnTrace
  refine sum_congr rfl fun a _ => ?_
  rw [Fiber.weighted_column_cancel τ _ (by omega) ht hβ,full_iff]
  by_cases h : diagonal σ τ w a <;> simp [h]

theorem column_sum [Nonempty A] [NeZero b] {β : J → Bar p}
    (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) (w : A → J → ℕ) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) *
      columnTrace σ τ (p^b) (fun j => teichLift p (β j)) w =
      ∑ x : Pts σ τ b β, ∏ i, ∏ j, teichLift p (x.val i j) ^ w i j := by
  have hQ : 1 < p^b := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have hx (j) : teichLift p (β (τ j)) = teichLift p (β j) ^ (p^b) := by
    rw [ht j,teichLift_pow]
  have hn (j) : teichLift p (β j) ≠ 0 := mt teichLift_eq_zero_iff.mp (hβ j)
  rw [columnTrace_eq σ τ hQ hx hn]
  by_cases hh : Silent.MonomialCloses σ τ (p^b) w
  · obtain ⟨a,ha,he⟩ := (exists_digit hQ).mp hh
    rw [sum_eq_single_of_mem a (mem_univ _),ite_eq_left ⟨ha,he⟩]
    · obtain ⟨x,hy⟩ := ha
      exact (Silent.sum_monomial_of_nat_closure σ τ hβ w x (digits a) hy).symm
    intro z _ hz
    exact ite_eq_right (fun hm => hz (unique_digit hQ hm.1 ha hm.2 he))
  rw [Silent.sum_monomial_of_no_closure σ τ β w hh,sum_eq_zero,mul_zero]
  exact fun a _ => ite_eq_right (fun h => hh ((exists_digit hQ).mpr ⟨a,h⟩))

variable [DecidableEq A] [NeZero b]

def rowTrace (p b : ℕ) [Fact p.Prime] (w : A → ℕ) : ℂ_[p] :=
  if h : ∃ e : A → ℕ, ∀ i, w i + e i = p^b * e (σ i) then
    ∑ M : Fiber.Missing σ h.choose,
      Fiber.missingWeight σ ((p^b:ℕ) : ℂ_[p]) M
  else 0

theorem row_sum (w : A → ℕ) :
    rowTrace σ p b w =
      (-1:ℂ_[p]) ^ Fintype.card A * (Perm.sign σ:ℤ) *
      (∑ y : V σ p b, ∏ i, teichLift p (y.val i) ^ w i) := by
  rw [rowTrace]
  split
  · rename_i h
    exact Fiber.affine_alternating σ h.choose_spec
  rename_i h
  rw [Fiber.affine_sum_zero σ h,mul_zero]

theorem all_rows (w : A → B → ℕ) :
    (∏ l, rowTrace σ p b (fun i => w i l)) =
      ((-1:ℂ_[p]) ^ Fintype.card A * (Perm.sign σ:ℤ)) ^ Fintype.card B *
      (∏ l, ∑ y : V σ p b, ∏ i, teichLift p (y.val i) ^ w i l) := by
  simp only [row_sum,prod_mul_distrib,prod_const,card_univ,mul_pow]

end Fruit.Grid
end
end
