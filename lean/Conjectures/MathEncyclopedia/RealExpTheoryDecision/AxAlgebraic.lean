import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxDescent
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxTaylor

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- AxAdjoin.lean
section
namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

theorem prescribe (hx : Transcendental A x) (d : Derivation C K K) (b : K) :
    ∃ e : Derivation C K K, (∀ a ∈ A, e a = d a) ∧ e x = b := by
  have ha : AlgebraicIndependent A (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨δ,hδ⟩ := TarskiAxSupport.FieldDerivation.derivation_of_independent ha
    (fun _ => b - d x)
  refine ⟨d + δ.restrictScalars C, ?_, ?_⟩
  · intro a ha
    have h : δ a = 0 := δ.map_algebraMap (⟨a,ha⟩ : A)
    rw [add_apply, Derivation.restrictScalars_apply, h, add_zero]
  · have h : δ x = b - d x := hδ ()
    rw [add_apply, Derivation.restrictScalars_apply, h, add_sub_cancel]

def Factors (A : IntermediateField C K) (x : K) : Set K :=
  {z | z ∈ A ∨ x-z ∈ A}

theorem Feasible.factors (h : Feasible C χ (A : Set K)) (hx : Transcendental A x) :
    Feasible C χ (Factors A x) := by
  classical
  intro T hT
  let B := T.filter (fun z => z ∉ A)
  have hb (z) (hz : z ∈ B) : x-z ∈ A :=
    (hT (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2
  rcases B.eq_empty_or_nonempty with he|he
  · apply h T
    intro z hz
    by_contra hn
    have : z ∈ B := Finset.mem_filter.mpr ⟨hz,hn⟩
    simp [he] at this
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image B v he
  have hza := hb z hz
  let S := T.filter (· ∈ A) ∪ B.image (fun y => y-z)
  have hs (y) (hy : y ∈ B) : y-z ∈ A := by
    simpa only [sub_sub_sub_cancel_left] using A.sub_mem hza (hb y hy)
  have ha : (S : Set K) ⊆ (A : Set K) := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · exact (Finset.mem_filter.mp h).2
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact hs u hu
  obtain ⟨d,hd⟩ := h S ha
  obtain ⟨e,he,hex⟩ := prescribe hx d (χ.w z * z + d (x-z))
  have hg (y) (hy : y ∈ S) : Good χ e y := by
    intro hn
    rw [he _ (ha hy)]
    exact hd y hy hn
  have hz' : Good χ e z := by
    intro hn
    have hez : e z = χ.w z * z := by
      calc
        _ = e x - e (x-z) := by rw [map_sub, sub_sub_cancel]
        _ = _ := by rw [he _ hza,hex,add_sub_cancel_right]
    rw [hez,sub_self,map_zero]; exact vpos v hn
  refine ⟨e, fun y hy => ?_⟩
  by_cases hy' : y ∈ A
  · exact hg _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hy'⟩))
  have hym : y ∈ B := Finset.mem_filter.mpr ⟨hy,hy'⟩
  have hd' := hg (y-z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hym))
  have hval : v (y-z+z) = max (v (y-z)) (v z) := by
    apply le_antisymm (v.map_add ..)
    rw [sub_add_cancel]
    exact max_le (v.map_sub_le le_rfl (hmin y hym)) (hmin y hym)
  simpa using hd'.add hz' hval

theorem SaturatedEuler.new_value (h : SaturatedEuler χ A)
    (hx : x ≠ 0) (hn : ∀ m : ℕ, 0 < m → ∀ a : A, v x ^ m ≠ v (a : K)) :
    x ∈ A := by
  have ht : Transcendental A x := by
    apply transcendental_iff.mpr
    intro p hp
    by_contra hne
    exact (new_value_poly (χ := χ) (S := Factors A x) hx hne (fun m hm _ => hn m hm)).1 hp
  apply h.by_poly (h.base.factors ht)
  intro p
  rcases eq_or_ne p 0 with rfl|hp
  · rw [map_zero]; exact Request.pure (fun _ => Good.zero)
  exact (new_value_poly hx hp (fun m hm _ => hn m hm)).2
    (fun _ ha => Or.inl ha) (Gets.mem (Or.inr (by rw [sub_self]; exact A.zero_mem)))

theorem SaturatedEuler.of_closed (h : SaturatedEuler χ A)
    [IsAlgClosed A] (hx : Transcendental A x) : x ∈ A := by
  apply h.by_poly (h.base.factors hx)
  have hprod (s : Multiset A) :
      Gets C χ (Factors A x) (aeval x (s.map (fun a => X - Polynomial.C a)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
      exact Request.pure (fun _ => Good.one)
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      exact Gets.mul (Gets.mem (Or.inr (by rw [sub_sub_cancel]; exact a.property))) ih
  intro p
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
  exact Gets.mul (Gets.mem (Or.inl p.leadingCoeff.property)) (hprod p.roots)

end TarskiAx
end

-- AxFull.lean
section
namespace TarskiAx
open IntermediateField
variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero K] in
lemma good_root (H : Scale C v) {d : Derivation C K K}
    {n : ℕ} (hn : 0 < n) (h : Good χ d (x^n)) : Good χ d x := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n =>
    intro hx
    have he := h (pow_ne_zero (n+1) hx)
    have heq : d (x^(n+1)) - χ.w (x^(n+1)) * x^(n+1) =
        (↑(n+1) : K) * x^n * (d x - χ.w x * x) := by
      rw [χ.pow hx, d.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
        nsmul_eq_mul, pow_succ]
      ring
    rw [heq, map_mul, map_mul, H.nat _ hn.ne', one_mul, pow_succ, map_mul] at he
    exact lt_of_mul_lt_mul_left he zero_le

def Full (v : Valuation K Γ) (A : IntermediateField C K) : Prop :=
  ∀ x : K, ∃ a : A, v x = v (a : K)

theorem SaturatedEuler.full [IsAlgClosed K] (H : Scale C v) (h : SaturatedEuler χ A) :
    Full v A := by
  classical
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let P (n : ℕ) := 0 < n ∧ ∃ a : A, v x ^ n = v (a : K)
  by_cases he : ∃ n, P n
  · let n := Nat.find he
    obtain ⟨hn,a,ha⟩ : P n := Nat.find_spec he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hn
    have hv : v z = v x := by
      apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
      rw [← map_pow, hz, ha]
    have hz' := vne v (hv.trans_ne (vpos v hx).ne')
    have hza : z^n ∈ A := hz.symm ▸ a.property
    have hg : Gets C χ (A : Set K) z := by
      exact Request.imp (Gets.mem (χ := χ) (C := C) hza) fun _ => good_root H hn
    have hi : z ∈ A := by
      apply h.torsion hn hz' hza hg
      intro m hm hmn b heq
      exact Nat.find_min he hmn ⟨hm, b, by rw [← hv]; exact heq⟩
    exact ⟨⟨z,hi⟩,hv.symm⟩
  have hi : x ∈ A := h.new_value hx (fun n hn a ha => he ⟨n,hn,a,ha⟩)
  exact ⟨⟨x,hi⟩,rfl⟩

omit [CharZero C] [CharZero K] in
theorem Full.improve (H : Scale C v) (h : Full v A) (hx : x ∉ A) (a : A) :
    ∃ b : A, v (x - b) < v (x - a) := by
  have hx' : x - a ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ a.property))
  obtain ⟨z,hz⟩ := h (x-a)
  have hp := vpos v hx'
  have hv : v ((x-a)/z) = 1 := by rw [v.map_div, ← hz, div_self hp.ne']
  obtain ⟨c,hc⟩ := H.residue _ hv.le
  let b := a + z * algebraMap C A c
  have hz' := vne v (hz.symm.trans_ne hp.ne')
  refine ⟨b, ?_⟩
  have hq : x - (b : K) = ((x-a)/z - algebraMap C K c) * z := by
    simp only [b, IntermediateField.coe_add, IntermediateField.coe_mul,
      show (↑(algebraMap C A c) : K) = algebraMap C K c from rfl, sub_mul, div_mul_cancel₀ _ hz']
    ring
  rw [hq,map_mul,hz]
  exact mul_lt_of_lt_one_left (vpos v hz') hc

end TarskiAx
end

-- AxGauss.lean
section
namespace TarskiAx
open Polynomial

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {x b : K} {p : K[X]}

def Dominates (v : Valuation K Γ) (x : K) (p : K[X]) : Prop :=
  ∀ i : ℕ, v (p.coeff i * x^i) ≤ v (p.eval x)

lemma Dominates.const (c : K) : Dominates v x (C c) := by
  intro i
  cases i with
  | zero => simp
  | succ i => simp only [coeff_C, Nat.succ_ne_zero, ite_false, zero_mul, map_zero]; exact zero_le

lemma Dominates.step (h : Dominates v x p) (hb : v x < v b) :
    Dominates v x (p * (X - C b)) := by
  have aux (i : ℕ) (y : K) (hy : v y ≤ v b) :
      v (p.coeff i * x^i * y) ≤ v (p.eval x) * v b := by
    rw [map_mul]
    exact mul_le_mul (h i) hy zero_le zero_le
  intro i
  rw [eval_mul, eval_sub, eval_X, eval_C, v.map_mul (p.eval x), v.map_sub_eq_of_lt_right hb,
    mul_sub, coeff_sub, coeff_mul_C, sub_mul, mul_right_comm (p.coeff i) b]
  apply v.map_sub_le _ (aux i b le_rfl)
  cases i with
  | zero => rw [coeff_mul_X_zero, zero_mul, map_zero]; exact zero_le
  | succ i =>
    rw [coeff_mul_X, pow_succ, ← mul_assoc]
    exact aux i x hb.le

theorem dominates_of_roots [IsAlgClosed K]
    (h : ∀ b : K, p.eval b = 0 → v x < v b) : Dominates v x p := by
  have aux (s : Multiset K) (hs : ∀ b ∈ s, v x < v b) (c : K) :
      Dominates v x (C c * (s.map (X - C ·)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one]
      exact Dominates.const _
    | @cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C b), ← mul_assoc]
      exact (ih (fun a ha => hs _ (Multiset.mem_cons_of_mem ha))).step
        (hs b (Multiset.mem_cons_self ..))
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact aux p.roots (fun b hb => h b (isRoot_of_mem_roots hb)) _

variable {B : Type} [Field B] [CharZero B] [Algebra B K]

lemma all_terms (H : Scale B v) (hp : p.eval x = 0)
    (hd : Dominates v x p.derivative) :
    ∀ i : ℕ, v (p.coeff i * x^i) ≤ v (p.derivative.eval x) * v x := by
  have h (i : ℕ) : v (p.coeff (i+1) * x^(i+1)) ≤ v (p.derivative.eval x) * v x := by
    have hi := hd i
    rw [coeff_derivative, mul_right_comm, map_mul, ← Nat.cast_succ,
      H.nat _ (Nat.succ_ne_zero _), mul_one] at hi
    rw [pow_succ, ← mul_assoc, map_mul]
    exact mul_le_mul_of_nonneg_right hi zero_le
  intro i
  cases i with
  | succ n => exact h n
  | zero =>
    rw [eval_eq_sum_range, Finset.sum_range_succ'] at hp
    rw [eq_neg_of_add_eq_zero_right hp, v.map_neg]
    exact v.map_sum_le (fun i _ => h i)

end TarskiAx
end

-- AxImplicit.lean
section
namespace TarskiAx
open Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x a : K} {p : K[X]}

lemma deriv_bound (H : Scale C v) (hp : p.eval x = 0)
    (hd : Dominates v x p.derivative) (hne : p.derivative.eval x ≠ 0)
    (d : Derivation C K K) (hg : ∀ i, Good χ d (p.coeff i)) : v (d x) ≤ v x := by
  have h := d.apply_eval_eq x p
  rw [hp, map_zero, smul_eq_mul] at h
  have hm := eq_neg_of_add_eq_zero_right h.symm
  apply (mul_le_mul_iff_right₀ (vpos v hne)).mp
  rw [← map_mul, hm, v.map_neg]
  change v (∑ i ∈ (d.mapCoeffs p).coeff.support, x ^ i • (d.mapCoeffs p).coeff i) ≤ _
  apply v.map_sum_le
  intro i _
  rw [d.mapCoeffs_apply, smul_eq_mul, mul_comm, map_mul]
  have he := all_terms H hp hd i
  rw [map_mul] at he
  exact le_trans (mul_le_mul_of_nonneg_right (hg i).bound zero_le) he

lemma request_bound [IsAlgClosed K] (H : Scale C v) (hc : ∀ i, p.coeff i ∈ A)
    (hp : p.eval x = 0) (hne : p.derivative.eval x ≠ 0)
    (h : ∀ b : K, p.derivative.eval b = 0 → v x < v b) :
    Request χ (A : Set K) (fun d : Derivation C K K => v (d x) ≤ v x) := by
  have hr := Request.all p.support (fun i (d : Derivation C K K) => Good χ d (p.coeff i))
    (fun i _ => Gets.mem (S := (A : Set K)) (hc i))
  refine hr.imp fun d hd => deriv_bound (χ := χ) H hp (dominates_of_roots h) hne d ?_
  intro i
  rcases eq_or_ne (p.coeff i) 0 with he|he
  · rw [he]; exact Good.zero
  exact hd i (mem_support_iff.mpr he)

omit [CharZero C] in
theorem gets_of_approximation (ha : a ∈ A) (hx : v (x - a) < v x)
    (h : Request χ (A : Set K) (fun d : Derivation C K K => v (d (x-a)) ≤ v (x-a))) :
    Gets C χ (A : Set K) x := by
  have he : v a = v x := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact hx)
  have hg : Gets C χ (A : Set K) a := .mem ha
  refine (Request.and h hg).imp fun d hd hn => ?_
  have h₁ : v (d (x-a) - χ.w x * (x-a)) < v x := by
    refine v.map_sub_lt (hd.1.trans_lt hx) ?_
    rw [map_mul]
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0 ≤ v (x-a) from zero_le)) hx
  have h₂ := hd.2.err_lt hn he.le
  convert v.map_add_lt h₁ h₂ using 2
  rw [map_sub]
  ring

end TarskiAx
end

-- AxCenters.lean
section
namespace TarskiAx
open Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero C] in
lemma choose_center (H : Scale C v) (hf : Full v A) (hx : x ∉ A)
    (p : A[X]) (hp : p ≠ 0) (hbase : ∀ z : K, aeval z p = 0 → z ∈ A) :
    ∃ a : A, v (x-a) < v x ∧ ∀ z : K, aeval z p = 0 → v (x-a) < v (z-a) := by
  classical
  let q := p.map (algebraMap A K)
  let s := insert 0 q.roots.toFinset
  have h0 : (0 : K) ∈ s := Finset.mem_insert_self ..
  have hm (z : K) : aeval z p = 0 ↔ z ∈ q.roots.toFinset := by
    have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap A K).injective).mpr hp
    rw [Multiset.mem_toFinset, mem_roots hq, IsRoot, ← eval_map_algebraMap]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image s (fun z => v (x-z)) ⟨0,h0⟩
  have hba : b ∈ A := by
    rcases Finset.mem_insert.mp hb with e|e
    · rw [e]; exact A.zero_mem
    exact hbase _ ((hm _).mpr e)
  obtain ⟨a,ha⟩ := hf.improve H hx (⟨b,hba⟩ : A)
  have h (z) (hz : z ∈ s) : v (x - a) < v (x - z) := ha.trans_le (hmin z hz)
  refine ⟨a, by simpa using h 0 h0, ?_⟩
  intro z hz
  have he := h z (Finset.mem_insert_of_mem ((hm z).mp hz))
  have hq := v.map_sub_eq_of_lt_right he
  rw [sub_sub_sub_cancel_left] at hq
  exact he.trans_eq hq.symm

theorem gets_of_critical_points [IsAlgClosed K] (H : Scale C v) (hf : Full v A)
    (hx : x ∉ A)
    (p : A[X]) (hp : aeval x p = 0) (hne : aeval x p.derivative ≠ 0)
    (hbase : ∀ z : K, aeval z p.derivative = 0 → z ∈ A) :
    Gets C χ (A : Set K) x := by
  have he : p.derivative ≠ 0 := fun h => hne (by rw [h, map_zero])
  obtain ⟨a,ha,hh⟩ := choose_center H hf hx p.derivative he hbase
  let q := (taylor a p).map (algebraMap A K)
  have hc (i : ℕ) : q.coeff i ∈ A := by
    rw [show q = _ from rfl, coeff_map]
    exact ((taylor a p).coeff i).property
  have hq : q.eval (x-a) = 0 := by
    dsimp only [q]
    rw [eval_map_algebraMap, taylor_apply, aeval_comp, map_add, aeval_X, aeval_C]
    change aeval (x - (a : K) + a) p = 0
    rw [sub_add_cancel, hp]
  have hd (b : K) : q.derivative.eval b = aeval (b + (a : K)) p.derivative := by
    dsimp only [q]
    rw [derivative_map, eval_map_algebraMap, taylor_apply, derivative_comp,
      map_add, derivative_X, derivative_C, add_zero, one_mul, aeval_comp, map_add,
      aeval_X, aeval_C]
    rfl
  apply gets_of_approximation a.property ha
  apply request_bound H hc hq
  · rw [hd, sub_add_cancel]; exact hne
  · intro b hb
    rw [hd] at hb
    have h := hh _ hb
    rw [add_sub_cancel_right] at h
    exact h

end TarskiAx
end

-- AxAlgebraic.lean
section
namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero C] [CharZero K] in
lemma simple_degree_bound (hx : IsIntegral A x) {z : K} (hz : z ∈ A⟮x⟯) :
    IsIntegral A z ∧ (minpoly A z).natDegree ≤ (minpoly A x).natDegree := by
  have hle : A⟮x⟯ ≤ algebraicClosure A K :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr hx)
  have hi : IsIntegral A z := mem_algebraicClosure_iff'.mp (hle hz)
  have : FiniteDimensional A A⟮x⟯ := adjoin.finiteDimensional hx
  refine ⟨hi, ?_⟩
  rw [← adjoin.finrank hi, ← adjoin.finrank hx]
  exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)

theorem SaturatedEuler.contains_algebraic [IsAlgClosed K] (H : Scale C v)
    (h : SaturatedEuler χ A) (n : ℕ) (x : K) (hx : IsIntegral A x)
    (hxdeg : (minpoly A x).natDegree ≤ n) : x ∈ A := by
  induction n generalizing x with
  | zero => exact False.elim ((minpoly.natDegree_pos hx).not_ge hxdeg)
  | succ n ih =>
    apply h.by_adjoin h.base
    intro z hz
    by_cases ha : z ∈ A
    · exact Gets.mem ha
    obtain ⟨hi,hd⟩ := simple_degree_bound hx hz
    have hsep := (minpoly.irreducible hi).separable
    have hn := hsep.aeval_derivative_ne_zero (minpoly.aeval A z)
    apply gets_of_critical_points H (h.full H) ha _ (minpoly.aeval A z) hn
    intro b hb
    have he : (minpoly A z).derivative ≠ 0 := fun h => hn (by rw [h,map_zero])
    have hb' := minpoly.dvd A b hb
    have hbi := minpoly.ne_zero_iff.mp (ne_zero_of_dvd_ne_zero he hb')
    apply ih b hbi
    have hlt := natDegree_derivative_lt (minpoly.natDegree_pos hi).ne'
    exact Nat.le_of_lt_succ ((natDegree_le_of_dvd hb' he).trans_lt
      (hlt.trans_le (hd.trans hxdeg)))

theorem SaturatedEuler.eq_top [IsAlgClosed K] (H : Scale C v) (h : SaturatedEuler χ A) :
    A = ⊤ := by
  have halg (x : K) (hx : IsIntegral A x) : x ∈ A :=
    h.contains_algebraic H _ x hx le_rfl
  have ha : algebraicClosure A K = ⊥ := by
    apply bot_unique
    intro x hx
    exact mem_bot.mpr ⟨⟨x, halg x (mem_algebraicClosure_iff'.mp hx)⟩,rfl⟩
  have : IsAlgClosed A := (IsAlgClosed.algebraicClosure_eq_bot_iff A K).mp ha
  apply top_unique
  intro x _
  rcases em (IsAlgebraic A x) with hi|hi
  · exact halg x hi.isIntegral
  exact h.of_closed hi

theorem approximate_euler [IsAlgClosed K] (H : Scale C v) (χ : Weight v) : Approx C χ := by
  obtain ⟨A,hA⟩ := exists_saturated H χ
  have hf := hA.base
  rw [hA.eq_top H] at hf
  exact fun S => hf S (by simp)

end TarskiAx
end
