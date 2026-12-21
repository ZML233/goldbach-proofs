import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part17
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Weyl -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {R : Type}


structure Central (f : G q → R) : Prop where
  conj {X Y} : IsConj X Y → f X = f Y
  scalar' (X s) : f (X * scalar s) = f X

namespace Central

open Strings
variable {f : G q → R} (h : Central f)
include h

theorem inv (X) : f X⁻¹ = f X :=
  (h.scalar' ..).symm.trans (h.conj (adj_conj X))

theorem symm_pow {X} {N : ℕ} {s} (e : X ^ N = scalar s)
    {i} (hi : i ≤ N) : f (X ^ (N-i)) = f (X ^ i) := by
  rw [← h.inv (X ^ i),← h.scalar' (X ^ i)⁻¹ s,← e]
  congr 1
  rw [eq_inv_mul_iff_mul_eq,← pow_add,Nat.add_sub_cancel' hi]

variable [CommRing R]

theorem upper_total :
    ∑ x : k q, f (upper x) = q.val * f (u q) + (f 1 - f (u q)) := by
  classical
  have e x : f (upper x) = f (u q) + if x = 0 then f 1 - f (u q) else 0 := by
    split
    · next hx => rw [hx,upper_zero]; ring
    · next hx => rw [h.conj (u_conj hx),add_zero]
  rw [sum_congr rfl (fun x _ => e x)]
  simp [sum_add_distrib]


variable (S : Strings q)

theorem D_upper_total (i : Fin (n q)) :
    ∑ x : k q, f (S.D ^ i.val * upper x) =
      q.val * f (S.D ^ i.val) +
      if i = 0 then n q * (f (u q) - f 1) else 0 := by
  split
  · next e =>
    subst i
    simp only [Fin.val_zero,pow_zero,one_mul]
    rw [h.upper_total,cast_n]
    ring
  · next ne => simp [fun x => h.conj (S.D_upper ne x)]

theorem little_total :
    ∑ p : Little q, f (S.above p.1 p.2.1 p.2.2) =
      n q * (q.val * ∑ i ∈ range (n q), f (S.D ^ i) +
        n q * (f (u q) - f 1)) := by
  simp_rw [Fintype.sum_prod_type, above, h.scalar', sum_const,card_univ,
    card_units,nsmul_eq_mul,h.D_upper_total]
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  simp [← Fin.sum_univ_eq_sum_range]

omit h in
theorem tempered_total {r} [NeZero r] (X : G q) :
    ∑ i : Fin r, f (tempered X i) =
      ∑ i ∈ range r, f (X ^ i) + (f (u q) - f 1) := by
  have e (i : Fin r) :
      f (tempered X i) = f (X ^ i.val) + if i = 0 then f (u q) - f 1 else 0 := by
    unfold tempered; split
    · next k => rw [k,Fin.val_zero,pow_zero]; ring
    · rw [add_zero]
  simp [e,sum_add_distrib,← Fin.sum_univ_eq_sum_range]


theorem companion_total :
    2 * ∑ l : Key q, f (companion l) =
      n q *
        ((∑ i ∈ range (n q), f (S.D ^ i) + (f (u q) - f 1)) +
        (∑ i ∈ range (m q), f (S.B ^ i) + (f (u q) - f 1))) := by
  rw [← S.sum_label (fun l => f (companion l)),Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp_rw [fun i s => h.conj (S.tag_D i s), fun i s => h.conj (S.tag_B i s),
    h.scalar',sum_const,card_univ,card_units,nsmul_eq_mul,← mul_sum,tempered_total]
  rw [← mul_add]

theorem total_raw :
    ∑ X : G q, f X =
      n q * (q.val * ∑ l : Key q, f (companion l)) +
      n q * (q.val * ∑ i ∈ range (n q), f (S.D ^ i) +
        n q * (f (u q) - f 1)) := by
  have k l c a : f (below l c a) = f (companion l) := by
    have e := companion_conj (not_scalar (below_c l c a))
    rw [below_key] at e
    exact h.conj e.symm
  rw [← Equiv.sum_comp (Equiv.ofBijective _ S.cover_bij) f,
    Fintype.sum_sum_type,← h.little_total S]
  congr 1
  change ∑ p : Big q, f (below p.1 p.2.1 p.2.2) = _
  simp_rw [Fintype.sum_prod_type,k,sum_const,card_univ,card_units,card_k,nsmul_eq_mul,← mul_sum]


omit h [CommRing R] in
theorem card_formula (S : Strings q) :
    Nat.card (G q) = q.val * m q * (n q)^2 := by
  rw [Nat.card_eq_fintype_card,← Fintype.card_congr (Equiv.ofBijective _ S.cover_bij)]
  simp only [Fintype.card_sum, Big, Little, Key, Fintype.card_prod, Fintype.card_fin,
    card_k, card_units]
  unfold m; ring

end Central


theorem Central.weyl [Field R] [CharZero R] {f : G q → R} (h : Central f) (S : Strings q) :
    2 * ((Nat.card (G q) : R)⁻¹ * ∑ X : G q, f X) =
      (n q : R)⁻¹ * ∑ i ∈ range (n q), f (S.D ^ i) +
      (m q : R)⁻¹ * ∑ i ∈ range (m q), f (S.B ^ i) +
      (2 * (q.val : R)⁻¹) * (f (u q) - f 1) := by
  rw [h.total_raw S,Central.card_formula S]
  have a := h.companion_total S
  push_cast
  have on : (n q : R) ≠ 0 := NeZero.ne _
  have om : (m q : R) ≠ 0 := NeZero.ne _
  have oq : (q.val : R) ≠ 0 := NeZero.ne _
  field_simp

  rw [cast_n] at a
  rw [cast_n,cast_m]
  linear_combination (q.val : R) * a

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Spectrum -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

def Plain {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (r : Representation R (G q) V) : Prop := ∀ s, r (scalar s) = 1

structure Noble (K : Type) [Field K] (q : Primes) where
  V : Type
  [add : AddCommGroup V]
  [space : Module K V]
  [finite : FiniteDimensional K V]
  r : Representation K (G q) V
  plain : Plain r
  detects : ∀ x, Flat r x → x = 0
  [nontrivial : Nontrivial V]
  [simple : Representation.IsIrreducible r]

instance {K : Type} [Field K] {q : Primes} (N : Noble K q) : AddCommGroup N.V := N.add
instance {K : Type} [Field K] {q : Primes} (N : Noble K q) : Module K N.V := N.space
instance {K : Type} [Field K] {q : Primes} (N : Noble K q) : FiniteDimensional K N.V := N.finite
instance {K : Type} [Field K] {q : Primes} (N : Noble K q) : Nontrivial N.V := N.nontrivial
instance {K : Type} [Field K] {q : Primes} (N : Noble K q) : Representation.IsIrreducible N.r := N.simple

namespace Noble

variable {K : Type} [Field K] (N : Noble K q)

abbrev χ : G q → K := N.r.character

theorem central : Central N.χ where
  conj h := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact (N.r.char_conj ..).symm
  scalar' X s := by simp [χ, Representation.character,map_mul,N.plain s]

theorem D_pow (S : Strings q) : N.r S.D ^ n q = 1 := by
  rw [← map_pow,S.D_pow,map_one]

theorem B_pow (S : Strings q) : N.r S.B ^ m q = 1 := by
  obtain ⟨s,e⟩ := S.B_pow
  rw [← map_pow,e,N.plain]


theorem D_symm (S : Strings q) : Mirrors (N.r S.D) (n q) := by
  intro i hi
  rw [← map_pow,← map_pow]
  exact N.central.symm_pow (S.D_pow.trans (map_one scalar).symm) hi

theorem B_symm (S : Strings q) : Mirrors (N.r S.B) (m q) := by
  obtain ⟨s,e⟩ := S.B_pow
  intro i hi
  rw [← map_pow,← map_pow]
  exact N.central.symm_pow e hi

def e : End K N.V := (q.val : K)⁻¹ • whistle N.r

def rank : ℕ := finrank K (LinearMap.range N.e)

variable (S : Strings q)
include S in
theorem trace_whistle : (LinearMap.trace K N.V) (whistle N.r) = N.χ 1 - N.χ (u q) := by
  rw [whistle,map_bite,bite,← Equiv.sum_comp (Equiv.ofBijective _ S.a_bij)]
  change ∑ i : Fin (n q), (N.χ (diagA (S.a ^ i.val)) - N.χ (diagA (S.a ^ i.val) * u q)) = _
  simp_rw [map_pow]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Fin.val_zero,pow_zero,one_mul]
  · intro i _ ne
    exact sub_eq_zero.mpr (N.central.conj (S.D_upper ne 1)).symm

variable [CharZero K]

theorem whistle_eq : whistle N.r = (q.val : K) • N.e := by
  rw [e,smul_smul,mul_inv_cancel₀ (NeZero.ne _),one_smul]

theorem idem : N.e * N.e = N.e := by
  unfold e
  rw [smul_mul_assoc,mul_smul_comm,whistle_sq,inv_smul_smul₀ (NeZero.ne _)]

include S in
theorem χ_u : N.χ (u q) = N.χ 1 - q.val * (N.rank : K) := by
  have w := N.trace_whistle S
  rw [N.whistle_eq,map_smul,trace_idem N.idem,smul_eq_mul] at w
  unfold rank; rw [w]; abel

theorem rank_pos : 0 < N.rank := by
  by_contra! h
  have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (show finrank K (LinearMap.range N.e) = 0 from Nat.eq_zero_of_le_zero h))
  obtain ⟨x,hx⟩ := exists_ne (0 : N.V)
  apply hx
  apply N.detects
  exact flat_of_silent N.r (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (fun g => by rw [N.whistle_eq,z,smul_zero]; rfl)


def slots (K : Type) [Field K] (q : Primes) : Finset (K ⊕ K) :=
  (circle K (n q)).disjSum (circle K (m q))

def dev : K ⊕ K → ℤ
  | .inl a => freq (N.r S.D) (n q) a - (N.rank : ℤ)
  | .inr a => (N.rank : ℤ) - freq (N.r S.B) (m q) a

variable [IsAlgClosed K]

theorem sum_dev :
    ∑ x ∈ slots K q, N.dev S x = 2 * (N.rank : ℤ) := by
  rw [slots,sum_disjSum]
  simp only [dev,sum_sub_distrib, ← Nat.cast_sum,
    sum_freq (N.D_pow S), sum_freq (N.B_pow S),sum_const,
    card_circle,nsmul_eq_mul]
  push_cast
  rw [cast_n,cast_m]
  ring

theorem sum_dev_sq :
    ∑ x ∈ slots K q, (N.dev S x)^2 = 2 := by
  have : Invertible (Nat.card (G q) : K) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have norm : (Nat.card (G q) : K)⁻¹ * ∑ X : G q, N.χ X ^ 2 = 1 := by
    have c := Representation.card_inv_mul_sum_char_mul_char_eq_finrank N.r N.r
    change _ * ∑ X, N.χ X * N.χ X⁻¹ = _ at c
    simp_rw [N.central.inv] at c
    simpa only [sq,Representation.IsIrreducible.finrank_intertwiningMap_self,
      Nat.cast_one] using c
  have ce : Central (fun X => N.χ X ^ 2) :=
    ⟨fun k => by rw [N.central.conj k],fun _ _ => by rw [N.central.scalar']⟩
  have du : (2 * (q.val : K)⁻¹) * (N.χ (u q)^2 - N.χ 1^2) =
      2 * (q.val * (N.rank : K)^2 - 2 * N.χ 1 * N.rank) := by
    have : (q.val : K) ≠ 0 := NeZero.ne _
    rw [N.χ_u S]; field_simp; ring
  have parse (X : G q) {r} [NeZero r] (h : N.r X ^ r = 1) (s : Mirrors (N.r X) r) :
      (r : K)⁻¹ * ∑ i ∈ range r, N.χ (X ^ i)^2 =
      ∑ a ∈ circle K r, (freq (N.r X) r a : K)^2 := by
    simp_rw [χ, Representation.character, map_pow]
    exact parseval h s
  have w := ce.weyl S
  rw [norm, mul_one, du, parse _ (N.D_pow S) (N.D_symm S),
    parse _ (N.B_pow S) (N.B_symm S),
    show N.χ 1 = _ from N.r.char_one] at w
  apply Int.cast_injective (α:=K)
  rw [slots,sum_disjSum]
  simp only [dev]
  push_cast
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const,nsmul_eq_mul,card_circle,cast_n,cast_m]
  rw [← Nat.cast_sum, ← Nat.cast_sum,sum_freq (N.D_pow S),sum_freq (N.B_pow S)]
  linear_combination -w

theorem rank_one_and_binary :
    N.rank = 1 ∧ ∀ x ∈ slots K q, N.dev S x = 0 ∨ N.dev S x = 1 := by
  have le x (_ : x ∈ slots K q) : N.dev S x ≤ (N.dev S x)^2 := by
    rcases le_or_gt (N.dev S x) 0 with a|a
    · exact a.trans (sq_nonneg _)
    · nlinarith [show 1 ≤ N.dev S x by omega]
  have h := sum_le_sum le
  rw [N.sum_dev,N.sum_dev_sq] at h
  have one : N.rank = 1 := by have := N.rank_pos; omega
  refine ⟨one,fun x hx => ?_⟩
  have k := (sum_eq_sum_iff_of_le le).mp
    (by rw [N.sum_dev,N.sum_dev_sq,one]; norm_num) x hx
  exact (mul_eq_zero.mp (show (N.dev S x) * (N.dev S x - 1) = 0 by linarith)).imp
    id sub_eq_zero.mp

include S in
theorem rank_one : N.rank = 1 := by
  
  exact (N.rank_one_and_binary S).1

omit [IsAlgClosed K] in
theorem ones :
    N.dev S (.inl 1) = N.dev S (.inr 1) := by
  have z : ∑ g : G q, N.r g = 0 := by
    ext x
    refine N.detects _ fun g _ => ?_
    rw [← End.mul_apply,mul_sum]
    simp_rw [← map_mul]
    rw [show ∑ i, N.r (g * i) = ∑ i, N.r i from
      Equiv.sum_comp (Equiv.mulLeft g) (fun i => N.r i)]
  have z' : ∑ g : G q, N.χ g = 0 := by
    unfold χ Representation.character; rw [← map_sum,z,map_zero]
  have u0 : (2 * (q.val : K)⁻¹) * (N.χ (u q) - N.χ 1) = -(2 * N.rank) := by
    have : (q.val : K) ≠ 0 := NeZero.ne _
    rw [N.χ_u S]; field_simp; ring
  have av (X : G q) {r : ℕ} [NeZero r] (h : N.r X ^ r = 1) :
      (r : K)⁻¹ * ∑ i ∈ range r, N.χ (X ^ i) = freq (N.r X) r 1 := by
    simp [χ, Representation.character,map_pow,
      freq_formula h (mem_circle.mpr (one_pow _))]
  have w := N.central.weyl S
  rw [z',mul_zero,mul_zero,av _ (N.D_pow S),av _ (N.B_pow S),u0] at w
  apply Int.cast_injective (α:=K)
  rw [dev,dev]; push_cast
  linear_combination -w

open Classical

def labels : Finset (K ⊕ K) := (slots K q).filter (N.dev S · = 1)

theorem labels_count : #(N.labels S) = 2 := by
  have e : ∑ x ∈ N.labels S, (1 : ℤ) = ∑ x ∈ slots K q, N.dev S x := by
    rw [labels,sum_filter]
    exact sum_congr rfl fun x hx => by
      rcases (N.rank_one_and_binary S).2 x hx with h|h <;> simp [h]
  rw [N.sum_dev,N.rank_one S] at e
  simp at e; exact_mod_cast e

abbrev color : K ⊕ K → K := Sum.elim id id

omit [CharZero K] [IsAlgClosed K] in
theorem color_ne {x} (h : x ∈ N.labels S) : color x ≠ 0 := by
  have m := (mem_filter.mp h).1
  cases x with
  | inl a => exact circle_ne (inl_mem_disjSum.mp m)
  | inr a => exact circle_ne (inr_mem_disjSum.mp m)

omit [IsAlgClosed K] in
theorem color_inv {x} (h : x ∈ N.labels S) :
    ∃ y ∈ N.labels S, color y = (color x)⁻¹ := by
  obtain ⟨m,d⟩ := mem_filter.mp h
  cases x with
  | inl a =>
    have k := inl_mem_disjSum.mp m
    refine ⟨.inl a⁻¹,mem_filter.mpr ⟨inl_mem_disjSum.mpr (circle_inv k),?_⟩,rfl⟩
    rw [dev,freq_inv (N.D_pow S) (N.D_symm S) k]; exact d
  | inr a =>
    have k := inr_mem_disjSum.mp m
    refine ⟨.inr a⁻¹,mem_filter.mpr ⟨inr_mem_disjSum.mpr (circle_inv k),?_⟩,rfl⟩
    rw [dev,freq_inv (N.B_pow S) (N.B_symm S) k]; exact d

theorem pair {x} (h : x ∈ N.labels S) :
    ∃ y, x ≠ y ∧ N.labels S = {x,y} ∧ color y = (color x)⁻¹ := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show #((N.labels S).erase x) = 1 by
    rw [card_erase_of_mem h,N.labels_count])
  obtain ⟨ne,hy⟩ := mem_erase.mp (show y ∈ (N.labels S).erase x by simp [e])
  have set : N.labels S = {x,y} := by rw [← e,insert_erase h]
  refine ⟨y,ne.symm,set,?_⟩
  have k : Sum.inl 1 ∈ N.labels S ↔ Sum.inr 1 ∈ N.labels S := by
    simp [labels,slots,N.ones S]
  by_cases a : Sum.inl 1 ∈ N.labels S
  · have b := k.mp a
    simp [set] at a b
    rcases a with rfl|rfl <;> rcases b with b|b <;> cases b <;> simp [color]
  have neg {z} (hz : z ∈ N.labels S) (eq : color z = (color z)⁻¹) :
      color z = -1 := by
    have ne : color z ≠ 1 := by
      cases z with
      | inl _ => exact fun e => a (by cases e; exact hz)
      | inr _ => exact fun e => a (k.mpr (by cases e; exact hz))
    have r : color z * color z = 1 := by
      nth_rw 2 [eq]; exact mul_inv_cancel₀ (N.color_ne S hz)
    have : (color z - 1) * (color z + 1) = 0 := by linear_combination r
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne))
  obtain ⟨u,hu,i⟩ := N.color_inv S h
  obtain ⟨v,hv,j⟩ := N.color_inv S hy
  simp [set] at hu hv
  rcases hu with xu|yu
  · rcases hv with xv|yv
    · rw [xv] at j; rw [j,inv_inv]
    · rw [xu] at i; rw [yv] at j
      rw [neg h i, neg hy j, inv_neg,inv_one]
  · rwa [← yu]


def moment (i : ℕ) : K := ∑ x ∈ N.labels S, color x ^ i

def point : K := N.moment S 1

theorem moment_at {x} (h : x ∈ N.labels S) (i : ℕ) :
    N.moment S i = color x ^ i + (color x)⁻¹ ^ i := by
  obtain ⟨y,ne,e,k⟩ := N.pair S h
  simp [moment,e,ne,k]

theorem point_at {x} (h : x ∈ N.labels S) :
    N.point S = color x + (color x)⁻¹ := by simpa [point] using N.moment_at S h 1

theorem difference (i : ℕ) :
    N.χ (S.D ^ i) - N.χ (S.B ^ i) =
    N.moment S i + (if n q ∣ i then (n q : K) else 0) -
      (if m q ∣ i then (m q : K) else 0) := by
  have e : N.moment S i = ∑ x ∈ slots K q, color x ^ i * (N.dev S x : K) := by
    rw [moment,labels,sum_filter]
    exact sum_congr rfl fun x hx => by
      rcases (N.rank_one_and_binary S).2 x hx with h|h <;> simp [h]
  rw [e,slots,sum_disjSum]
  unfold χ Representation.character
  rw [map_pow,map_pow N.r, expand_trace (N.D_pow S),expand_trace (N.B_pow S)]
  simp only [color,Sum.elim_inl,Sum.elim_inr,id_eq,dev,N.rank_one S]
  push_cast
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_circle_pow]
  ring

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Ink -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


namespace Strings

open Polynomial
variable {q : Primes} (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S : Strings q)

def InkRel (g h : G q) : Prop :=
  ∃ p : ℤ[X], ∀ N : Noble K q, aeval (N.point S) p = N.χ g - N.χ h

omit [CharZero K] [IsAlgClosed K] in
theorem ink_const {g h} (c : ℤ) (e : ∀ N : Noble K q, N.χ g - N.χ h = c) :
    S.InkRel K g h :=
  ⟨C c,fun N => by simp [e]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem ink_eq {g h} (e : ∀ N : Noble K q, N.χ g = N.χ h) : S.InkRel K g h :=
  S.ink_const K 0 (fun N => by rw [e]; simp)


omit [CharZero K] [IsAlgClosed K] in
theorem ink_scale (g s) : S.InkRel K (g * scalar s) g :=
  S.ink_eq K (fun N => N.central.scalar' ..)

section
omit [CharZero K] [IsAlgClosed K]
variable {K S}

theorem InkRel.symm {g h} : S.InkRel K g h → S.InkRel K h g
  | ⟨p,e⟩ => ⟨-p, fun N => by simp [e]⟩

theorem InkRel.trans {g h i} : S.InkRel K g h → S.InkRel K h i → S.InkRel K g i
  | ⟨p,e⟩,⟨r,f⟩ => ⟨p+r,fun N => by simp [e,f]⟩

end

theorem ink_u : S.InkRel K (u q) 1 :=
  S.ink_const K (-q.val) (fun N => by rw [N.χ_u S,N.rank_one S]; push_cast; ring)

theorem ink_tempered {r} [NeZero r] (g : G q) (i : Fin r) :
    S.InkRel K (tempered g i) (g ^ i.val) := by
  unfold tempered; split
  · next e => subst i; simpa using S.ink_u K
  · exact S.ink_eq K (fun _ => rfl)

omit [IsAlgClosed K] in
private theorem cheby (i : ℕ) :
    ∃ p : ℤ[X], ∀ x : K, x ≠ 0 →
      aeval (x + x⁻¹) p = x ^ i + x⁻¹ ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨1+1, by simp⟩
  | one => exact ⟨X, by simp⟩
  | more i h k =>
    obtain ⟨p,h⟩ := h; obtain ⟨r,k⟩ := k
    refine ⟨X*r-p,fun x hx => ?_⟩
    rw [map_sub,map_mul,aeval_X,k x hx,h x hx]
    linear_combination (x ^ i + x⁻¹ ^ i) * mul_inv_cancel₀ hx

theorem ink_pair (i : ℕ) : S.InkRel K (S.D ^ i) (S.B ^ i) := by
  obtain ⟨p,h⟩ := cheby K i
  refine ⟨p + (if n q ∣ i then (n q : ℤ[X]) else 0) -
    (if m q ∣ i then (m q : ℤ[X]) else 0), fun N => ?_⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < #(N.labels S) by rw [N.labels_count]; decide)
  rw [N.difference, N.point_at S hx, map_sub,map_add,h _ (N.color_ne S hx),
    N.moment_at S hx i, apply_ite (aeval _),apply_ite (aeval _)]
  simp

theorem ink_shift (i : ℕ) : S.InkRel K (S.D ^ (i+2)) (S.D ^ i) := by
  rw [show S.D ^ (i+2) = S.D ^ (i+m q) by
    rw [← n_add_two,add_comm (n q),← add_assoc,pow_add _ (i+2),S.D_pow,mul_one]]
  refine (S.ink_pair K _).trans (InkRel.trans ?_ (S.ink_pair K _).symm)
  obtain ⟨s,e⟩ := S.B_pow
  rw [pow_add,e]; exact S.ink_scale K ..

omit [CharZero K] [IsAlgClosed K] in
theorem det_B : ∃ s, det S.B = S.a * s ^ 2 := by
  obtain ⟨i,h⟩ := S.a_bij.2 (det S.B)
  dsimp only at h
  rcases Nat.even_or_odd i.val with ⟨j,e⟩ | ⟨j,e⟩
  · obtain ⟨r,t,f⟩ := S.det_twist S.a
    let x := (S.a ^ j) ^ r * t
    have p : det S.B = (S.a ^ j) ^ 2 := by rw [← h,e,pow_add,pow_two]
    have a : S.a = x ^ 2 := by
      calc
        _ = _ := f
        _ = x ^ 2 := by rw [p]; dsimp [x]; rw [mul_pow,pow_right_comm _ 2 r]
    refine ⟨x⁻¹ * S.a ^ j,?_⟩
    rw [mul_pow,inv_pow,← a,mul_inv_cancel_left,p]
  · exact ⟨S.a ^ j,by rw [← h,e,pow_succ',mul_comm 2 j,pow_mul]⟩

theorem ink_diag (a s : (k q)ˣ) : S.InkRel K (diagA a) (diagA (a * s ^ 2)) := by
  obtain ⟨i,rfl⟩ := S.a_bij.2 a
  obtain ⟨j,rfl⟩ := S.a_bij.2 s
  dsimp only
  rw [← pow_mul,← pow_add,map_pow,map_pow]
  change S.InkRel K (S.D ^ i.val) (S.D ^ _)
  induction j.val with
  | zero => rw [zero_mul,add_zero]; exact S.ink_eq K (fun _ => rfl)
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact ih.trans (S.ink_shift K _).symm

theorem ink_label (x : Tag q) :
    S.InkRel K (companion (S.label x)) (diagA (S.label x).2) := by
  rcases x with ⟨i|i,s⟩
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_D i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    rw [S.det_split,D,← map_pow]
    exact S.ink_diag K _ _
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_B i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    refine (S.ink_pair K _).symm.trans ?_
    obtain ⟨t,h⟩ := S.det_B
    change S.InkRel K _ (diagA (det (S.B ^ i.val * scalar s)))
    rw [map_mul,map_pow,det_scalar,h,mul_pow,pow_right_comm _ 2,
      mul_assoc,← mul_pow,D,← map_pow]
    exact S.ink_diag K _ _


theorem ink (g) : S.InkRel K g (diagA (det g)) := by
  by_cases h : Scalar g
  · obtain ⟨s,rfl⟩ := h
    simpa using (S.ink_scale K 1 s).trans (by
      simpa using S.ink_diag K 1 s :
      S.InkRel K 1 (diagA (s ^ 2)))
  · refine (S.ink_eq K fun N => (N.central.conj (companion_conj h)).symm).trans ?_
    change S.InkRel K (companion (key g)) (diagA (key g).2)
    obtain ⟨x,h⟩ := S.has_label (key g)
    rw [← h]; exact S.ink_label K x


def dyes (g : G q) : ℤ[X] :=
  bite (fun x => Classical.choose (S.ink K (x * g)))

theorem dyes_eval (N : Noble K q) (g) :
    aeval (N.point S) (S.dyes K g) = bite (fun x => N.χ (x * g)) := by
  rw [dyes,map_bite,bite,bite]
  refine sum_congr rfl fun t _ => ?_
  rw [Classical.choose_spec (S.ink K _),Classical.choose_spec (S.ink K _)]
  simp only [map_mul,u,det_upper,mul_one]
  abel

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Echo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}


structure Echo {R : Type*} [CommRing R] (L : G q → R) : Prop where
  one : L 1 = q.val
  scalar' (g s) : L (g * scalar s) = L g
  mult (g h) : bite (fun x => L (g * x * h)) = L g * L h

def rightRep (R : Type*) [CommRing R] {H : Type*} [Group H]
    {V : Type*} [AddCommGroup V] [Module R V] :
    Representation R H (H → V) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x; exact congrArg f (mul_one x)
  map_mul' := by
    intro g h; ext f x
    exact congrArg f (mul_assoc x g h).symm

namespace Noble

variable {K : Type} [Field K]

open LinearMap

private theorem corner {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f e : End K V) (idem : e * e = e) (one : finrank K (LinearMap.range e) = 1) :
    e * f * e = trace K V (e * f) • e := by
  obtain ⟨v,_,span⟩ := finrank_eq_one_iff'.mp one
  have line x : ∃ c : K, c • v.val = e x := by
    obtain ⟨c,h⟩ := span ⟨e x, x,rfl⟩
    exact ⟨_,congrArg Subtype.val h⟩
  obtain ⟨c,h⟩ := line (f v.val)
  have k : e * f * e = c • e := by
    ext x
    obtain ⟨d,t⟩ := line x
    rw [End.mul_apply,End.mul_apply,LinearMap.smul_apply,← t,map_smul,map_smul,← h,smul_comm]
  have tr := trace_mul_comm K (e * f) e
  rw [k, map_smul, trace_idem idem,one,Nat.cast_one,smul_eq_mul,mul_one,
    ← mul_assoc,idem] at tr
  rwa [← tr]

variable (N : Noble K q) (S : Strings q)


def glyph (g : G q) : K := trace K N.V (whistle N.r * N.r g)

theorem glyph_bite (g) : N.glyph g = bite (fun x => N.χ (x * g)) := by
  simp [glyph,whistle,bite,sum_mul,sub_mul,χ,Representation.character]

variable [CharZero K] [IsAlgClosed K]
include S

theorem glyph_eq (g) : N.glyph g = Polynomial.aeval (N.point S) (S.dyes K g) := by
  rw [glyph_bite, S.dyes_eval K]

theorem sandwich (g) : whistle N.r * N.r g * whistle N.r = N.glyph g • whistle N.r := by
  rw [glyph,N.whistle_eq,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    corner _ _ N.idem (N.rank_one S),map_smul]
  rw [smul_eq_mul]
  simp only [smul_smul]
  congr 1
  ring

theorem echo : Echo N.glyph where
  one := by
    rw [glyph,map_one,mul_one,N.whistle_eq,map_smul,trace_idem N.idem,
      show finrank K (LinearMap.range N.e) = 1 from N.rank_one S,Nat.cast_one,smul_eq_mul,mul_one]
  scalar' g s := by rw [glyph,map_mul N.r,N.plain,mul_one]; rfl
  mult g h := by
    have k : bite (fun x => N.r (g * x * h)) = N.r g * whistle N.r * N.r h := by
      simp [whistle,bite,mul_sum,sum_mul,mul_sub,sub_mul]
    simp only [glyph]
    have l : bite (fun x => whistle N.r * N.r (g * x * h)) =
        whistle N.r * bite (fun x => N.r (g * x * h)) := by
      simp [bite,mul_sum,mul_sub]
    rw [← map_bite (trace K N.V),l,k, ← mul_assoc, ← mul_assoc,
      N.sandwich S,smul_mul_assoc,map_smul]
    rfl

omit S [CharZero K] [IsAlgClosed K] in
private theorem whistle_χ (g h) :
    whistle (rightRep K) ((rightRep K) g N.χ) h = N.glyph (g * h) := by
  have e (x) : N.χ (h * x * g) = N.χ (x * (g * h)) := by
    rw [mul_assoc]
    exact (N.r.char_mul_comm ..).trans (by rw [mul_assoc])
  rw [glyph_bite, whistle_apply,bite,bite,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => congrArg₂ (· - ·) (e _) (e _)

theorem glyph_detect (M : Noble K q) (h : N.glyph = M.glyph) :
    N.point S = M.point S := by
  have f : Flat (rightRep K) (N.χ - M.χ) := by
    refine flat_of_silent _ (isUnit_iff_ne_zero.mpr (NeZero.ne _)) (fun g => ?_)
    ext
    rw [map_sub,map_sub,Pi.sub_apply,whistle_χ,whistle_χ,h,sub_self]; rfl
  obtain ⟨s,e⟩ := S.det_B
  let g := S.D * scalar s
  have k : det (S.B⁻¹ * g) = 1 := by simp [g,Strings.D,e]
  have w : N.χ g - M.χ g = N.χ S.B - M.χ S.B := by
    have z := congrFun (f _ k) S.B
    change (N.χ - M.χ) (S.B * (S.B⁻¹ * g)) = _ at z
    rw [mul_inv_cancel_left] at z
    exact z
  unfold g at w
  rw [N.central.scalar', M.central.scalar'] at w
  have a := N.difference S 1
  have b := M.difference S 1
  simp only [pow_one] at a b
  unfold point
  linear_combination w - a + b

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Projection -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {R : Type} [CommRing R]
    {J : Type} [Group J] {U : Subgroup J}
    {V : Type} [AddCommGroup V] [Module R V]
    {I : Type} {T : Representation R J V}


def choir (r : Representation R (G q) V) (L : G q → R) : Submodule R V where
        carrier := {x | ∀ g, whistle r (r g x) = L g • x}
        zero_mem' _ := by simp
  /- -/ add_mem' a b g := by rw [map_add,map_add,a g,b g,smul_add]
        smul_mem' t _ a g := by rw [map_smul,map_smul,a g,smul_comm]

theorem mem_choir {r : Representation R (G q) V} {L x} :
    x ∈ choir r L ↔ ∀ g, whistle r (r g x) = L g • x := .rfl

theorem whistle_comm {r : Representation R (G q) V} {f : End R V}
    (h : ∀ g, Commute f (r g)) : Commute f (whistle r) :=
  Commute.sum_right _ _ _ fun _ _ => (h _).sub_right (h _)

theorem choir_map {r : Representation R (G q) V} {L x} (hx : x ∈ choir r L)
    {f : End R V} (h : ∀ g, Commute f (r g)) :
    f x ∈ choir r L := by
  intro g
  rw [← End.mul_apply (r g),(h g).symm.eq,End.mul_apply,← End.mul_apply,
    (whistle_comm h).symm.eq,End.mul_apply,mem_choir.mp hx,map_smul]




def SplitDeck (U : Subgroup J) (T : Representation R J V) : Prop :=
  ∀ c : End R V, (∀ x, (∀ j, c (T j x) = 0) → x = 0) →
    ∃ F : (J → V) →ₗ[R] V,
      (∀ x, F (fun j => c (T j x)) = x) ∧
      ∀ f, (∀ u ∈ U, ∀ j k, f (j * u * k) = f (j * k)) →
        ∀ j, T j (F f) = F (rightRep R j f)


theorem splitDeck_of_reynolds [Fintype I]
    (inj : Module.Injective R V)
    (fixed : ∀ u ∈ U, T u = 1)
    (h : I → J)
    (reindex : ∀ j, ∃ e : Equiv.Perm I, ∀ i, (h (e i))⁻¹ * (j * h i) ∈ U)
    (p : End R V) (reynolds : ∀ x, ∑ i, T (h i) (p (T (h i)⁻¹ x)) = x) :
    SplitDeck U T := by
  intro c hc
  let C : V →ₗ[R] (J → V) := LinearMap.pi (fun j => c * T j)
  obtain ⟨P,e⟩ := inj.out C
    ((injective_iff_map_eq_zero _).mpr fun x k => hc x (congrFun k)) p
  refine ⟨∑ i, T (h i) ∘ₗ P ∘ₗ rightRep R (h i)⁻¹, ?_, ?_⟩
  · intro x
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (reynolds x)
    refine sum_congr rfl fun i _ => congrArg (T (h i)) ?_
    rw [← e]
    refine congrArg P (funext fun j => ?_)
    change c (T (j * _) x) = _
    rw [map_mul]; rfl
  · intro f good j
    obtain ⟨π,d⟩ := reindex j
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [LinearMap.comp_apply]
    let u := (h (π i))⁻¹ * (j * h i)
    have tj : T j * T (h i) = T (h (π i)) := by
      rw [← map_mul,show j * h i = h (π i) * u by simp [u],map_mul,fixed u (d i),mul_one]
    rw [← End.mul_apply,tj]
    refine congrArg _ (congrArg P (funext fun k => ?_))
    change f (k * _) = f (k * _ * j)
    rw [← good u (d i)]
    simp [u,mul_assoc]


structure Slot (U : Subgroup J) (T : Representation R J V) (q : Primes) where
  r : Representation R (G q) V
  π : J →* G q
  rest : Representation R J V
  factor (j) : T j = rest j * r (π j)
  commute (j g) : Commute (rest j) (r g)
  central (j) : j ∈ U → ∃ s, π j = scalar s
  fixed (j) : j ∈ U → rest j = 1
  full (g) : ∃ j, π j = g ∧ rest j = 1

namespace Slot
variable (S : Slot U T q) {L : G q → R}

theorem ker_comm (g) {j} (hj : S.π j = 1) :
    Commute (S.r g) (T j) := by
  rw [S.factor,hj,map_one,mul_one]; exact (S.commute ..).symm

def chord (L : G q → R) : V →ₗ[R] (J → V) :=
  LinearMap.pi (fun j => L (S.π j) • S.rest j)

theorem chord_apply (x j) :
    S.chord L x j = L (S.π j) • S.rest j x := rfl

theorem chord_good (w : Echo L) (x) (j) (hj : j ∈ U) (a b) :
    S.chord L x (a * j * b) = S.chord L x (a * b) := by
  obtain ⟨t,e⟩ := S.central j hj
  simp only [chord_apply,map_mul,e,S.fixed j hj,mul_one]
  rw [mul_assoc,(scalar_commute ..).eq,← mul_assoc,w.scalar']




theorem projection (split : SplitDeck U T) (w : Echo L)
    (unit : IsUnit (q.val : R))
    (detect : ∀ x, Flat S.r x → x = 0) :
    ∃ f : End R V,
      (∀ x, f x ∈ choir S.r L) ∧
      (∀ x ∈ choir S.r L, f x = x) ∧
      (∀ j, S.π j = 1 → Commute f (T j)) := by
  have inj x (h : ∀ j, whistle S.r (T j x) = 0) : x = 0 := by
    refine detect x (flat_of_silent _ unit fun g => ?_)
    obtain ⟨j,a,b⟩ := S.full g
    simpa only [S.factor j,a,b,one_mul] using h j
  obtain ⟨F,ret,equiv⟩ := split _ inj
  refine ⟨F ∘ₗ S.chord L, ?_, ?_, ?_⟩
  · intro x g
    have act (h : G q) :
        S.r h (F (S.chord L x)) =
          F (fun j => L (S.π j * h) • S.rest j x) := by
      obtain ⟨i,a,b⟩ := S.full h
      rw [← show T i = S.r h by rw [S.factor,a,b,one_mul],equiv _ (S.chord_good w x)]
      refine congrArg F (funext fun j => ?_)
      change S.chord L x (j * i) = _
      rw [chord_apply,map_mul,map_mul,a,b,mul_one]
    rw [whistle_apply,LinearMap.comp_apply]
    simp_rw [← End.mul_apply,← map_mul,act,← mul_assoc]
    rw [← map_bite,← map_smul]
    refine congrArg F (funext fun j => ?_)
    rw [Pi.smul_apply,chord_apply,smul_smul,mul_comm,← w.mult]
    simp only [bite,Finset.sum_apply,Pi.sub_apply,sum_smul,sub_smul]
  · intro x hx
    refine Eq.trans (congrArg F (funext fun j => ?_)) (ret x)
    rw [chord_apply,S.factor,End.mul_apply,← End.mul_apply,
      (whistle_comm (S.commute _)).symm.eq,End.mul_apply,mem_choir.mp hx,map_smul]
  · intro j hj
    exact LinearMap.ext fun x => by
      simp only [End.mul_apply,LinearMap.comp_apply]
      rw [equiv _ (S.chord_good w x)]
      refine congrArg F (funext fun i => ?_)
      change _ = S.chord L x (i * j)
      rw [chord_apply,chord_apply,map_mul,map_mul,hj,mul_one,End.mul_apply,S.factor,hj,map_one,
        mul_one]


end Slot



theorem joint_projection [Finite I] {p : I → Primes}
    (S : ∀ i, Slot U T (p i))
    (split : SplitDeck U T)
    (pair : ∀ i j, i ≠ j → ∀ g, ∃ k, (S i).π k = 1 ∧ T k = (S j).r g)
    (unit : ∀ i, IsUnit ((p i).val : R))
    (detect : ∀ i x, Flat (S i).r x → x = 0)
    {L : ∀ i, G (p i) → R} (w : ∀ i, Echo (L i)) :
    ∃ f : End R V,
      (∀ x i, f x ∈ choir (S i).r (L i)) ∧
      (∀ x, (∀ i, x ∈ choir (S i).r (L i)) → f x = x) := by
  suffices step : ∀ s : Finset I, ∃ f : End R V,
      (∀ x, ∀ i ∈ s, f x ∈ choir (S i).r (L i)) ∧
      (∀ x, (∀ i, x ∈ choir (S i).r (L i)) → f x = x) by
    let := Fintype.ofFinite I
    simpa only [mem_univ,forall_true_left] using step univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun _ _ => rfl⟩
  | @insert i s ni ih =>
    obtain ⟨f,h,h'⟩ := ih
    obtain ⟨g,len,fix,comm⟩ := (S i).projection split (w i) (unit i) (detect i)
    refine ⟨g * f, ?_, fun x hx => by rw [End.mul_apply,h' x hx,fix x (hx i)]⟩
    intro x j mem
    rcases mem_insert.mp mem with rfl | m
    · exact len (f x)
    · refine choir_map (h x j m) fun a => ?_
      obtain ⟨k,t,e⟩ := pair i j (ne_of_mem_of_not_mem m ni).symm a
      rw [← e]; exact comm k t

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.LabelTest -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {K : Type} [Field K]

namespace Strings

variable (S : Strings q) {V : Type} [AddCommGroup V] [Module K V]
    (r : Representation K (G q) V)

def scan (θ : K) : End K V := upSum r * ringSum (r S.D) (n q * m q) θ
def hide (θ : K) : End K V := ringSum (r S.B) (m q) θ

def Test (θ : K) : Prop :=
  ∀ x, (∀ g, S.scan r θ (r g x) = 0) → S.hide r θ x = 0

end Strings

namespace Noble

open LinearMap

variable (N : Noble K q) (S : Strings q)


def comb (a : K) : End K N.V := spin (N.r S.D) (n q) a * upSum N.r

theorem comb_eigen {a} (ha : a ∈ circle K (n q)) :
    N.r S.D * N.comb S a = a • N.comb S a := by
  rw [comb, ← mul_assoc,mul_spin (N.D_pow S) ha,smul_mul_assoc]

theorem comb_up (a x) : N.r (upper x) * N.comb S a = N.comb S a := by
  have d : Commute (upSum N.r) (N.r S.D) := (diag_upSum ..).symm
  have e : Commute (upSum N.r) (spin (N.r S.D) (n q) a) :=
    (Commute.sum_right _ _ _ fun i _ => (d.pow_right i).smul_right _).smul_right _
  rw [comb,← e.eq, ← mul_assoc,upper_upSum]

variable [CharZero K]

theorem comb_fix {a} (nz : a ≠ 0) {x : N.V}
    (d : N.r S.D x = a • x) (up : ∀ r, N.r (upper r) x = x) :
    N.comb S a x = (q.val : K) • x := by
  rw [comb,End.mul_apply,upSum,LinearMap.sum_apply]
  simp_rw [up]
  rw [sum_const,card_univ,card_k, ← Nat.cast_smul_eq_nsmul K,map_smul,spin_fix nz d]

theorem comb_sq {a} (ha : a ∈ circle K (n q)) :
    N.comb S a * N.comb S a = (q.val : K) • N.comb S a := by
  ext x
  exact N.comb_fix S (circle_ne ha)
    (DFunLike.congr_fun (N.comb_eigen S ha) x)
    (fun r => DFunLike.congr_fun (N.comb_up S _ r) x)

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem trace_comb {a} (ha : a ∈ circle K (n q)) :
    trace K N.V (N.comb S a) = (q.val : K) * (N.dev S (.inl a) : K) := by
  have each (i : Fin (n q)) :
      trace K N.V ((N.r S.D)^i.val * upSum N.r) =
        q.val * trace K N.V ((N.r S.D)^i.val) +
          if i = 0 then n q * (N.χ (u q) - N.χ 1) else 0 := by
    rw [← map_pow, upSum, mul_sum,map_sum]
    simp_rw [← map_mul N.r]
    exact N.central.D_upper_total S _
  rw [comb,spin,ringSum,smul_mul_assoc,sum_mul,map_smul,smul_eq_mul,map_sum,
    dev, Int.cast_sub,Int.cast_natCast,Int.cast_natCast, freq_formula (N.D_pow S) ha,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [smul_mul_assoc,map_smul, smul_eq_mul,each,mul_add]
  rw [sum_add_distrib]
  simp_rw [mul_left_comm (a⁻¹ ^ _) (q.val : K)]
  rw [← mul_sum]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Fin.val_zero,pow_zero,
    one_mul,N.χ_u S]
  have : (n q : K) ≠ 0 := NeZero.ne _
  field_simp; ring

theorem point_comb {a} (ha : a ∈ circle K (n q)) (h : N.comb S a ≠ 0) :
    N.point S = a + a⁻¹ := by
  refine N.point_at S (x := .inl a) ?_
  have k : (Sum.inl a) ∈ slots K q := inl_mem_disjSum.mpr ha
  refine mem_filter.mpr ⟨k, ((N.rank_one_and_binary S).2 _ k).resolve_left ?_⟩
  intro z
  have nz : (q.val : K) ≠ 0 := NeZero.ne _
  let p := (q.val : K)⁻¹ • N.comb S a
  have idm : p * p = p := by
    unfold p
    rw [smul_mul_assoc,mul_smul_comm,N.comb_sq S ha,inv_smul_smul₀ nz]
  have e : p = 0 := by
    rw [← trace_idem_zero idm]
    simp [p,N.trace_comb S ha,z]
  exact h ((smul_eq_zero.mp e).resolve_left (inv_ne_zero nz))

theorem point_operator :
    (N.r S.D + N.r S.D⁻¹) * upSum N.r = N.point S • upSum N.r := by
  have e : ∑ a ∈ circle K (n q), N.comb S a = upSum N.r := by
    simp only [comb, ← sum_mul,sum_spin,one_mul]
  rw [← e,mul_sum,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases z : N.comb S a = 0
  · rw [z,mul_zero,smul_zero]
  rw [add_mul,N.comb_eigen S ha,N.point_comb S ha z,add_smul,add_right_inj]
  apply smul_right_injective _ (circle_ne ha)
  dsimp only
  rw [smul_inv_smul₀ (circle_ne ha),← mul_smul_comm, ← N.comb_eigen S ha,← mul_assoc,
    ← map_mul,inv_mul_cancel,map_one,one_mul]


theorem test_point {θ} (h : S.Test N.r θ) (rt : θ ^ (n q * m q) = 1) :
    N.point S = θ + θ⁻¹ := by
  have nz : θ ≠ 0 := circle_ne (mem_circle.mpr rt)
  by_cases z : S.scan N.r θ = 0
  · have t : ringSum (N.r S.B) (m q) θ = 0 := by
      ext x
      exact h x (fun _ => by rw [z]; rfl)
    have g := mul_ringSum (N.B_pow S) θ
    rw [t,mul_zero,eq_comm,smul_eq_zero] at g
    have a : θ⁻¹ ∈ circle K (m q) :=
      circle_inv (mem_circle.mpr (sub_eq_zero.mp (g.resolve_right one_ne_zero)).symm)
    have hz : freq (N.r S.B) (m q) θ⁻¹ = 0 := by
      rw [freq,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
      simp [spin,t]
    have lab : Sum.inr θ⁻¹ ∈ N.labels S :=
      mem_filter.mpr ⟨inr_mem_disjSum.mpr a,by simp [dev,N.rank_one S,hz]⟩
    simpa [color,add_comm] using N.point_at S lab
  · let p := ringSum (N.r S.D) (n q * m q) θ
    have pow : (N.r S.D) ^ (n q * m q) = 1 := by rw [pow_mul,N.D_pow,one_pow]
    have d : N.r S.D * p = θ⁻¹ • p := by
      have e := mul_ringSum pow θ
      rw [rt,sub_self,zero_smul,sub_mul,one_mul,smul_mul_assoc,sub_eq_zero] at e
      exact ((inv_smul_eq_iff₀ nz).mpr e).symm
    let u := upSum N.r * p
    have d' : N.r S.D * u = θ⁻¹ • u := by
      have c : Commute (N.r S.D) (upSum N.r) := diag_upSum ..
      unfold u
      rw [← mul_assoc,c.eq,mul_assoc,d,mul_smul_comm]
    have i : N.r S.D⁻¹ * u = θ • u := by
      apply smul_right_injective _ (inv_ne_zero nz)
      dsimp only
      rw [inv_smul_smul₀ nz,← mul_smul_comm,← d',← mul_assoc, ← map_mul,inv_mul_cancel,map_one,
        one_mul]
    have w : (N.r S.D + N.r S.D⁻¹) * u = N.point S • u := by
      unfold u; rw [← mul_assoc,N.point_operator,smul_mul_assoc]
    rw [add_mul,d',i,add_comm,← add_smul] at w
    exact smul_left_injective K (show u ≠ 0 from z) w.symm

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Separation -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

open Representation
open scoped MonoidAlgebra



private theorem separate_irreducible {H : Type} [Group H] [Finite H] [CharZero K]
    (r : Representation K H V) {x y : V} (h : x ≠ y) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (s : Representation K H W) (_ : IsIrreducible s)
      (i : IntertwiningMap s r) (p : IntertwiningMap r s),
      Function.Injective i ∧ p x ≠ p y := by
  let z := r.asModuleEquiv.symm (x - y)
  have hz : z ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (K[H] ∙ z) with bot | ⟨S,le,simple⟩
  · exact (hz (Submodule.span_singleton_eq_bot.mp bot)).elim
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property S.subtype S.subtype_injective
    LinearMap.id
  have catches : p z ≠ 0 := by
    intro k
    have : Nontrivial S := IsSimpleModule.nontrivial K[H] S
    obtain ⟨w,ne⟩ := exists_ne (0 : S)
    have mem : (w.val) ∈ LinearMap.ker p :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr k (le w.prop)
    exact ne ((DFunLike.congr_fun hp w).symm.trans mem)
  let s := Representation.ofModule (k := K) (G := H) S
  let e : s.asModule ≃ₗ[K[H]] S :=
    { (AddEquiv.refl _) with map_smul' := Representation.smul_ofModule_asModule S }
  refine ⟨_,_,_,s,(isSimpleModule_iff_irreducible_ofModule S).mp simple,
    (IntertwiningMap.equivLinearMapAsModule s r).symm (S.subtype ∘ₗ e.toLinearMap),
    (IntertwiningMap.equivLinearMapAsModule r s).symm (e.symm.toLinearMap ∘ₗ p),?_,?_⟩
  · exact S.subtype_injective
  · change p (r.asModuleEquiv.symm x) ≠ p (r.asModuleEquiv.symm y)
    rw [← sub_ne_zero,← map_sub,← map_sub]; exact catches

private theorem finite_irreducible {H : Type} [Group H] [Finite H]
    (r : Representation K H V) [IsIrreducible r] : FiniteDimensional K V := by
  have : Module.Finite K r.asModule := Module.Finite.trans K[H] _
  exact Module.Finite.equiv r.asModuleEquiv

variable {r : Representation K (G q) V}
variable {W : Type} [AddCommGroup W] [Module K W] {s : Representation K (G q) W}

theorem Flat.project {x} (h : Flat r x) (p : IntertwiningMap r s) :
    Flat s (p x) := fun g e => by rw [← p.isIntertwining,h g e]

private theorem split_flat (r : Representation K (G q) V) [IsIrreducible r] :
    (∀ x, Flat r x) ∨ (∀ x, Flat r x → x = 0) := by
  let U : Subrepresentation r :=
    { toSubmodule :=
        { carrier := {x | Flat r x}
          zero_mem' _ _ := map_zero _
    /- -/ add_mem' a b g e := by rw [map_add,a g e,b g e]
          smul_mem' t _ a g e := by rw [map_smul,a g e] }
      apply_mem_toSubmodule := fun g _ a => Flat.act a g }
  rcases eq_bot_or_eq_top U with b|t
  · right; intro x h
    change x ∈ U at h
    rw [b] at h
    exact h
  · left; intro x
    change x ∈ U
    rw [t]
    trivial

theorem Plain.through (h : Plain r) (i : IntertwiningMap s r) (inj : Function.Injective i) :
    Plain s := by
  intro t
  ext
  apply inj
  rw [i.isIntertwining,h]; rfl



theorem catches [CharZero K] (h : Plain r) {x y} (ne : x ≠ y)
    (flat : ∀ p : IntertwiningMap r r, (∀ z, Flat r (p z)) → p x = p y) :
    ∃ (N : Noble K q) (i : IntertwiningMap N.r r) (p : IntertwiningMap r N.r),
      Function.Injective i ∧ p x ≠ p y := by
  obtain ⟨W,_,_,s,_,i,p,inj,ne'⟩ := separate_irreducible r ne
  rcases split_flat s with sl | detects
  · exact (ne' (inj (flat (i.comp p) (fun z => (sl (p z)).project i)))).elim
  · exact ⟨{ V := W, r := s, finite := finite_irreducible s,
             plain := h.through i inj, detects := detects, nontrivial := ⟨_,_,ne'⟩ },
            i,p,inj,ne'⟩


theorem whistle_project (p : IntertwiningMap r s) (x) :
    p (whistle r x) = whistle s (p x) := by
  simp [whistle_apply,map_bite,p.isIntertwining]

theorem upSum_project (p : IntertwiningMap r s) (x) :
    p (upSum r x) = upSum s (p x) := by
  simp [upSum,LinearMap.sum_apply,p.isIntertwining]

theorem ringSum_project (p : IntertwiningMap r s) (g d θ x) :
    p (ringSum (r g) d θ x) = ringSum (s g) d θ (p x) := by
  simp [ringSum,LinearMap.sum_apply,← map_pow,p.isIntertwining]

def Upper (r : Representation K (G q) V) (x : V) : Prop :=
  ∀ a, r (upper a) x = x

theorem Upper.project {x} (h : Upper r x) (p : IntertwiningMap r s) :
    Upper s (p x) := fun a => by rw [← p.isIntertwining,h]

namespace Strings

variable {S : Strings q}

theorem Test.through {θ} (h : S.Test r θ)
    (i : IntertwiningMap s r) (inj : Function.Injective i) :
    S.Test s θ := by
  intro x e
  apply inj
  rw [hide,ringSum_project,map_zero]
  apply h
  intro g
  rw [scan,End.mul_apply,← i.isIntertwining,← ringSum_project,← upSum_project]
  exact (congrArg i (e g)).trans (map_zero _)


variable [CharZero K] [IsAlgClosed K]


structure Accord (S : Strings q) (r : Representation K (G q) V) (t : K) : Prop where
  plain : Plain r
  point (N : Noble K q) (i : IntertwiningMap N.r r) :
    Function.Injective i → N.point S = t
  flat (x : V) : Flat r x → r S.D x + r S.D⁻¹ x = t • x

theorem Test.accord {θ} (h : S.Test r θ)
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (plain : Plain r)
    (flat : ∀ x, Flat r x → r S.D x + r S.D⁻¹ x = (θ + θ⁻¹) • x) :
    S.Accord r (θ + θ⁻¹) := by
  rw [period] at root
  exact ⟨plain,fun N i e => N.test_point S (h.through i e) root,flat⟩

theorem noble_upper (N : Noble K q) (S : Strings q) {x} (u : Upper N.r x) :
    N.r S.D x + N.r S.D⁻¹ x = N.point S • x := by
  have a : upSum N.r x = (q.val : K) • x := by
    rw [upSum,LinearMap.sum_apply]
    simp_rw [u _]
    rw [sum_const,card_univ,card_k,Nat.cast_smul_eq_nsmul]
  have t := DFunLike.congr_fun (N.point_operator S) x
  rw [End.mul_apply,LinearMap.smul_apply,a,map_smul,smul_comm (N.point S)] at t
  exact smul_right_injective _ (NeZero.ne _) t


theorem Accord.upper_rule {t} (h : S.Accord r t) {x} (u : Upper r x) :
    r S.D x + r S.D⁻¹ x = t • x := by
  by_contra ne
  have f (p : IntertwiningMap r r) (l : ∀ z, Flat r (p z)) :
      p (r S.D x + r S.D⁻¹ x) = p (t • x) := by
    rw [map_add,p.isIntertwining,p.isIntertwining,map_smul,h.flat _ (l x)]
  obtain ⟨N,i,p,inj,ne'⟩ := catches h.plain ne f
  apply ne'
  rw [map_add,p.isIntertwining,p.isIntertwining,map_smul,
    noble_upper N S (u.project p),h.point N i inj]

def paint (S : Strings q) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {R : Type*} [CommRing R] (t : R) (g : G q) : R :=
  Polynomial.aeval t (S.dyes K g)


omit [CharZero K] [IsAlgClosed K] in
theorem whistle_flat {x} (h : Flat r x) : whistle r x = 0 := by
  simp [whistle_apply,bite,h (u q) (by simp [u])]

theorem Accord.sandwich {t} (h : S.Accord r t) (g x) :
    whistle r (r g (whistle r x)) = S.paint K t g • whistle r x := by
  by_contra ne
  have f (p : IntertwiningMap r r) (l : ∀ z, Flat r (p z)) :
      p (whistle r (r g (whistle r x))) = p (S.paint K t g • whistle r x) := by
    rw [whistle_project,p.isIntertwining,map_smul,whistle_project,whistle_flat (l x),
      smul_zero,map_zero,map_zero]
  obtain ⟨N,i,p,inj,ne'⟩ := catches h.plain ne f
  apply ne'
  rw [whistle_project,p.isIntertwining,map_smul,whistle_project,paint,
      ← h.point N i inj,← N.glyph_eq]
  exact DFunLike.congr_fun (N.sandwich S g) (p x)


def Realized (S : Strings q) (t : K) : Prop := ∃ N : Noble K q, N.point S = t

omit [IsAlgClosed K] in
theorem Accord.realized {t} (h : S.Accord r t) {x} (nx : ¬Flat r x) :
    S.Realized t := by
  unfold Flat at nx
  push Not at nx
  obtain ⟨g,d,ne⟩ := nx
  obtain ⟨N,i,p,inj,_⟩ := catches h.plain ne (fun p l => by rw [p.isIntertwining,l x g d])
  exact ⟨N,h.point N i inj⟩


theorem Realized.echo {t} (h : S.Realized (t : K)) : Echo (S.paint K t) := by
  obtain ⟨N,rfl⟩ := h
  rw [← show N.glyph = S.paint K (N.point S) from funext (N.glyph_eq S)]
  exact N.echo S

theorem Realized.detect {t u} (h : S.Realized t) (k : S.Realized u)
    (e : S.paint K (t : K) = S.paint K u) : t = u := by
  obtain ⟨N,rfl⟩ := h
  obtain ⟨M,rfl⟩ := k
  exact N.glyph_detect S M ((funext (N.glyph_eq S)).trans (e.trans (funext (M.glyph_eq S)).symm))



theorem realized_two (S : Strings q) : S.Realized (2 : K) := by
  let V : Subrepresentation (rightRep K (H := G q) (V := K)) :=
    { toSubmodule :=
        { carrier := {f | ∀ s g, f (scalar s * g) = f g}
          zero_mem' _ _ := rfl
    /- -/ add_mem' a b s g := congrArg₂ (· + ·) (a s g) (b s g)
          smul_mem' t _ a s g := congrArg (t • ·) (a s g) }
      apply_mem_toSubmodule h f a s g := by
        change f (scalar s * g * h) = _
        rw [mul_assoc,a]; rfl }
  let r := V.toRepresentation
  have plain : Plain r := by
    intro s
    ext f g
    change f.val (g * scalar s) = _
    rw [← (scalar_commute ..).eq]
    exact f.prop s g
  let x : V.toSubmodule :=
    ⟨fun g => if g.c = 0 then 1 else 0,fun s g => by simp⟩
  have fix (g : G q) (u : g.c = 0) : r g x = x := by
    ext h
    change x.val (h * g) = _
    simp [x,u,(upper_diag u).1]
  have up : Upper r x := fun a => fix _ (by simp)
  have ne : r turn x ≠ x := by
    intro e
    have : x.val (1 * turn) = x.val 1 := congrFun (congrArg Subtype.val e) 1
    simp [x] at this
  obtain ⟨N,_,p,_,ne'⟩ := catches plain ne
    (fun p l => by rw [p.isIntertwining,l x turn det_turn])
  have nx : p x ≠ 0 := fun z => ne' (by rw [p.isIntertwining,z,map_zero])
  refine ⟨N,smul_left_injective K nx ?_⟩
  dsimp only
  rw [← noble_upper N S (up.project p),← p.isIntertwining,← p.isIntertwining,
    fix S.D (by simp [D]),fix S.D⁻¹ (by simp [D,← map_inv]),two_smul]

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Modulation -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}
variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace Strings

variable {S : Strings q}


theorem map_paint (S : Strings q) {A : Type*} [CommRing A]
    (f : R →+* A) (t : R) (g) :
    f (S.paint K t g) = S.paint K (f t) g :=
  (Polynomial.aeval_algHom_apply f.toIntAlgHom ..).symm

theorem Realized.echo_descend {f : R →+* K} {t : R} (h : S.Realized (f t))
    (inj : Function.Injective f) : Echo (S.paint K t) where
  one := inj (by rw [map_paint,map_natCast,h.echo.one])
  scalar' _ _ := inj (by rw [map_paint,map_paint,h.echo.scalar'])
  mult _ _ := inj (by
    rw [map_bite,map_mul]
    simp_rw [map_paint]
    exact h.echo.mult _ _)

theorem paint_congr (S : Strings q) {p t u : R} (h : p ∣ t - u) (g) :
    p ∣ S.paint K t g - S.paint K u g := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq] at h ⊢
  rw [map_paint,map_paint,h]

theorem choir_congr (S : Strings q) {V : Type} [AddCommGroup V] [Module R V]
    (r : Representation R (G q) V) {p t u : R} (h : p ∣ t - u)
    {x : V} (z : p • x = 0) :
    x ∈ choir r (S.paint K t) ↔ x ∈ choir r (S.paint K u) := by
  rw [mem_choir,mem_choir]
  refine forall_congr' fun g => ?_
  have k : S.paint K t g • x = S.paint K u g • x := by
    obtain ⟨c,e⟩ := S.paint_congr (K := K) h g
    rw [← sub_eq_zero,← sub_smul,e,mul_comm,mul_smul,z,smul_zero]
  rw [k]


variable {V : Type} [AddCommGroup V] [Module K V]


theorem Accord.point_of_choir {r : Representation K (G q) V}
    {t u : K} (h : S.Accord r t) (hu : S.Realized u)
    {x : V} (nx : x ≠ 0) (hx : x ∈ choir r (S.paint K u)) : t = u := by
  rw [mem_choir] at hx
  have e := hx 1
  rw [map_one,End.one_apply,hu.echo.one] at e
  have nz : whistle r x ≠ 0 := by rw [e]; exact smul_ne_zero (NeZero.ne _) nx
  refine (h.realized (x := x) (fun k => nz (whistle_flat k))).detect hu (funext fun g => ?_)
  refine smul_left_injective K nz ?_
  dsimp only
  rw [← h.sandwich,e,map_smul,map_smul,hx,smul_comm]



theorem joint_paints [Nontrivial V] {I : Type} [Finite I] {p : I → Primes}
    {S : ∀ i, Strings (p i)} {r : ∀ i, Representation K (G (p i)) V} {t : I → K}
    (accord : ∀ i, (S i).Accord (r i) (t i))
    (pair : ∀ i j, i ≠ j → ∀ g h, Commute (r i g) (r j h))
    (detect : ∀ i x, Flat (r i) x → x = 0) :
    ∃ x ≠ 0, ∀ i, x ∈ choir (r i) ((S i).paint K (t i)) := by
  suffices step : ∀ s : Finset I, ∃ x ≠ 0, ∀ i ∈ s,
      x ∈ choir (r i) ((S i).paint K (t i)) by
    let := Fintype.ofFinite I
    simpa only [mem_univ,forall_true_left] using step univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,nx⟩ := exists_ne (0 : V)
    exact ⟨x,nx,by simp⟩
  | @insert i s ni ih =>
    obtain ⟨x,nx,hx⟩ := ih
    obtain ⟨g,nz⟩ : ∃ g, whistle (r i) (r i g x) ≠ 0 := by
      by_contra! k
      exact nx (detect _ _ (flat_of_silent _ (isUnit_iff_ne_zero.mpr (NeZero.ne _)) k))
    refine ⟨_,nz,fun j mem => ?_⟩
    rcases mem_insert.mp mem with eq | k
    · subst j
      exact fun h => (accord i).sandwich h _
    · have c := pair _ _ (ne_of_mem_of_not_mem k ni)
      exact choir_map (choir_map (hx _ k) (fun _ => (c _ _).symm))
        (fun _ => (whistle_comm (c _)).symm)

end Strings

variable {V : Type} [AddCommGroup V] [Module R V]









theorem modulate {A B : Submodule R V} {p : R} {k : End R V}
    (primary : ∀ x ∈ A, ∃ n : ℕ, p ^ n • x = 0)
    (aDiv : ∀ x ∈ A, ∃ y ∈ A, p • y = x)
    (bDiv : ∀ x ∈ B, ∃ y ∈ B, p • y = x)
    (stableA : ∀ x ∈ A, k x ∈ A)
    (stableB : ∀ x ∈ B, k x ∈ B)
    (common : ∀ x : V, p • x = 0 → (x ∈ A ↔ x ∈ B))
    (cubic : ∀ x ∈ A, k (k (k x)) = p • k x)
    (quad : ∀ x ∈ B, k (k x) = p • x) :
    ∀ x ∈ A, k (k x) = p • x := by
  have two (x) (hx : x ∈ A) (kx : k x = 0) (px : p • p • x = 0) : p • x = 0 := by
    obtain ⟨y,hy,d⟩ := bDiv _ ((common _ px).mp (A.smul_mem _ hx))
    have ky : p • k y = 0 := by rw [← map_smul,d,map_smul,kx,smul_zero]
    obtain ⟨z,hz,e⟩ := aDiv _ ((common _ ky).mpr (stableB y hy))
    have kz : p • k z = p • x := by rw [← map_smul,e,quad _ hy,d]
    have sub : p • (k z - x) = 0 := by rw [smul_sub,kz,sub_self]
    have w := quad _ ((common _ sub).mp (A.sub_mem (stableA z hz) hx))
    rwa [sub,map_sub,kx,sub_zero,cubic _ hz,kz] at w
  have all (x) (hx : x ∈ A) (kx : k x = 0) : p • x = 0 := by
    obtain ⟨n,e⟩ := primary x hx
    induction n generalizing x with
    | zero => rw [pow_zero,one_smul] at e; rw [e,smul_zero]
    | succ n ih =>
      rw [pow_succ,mul_smul] at e
      exact two x hx kx (ih _ (A.smul_mem p hx) (by rw [map_smul,kx,smul_zero]) e)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := aDiv x hx
  rw [map_smul,map_smul,← sub_eq_zero,← smul_sub]
  exact all _ (A.sub_mem (stableA _ (stableA _ hy)) (A.smul_mem _ hy))
    (by rw [map_sub,map_smul,cubic _ hy,sub_self])

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Principal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys


variable {q p : Primes} {L : Level}


abbrev red (q : Primes) : Kq q →* G q := GL2.map PadicInt.toZMod

theorem red_surj (q : Primes) : Function.Surjective (red q) := by
  intro g
  obtain ⟨a,e⟩ := KA.res_surjective q.val g
  exact ⟨_,(KA.res_prime q a).symm.trans e⟩

theorem red_eq_one (a : Kq q) : red q a = 1 ↔ a ∈ ball q 1 := by
  let g := KA.single q a
  have h : g q = a := by simp [g]
  rw [← h,mem_ball,red,← KA.res_prime,← KA.res_prime_power]
  have e (N : ℕ) [NeZero N] (hn : N = q.val) :
      KA.res q.val g = 1 ↔ KA.res N g = 1 := by subst N; rfl
  exact e _ (pow_one _)

def rises (g : G q) : Kq q := (red_surj q g).choose
def loud (g : G q) : GA := hereK q (rises g)
@[simp] theorem red_rises (g : G q) : red q (rises g) = g := (red_surj q g).choose_spec

theorem pool_normal (q : Primes) : (pool q 1).Normal := by
  unfold pool; infer_instance

theorem red_pool {a : Kq q} (h : a ∈ pool q 1) :
    ∃ t, scalar t = red q a := by
  have le : pool q 1 ≤ (Subgroup.center (G q)).comap (red q) := by
    refine sup_le (fun g hg => ?_) (fun g hg => ?_)
    · rw [Subgroup.mem_comap,(red_eq_one _).mpr hg]
      exact Subgroup.one_mem _
    · obtain ⟨s,rfl⟩ := (GL2.mem_center _).mp hg
      rw [Subgroup.mem_comap,GL2.mem_center]
      exact ⟨_,(map_scalar ..).symm⟩
  exact (GL2.mem_center _).mp (le h)

theorem scalar_lift (s : (k q)ˣ) : ∃ u, red q (scalar u) = scalar s := by
  obtain ⟨x,h⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := q.val)) s.val
  obtain ⟨u,rfl⟩ := (padic_isUnit _ _).mpr (h.symm ▸ s.ne_zero)
  exact ⟨u,(map_scalar ..).trans (congrArg _ (Units.ext h))⟩


theorem pool_move {X : Type} [MulAction GA X] {x : X}
    (h : Stable q (pool q 1) x) (k : Kq q) :
    Stable q (pool q 1) (hereK q k • x) := by
  intro a ha
  rw [← inv_smul_eq_iff,← mul_smul,← mul_smul,← map_inv,← map_mul,← map_mul]
  exact h _ ((pool_normal q).conj_mem' a ha k)

variable {R : Type} [CommRing R] {X : Type} [AddCommGroup X] [Module R X]
    [DistribMulAction GA X] [SMulCommClass GA R X]


structure Principal (q : Primes) (M : Submodule R X) : Prop where
  poolFix : ∀ ⦃x⦄, x ∈ M → Stable q (pool q 1) x
  here (k) : ∀ ⦃x⦄, x ∈ M → hereK q k • x ∈ M

namespace Principal

variable {M : Submodule R X}

theorem principal_pool (q : Primes) :
    Principal q (stableSpace R X q (pool q 1)) :=
  ⟨fun _ h => h,fun k _ h => pool_move h k⟩

theorem quarter (h : L q = pool q 1) :
    Principal q (fixedSpace R X L) := by
  have f {x : X} (hx : Fixed L x) : Stable q (pool q 1) x := h ▸ hx q
  refine ⟨fun _ hx => f hx,fun k x hx => ?_⟩
  change Fixed L x at hx
  intro l
  rcases eq_or_ne l q with rfl|d
  · rw [h]
    exact pool_move (f hx) k
  exact (hx l).away d (kin q k)


variable (h : Principal q M)
include h

omit [SMulCommClass GA R X] in
theorem same {g₁ g₂} (e : red q g₁ = red q g₂) {x} (hx : x ∈ M) :
    hereK q g₁ • x = hereK q g₂ • x := by
  rw [← inv_smul_eq_iff,← mul_smul,← map_inv,← map_mul]
  exact h.poolFix hx _ (ball_le_pool _ _ ((red_eq_one _).mp (by rw [map_mul,map_inv,e,
    inv_mul_cancel])))

def rep : Representation R (G q) M where
  toFun g := (DistribSMul.toLinearMap R X (loud g)).restrict (h.here _)
  map_one' := by
    ext x
    exact (h.same (g₁ := rises 1) (g₂ := 1) (by simp) x.prop).trans (by simp)
  map_mul' g k := by
    ext x
    change _ = hereK q _ • hereK q _ • x.val
    rw [← mul_smul,← map_mul]
    exact h.same (g₁ := rises (g * k)) (by simp) x.prop

theorem val_rep (g x) : (h.rep g x).val = loud g • x.val := rfl

theorem at_rep (g x) : (h.rep (red q g) x).val = hereK q g • x.val :=
  h.same (red_rises _) x.prop

theorem plain : Plain h.rep := by
  intro s
  obtain ⟨u,e⟩ := scalar_lift s
  ext x
  rw [← e,h.at_rep]
  exact h.poolFix x.prop _
    (center_le_pool _ _ ((GL2.mem_center _).mpr ⟨_,rfl⟩))


theorem pair (h' : Principal p M) (d : q ≠ p) (a b) :
    Commute (h.rep a) (h'.rep b) := by
  have c : Commute (loud a) (loud b) := commute_hereG_ne d (kin q _) (kin p _)
  unfold Commute SemiconjBy
  ext
  simp only [End.mul_apply,val_rep,← mul_smul,c.eq]

end Principal


def evenPool (q : Primes) : Subgroup (Kq q) :=
  pool q 1 ⊔ (det.comp (red q)).ker

theorem pool_le_evenPool : pool q 1 ≤ evenPool q := le_sup_left

theorem calm_evenPool (h : Calm p L) (d : q ≠ p) :
    Calm p (L.set q (evenPool q)) :=
  h.set d (Subgroup.isOpen_mono pool_le_evenPool (open_pool ..))
    ((center_le_pool ..).trans pool_le_evenPool)

theorem mem_evenPool {g : Kq q} (e : det (red q g) = 1) : g ∈ evenPool q :=
  (le_sup_right : (det.comp (red q)).ker ≤ evenPool q) e

theorem Principal.flat {M : Submodule R X} (h : Principal q M) (x : M) :
    Flat h.rep x ↔ Stable q (evenPool q) x.val := by
  constructor
  · intro f
    refine (h.poolFix x.prop).sup (fun g e => ?_)
    rw [← h.at_rep,f _ e]
  · intro t g e
    apply Subtype.ext
    exact t _ (mem_evenPool (g := rises g) (by rw [red_rises,e]))


theorem det_one_evenPool {g : Kq q} (e : det g = 1) : g ∈ evenPool q :=
  mem_evenPool (by rw [red,det_map,e,map_one])

theorem Principal.upper_of_one {M : Submodule R X} (h : Principal q M) {x : M}
    (f : hereK q (upper 1) • x.val = x.val) (t) :
    h.rep (upper t) x = x := by
  have e : h.rep (u q) x = x := by
    apply Subtype.ext
    rw [show u q = red q (upper 1) by rw [red,map_upper,map_one],h.at_rep,f]
  obtain ⟨i,hi⟩ := u_power t
  rw [← hi,map_pow]
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,End.mul_apply,e,ih]


def tuned (X : Type) [AddCommGroup X] [Module R X] [DistribMulAction GA X]
          [SMulCommClass GA R X] (L : G q → R) : Submodule R X where
        carrier := {x | ∀ g, bite (fun a => loud (a * g) • x) = L g • x}
        zero_mem' _ := by simp [bite]
  /- -/ add_mem' a b g := by
          rw [smul_add,← a g,← b g]
          simp [bite,add_sub_add_comm, sum_add_distrib]
        smul_mem' t _ a g := by
          rw [smul_comm,← a g]
          simp only [bite, smul_sum,smul_sub,smul_comm (loud _) t]


variable {c : G q → R} {x : X}

theorem mem_tuned :
    x ∈ tuned X c ↔ ∀ g, bite (fun a => loud (a * g) • x) = c g • x := .rfl

theorem Principal.tuned_iff {M : Submodule R X} (h : Principal q M) (x : M) :
    x.val ∈ tuned X c ↔ x ∈ choir h.rep c := by
  rw [mem_tuned,mem_choir]
  refine forall_congr' fun g => ?_
  rw [← M.subtype_injective.eq_iff,whistle_apply]
  simp_rw [← End.mul_apply,← map_mul]
  rw [map_bite]
  rfl

theorem tuned_map (f : End R X) (e : ∀ (g : GA) x, f (g • x) = g • f x)
    (hx : x ∈ tuned X c) :
    f x ∈ tuned X c := by
  intro g
  simp_rw [← e]
  rw [← map_bite,mem_tuned.mp hx,map_smul]

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Diamond -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

variable (q : Primes)

def diamond : Kq q := GL2.diagA (cycl q (loc q (tau q)))
def jewel : GA := hereK q (diamond q)

def gem : (ZMod q)ˣ := cycl₁ q (loc q (tau q))

lemma diamond_mem : diamond q ∈ flag q 1 := diagA_mem_flag ..

def ratioA : (flag q 1) →* ZMod q where
  toFun k := PadicInt.toZMod (k : Kq q).a
  map_one' := map_one _
  map_mul' k s := by
    have e : PadicInt.toZMod (s : Kq q).c = 0 := by
      rw [← castHom_residue_prime q 1 one_ne_zero, (mem_flag ..).mp s.2, map_zero]
    simp [e]

def ratioD : (flag q 1) →* ZMod q where
  toFun k := PadicInt.toZMod (k : Kq q).d
  map_one' := map_one _
  map_mul' k s := by
    have e : PadicInt.toZMod (k : Kq q).c = 0 := by
      rw [← castHom_residue_prime q 1 one_ne_zero, (mem_flag ..).mp k.2, map_zero]
    simp [e]

def ratio : (flag q 1) →* (ZMod q)ˣ :=
  (ratioA q).toHomUnits / (ratioD q).toHomUnits

lemma ratio_diag {k : Kq q} (hk : k ∈ flag q 1)
    (e : PadicInt.toZMod k.a = PadicInt.toZMod k.d) :
    ratio q ⟨k,hk⟩ = 1 :=
  div_eq_one.mpr (Units.ext e)

lemma ratio_diamond : ratio q ⟨diamond q, diamond_mem q⟩ = gem q := by
  have e : (ratioD q).toHomUnits ⟨diamond q, diamond_mem q⟩ = 1 :=
    Units.ext (map_one PadicInt.toZMod)
  rw [ratio, MonoidHom.div_apply, e, div_one]
  exact Units.ext (cycl₁_val q _).symm

variable (d : ℕ)

def facets : (flag q 1) →* (ZMod q)ˣ :=
  ratio q ^ (((q : ℕ)-1)/d)


def cut : Subgroup (Kq q) :=
  (facets q d).ker.map (flag q 1).subtype

lemma mem_cut {k : Kq q} :
    k ∈ cut q d ↔ ∃ h : k ∈ flag q 1, facets q d ⟨k,h⟩ = 1 := by
  constructor
  · rintro ⟨⟨u,h⟩,e,rfl⟩
    exact ⟨h,e⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨k,h⟩,e,rfl⟩

lemma cut_le : cut q d ≤ flag q 1 := by
  intro k hk
  exact ((mem_cut q d).mp hk).choose

lemma cut_mem_iff {k : flag q 1} :
    (k : Kq q) ∈ cut q d ↔ facets q d k = 1 :=
  ⟨fun h => ((mem_cut ..).mp h).choose_spec, fun h => (mem_cut ..).mpr ⟨k.2,h⟩⟩

lemma cut_diag {k : Kq q} (hk : k ∈ flag q 1)
    (e : PadicInt.toZMod k.a = PadicInt.toZMod k.d) :
    k ∈ cut q d := by
  refine (mem_cut ..).mpr ⟨hk, ?_⟩
  rw [facets, MonoidHom.pow_apply, ratio_diag _ hk e, one_pow]

lemma cut_upper (z : ℤ_[q]) : GL2.upper z ∈ cut q d :=
  cut_diag _ _ (upper_mem_flag ..) rfl

lemma center_le_cut : Subgroup.center _ ≤ cut q d := by
  intro k hk
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hk
  exact cut_diag _ _ (scalar_mem_flag ..) rfl

lemma ball_le_cut : ball q 1 ≤ cut q d := by
  intro k hk
  refine cut_diag _ _ (ball_le_flag _ _ hk) ?_
  obtain ⟨ha,-,-,hd⟩ := (mem_ball_entries _ _ _).mp hk
  simp only [← castHom_residue_prime q 1 one_ne_zero, ha, hd]

lemma open_cut : IsOpen (cut q d : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_cut ..) (isOpen_ball ..)

lemma cut_self : cut q 1 = flag q 1 := by
  apply (cut_le ..).antisymm
  intro k hk
  refine (mem_cut ..).mpr ⟨hk, ?_⟩
  rw [facets, MonoidHom.pow_apply, Nat.div_one, ← Nat.totient_prime q.property, ← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

lemma cut_conj {g k : Kq q} (hg : g ∈ flag q 1) (hk : k ∈ cut q d) :
    g⁻¹ * k * g ∈ cut q d := by
  let a : flag q 1 := ⟨g,hg⟩
  let b : flag q 1 := ⟨k,cut_le _ _ hk⟩
  have t : facets q d b = 1 := (cut_mem_iff ..).mp hk
  apply (cut_mem_iff (k := a⁻¹ * b * a) ..).mpr
  rw [map_mul, map_mul, t, mul_one, map_inv, inv_mul_cancel]

lemma cut_pow (hd : d ∣ (q : ℕ) - 1) {k : Kq q} (hk : k ∈ flag q 1) :
    k ^ d ∈ cut q d := by
  let b : flag q 1 := ⟨k,hk⟩
  apply (cut_mem_iff (k := b ^ d) ..).mpr
  rw [map_pow, facets, MonoidHom.pow_apply, ← pow_mul, Nat.div_mul_cancel hd,
    ← Nat.totient_prime q.property, ← ZMod.card_units_eq_totient]
  exact pow_card_eq_one


theorem cut_reps (hd : d ∣ (q : ℕ) - 1)
    (ord : orderOf (gem q) = (q : ℕ) - 1)
    (k : Kq q) (hk : k ∈ flag q 1) :
    ∃! i : Fin d, (diamond q ^ (i : ℕ))⁻¹ * k ∈ cut q d := by
  let a : flag q 1 := ⟨diamond q,diamond_mem q⟩
  let b : flag q 1 := ⟨k,hk⟩
  have ha : ratio q a = gem q := ratio_diamond _
  let r := facets q d
  have q1 : (q : ℕ) - 1 ≠ 0 := (Nat.sub_pos_of_lt q.property.one_lt).ne'
  have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero q1)
  have o : orderOf (r a) = d := by
    have dv := Nat.div_dvd_of_dvd hd
    dsimp only [r]
    rw [facets, MonoidHom.pow_apply, ha,
      orderOf_pow_of_dvd (ne_zero_of_dvd_ne_zero q1 dv) (by rwa [ord]),
      ord, Nat.div_div_self hd q1]
  have bij : Function.Bijective (fun n : Fin (orderOf (gem q)) => gem q ^ (n : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h),
        by rw [Fintype.card_fin, ord, ZMod.card_units_eq_totient, Nat.totient_prime q.property]⟩
  obtain ⟨⟨n,_⟩, hn⟩ := bij.2 (ratio q b)

  let i : Fin d := ⟨n % d,Nat.mod_lt _ dp⟩
  have hm := pow_mod_orderOf (r a) n
  rw [o] at hm
  have eq : r a ^ (i : ℕ) = r b := hm.trans <| by
    change gem q ^ n = _ at hn
    dsimp only [r]
    rw [facets, MonoidHom.pow_apply, MonoidHom.pow_apply, ha, ← hn, ← pow_mul,
      ← pow_mul, mul_comm]
  have iff (j : Fin d) : (diamond q ^ (j : ℕ))⁻¹ * k ∈ cut q d ↔ r a ^ (j : ℕ) = r b :=
    (cut_mem_iff (k := (a ^ (j : ℕ))⁻¹ * b) ..).trans <| by
      rw [map_mul, map_inv, map_pow, inv_mul_eq_one]
  refine ⟨i,(iff i).mpr eq, fun j e => Fin.ext ?_⟩
  have sm (j : Fin d) : (j : ℕ) < orderOf (r a) := by rw [o]; exact j.isLt
  exact pow_injOn_Iio_orderOf (sm j) (sm i) (((iff j).mp e).trans eq.symm)

variable {q d} {X : Type*} [MulAction GA X] {x : X}

lemma cut_move (hx : Stable q (cut q d) x) {g} (hg : g ∈ flag q 1) :
    Stable q (cut q d) (hereK q g • x) := by
  intro k hk
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul,
    ← map_inv, ← map_mul, ← map_mul]
  exact hx _ (cut_conj _ _ hg hk)

lemma cut_power (hx : Stable q (cut q d) x) (hd : d ∣ (q : ℕ) - 1) :
    jewel q ^ d • x = x := by
  rw [jewel, ← map_pow]
  exact hx _ (cut_pow _ _ hd (diamond_mem _))

lemma cut_restore (hx : Stable q (cut q d) x) (hd : d ∣ (q : ℕ) - 1)
    (ord : orderOf (gem q) = (q : ℕ) - 1)
    (hj : jewel q • x = x) :
    Stable q (flag q 1) x := by
  intro k hk
  obtain ⟨i,hi,-⟩ := cut_reps _ _ hd ord k hk
  have he := hx _ hi
  rw [map_mul, map_inv, map_pow, mul_smul, inv_smul_eq_iff] at he
  rw [he]
  exact (MulAction.stabilizer GA x).pow_mem hj _
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Concord -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

theorem red_diamond (q : Primes) : red q (diamond q) = diagA (gem q) := by
  rw [red,diamond,map_diagA]
  exact congrArg _ (Units.ext (cycl₁_val q _).symm)



structure Keyed (p : Primes) (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]
    (S : Strings q) : Prop extends Snow q X where
  inertia' : tau q ∈ inertia q
  diamond' : red q (diamond q) = S.D
  constraint : ∃ t : Kq q, red q t = S.B ∧
    ∀ x : Tide p X, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      echoTame q t (q.val + 1) x = 0

theorem Snow.keyed (s : Snow q X)
    (i : tau q ∈ inertia q) (gen : orderOf (gem q) = q.val - 1) :
    ∃ S : Strings q, Keyed p X S := by
  obtain ⟨t,e,h⟩ := s.dl (p := p)
  rw [period] at e
  exact ⟨⟨gem q,red q t,gen,e⟩,s,i,red_diamond _,t,rfl,h⟩


namespace Keyed

variable {S : Strings q} {N : Noble (QL p) q}

private theorem simple_eigen (key : Keyed p X S) {θ : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (f : N.V →ₗ[QL p] Tide p X) (ne : f ≠ 0)
    (eqv : ∀ k x, hereK q k • f x = f (N.r (red q k) x))
    (eig : ∀ x, loc q (tau q) • f x = θ • f x) :
    N.point S = θ + θ⁻¹ := by
  have inj : Function.Injective f := by
    let Z : Subrepresentation N.r :=
      ⟨LinearMap.ker f, fun g x (hx : f x = 0) => by
        obtain ⟨k,rfl⟩ := red_surj _ g
        rw [LinearMap.mem_ker,← eqv,hx,smul_zero]⟩
    rcases eq_bot_or_eq_top Z with h|h
    · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
    · exfalso
      apply ne
      ext x : 1
      change x ∈ Z
      rw [h]; trivial
  have powers (i : ℕ) (x) : loc q (tau q) ^ i • f x = f (θ ^ i • x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_smul,ih,eig,← map_smul,pow_succ',mul_smul]
  have echo (a n x) :
      echoTame q a n (f x) = f (ringSum (N.r (red q a)) n θ x) := by
    simp_rw [echoTame,powers,eqv]
    simp only [map_pow,map_smul,ringSum,LinearMap.sum_apply,
      LinearMap.smul_apply,map_sum]
  have rise (x) : swell q (f x) = f (upSum N.r x) := by
    simp [swell,upSum,eqv,red,map_upper,LinearMap.sum_apply]
  have comm : Commute (upSum N.r) (ringSum (N.r S.D) (n q * m q) θ) :=
    Commute.sum_right _ _ _ fun _ _ => ((diag_upSum ..).symm.pow_right _).smul_right _
  rw [period] at root
  refine N.test_point S (fun x hx => inj ?_) root
  obtain ⟨t,e,h⟩ := key.constraint
  rw [Strings.hide,← e,← echo,map_zero]
  apply h
  · intro k hk
    rw [eqv,(red_eq_one k).mpr hk,map_one]
    rfl
  · intro k
    rw [eqv,downstream,rise,echo,show mirror q (tau q) = diamond q from rfl,key.diamond',
      period,← End.mul_apply,← comm.eq,← Strings.scan,hx,map_zero]


variable [SMulCommClass GQ GA X]

private theorem simple_trace (key : Keyed p X S) {θ : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (f : N.V →ₗ[QL p] Tide p X) (ne : f ≠ 0)
    (eqv : ∀ k x, hereK q k • f x = f (N.r (red q k) x))
    (tr : ∀ x, loc q (tau q) • f x + (loc q (tau q))⁻¹ • f x =
      (θ + θ⁻¹) • f x) :
    N.point S = θ + θ⁻¹ := by
  let a := loc q (tau q)
  let d := f - θ • ((DistribSMul.toLinearMap (QL p) (Tide p X) a⁻¹) ∘ₗ f)
  have e x : a • d x = a • f x - θ • f x := by
    change a • (f x - θ • a⁻¹ • f x) = _
    rw [smul_sub,smul_comm a θ,smul_inv_smul]
  by_cases z : d = 0
  · apply key.simple_eigen root f ne eqv
    intro x
    rw [← sub_eq_zero,show loc q (tau q) = a from rfl,← e,z]
    simp
  · have nz : θ ≠ 0 := by rw [period] at root; exact circle_ne (mem_circle.mpr root)
    suffices N.point S = θ⁻¹ + θ⁻¹⁻¹ by simpa [add_comm]
    refine key.simple_eigen (by rw [inv_pow,root,inv_one]) d z (fun k x => ?_) (fun x => ?_)
    · change _ • (f x - θ • a⁻¹ • f x) = _
      rw [smul_sub,smul_comm (hereK _ _) θ,smul_comm _ a⁻¹,eqv]
      rfl
    · rw [show loc q (tau q) = a from rfl,e]
      change _ = _ • (f x - θ • a⁻¹ • f x)
      rw [smul_sub,inv_smul_smul₀ nz,eq_sub_iff_add_eq,sub_add_eq_add_sub,
        sub_eq_iff_eq_add,← add_smul,add_comm θ⁻¹,tr]




theorem accord (key : Keyed p X S) {M : Submodule (QL p) (Tide p X)}
    (h : Principal q M) {θ t : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1) (pair : t = θ + θ⁻¹)
    (tr : ∀ x ∈ M, loc q (tau q) • x + (loc q (tau q))⁻¹ • x = t • x) :
    S.Accord h.rep t where
  plain := h.plain
  point N i inj := by
    subst t
    let f := M.subtype ∘ₗ i.toLinearMap
    refine key.simple_trace root f ?_ (fun k x => ?_) (fun x => tr _ (i x).prop)
    · obtain ⟨x,ne⟩ := exists_ne (0 : N.V)
      intro z
      exact ne (inj (Subtype.ext (show f x = f 0 by rw [z]; rfl)))
    · change _ = (i _).val
      rw [i.isIntertwining,h.at_rep]
      rfl
  flat x hx := by
    have e := key.unram key.inertia'
      (((h.flat x).mp hx).mono (fun _ hk => det_one_evenPool hk))
    change hereK q (diamond q) • _ = _ at e
    apply Subtype.ext
    rw [← key.diamond',← map_inv,Submodule.coe_add,h.at_rep,h.at_rep,
      Submodule.coe_smul_of_tower,map_inv,← tr _ x.prop]
    have d : hereK q (diamond q) • x.val = (loc q (tau q))⁻¹ • x.val :=
      (inv_smul_eq_iff.mpr (by rw [smul_comm,e])).symm
    rw [d,inv_smul_eq_iff.mpr e.symm,add_comm]


theorem upper_rule (key : Keyed p X S) {θ t : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1) (pair : t = θ + θ⁻¹)
    {x : Tide p X} (level : Stable q (pool q 1) x)
    (up : hereK q (upper 1) • x = x)
    (tr : loc q (tau q) • x + (loc q (tau q))⁻¹ • x = t • x) :
    jewel q • x + (jewel q)⁻¹ • x = t • x := by
  let a := loc q (tau q)
  let M : Submodule (QL p) (Tide p X) :=
    stableSpace _ _ q (pool q 1) ⊓
    { carrier := {x | a • x + a⁻¹ • x = t • x}
      zero_mem' := by simp
/- -/ add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        rw [smul_add,smul_add,add_add_add_comm,hx,hy,smul_add]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at *
        rw [smul_comm a c, smul_comm a⁻¹ c, ← smul_add,hx, smul_comm] }
  have h : Principal q M := by
    refine ⟨fun _ hx => hx.1,fun k y hy => ⟨pool_move hy.1 _,?_⟩⟩
    have d : a • y + a⁻¹ • y = t • y := hy.2
    change a • _ + a⁻¹ • _ = t • _
    rw [smul_comm a,smul_comm a⁻¹,← smul_add,d,smul_comm]

  let y : M := ⟨x,level,tr⟩
  have e := congrArg Subtype.val ((key.accord h root pair (fun _ hy => hy.2)).upper_rule
    (x := y) (h.upper_of_one up))
  rw [← key.diamond',← map_inv,Submodule.coe_add,h.at_rep,h.at_rep,map_inv] at e
  exact e

end Keyed
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Bay -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology





structure Bay (p : Primes) where
  anchor : Anchor p
  seed : GRep p
  trace (g : GQ) : seed.bar.tr g = anchor.bar.tr g

namespace Bay
variable {p : Primes} (b : Bay p)

abbrev packets := Packet b.anchor

lemma bar_trace (g : GQ) :
    PadicInt.toZMod (b.seed.tr g) = b.anchor.bar.tr g :=
  (b.seed.bar_tr g).symm.trans (b.trace g)

lemma bar_traceFr (q : Primes) :
    PadicInt.toZMod (b.seed.trFr q) = b.anchor.bar.trFr q := b.bar_trace _

lemma reduces_trace (g : GQ) :
    Reduces (ink p (b.seed.tr g)) (b.anchor.bar.tr g) :=
  ink_reduces_iff.mpr (b.bar_trace _)
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Sea -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])

structure Seawater where
  [action : DistribMulAction GQ (SymH p t)]
  [linear : SMulCommClass GQ ℤ_[p] (SymH p t)]
  [adelic : SMulCommClass GQ GA (SymH p t)]
  smooth : ∀ (x : SymH p t) (g : GQ), ∀ᶠ f in 𝓝 g, f • x = g • x

structure Buoyant [DistribMulAction GQ (SymH p t)] : Prop where
  ice : ∀ q, q ≠ p → ∃ n, Fiber.Case q (SymH p t) n
  bound (U : Subgroup GQ) (hU : IsOpen (U : Set GQ)) (B : ℕ) (hB : B ≠ 0) (hp : p.val ∣ B) :
    ∃ C : ℕ, ∀ (m : ℕ) (s : Finset (SymH p t)),
      (∀ x ∈ s, p.val • x = 0 ∧
        Fixed (Level.full (B*p.val^m)) x ∧
        (∀ g ∈ U, g • x = x) ∧
        (∀ q : Primes, ¬ q.val ∣ B → Hec q x = t q • x)) →
      s.card ≤ p.val ^ (C * p.val^m * (m+1)^C)

instance : Nonempty (Seawater p t) :=
  letI : DistribMulAction GQ (SymH p t) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  ⟨{ linear := ⟨fun _ _ _ => rfl⟩
     adelic := ⟨fun _ _ _ => rfl⟩
     smooth := fun _ _ => Eventually.of_forall fun _ => rfl }⟩

def salt : Seawater p t :=
  Classical.epsilon fun s : Seawater p t => @Buoyant p t s.action

variable {p t}

scoped instance : DistribMulAction GQ (SymH p t) := (salt p t).action
scoped instance : SMulCommClass GQ ℤ_[p] (SymH p t) := (salt p t).linear
scoped instance : SMulCommClass GQ GA (SymH p t) := (salt p t).adelic
scoped instance : SMulCommClass ℤ_[p] GQ (SymH p t) := .symm _ _ _
scoped instance : SMulCommClass GA GQ (SymH p t) := .symm _ _ _

lemma salt_smooth (x : SymH p t) (g : GQ) : ∀ᶠ f in 𝓝 g, f • x = g • x :=
  (salt p t).smooth _ _

lemma salt_buoyant (s : Seawater p t) (h : @Buoyant p t s.action) : Buoyant p t :=
  Classical.epsilon_spec (p := fun s : Seawater p t => @Buoyant p t s.action) ⟨s,h⟩

abbrev Bay.H (b : Bay p) := SymH p b.seed.trFr


class Sea : Prop where
  buoyant {p : Primes} (b : Bay p) : Buoyant p b.seed.trFr
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Torsion -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Module Filter Auto
open scoped Topology

variable {p : Primes} {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]

def Floats (p : Primes) {X : Type} [AddCommGroup X] (x : X) : Prop :=
  ∃ n : ℕ, (p.val^n : ℕ) • x = 0

lemma smul_of_residue {x : M} {n : ℕ} (hx : (p.val^n : ℕ) • x = 0)
    {a b : ℤ_[p]} (e : residue p n a = residue p n b) :
    a • x = b • x := by
  obtain ⟨c, hc⟩ := (residue_eq_iff _ _ _ _).mp e
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma Floats.smooth {x : M} (hx : Floats p x) (a : ℤ_[p]) :
    ∀ᶠ b : ℤ_[p] in 𝓝 a, b • x = a • x := by
  obtain ⟨n, hn⟩ := hx
  filter_upwards [((continuous_residue p n).tendsto a).eventually
    (show ∀ᶠ x in 𝓝 (residue p n a), x = residue p n a by simp [nhds_discrete])]
    with b hb
  exact smul_of_residue hn hb

lemma Floats.map_smul {x : M} (hx : Floats p x) (f : M →+ N) (a : ℤ_[p]) :
    f (a • x) = a • f x := by
  obtain ⟨n, hn⟩ := hx
  have hn' : (p.val^n : ℕ) • f x = 0 := by rw [← map_nsmul, hn, map_zero]
  have e : residue p n a = residue p n (residue p n a).val := by simp
  rw [smul_of_residue hn e, smul_of_residue hn' e]
  simp_rw [Nat.cast_smul_eq_nsmul, map_nsmul]

lemma divs_end (f : End ℤ_[p] (Divs p)) :
    ∃ a : ℤ_[p], ∀ x, f x = a • x := by
  let S (n) := {a : ℤ_[p] | f (Divs.coin p n) = a • Divs.coin p n}
  have hdown n : S (n+1) ⊆ S n := by
    intro a ha
    change f _ = _ at ha
    change f _ = _
    rw [← Divs.coin_succ, map_nsmul, ha, smul_comm]
  have hne n : (S n).Nonempty := by
    obtain ⟨z, hz⟩ := Divs.exists_coins p n (f (Divs.coin p n)) (by
      rw [← map_nsmul, ← Divs.coins_one, Divs.torsion_coins, map_zero])
    exact ⟨z.val, hz.symm⟩

  have hcl n : IsClosed (S n) := by
    constructor
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change f _ ≠ _ at ha
    filter_upwards [Floats.smooth (p := p) (Divs.torsion p (Divs.coin p n)) a] with b hb
    exact fun he => ha (he.trans hb)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdown hne
    (hcl 0).isCompact hcl
  refine ⟨a, fun x => ?_⟩
  obtain ⟨n, hn⟩ := Divs.torsion p x
  obtain ⟨z, rfl⟩ := Divs.exists_coins p n x hn
  have ha' : f (Divs.coin p n) = a • Divs.coin p n := Set.mem_iInter.mp ha n
  rw [Divs.coins_eq, map_nsmul, ha', smul_comm]

structure Light (p : Primes) (X : Type) [AddCommGroup X] : Prop where
  torsion : ∀ x : X, Floats p x
  fin : {x : X | p.val • x = 0}.Finite

lemma Light.separates (h : Light p M) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → M →ₗ[ℤ_[p]] Divs p),
      ∀ x, (∀ i, b i x = 0) → x = 0 := by
  let S := {x : M | p.val • x = 0} \ {0}
  have hf : S.Finite := h.fin.sdiff
  have he (x : S) : ∃ f : M →ₗ[ℤ_[p]] Divs p, f x ≠ 0 := by
    by_contra! hv
    exact x.property.2 (Divs.cogenerates p _ hv)
  choose b hb using he
  refine ⟨S, hf.fintype, b, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := h.torsion x
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    have hx' : p.val • x = 0 := ih _ (by intro; rw [map_nsmul, hx, smul_zero]) hn
    by_contra hz
    exact hb ⟨x, hx', hz⟩ (hx _)

lemma Light.dual_finite (h : Light p M) :
    Module.Finite ℤ_[p] (M →ₗ[ℤ_[p]] Divs p) := by
  classical
  obtain ⟨ι, _, b, hb⟩ := h.separates
  refine Module.Finite.of_surjective (Fintype.linearCombination ℤ_[p] b) ?_
  intro f
  let e := LinearMap.pi b
  obtain ⟨l, hl⟩ := Divs.extend p e f (by
    intro x hx
    have := hb x (fun i => congrFun hx i)
    rw [this, map_zero])
  have he i : ∃ a : ℤ_[p], ∀ x, l (Pi.single i x) = a • x :=
    divs_end (l.comp (LinearMap.single ℤ_[p] (fun _ => Divs p) i))
  choose a ha using he
  refine ⟨a, ?_⟩
  rw [Fintype.linearCombination_apply]
  ext x
  rw [LinearMap.sum_apply, ← hl, ← Finset.univ_sum_single (e x), map_sum]
  exact Finset.sum_congr rfl fun i _ => (ha i _).symm

lemma Light.hom_finite (hm : Light p M) (hn : Light p N) :
    Module.Finite ℤ_[p] (M →ₗ[ℤ_[p]] N) := by
  have := hm.dual_finite
  obtain ⟨ι, _, b, hb⟩ := hn.separates
  let F : (M →ₗ[ℤ_[p]] N) →ₗ[ℤ_[p]] ι → M →ₗ[ℤ_[p]] Divs p :=
    LinearMap.pi fun i => LinearMap.llcomp ℤ_[p] M N (Divs p) (b i)
  refine Module.Finite.of_injective F ((injective_iff_map_eq_zero F).mpr ?_)
  intro f hf
  ext x
  exact hb (f x) fun i => DFunLike.congr_fun (congrFun hf i) x

lemma Light.finite_torsion (hm : Light p M) (n : ℕ) :
    {x : M | (p.val ^ n : ℕ) • x = 0}.Finite := by
  obtain ⟨ι, _, b, hb⟩ := hm.separates
  let f := LinearMap.pi b
  have hinj : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun x hx => hb _ (congrFun hx)
  refine ((Set.Finite.pi (fun _ : ι => Divs.finite_torsion p n)).preimage hinj.injOn).subset ?_
  intro x hx i _
  change (p.val ^ n : ℕ) • b i x = 0
  change (p.val ^ n : ℕ) • x = 0 at hx
  rw [← map_nsmul, hx, map_zero]

lemma Light.of_injective (hn : Light p N) (f : M →ₗ[ℤ_[p]] N)
    (hf : Function.Injective f) : Light p M where
  torsion x := by
    obtain ⟨n, hn⟩ := hn.torsion (f x)
    exact ⟨n, hf (by rw [map_nsmul, hn, map_zero])⟩
  fin := (hn.fin.preimage hf.injOn).subset (fun x hx => by
    change p.val • x = 0 at hx
    change p.val • f x = 0
    rw [← map_nsmul, hx, map_zero])


def Spills (S : Submodule ℤ_[p] M) : Prop := ∀ x ∈ S, ∃ y ∈ S, p.val • y = x

namespace Spills

variable {S : Submodule ℤ_[p] M}

lemma by_power (h : Spills S) (n : ℕ) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, (p.val^n : ℕ) • y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, e⟩ := h x hx
    obtain ⟨y, hy, hyz⟩ := ih hz
    exact ⟨y, hy, by rw [pow_succ', mul_smul, hyz, e]⟩

lemma by_nonzero (h : Spills S) {a : ℤ_[p]} (ha : a ≠ 0) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, a • y = x := by
  let u := PadicInt.unitCoeff ha
  obtain ⟨y, hy, e⟩ := h.by_power a.valuation (S.smul_mem (u⁻¹ : ℤ_[p]ˣ).val hx)
  refine ⟨y, hy, ?_⟩
  rw [PadicInt.unitCoeff_spec ha, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, e, ← mul_smul, u.mul_inv, one_smul]

lemma by_nat (h : Spills S) {n : ℕ} (hn : n ≠ 0) {x : M} (hx : x ∈ S) :
    ∃ y ∈ S, n • y = x := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.by_nonzero
    (show (n : ℤ_[p]) ≠ 0 by exact_mod_cast hn) hx

lemma injective (h : Spills S) : Module.Injective ℤ_[p] S := by
  refine (baer_of_divisible ?_).injective
  intro a ha x
  obtain ⟨y, hy, e⟩ := h.by_nonzero ha x.property
  exact ⟨⟨y, hy⟩, Subtype.ext e⟩

end Spills
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Spray -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

variable {p : Primes} {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

lemma Spills.envelope {S : Submodule ℤ_[p] M} (h : Spills S) {x : M} (hx : x ∈ S) :
    ∃ y ∈ Wave.overSub (QL p) S, y 1 = x := by
  have := h.injective
  obtain ⟨f,hf⟩ := Module.Injective.extension_property ℤ_[p] S ℤ_[p] (QL p)
    (Algebra.linearMap _ _) (Gal.ink_injective p)
    (LinearMap.toSpanSingleton _ _ ⟨x,hx⟩)
  have hh : f 1 = ⟨x,hx⟩ := by
    simpa [LinearMap.toSpanSingleton_apply] using DFunLike.congr_fun hf 1
  exact ⟨⟨S.subtype.comp f⟩, fun z => (f z).property, congrArg Subtype.val hh⟩

namespace Wave

variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]

variable {q : Primes} {U : Subgroup (Kq q)} {L : Level} {x : Tide p M}

lemma stable : Stable q U x ↔ ∀ z, Stable q U (x z) :=
  ⟨fun h z k hk => DFunLike.congr_fun (h k hk) z,
    fun h k hk => ext fun z => h z k hk⟩

lemma sph : Sph q x ↔ ∀ z, Sph q (x z) := stable

lemma fixed : Fixed L x ↔ ∀ z, Fixed L (x z) :=
  ⟨fun h z q => stable.mp (h q) z, fun h q => stable.mpr fun z => h z q⟩

lemma centered : Centered x ↔ ∀ z, Centered (x z) :=
  ⟨fun h z g hg => DFunLike.congr_fun (h g hg) z,
    fun h g hg => ext fun z => h z g hg⟩

@[simp] lemma act_batch (b : Batch q) (x : Tide p M) (z) :
    b.act x z = b.act (x z) :=
  b.map (read z) (fun _ _ => rfl) _

@[simp] lemma hec_apply (q : Primes) (x : Tide p M) (z) : Hec q x z = Hec q (x z) :=
  act_batch _ _ _

@[simp] lemma up_apply (q : Primes) (x : Tide p M) (z) : Up q x z = Up q (x z) :=
  act_batch _ _ _

@[simp] lemma lower_apply (q : Primes) (n : ℕ) (x : Tide p M) (z) :
    Lower q n x z = Lower q n (x z) :=
  act_batch _ _ _

lemma new {n : ℕ} : New q n x ↔ ∀ z, New q n (x z) :=
  ⟨fun h z => h.map (read z) (fun _ _ => rfl), fun h =>
    ⟨stable.mpr (fun z => (h z).stable),
      ext fun z => by simpa using (h z).left,
      ext fun z => by simpa using (h z).right⟩⟩
end Wave
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Mirror -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

namespace Mirror

open scoped Matrix

variable {G L : Type} [Group G] [Field L]
variable (c h : G) (t : G → L)

def a (g : G) : L := (t g + t (c*g))/2
def d (g : G) : L := (t g - t (c*g))/2
def hi (g : G) : L := a c t (g*h) - a c t g * a c t h
def lo (g : G) : L := d c t (g*h) - d c t g * d c t h
def test : Prop := hi c h t h ≠ 0 ∧ lo c h t h ≠ 0

def frame (g : G) : Matrix (Fin 2) (Fin 2) L :=
  !![a c t g, hi c h t g / hi c h t h; lo c h t g, d c t g]

lemma peg (good : test c h t) : frame c h t h 0 1 = 1 := div_self good.1

lemma trace (two : (2 : L) ≠ 0) (g) : (frame c h t g).trace = t g := by
  rw [Matrix.trace_fin_two]
  change a c t g + d c t g = _
  unfold a d
  field_simp
  ring

lemma known (two : (2 : L) ≠ 0) (V : G → Matrix (Fin 2) (Fin 2) L)
    (mul : ∀ g k, V (g*k) = V g * V k)
    (tr : ∀ g, t g = (V g).trace)
    (sgn : V c = !![1, 0; 0, -1])
    (one : V h 0 1 = 1)
    (nz : V h 1 0 ≠ 0) :
    test c h t ∧ ∀ g, frame c h t g = V g := by
  have ha g : a c t g = V g 0 0 := by
    simp only [a, tr, mul, sgn, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    field_simp
    ring
  have hd g : d c t g = V g 1 1 := by
    simp only [d, tr, mul, sgn, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    field_simp
    ring
  have hi' g : hi c h t g = V g 0 1 * V h 1 0 := by
    simp [hi, ha, mul, Matrix.mul_apply, Fin.sum_univ_two]
  have lo' g : lo c h t g = V g 1 0 := by
    simp [lo, hd, mul, Matrix.mul_apply, Fin.sum_univ_two, one]
  refine ⟨by simpa [test, hi', lo', one] using nz, fun g => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, ha, hd, hi', lo', one, nz]

variable {M : Type} [AddCommGroup M] [Module L M]
variable (U : G →* End L M) (S : Submodule L M)


structure Glass (χ : G → L) : Prop where
  two : (2 : L) ≠ 0
  bar : c * c = 1
  flip : ∀ g, χ (c*g) = -χ g
  peg : test c h t
  move : ∀ g, ∀ x ∈ S, U g x ∈ S
  rule : ∀ g, ∀ x ∈ S, U g x + χ g • U g⁻¹ x = t g • x

private def p : End L M := (2 : L)⁻¹ • (1 + U c)
private def n : End L M := (2 : L)⁻¹ • (1 - U c)

variable {c h t U S} {χ : G → L}

namespace Glass

private lemma p_mem (hS : ∀ g, ∀ x ∈ S, U g x ∈ S) {x} (hx : x ∈ S) :
    p c U x ∈ S := S.smul_mem _ (S.add_mem hx (hS c _ hx))

private lemma n_mem (hS : ∀ g, ∀ x ∈ S, U g x ∈ S) {x} (hx : x ∈ S) :
    n c U x ∈ S := S.smul_mem _ (S.sub_mem hx (hS c _ hx))

variable (r : Glass c h t U S χ)
include r

private lemma sum (x) : p c U x + n c U x = x := by
  simp only [p, n, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, End.one_apply]
  match_scalars
  · have := r.two
    field_simp
    ring
  · ring

private lemma c_p (x) : U c (p c U x) = p c U x := by
  simp [p, ← End.mul_apply, ← map_mul, r.bar, add_comm]

private lemma c_n (x) : U c (n c U x) = -n c U x := by
  simp only [n, LinearMap.smul_apply, LinearMap.sub_apply, End.one_apply]
  rw [map_smul, map_sub, ← End.mul_apply, ← map_mul, r.bar, map_one, End.one_apply]
  module

private lemma diagonal_p (g) {x} (hx : x ∈ S) (hcx : U c x = x) :
    p c U (U g x) = a c t g • x := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right r.bar
  have e := r.rule (c*g) x hx
  rw [r.flip, mul_inv_rev, hci, map_mul, map_mul, End.mul_apply, End.mul_apply, hcx] at e
  change (2 : L)⁻¹ • (U g x + U c (U g x)) = _
  rw [a, div_eq_mul_inv]
  linear_combination (norm := module)
    (2 : L)⁻¹ • (e + r.rule g x hx)

private lemma diagonal_n (g) {x} (hx : x ∈ S) (hcx : U c x = -x) :
    n c U (U g x) = d c t g • x := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right r.bar
  have e := r.rule (c*g) x hx
  rw [r.flip, mul_inv_rev, hci, map_mul, map_mul, End.mul_apply, End.mul_apply, hcx, map_neg] at e
  change (2 : L)⁻¹ • (U g x - U c (U g x)) = _
  rw [d, div_eq_mul_inv]
  linear_combination (norm := module)
    (2 : L)⁻¹ • (r.rule g x hx - e)

private lemma high (g) {x} (hx : x ∈ S) (hcx : U c x = x) :
    p c U (U g (n c U (U h x))) = hi c h t g • x := by
  have e := r.sum (U h x)
  rw [r.diagonal_p h hx hcx] at e
  rw [eq_sub_of_add_eq' e, map_sub, ← End.mul_apply, ← map_mul, map_smul]
  rw [map_sub, map_smul, r.diagonal_p _ hx hcx, r.diagonal_p _ hx hcx]
  unfold hi
  module

private lemma low (g) {x} (hx : x ∈ S) (hcx : U c x = -x) :
    n c U (U g (p c U (U h x))) = lo c h t g • x := by
  have e := r.sum (U h x)
  rw [r.diagonal_n h hx hcx] at e
  rw [eq_sub_of_add_eq e, map_sub, ← End.mul_apply, ← map_mul, map_smul]
  rw [map_sub, map_smul, r.diagonal_n _ hx hcx, r.diagonal_n _ hx hcx]
  unfold lo
  module

private lemma plus {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B) (hb : ¬S ≤ B) :
    ∃ x ∈ S, x ∉ B ∧ U c x = x := by
  by_contra hf
  have hp (x) (hx : x ∈ S) : p c U x ∈ B := by
    by_contra hno
    exact hf ⟨_, p_mem r.move hx, hno, r.c_p _⟩
  refine hb (fun x hx => ?_)
  rw [← r.sum x]
  refine B.add_mem (hp x hx) ((B.smul_mem_iff r.peg.2).mp ?_)
  rw [← r.low h (n_mem r.move hx) (r.c_n x)]
  exact n_mem hB (hB _ _ (hp _ (r.move _ _ (n_mem r.move hx))))

omit r in
private def cross (x y : M) : (Fin 2 → L) →ₗ[L] M where
  toFun z := z 0 • x + z 1 • y
  map_add' := by intro z z'; simp only [Pi.add_apply]; module
  map_smul' := by intro z z'; simp [mul_smul]

omit r in
private lemma cross_apply (x y : M) (z : Fin 2 → L) :
    cross x y z = z 0 • x + z 1 • y := rfl

private lemma clean {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B)
    {x y} (xb : x ∉ B) (xc : U c x = x) (yb : y ∉ B) (yc : U c y = -y)
    (z : Fin 2 → L) (hz : cross x y z ∈ B) : z = 0 := by
  rw [cross_apply] at hz
  have h1 := B.add_mem hz (hB c _ hz)
  have e : z 0 • x + z 1 • y + U c (z 0 • x + z 1 • y) = (2 : L) • (z 0 • x) := by
    rw [map_add, map_smul, map_smul, xc, yc]
    module
  rw [e, B.smul_mem_iff r.two] at h1
  have e0 : z 0 = 0 := by
    by_contra hn
    exact xb ((B.smul_mem_iff hn).mp h1)
  rw [e0, zero_smul, zero_add] at hz
  ext i
  fin_cases i
  · exact e0
  · by_contra hn
    exact yb ((B.smul_mem_iff hn).mp hz)


lemma copy {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B) (hb : ¬S ≤ B) :
    ∃ e : (Fin 2 → L) →ₗ[L] M,
      (∀ z, e z ∈ S) ∧ (∀ z, e z ∈ B → z = 0) ∧
      (∀ g z, U g (e z) = e (frame c h t g *ᵥ z)) ∧
      (∀ z, U c (e z) = e (!![1, 0; 0, -1] *ᵥ z)) := by
  obtain ⟨x, hx, xb, xc⟩ := r.plus hB hb
  let y := (hi c h t h)⁻¹ • n c U (U h x)
  have hy : y ∈ S := S.smul_mem (hi c h t h)⁻¹ (n_mem r.move (r.move h _ hx))
  have yc : U c y = -y := by unfold y; rw [map_smul, r.c_n, smul_neg]
  have yp (g) : p c U (U g y) = (hi c h t g / hi c h t h) • x := by
    unfold y
    rw [map_smul, map_smul, r.high _ hx xc]
    module
  have yp' : p c U (U h y) = x := by rw [yp, div_self r.peg.1, one_smul]
  have yb : y ∉ B := by
    intro hn
    exact xb (yp' ▸ p_mem hB (hB h y hn))
  have xn (g) : n c U (U g x) = lo c h t g • y := by
    conv => lhs; rw [← yp']
    exact r.low _ hy yc

  refine ⟨cross x y, (fun z => S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)),
    r.clean hB xb xc yb yc, ?_, ?_⟩
  · intro g z
    rw [cross_apply, map_add, map_smul, map_smul, cross_apply]
    rw [← r.sum (U g x), ← r.sum (U g y)]
    rw [r.diagonal_p g hx xc, r.diagonal_n g hy yc, xn, yp]
    simp [Matrix.mulVec, frame, dotProduct, Fin.sum_univ_two]
    module
  · intro z
    rw [cross_apply, map_add, map_smul, map_smul, cross_apply, xc, yc]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit r in
lemma square_entry (A : Matrix (Fin 2) (Fin 2) L) :
    (A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) L) - A)) 0 0 = A.det := by
  simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

lemma shapes (hne : S ≠ ⊥) :
    frame c h t 1 = 1 ∧
    (∀ g k, frame c h t (g*k) = frame c h t g * frame c h t k) ∧
    frame c h t c = !![1, 0; 0, -1] ∧
    ∀ g, (frame c h t g).det = χ g := by
  obtain ⟨e, heS, hej, he, hec⟩ := r.copy (B := ⊥) (by simp) (mt le_bot_iff.mp hne)
  have inj := (injective_iff_map_eq_zero e).mpr hej
  have one : frame c h t 1 = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [← he, map_one, End.one_apply, Matrix.one_mulVec]
  have mul g k : frame c h t (g*k) = frame c h t g * frame c h t k := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [← he, map_mul, End.mul_apply, he k, he g, Matrix.mulVec_mulVec]
  refine ⟨one, mul, Matrix.ext_of_mulVec_single (fun i =>
    inj ((he c _).symm.trans (hec _))), fun g => ?_⟩
  have adj : frame c h t g + χ g • frame c h t g⁻¹ = t g • 1 := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [map_add, map_smul, map_smul, ← he, ← he]
    exact r.rule _ _ (heS _)
  rw [← square_entry, trace c h t r.two, ← eq_sub_of_add_eq' adj]
  rw [Matrix.mul_smul, ← mul, mul_inv_cancel, one]
  simp
end Glass
end Mirror
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Portrait -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

open scoped Matrix

variable {p : Primes}

abbrev chi (p : Primes) : GQ →* ℤ_[p] := (Units.coeHom _).comp (cycl p)
abbrev qi (p : Primes) : GQ →* QL p := (ink p).toMonoidHom.comp (chi p)

lemma two_ne_zero_mod (p : Primes) (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  have : ¬(p : ℕ) ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp this

lemma two_reduces (p : Primes) : Reduces (2 : QL p) 2 := by
  simpa using Reduces.natCast (p := p) 2

namespace Mirror
variable (r : Anchor p)

lemma res_known :
    test conjInf r.h r.bar.tr ∧
    ∀ g, frame conjInf r.h r.bar.tr g = r.bar.rho g :=
  known _ _ _ (two_ne_zero_mod _ r.three_le) r.bar.rho (map_mul _) (fun _ => rfl)
    r.sigma r.upper r.lower

lemma char_known (V : Packet r) :
    test conjInf r.h V.tr ∧ ∀ g, frame conjInf r.h V.tr g = V.rho g :=
  known _ _ _ two_ne_zero V.rho (map_mul _) (fun _ => rfl) V.sigma V.upper V.lower

lemma continuous_frame (t : GQ → QL p) (ht : Continuous t) :
    Continuous (frame conjInf r.h t) := by
  let c := conjInf
  have ha : Continuous (a c t) :=
    (ht.add (ht.comp (continuous_const.mul continuous_id))).div_const 2
  have hd : Continuous (d c t) :=
    (ht.sub (ht.comp (continuous_const.mul continuous_id))).div_const 2
  have hh : Continuous (hi c r.h t) :=
    (ha.comp (continuous_id.mul continuous_const)).sub (ha.mul continuous_const)
  have hl : Continuous (lo c r.h t) :=
    (hd.comp (continuous_id.mul continuous_const)).sub (hd.mul continuous_const)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hh.div_const _
  · exact hl
  · exact hd

lemma reduction_frame (t : GQ → QL p) (ht : ∀ g, Reduces (t g) (r.bar.tr g)) :
    test conjInf r.h t ∧
    ∀ g, MatRed (frame conjInf r.h t g) (r.bar.rho g) := by
  let c := conjInf
  have ha g : Reduces (a c t g) (a c r.bar.tr g) :=
    ((ht g).add (ht _)).div (two_reduces p) (two_ne_zero_mod _ r.three_le)
  have hd g : Reduces (d c t g) (d c r.bar.tr g) :=
    ((ht g).sub (ht _)).div (two_reduces p) (two_ne_zero_mod _ r.three_le)
  have hh g : Reduces (hi c r.h t g) (hi c r.h r.bar.tr g) :=
    (ha _).sub ((ha _).mul (ha _))
  have hl g : Reduces (lo c r.h t g) (lo c r.h r.bar.tr g) :=
    (hd _).sub ((hd _).mul (hd _))
  obtain ⟨⟨ih,il⟩, e⟩ := res_known r

  refine ⟨⟨(hh _).ne ih,(hl _).ne il⟩, fun g => ?_⟩
  rw [← e]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha g
  · exact (hh g).div (hh _) ih
  · exact hl g
  · exact hd g

lemma qi_flip (r : Anchor p) (g : GQ) : qi p (conjInf * g) = -qi p g := by
  have es : chi p conjInf * chi p conjInf = 1 := by
    rw [← map_mul, ← sq, conjInf_sq, map_one]
  have h : chi p conjInf = -1 := by
    apply sub_eq_zero.mp
    have hz : (chi p conjInf - 1) * (chi p conjInf - -1) = 0 := by
      linear_combination es
    refine (mul_eq_zero.mp hz).resolve_left (fun hw => ?_)
    have hz : (r.bar.rho conjInf).det = PadicInt.toZMod (chi p conjInf) := r.bar.det _
    rw [sub_eq_zero.mp hw, map_one, r.sigma] at hz
    simp at hz
    apply two_ne_zero_mod p r.three_le
    linear_combination -hz
  rw [map_mul]
  change ink p (chi p conjInf) * _ = _
  rw [h, map_neg, map_one, neg_one_mul]

variable {M : Type} [AddCommGroup M] [Module (QL p) M]
  (U : GQ →* End (QL p) M)

lemma portrait (t : GQ → QL p) (ct : Continuous t)
    (rt : ∀ g, Reduces (t g) (r.bar.tr g))
    (S : Submodule (QL p) M) (m : ∀ g, ∀ x ∈ S, U g x ∈ S)
    (e : ∀ g, ∀ x ∈ S, U g x + qi p g • U g⁻¹ x = t g • x)
    (nz : S ≠ ⊥) :
    ∃ V : Packet r, V.tr = t := by
  obtain ⟨good, red⟩ := reduction_frame r t rt
  have glass : Glass conjInf r.h t U S (qi p) :=
    ⟨two_ne_zero, by rw [← sq, conjInf_sq], qi_flip r, good, m, e⟩
  obtain ⟨one, mul, bar, det⟩ := glass.shapes nz
  exact ⟨{ rho := ⟨⟨_,one⟩,mul⟩
           continuous := continuous_frame r t ct
           det := det
           reduction := red
           sigma := bar
           upper := peg _ _ _ good },
    funext (trace _ _ _ two_ne_zero)⟩

lemma replicate (V : Packet r)
    (S : Submodule (QL p) M) (m : ∀ g, ∀ x ∈ S, U g x ∈ S)
    (e : ∀ g, ∀ x ∈ S, U g x + qi p g • U g⁻¹ x = V.tr g • x)
    (B : Submodule (QL p) M) (b : ∀ g, ∀ x ∈ B, U g x ∈ B)
    (h : ¬S ≤ B) :
    ∃ f : (Fin 2 → QL p) →ₗ[QL p] M, (∀ v, f v ∈ S) ∧
      (∀ v, f v ∈ B → v = 0) ∧ Function.Injective f ∧
      ∀ g v, U g (f v) = f (V.rho g *ᵥ v) := by
  obtain ⟨good, eq⟩ := char_known r V
  have glass : Glass conjInf r.h V.tr U S (qi p) :=
    ⟨two_ne_zero, by rw [← sq, conjInf_sq], qi_flip r, good, m, e⟩
  obtain ⟨f, mem, inj, move, -⟩ := glass.copy b h
  exact ⟨f, mem, inj, (injective_iff_map_eq_zero f).mpr (fun v hv => inj v (hv ▸ B.zero_mem)),
    fun g v => by rw [move, eq]⟩
end Mirror
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Pulse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
  (U : G →* End R M) (χ : G →* R)

def pulse (g : G) : End R M := U g + χ g • U g⁻¹

lemma pulse_apply (g : G) (x : M) : pulse U χ g x = U g x + χ g • U g⁻¹ x := rfl

lemma pulse_one : pulse U χ 1 = 1 + 1 := by simp [pulse]

lemma pulse_commutes {f : End R M} (hf : ∀ g, Commute f (U g)) (g) :
    Commute f (pulse U χ g) :=
  (hf g).add_right ((hf _).smul_right _)


def Ringing : Prop := ∀ g k, Commute (pulse U χ g) (U k)


def Awake : Prop := ∀ x, (∀ g k, U g (U k x) = U k (U g x)) → x = 0

variable {U χ}

lemma Ringing.comm (h : Ringing U χ) (g k) : Commute (pulse U χ g) (pulse U χ k) :=
  pulse_commutes _ _ (h g) _

lemma Ringing.move (h : Ringing U χ) (g k) (x) :
    pulse U χ g (U k x) = U k (pulse U χ g x) := DFunLike.congr_fun (h _ _).eq x

lemma Ringing.mul (h : Ringing U χ) (g k) :
    pulse U χ g * pulse U χ k = pulse U χ (g*k) + χ k • pulse U χ (g*k⁻¹) := by
  rw [pulse, add_mul, smul_mul_assoc, ← (h k g⁻¹).eq]
  have e : χ k * χ (g*k⁻¹) = χ g := by
    rw [map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simp only [pulse, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, e]
  simp only [map_mul, mul_inv_rev, inv_inv]
  module


lemma Ringing.fixed (h : Ringing U χ) (ha : Awake U) {x : M} {s : G}
    (hx : ∀ g, pulse U χ (s*g) x = pulse U χ g x) :
    U s x = x := by
  let N := U s - 1
  have H₀ (y : M) (hy : ∀ g, pulse U χ (s*g) y = pulse U χ g y)
      (g : G) : N (U g y) = χ g • U g⁻¹ (N y) := by
    have e := hy 1
    rw [mul_one, pulse_apply, pulse_one] at e
    change _ = y + y at e
    have d : N y = y - χ s • U s⁻¹ y := by
      change U s y - y = _
      linear_combination (norm := module) e
    rw [d, map_sub, map_smul]
    have e' := hy g
    rw [pulse_apply, pulse_apply, mul_inv_rev, map_mul, map_mul, map_mul,
      End.mul_apply, End.mul_apply] at e'
    change U s (U g y) - U g y = _
    linear_combination (norm := module) e'

  refine sub_eq_zero.mp (ha (N x) fun g k => ?_)
  have Hk : ∀ r, pulse U χ (s*r) (U k⁻¹ x) = pulse U χ r (U k⁻¹ x) := by
    intro; rw [h.move, h.move, hx]
  refine (((Group.isUnit (g⁻¹ * k⁻¹)).map χ).smul_left_cancel).mp ?_
  have e := H₀ x hx (g⁻¹*k⁻¹)
  rw [map_mul, End.mul_apply, H₀ _ Hk, H₀ x hx, map_smul,
    smul_smul, ← map_mul, mul_inv_rev, inv_inv, inv_inv, map_mul (f := U)] at e
  exact e


lemma Ringing.scalar (h : Ringing U χ) (ha : Awake U) {x : M} {f : G} {a : R}
    (hx : ∀ g, U f (U g x) = a • U g x) :
    (a^2 - χ f) • x = 0 := by
  have H₀ (g) (y) (hy : ∀ k, U f (U k y) = a • U k y) :
      a • pulse U χ (f*g) y - χ f • pulse U χ g y =
      (a^2 - χ f) • U g y := by
    have e : y = a • U f⁻¹ y := by
      rw [← hy, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    simp only [pulse_apply, map_mul, mul_inv_rev, End.mul_apply, hy]
    have e' := congrArg (U g⁻¹) e
    rw [map_smul] at e'
    linear_combination (norm := module) (-(χ f * χ g)) • e'
  refine ha _ (fun g k => ?_)
  have hy : ∀ l, U f (U l (U k x)) = a • U l (U k x) := by
    intro l
    rw [← End.mul_apply (U l), ← map_mul, hx]
  rw [map_smul, map_smul, ← H₀ _ _ hy, h.move, h.move]
  rw [map_smul (U g), ← H₀ _ _ hx, map_sub, map_smul, map_smul]

lemma awake_of_commutator (g k : G) {w : G}
    (hw : w = g * k * g⁻¹ * k⁻¹) (hc : χ w = 1)
    (hv : ∀ x, pulse U χ w x = x + x → x = 0) : Awake U := by
  intro x hx
  have e : U w x = x := by
    rw [hw]
    simp only [map_mul, End.mul_apply]
    rw [hx g⁻¹ k⁻¹, ← End.mul_apply (U k), ← map_mul,
      mul_inv_cancel, map_one, End.one_apply]
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have e' : U w⁻¹ x = x := by
    nth_rw 1 [← e]
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  apply hv
  rw [pulse_apply, e, e', hc, one_smul]
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Buoy -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open scoped Matrix
namespace Bay

variable {p : Primes} (b : Bay p)

def current : GQ →* End ℤ_[p] b.H :=
  DistribMulAction.toModuleEnd _ _

@[simp] lemma current_apply (g : GQ) (x : b.H) : b.current g x = g • x := rfl

abbrev tr : GQ → End ℤ_[p] b.H := pulse b.current (chi p)

lemma tr_apply (g : GQ) (x : b.H) :
    b.tr g x = g • x + chi p g • g⁻¹ • x := rfl

lemma tr_ga (g : GQ) (a : GA) (x : b.H) :
    b.tr g (a • x) = a • b.tr g x := by
  rw [tr_apply, tr_apply, smul_add, smul_comm g a, smul_comm g⁻¹ a, smul_comm a (chi p g)]

abbrev sea := Tide p b.H

def lap (g : GQ) : End (QL p) b.sea :=
  Wave.act _ (b.tr g)

@[simp] lemma lap_sample (g : GQ) (x : b.sea) (z) :
    b.lap g x z = b.tr g (x z) := rfl

lemma lap_apply (g : GQ) (x : b.sea) :
    b.lap g x = g • x + chi p g • g⁻¹ • x := rfl

lemma lap_apply' (g : GQ) (x : b.sea) :
    b.lap g x = g • x + qi p g • g⁻¹ • x := by
  rw [lap_apply]
  exact congrArg _ (Wave.ink_smul _ _).symm

lemma lap_ga (g : GQ) (a : GA) (x : b.sea) :
    b.lap g (a • x) = a • b.lap g x :=
  Wave.ext fun _ => b.tr_ga _ _ _

lemma centered (x : b.sea) : Centered x :=
  Wave.centered.mpr fun _ => SymH.centered _


def glows (a : GQ → QL p) : Submodule (QL p) b.sea where
        carrier := {x | ∀ g, b.lap g x = a g • x}
        zero_mem' := fun _ => by rw [map_zero, smul_zero]
  /- -/ add_mem' h k _ := by rw [map_add, smul_add, h, k]
        smul_mem' _ _ h _ := by rw [map_smul, h, smul_comm]

abbrev deck (V : b.packets) := b.glows V.tr

def Eigen (V : b.packets) (x : b.sea) : Prop := ∀ g : GQ, b.lap g x = V.tr g • x

abbrev pier (L : Level) := fixedSpace ℤ_[p] b.H L


def Occurs (S : Submodule ℤ_[p] b.H) (V : b.packets) : Prop :=
  ∃ x ∈ Wave.overSub (QL p) S, x ≠ 0 ∧ b.Eigen V x

abbrev Hears (L : Level) := b.Occurs (b.pier L)


structure Post (S : Submodule ℤ_[p] b.H) : Prop where
  level : ∃ L : Level, L.Good ∧ S ≤ b.pier L
  closed (g) : ∀ x ∈ S, b.tr g x ∈ S

lemma post_pier {L : Level} (g : L.Good) : b.Post (b.pier L) :=
  ⟨⟨_,g,le_rfl⟩, fun k _ h => Fixed.map h _ (b.tr_ga k)⟩

lemma post_of_gq {S : Submodule ℤ_[p] b.H} {L : Level} (g : L.Good) (l : S ≤ b.pier L)
    (m : ∀ u : GQ, ∀ x ∈ S, u • x ∈ S) : b.Post S :=
  ⟨⟨_,g,l⟩, fun _ _ h => S.add_mem (m _ _ h) (S.smul_mem _ (m _ _ h))⟩

variable {b} {V : b.packets} {S S' : Submodule ℤ_[p] b.H} {L : Level} {x y : b.sea}

@[simp] lemma mem_deck : x ∈ b.deck V ↔ b.Eigen V x := Iff.rfl

lemma pier_over : x ∈ Wave.overSub (QL p) (b.pier L) ↔ Fixed L x := Wave.fixed.symm

lemma hears_iff : b.Hears L V ↔ ∃ x, Fixed L x ∧ x ≠ 0 ∧ b.Eigen V x := by
  simp only [Hears, Occurs, pier_over]

lemma Occurs.mono (h : b.Occurs S V) (l : S ≤ S') : b.Occurs S' V :=
  have ⟨x,hx,hn,he⟩ := h
  ⟨x, Wave.over_mono l hx, hn, he⟩

lemma Eigen.zero : b.Eigen V 0 := (b.deck V).zero_mem

lemma Eigen.add (hx : b.Eigen V x) (hy : b.Eigen V y) : b.Eigen V (x+y) :=
  (b.deck V).add_mem hx hy

lemma Eigen.sub (hx : b.Eigen V x) (hy : b.Eigen V y) : b.Eigen V (x-y) :=
  (b.deck V).sub_mem hx hy

lemma Eigen.smul (hx : b.Eigen V x) (a : QL p) : b.Eigen V (a • x) :=
  (b.deck V).smul_mem _ hx

lemma Eigen.ga (hx : b.Eigen V x) (a : GA) : b.Eigen V (a • x) :=
  fun _ => by rw [lap_ga, hx, smul_comm]


lemma copy (S : Submodule (QL p) b.sea)
    (m : ∀ g : GQ, ∀ x ∈ S, g • x ∈ S)
    (e : ∀ x ∈ S, b.Eigen V x) (n : S ≠ ⊥) :
    ∃ f : (Fin 2 → QL p) →ₗ[QL p] b.sea, (∀ v, f v ∈ S) ∧ Function.Injective f ∧
      ∀ g v, g • f v = f (V.rho g *ᵥ v) := by
  obtain ⟨f,mem,-,inj,act⟩ := Mirror.replicate b.anchor (DistribMulAction.toModuleEnd _ _)
    V S m (fun g x hx => (b.lap_apply' g x).symm.trans (e x hx g))
    ⊥ (fun g x hx => by rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _)
    (mt le_bot_iff.mp n)
  exact ⟨f,mem,inj,act⟩
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

