import Conjectures.Goldbach.FctBalanced.Compare

/-
SPDX-License-Identifier: Apache-2.0
A degree-twelve factor of the Gaussian cover. Its four marked directions
are rational in the squared coordinate. Products count roots with multiplicity.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal.Cyclic
open Finset

abbrev Index := Fin 12

variable {K : Type*} [Field K]

def A (a : K) := a^2 - 2*a + 2
def B (a : K) := 4*a^3 - 27*A a
def M (a : K) := a^2 - 2*a + 3
def L (a : K) := a^2 - 4*a + 6
def C (a : K) := a^3 - 27*A a
def Z (a : K) := L a * C a
def mark (i a e : K) := i * (A a - (a-1)*e)

lemma A_sq (a : K) : A a = (a-1)^2 + 1 := by unfold A; ring
lemma M_sq (a : K) : M a = (a-1)^2 + 2 := by unfold M; ring

lemma pythagoras (a : K) : M a * Z a ^ 2 + A a * B a ^ 3 = a ^ 12 := by
  unfold M Z L C B A
  ring

variable {i e a Y : K}

lemma recip (he : e^2 = M a) :
    (A a - (a-1)*e)*(A a + (a-1)*e) = 1 := by
  rw [mul_comm,← sq_sub_sq,mul_pow,he,A_sq,M_sq]
  ring

lemma mark_relation (hi : i^2 = -1) (he : e^2 = M a) :
    mark i a e ^2 - 1 = 2*i*A a*mark i a e := by
  unfold mark
  linear_combination recip he - ((A a - (a-1)*e)*(A a + (a-1)*e))*hi

lemma mark_ne (hi : i^2 = -1) (he : e^2 = M a) : mark i a e ≠ 0 := by
  intro h
  have hh := mark_relation hi he
  rw [h] at hh
  norm_num at hh

structure Point (Y a e : K) : Prop where
  rel : A a * B a ^ 3 = Y * a ^ 12
  aux : e^2 = M a
  nz : a ≠ 0

lemma Point.square (h : Point Y a e) : (e*Z a)^2 = (1-Y)*a^12 := by
  rw [mul_pow,h.aux]
  linear_combination pythagoras a - h.rel

lemma Point.ne (h : Point Y a e) (hy : Y ≠ 0) : A a ≠ 0 ∧ B a ≠ 0 := by
  have hh : A a * B a ^ 3 ≠ 0 := h.rel.symm ▸ mul_ne_zero hy (pow_ne_zero _ h.nz)
  exact ⟨left_ne_zero_of_mul hh,fun he => hh (by simp [he])⟩

structure Family (Y : K) (a e : Index → K) : Prop where
  pt : ∀ j, Point Y (a j) (e j)
  constant : Y * ∏ j, a j = 2^4*3^9
  prodA : ∏ j, A (a j) = 2^12
  plus : Y * ∏ j, (1-a j) = Y - A 1 * B 1 ^ 3
  minus : Y * ∏ j, (-1-a j) = Y - A (-1) * B (-1) ^ 3

variable {F : Type*} [Field F]

lemma Point.map (σ : K →+* F) (h : Point Y a e) : Point (σ Y) (σ a) (σ e) := by
  refine ⟨?_,?_,(map_ne_zero σ).mpr h.nz⟩
  · simpa [A,B,map_ofNat] using congrArg σ h.rel
  simpa [M,map_ofNat] using congrArg σ h.aux

lemma map_mark (σ : K →+* F) (i a e : K) :
    σ (mark i a e) = mark (σ i) (σ a) (σ e) := by simp [mark,A,map_ofNat]

lemma Family.map {a e : Index → K} (σ : K →+* F) (h : Family Y a e) :
    Family (σ Y) (fun j => σ (a j)) (fun j => σ (e j)) := by
  refine ⟨fun j => (h.pt j).map σ,?_,?_,?_,?_⟩
  · simpa [map_ofNat] using congrArg σ h.constant
  · simpa [A,map_ofNat] using congrArg σ h.prodA
  · simpa [A,B,map_ofNat] using congrArg σ h.plus
  simpa [A,B,map_ofNat] using congrArg σ h.minus

private lemma enumerate (m : Multiset K) {n : ℕ} (hc : m.card = n) :
    ∃ a : Fin n → K, ∀ z, ∏ j, (z-a j) = (m.map (z-·)).prod := by
  classical
  have he : m.toList.length = n := by simp [hc]
  subst n
  refine ⟨fun j => m.toList.get (Fin.cast he.symm j),?_⟩
  intro z
  rw [← Fin.prod_ofFn]
  have h (l : List K) {n : ℕ} (h : l.length = n) :
      List.ofFn (fun j => z-l.get (Fin.cast h.symm j)) = l.map (z-·) := by
    subst n
    simp
  rw [h _ he]
  simp [← Multiset.prod_coe,← Multiset.map_coe]

open Polynomial in
private lemma choose_a [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) :
    ∃ a : Index → K, ∀ z, Y * ∏ j, (z-a j) = Y*z^12 - A z * B z ^ 3 := by
  let P : K[X] := X^2 - 2*X + 2
  let Q : K[X] := 4*X^3 - 27*P
  let G : K[X] := Polynomial.C Y⁻¹ * P * Q^3
  have hG : G.natDegree ≤ 11 := by
    unfold G Q P
    compute_degree!
  let f : K[X] := X^12 - G
  have hf : f.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show G.natDegree < 12 by omega)))
  have hd : f.natDegree = 12 := by
    rw [show f = X^12 - G from rfl,natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hs := IsAlgClosed.splits f
  obtain ⟨a,ha⟩ := enumerate f.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨a,fun z => ?_⟩
  rw [ha,← hs.eval_eq_prod_roots_of_monic hf]
  simp [f,G,Q,P,A,B]
  field_simp

lemma family [CharZero K] [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) (hi : i^2 = -1) :
    ∃ a e : Index → K, Family Y a e := by
  obtain ⟨a,ha⟩ := choose_a Y hy
  choose e he using fun j => IsAlgClosed.exists_pow_nat_eq (M (a j)) (by decide : 0 < 2)
  refine ⟨a,e,?_,?_,?_,?_,?_⟩
  · intro j
    have h := ha (a j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),mul_zero] at h
    exact ⟨(sub_eq_zero.mp h.symm).symm,he j,fun hn => by norm_num [hn,A,B] at h⟩
  · have h := ha 0
    norm_num [Finset.prod_neg,Index,A,B] at h ⊢
    exact h
  · have hm : A (1+i) = 0 := by rw [A_sq]; simp [hi]
    have hn : A (1-i) = 0 := by rw [A_sq]; simp [hi]
    have hp (z : K) (hz : A z = 0) : ∏ j, (z-a j) = z^12 := by
      apply mul_left_cancel₀ hy
      simpa [hz] using ha z
    have hA (j) : A (a j) = (1+i-a j)*(1-i-a j) := by
      unfold A
      linear_combination hi
    simp_rw [hA]
    rw [Finset.prod_mul_distrib,hp _ hm,hp _ hn,← mul_pow,show (1+i)*(1-i) = 2 by
      linear_combination -hi]
  · simpa using ha 1
  simpa [show (-1:K)^12=1 by norm_num] using ha (-1)

end SquareProfile
end
