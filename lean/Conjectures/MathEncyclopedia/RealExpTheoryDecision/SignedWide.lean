import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedPair

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedExtend.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}

def append {α : Type} (x : Fin n → α) (z : α) : Fin (n+1) → α := Fin.snoc x z

@[simp] theorem append_old {α : Type} (x : Fin n → α) (z : α) (i : Fin n) :
    append x z i.castSucc = x i := by simp [append]
@[simp] theorem append_last {α : Type} (x : Fin n → α) (z : α) :
    append x z (Fin.last n) = z := by simp [append]

def baseVec {α : Type} (y : Fin (n+1) → α) : Fin n → α := y ∘ Fin.castSucc

@[simp] theorem baseVec_append {α : Type} (x : Fin n → α) (z : α) :
    baseVec (append x z) = x := funext fun _ => append_old _ _ _

def plusOne (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  ((Equiv.refl _).sumCongr (Equiv.ofUnique _ _)).trans finSumFinEquiv

@[simp] theorem plusOne_left (i : Fin n) : plusOne n (.inl i) = i.castSucc := by
  simp [plusOne]; rfl
@[simp] theorem plusOne_right (u : Unit) : plusOne n (.inr u) = Fin.last n := by
  cases u; rfl

theorem slots_append (s : Fin n → Bool) : slots (append s false) = slots s := by
  unfold slots
  symm
  apply Finset.card_bij (fun i _ => i.castSucc)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.castSucc_injective _ h
  · intro j hj
    have hj := (Finset.mem_filter.mp hj).2
    cases j using Fin.lastCases with
    | last => simp at hj
    | cast j => exact ⟨j, by simpa using hj, rfl⟩

def off (s : Fin n → Bool) (j : Fin n) := Function.update s j false

theorem slots_off (s : Fin n → Bool) (j : Fin n) (hj : s j = true) :
    slots (off s j) < slots s := by
  unfold slots
  apply Finset.card_lt_card
  constructor
  · intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    by_cases h : i = j
    · subst i; simp [off] at hi
    simpa [off,h] using hi
  · intro he
    have := he (show j ∈ Finset.univ.filter (fun i => s i = true) by simp [hj])
    have := (Finset.mem_filter.mp this).2
    simp [off] at this

def raise : Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i.castSucc)) (fun i => X (.inr i.castSucc)))

@[simp] theorem raise_X (i : Fin n) :
    raise (M := M) (X (.inl i)) = X (.inl i.castSucc) := by simp [raise]
@[simp] theorem raise_Y (i : Fin n) :
    raise (M := M) (X (.inr i)) = X (.inr i.castSucc) := by simp [raise]
@[simp] theorem raise_C (a : M) : raise (n := n) (C a) = C a := by simp [raise]

theorem clean_raise (s : Fin n → Bool) {p : Poly M n} (hp : Clean s p) :
    Clean (append s false) (raise p) := by
  have h (q : Poly M n) : prune (append s false) (raise q) = raise (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i => cases h : s i <;> simp [hp,h]
  rw [Clean,h,show prune s p = p from hp]

variable (f : M →+* K) (d : K → K)

theorem grad_mul (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p*q) x j = grad f d p x j * ev f d q x + ev f d p x * grad f d q x j := by
  simp [grad, ev]
  ring

theorem grad_add (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p+q) x j = grad f d p x j + grad f d q x j := by
  simp [grad, ev]
  ring

theorem grad_sub (p q : Poly M n) (x : Fin n → K) (j : Fin n) :
    grad f d (p-q) x j = grad f d p x j - grad f d q x j := by
  simp [grad, ev]
  ring

@[simp] theorem grad_C (a : M) (x : Fin n → K) (j : Fin n) :
    grad f d (C a) x j = 0 := by simp [grad,ev]

@[simp] theorem grad_X (i : Fin n) (x : Fin n → K) (j : Fin n) :
    grad f d (X (.inl i)) x j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [grad,ev,h,Ne.symm,eq_comm]

@[simp] theorem grad_Y (i : Fin n) (x : Fin n → K) (j : Fin n) :
    grad f d (X (.inr i)) x j = if i = j then d (x j) else 0 := by
  by_cases h : i = j <;> simp [grad,ev,h,Ne.symm,eq_comm]

theorem ev_raise (p : Poly M n) (y : Fin (n+1) → K) :
    ev f d (raise p) y = ev f d p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add p q hp hq => simp only [map_add,ev,eval₂_add] at *; rw [hp,hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul,raise_X,raise_Y,ev,eval₂_mul] at * <;>
      rw [hp] <;> simp [graph,baseVec]

theorem grad_raise (p : Poly M n) (y : Fin (n+1) → K) (j : Fin n) :
    grad f d (raise p) y j.castSucc = grad f d p (baseVec y) j := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,grad_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,grad_mul,hp,ev_raise,ev_raise]
    cases i <;> simp [baseVec]

theorem grad_raise_last (p : Poly M n) (y : Fin (n+1) → K) :
    grad f d (raise p) y (Fin.last n) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [grad_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,hp]
    cases i <;> simp

end TarskiDC.Reg.Signed
end
end

-- SignedRecip.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix
variable {M K : Type} [Field M] [Field K] {n : ℕ}
variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n) (q : Poly M n)

def recipEq : Poly M (n+1) := X (.inl (Fin.last n)) * raise q - C 1
def recip : Fin (n+1) → Poly M (n+1) := append (fun i => raise (P i)) (recipEq q)
def recipVec (x : Fin n → K) : Fin (n+1) → K := append x (ev f d q x)⁻¹

@[simp] theorem recip_old (i : Fin n) : recip P q i.castSucc = raise (P i) := append_old _ _ _
@[simp] theorem recip_last : recip P q (Fin.last n) = recipEq q := append_last _ _

theorem ev_recipEq (y : Fin (n+1) → K) :
    ev f d (recipEq q) y = y (Fin.last n) * ev f d q (baseVec y) - 1 := by
  rw [← ev_raise]
  simp [recipEq,ev,graph]

theorem recip_clean {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hq : Clean s q) :
    ∀ i, Clean (append s false) (recip P q i) := by
  intro i
  cases i using Fin.lastCases with
  | cast i => rw [recip_old]; exact clean_raise s (hP i)
  | last =>
    rw [recip_last,Clean,recipEq,map_sub,map_mul,prune_X,prune_C,
      show prune (append s false) (raise q) = raise q from clean_raise s hq]

theorem recip_update (p : Poly M n) :
    Function.update (recip P q) k.castSucc (raise p) = recip (Function.update P k p) q := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last k).symm]
  | cast i =>
    by_cases h : i = k
    · subst i; simp
    · simp [h]

theorem recip_coord (hk : P k = X (.inl k)) : recip P q k.castSucc = X (.inl k.castSucc) := by
  simp [hk]

theorem det_recip (y : Fin (n+1) → K) :
    (jac f d (recip P q) y).det = (jac f d P (baseVec y)).det * ev f d q (baseVec y) := by
  let G : Matrix Unit (Fin n) K := Matrix.of fun _ i => grad f d (recipEq q) y i.castSucc
  let R : Matrix Unit Unit K := Matrix.of fun _ _ => ev f d q (baseVec y)
  have hdet : R.det = ev f d q (baseVec y) := by rw [Matrix.det_unique]; rfl
  have h : (jac f d (recip P q) y).submatrix (plusOne n) (plusOne n) =
      Matrix.fromBlocks (jac f d P (baseVec y)) 0 G R := by
    ext i j
    cases i <;> cases j <;> simp [jac,G,R,grad_raise,grad_raise_last]
    simp [recipEq,grad_sub,grad_mul,grad_raise_last,ev_raise]
    simp [grad,ev]
  rw [← Matrix.det_submatrix_equiv_self (plusOne n),h,Matrix.det_fromBlocks_zero₁₂,hdet]

theorem D_recip (p : Poly M n) (y : Fin (n+1) → K) :
    ev f d (D (recip P q) k.castSucc (raise p)) y =
      ev f d (D P k p) (baseVec y) * ev f d q (baseVec y) := by
  rw [D,D,recip_update,ev_detPoly,det_recip,ev_detPoly]

theorem recip_zeros {x : Fin n → K} (hp : ∀ i, ev f d (P i) x = 0)
    (hq : ev f d q x ≠ 0) : ∀ i, ev f d (recip P q i) (recipVec f d q x) = 0 := by
  intro i
  cases i using Fin.lastCases with
  | cast i => simp [recipVec,ev_raise,hp]
  | last => simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]

theorem recip_curve {x : Fin n → K} (hx : x ∈ curve f d P k)
    (hq : ev f d q x ≠ 0) : recipVec f d q x ∈ curve f d (recip P q) k.castSucc := by
  intro i hi
  cases i using Fin.lastCases with
  | cast i =>
    have hi' : i ≠ k := fun h => hi (congrArg Fin.castSucc h)
    simp [recipVec,ev_raise,hx i hi']
  | last => simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]

theorem of_recip_curve {y : Fin (n+1) → K} (hy : y ∈ curve f d (recip P q) k.castSucc) :
    baseVec y ∈ curve f d P k ∧ ev f d q (baseVec y) ≠ 0 := by
  constructor
  · intro i hi
    have h := hy i.castSucc (by simpa using hi)
    simpa [ev_raise] using h
  · have h := hy (Fin.last n) (Fin.castSucc_ne_last k).symm
    rw [recip_last,ev_recipEq,sub_eq_zero] at h
    exact right_ne_zero_of_mul_eq_one h

theorem recip_regular {s : Fin n → Bool} {x : Fin n → K} (hx : RegularOn f d s x)
    (hclean : Clean s q) (hq : ev f d q x ≠ 0) :
    RegularOn f d (append s false) (recipVec f d q x) := by
  obtain ⟨P,hP,hz,hr⟩ := hx
  refine ⟨recip P q,recip_clean _ _ hP hclean,recip_zeros _ _ _ _ hz hq,?_⟩
  rw [det_recip,recipVec,baseVec_append]
  exact mul_ne_zero hr hq

end TarskiDC.Reg.Signed
end
end

-- SignedGuards.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n) (q g : Poly M n)

def guarded : Fin (n+2) → Poly M (n+2) :=
  recip (recip P q) (raise (detPoly P ^ 2))

def guardedVec (x : Fin n → K) :=
  recipVec f d (raise (detPoly P ^ 2)) (recipVec f d q x)

def twice (i : Fin n) : Fin (n+2) := i.castSucc.castSucc

theorem guarded_coord (hk : P k = X (.inl k)) :
    guarded P q (twice k) = X (.inl (twice k)) := by
  simp [guarded,twice,hk]

theorem guarded_clean {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hq : Clean s q) :
    ∀ i, Clean (append (append s false) false) (guarded P q i) := by
  apply recip_clean _ _ (recip_clean _ _ hP hq)
  apply clean_raise
  rw [Clean,map_pow,show prune s (detPoly P) = _ from clean_det s hP]

theorem ev_sq_det (x : Fin n → K) :
    ev f d (detPoly P ^ 2) x = (jac f d P x).det ^ 2 := by
  rw [← ev_detPoly]
  simp [ev]

theorem guarded_curve {x : Fin n → K} (hx : x ∈ curve f d P k)
    (hq : ev f d q x ≠ 0) (hr : (jac f d P x).det ≠ 0) :
    guardedVec f d P q x ∈ curve f d (guarded P q) (twice k) := by
  apply recip_curve _ _ _ _ _ (recip_curve f d P k q hx hq)
  rw [ev_raise,recipVec,baseVec_append,ev_sq_det]
  exact pow_ne_zero 2 hr

theorem guarded_conditions {y : Fin (n+2) → K}
    (hy : y ∈ curve f d (guarded P q) (twice k)) :
    baseVec (baseVec y) ∈ curve f d P k ∧ ev f d q (baseVec (baseVec y)) ≠ 0 ∧
      (jac f d P (baseVec (baseVec y))).det ≠ 0 := by
  obtain ⟨hz,hr⟩ := of_recip_curve f d (recip P q) k.castSucc (raise (detPoly P ^ 2)) hy
  obtain ⟨hx,hq⟩ := of_recip_curve f d P k q hz
  rw [ev_raise,ev_sq_det] at hr
  exact ⟨hx,hq,fun h => hr (by simp [h])⟩

theorem guarded_regular (y : Fin (n+2) → K)
    (hy : y ∈ curve f d (guarded P q) (twice k)) :
    (jac f d (guarded P q) y).det ≠ 0 := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [guarded,det_recip,det_recip,ev_raise,ev_sq_det]
  exact mul_ne_zero (mul_ne_zero hr hq) (pow_ne_zero 2 hr)

theorem guarded_restored [LinearOrder K] [IsOrderedRing K]
    (hm : ∀ x, ev f d g x = 0 → ev f d (D P k g) x = ev f d q x)
    (y : Fin (n+2) → K) (hy : y ∈ curve f d (guarded P q) (twice k))
    (hg : ev f d (raise (raise g)) y = 0) :
    0 < ev f d (D (guarded P q) (twice k) (raise (raise g))) y := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [ev_raise,ev_raise] at hg
  rw [guarded,twice,D_recip,D_recip,ev_raise,ev_sq_det,hm _ hg,← sq]
  exact mul_pos (sq_pos_of_ne_zero hq) (sq_pos_of_ne_zero hr)

@[simp] theorem guardedVec_old (x : Fin n → K) (i : Fin n) :
    guardedVec f d P q x (twice i) = x i := by
  simp [guardedVec,recipVec,twice]

theorem ev_guardedVec (x : Fin n → K) :
    ev f d (raise (raise g)) (guardedVec f d P q x) = ev f d g x := by
  simp [ev_raise,guardedVec,recipVec]

end TarskiDC.Reg.Signed
end
end

-- SignedWide.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n l : ℕ} {s : Fin n → Bool} {x : Fin n → K}

theorem bounded_gap (h : Pair f) (b : BoundedAt l) (hs : slots s ≤ l)
    (hx : RegularOn f E s x) (p : Poly M n) (hc : Clean s p)
    (hp : 0 < ev f E p x) : ∃ y : M, 0 < f y ∧ f y < ev f E p x := by
  obtain ⟨z,hz⟩ := b h _ _ ((slots_append s).trans_le hs)
    (recip_regular f E p hx hc hp.ne') (Fin.last n)
  simp only [recipVec,append_last] at hz
  have hlt : (ev f E p x)⁻¹ < f (z+1) := by
    rw [map_add,map_one]
    exact lt_of_le_of_lt ((le_abs_self _).trans hz) (lt_add_one _)
  have hz' := (inv_pos.mpr hp).trans hlt
  refine ⟨(z+1)⁻¹,?_,?_⟩
  · rw [map_inv₀]; exact inv_pos.mpr hz'
  · rw [map_inv₀]
    exact (inv_lt_comm₀ hz' hp).mpr hlt

theorem bounded_wide (h : Pair f) (b : BoundedAt l) (hs : slots s ≤ l)
    (hx : RegularOn f E s x) (k : Fin n) : Wide f (x k) := by
  constructor
  · intro a ha
    have e : ev f E (X (.inl k) - C a) x = x k - f a := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (X (.inl k) - C a) (by simp [Clean])
      (by rw [e]; exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a+y,?_⟩
    rw [map_add]
    constructor <;> linarith
  · intro a ha
    have e : ev f E (C a - X (.inl k)) x = f a - x k := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (C a - X (.inl k)) (by simp [Clean])
      (by rw [e]; exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a-y,?_⟩
    rw [map_sub]
    constructor <;> linarith

end TarskiDC.Reg.Signed
end
end
