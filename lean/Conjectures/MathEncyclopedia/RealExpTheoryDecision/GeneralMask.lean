import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- GeneralJac.lean
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial

abbrev Poly (M : Type) [Field M] (n : ℕ) := MvPolynomial (Coordinates n n) M
variable {M N : Type} [Field M] [Field N] {n : ℕ}

def Deriv [LinearOrder N] (g : N → N) (x b : N) : Prop :=
  ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧
    ∀ y : N, |y-x| < δ → |g y - g x - b * (y-x)| ≤ ε * |y-x|

def gradPoly (p : Poly M n) (j : Fin n) : Poly M n :=
  pderiv (.inl j) p + pderiv (.inr j) p * X (.inr j)

def detPoly (P : Fin n → Poly M n) : Poly M n :=
  (Matrix.of fun i => gradPoly (P i)).det

def D (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) : Poly M n :=
  detPoly (Function.update P k p)

variable (f : M →+* N) (d : N → N)

def ev (p : Poly M n) (x : Fin n → N) : N := eval₂ f (graph d id x) p

def grad (p : Poly M n) (x : Fin n → N) (j : Fin n) : N :=
  ev f d (pderiv (.inl j) p) x + ev f d (pderiv (.inr j) p) x * d (x j)

def jac (P : Fin n → Poly M n) (x : Fin n → N) : Matrix (Fin n) (Fin n) N :=
  Matrix.of fun i => grad f d (P i) x

@[simp] theorem ev_coord (i : Fin n) (x : Fin n → N) :
    ev f d (X (.inl i)) x = x i := by simp [ev, graph]

@[simp] theorem ev_exp (i : Fin n) (x : Fin n → N) :
    ev f d (X (.inr i)) x = d (x i) := by simp [ev, graph]

theorem ev_detPoly (P : Fin n → Poly M n) (x : Fin n → N) :
    ev f d (detPoly P) x = (jac f d P x).det := by
  change eval₂Hom f (graph d id x) _ = _
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [jac, gradPoly, grad, ev, graph]

theorem jac_replace (P : Fin n → Poly M n) (x : Fin n → N) (k : Fin n) (p : Poly M n) :
    jac f d (Function.update P k p) x = (jac f d P x).updateRow k (grad f d p x) := by
  ext i j
  by_cases hi : i = k
  · subst i
    simp [jac]
  · simp [jac, Function.update_of_ne hi, Matrix.updateRow_ne hi]

theorem grad_coord (x : Fin n → N) (i : Fin n) :
    grad f d (X (.inl i)) x = Pi.single i 1 := by
  funext j
  by_cases h : i = j <;> simp [grad, ev, eq_comm, h]

theorem jac_coord (x : Fin n → N) :
    jac f d (fun i => X (.inl i)) x = 1 := by
  ext i j
  simp [jac, grad_coord, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem ev_D (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) (x : Fin n → N) :
    ev f d (D P k p) x = ∑ j, grad f d p x j * (jac f d P x).adjugate j k := by
  unfold D
  rw [ev_detPoly, jac_replace, ← Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem ev_D_div (P : Fin n → Poly M n) (k : Fin n) (p : Poly M n) (x : Fin n → N) :
    ev f d (D P k p) x / (jac f d P x).det =
      ∑ j, grad f d p x j * ((jac f d P x).adjugate j k / (jac f d P x).det) := by
  simp only [ev_D, Finset.sum_div, mul_div_assoc]

theorem tangent_ideal (P : Fin n → Poly M n) (k : Fin n) (a : Fin n → N)
    (htan : ∀ p, ev f d p a = 0 → ev f d (D P k p) a = 0) :
    ∃ (m : ℕ) (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n),
      (∀ i, ev f d (q i) a = 0) ∧
      (∀ i x, ev f d (D P k (q i)) x = ∑ j, ev f d (c i j) x * ev f d (q j) x) ∧
      ∀ x, (∀ i, ev f d (q i) x = 0) → ∀ p, ev f d p a = 0 → ev f d p x = 0 := by
  let I : Ideal (Poly M n) := RingHom.ker (eval₂Hom f (graph d id a))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d p a = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have qzero (i) : ev f d (q i) a = 0 := by
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have repr (p : Poly M n) (hp : ev f d p a = 0) : ∃ c : Fin m → Poly M n,
      ∀ x, ev f d p x = ∑ j, ev f d (c j) x * ev f d (q j) x := by
    rw [← hI, ← hq] at hp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
    refine ⟨c, fun x => ?_⟩
    rw [← hc]
    simp only [ev, smul_eq_mul, eval₂_sum, eval₂_mul]
  choose c hc using fun i => repr (D P k (q i)) (htan _ (qzero i))
  refine ⟨m, q, c, qzero, hc, ?_⟩
  intro x hx p hp
  obtain ⟨r, hr⟩ := repr p hp
  rw [hr]
  simp [hx]

end TarskiDC.Reg
end
end

-- GeneralMask.lean
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial
variable {M N : Type} [Field M] [Field N] {n : ℕ} (s : Fin n → Bool)

def prune : Poly M n →+* Poly M n :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i)) (fun i => if s i then X (.inr i) else 0))

def Clean (p : Poly M n) : Prop := prune s p = p

@[simp] theorem prune_X (i : Fin n) :
    prune (M := M) s (X (.inl i)) = X (.inl i) := by simp [prune]

@[simp] theorem prune_Y (i : Fin n) :
    prune (M := M) s (X (.inr i)) = if s i then X (.inr i) else 0 := by simp [prune]

@[simp] theorem prune_C (a : M) : prune s (C a) = C a := by simp [prune]

@[simp] theorem prune_prune (p : Poly M n) : prune s (prune s p) = prune s p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp]
    | inr i => cases h : s i <;> simp [h, hp]

theorem clean_all (p : Poly M n) : Clean (fun _ => true) p := by
  unfold Clean
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem gradPoly_mul (p q : Poly M n) (j : Fin n) :
    gradPoly (p*q) j = gradPoly p j * q + p * gradPoly q j := by
  simp only [gradPoly, pderiv_mul]
  ring

theorem gradPoly_add (p q : Poly M n) (j : Fin n) :
    gradPoly (p+q) j = gradPoly p j + gradPoly q j := by
  simp only [gradPoly, map_add]
  ring

theorem prune_grad (p : Poly M n) (j : Fin n) :
    prune s (gradPoly p j) = gradPoly (prune s p) j := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [gradPoly]
  | add p q hp hq => simp only [map_add, gradPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [gradPoly_mul, map_add, map_mul, map_mul, hp, map_mul, gradPoly_mul]
    cases i with
    | inl i =>
      by_cases h : i = j <;> simp [gradPoly, h]
    | inr i =>
      by_cases h : i = j
      · subst i
        cases h : s j <;> simp [gradPoly, h]
      · cases he : s i <;> simp [gradPoly, h, he]

theorem clean_det {P : Fin n → Poly M n} (h : ∀ i, Clean s (P i)) :
    Clean s (detPoly P) := by
  unfold Clean detPoly
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change prune s (gradPoly (P i) j) = gradPoly (P i) j
  rw [prune_grad, show prune s (P i) = P i from h i]

theorem clean_update {P : Fin n → Poly M n} {p : Poly M n}
    (h : ∀ i, Clean s (P i)) (k : Fin n) (hp : Clean s p) :
    ∀ i, Clean s (Function.update P k p i) := by
  intro i
  by_cases h' : i = k
  · simpa [h'] using hp
  · rw [Function.update_of_ne h']
    exact h i

theorem clean_D {P : Fin n → Poly M n} {p : Poly M n} (h : ∀ i, Clean s (P i))
    (k : Fin n) (hp : Clean s p) : Clean s (D P k p) :=
  clean_det s (clean_update s h k hp)

theorem masked_ideal (f : M →+* N) (d : N → N) (P : Fin n → Poly M n)
    (k : Fin n) (a : Fin n → N) (hP : ∀ i, Clean s (P i))
    (htan : ∀ p, Clean s p → ev f d p a = 0 → ev f d (D P k p) a = 0) :
    ∃ (m : ℕ) (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n),
      (∀ i, ev f d (q i) a = 0) ∧
      (∀ i x, ev f d (D P k (q i)) x = ∑ j, ev f d (c i j) x * ev f d (q j) x) ∧
      ∀ x, (∀ i, ev f d (q i) x = 0) → ∀ p, Clean s p → ev f d p a = 0 → ev f d p x = 0 := by
  let I : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id a)).comp (prune s))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d (prune s p) a = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let Q := fun i => prune s (q i)
  have qzero (i) : ev f d (Q i) a = 0 := by
    rw [show Q i = prune s (q i) from rfl, ← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have qclean (i) : Clean s (Q i) := prune_prune s (q i)
  have repr (p : Poly M n) (hc : Clean s p) (hp : ev f d p a = 0) :
      ∃ c : Fin m → Poly M n, ∀ x, ev f d p x = ∑ j, ev f d (c j) x * ev f d (Q j) x := by
    have hp' : p ∈ I := (hI p).mpr (by rw [show prune s p = p from hc]; exact hp)
    rw [← hq] at hp'
    obtain ⟨c, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp'
    refine ⟨fun i => prune s (c i), fun x => ?_⟩
    conv_lhs => rw [← show prune s p = p from hc, ← he]
    simp only [ev, Q, smul_eq_mul, map_sum, map_mul, eval₂_sum, eval₂_mul]
  choose c hc using fun i => repr (D P k (Q i)) (clean_D s hP k (qclean i))
    (htan _ (qclean i) (qzero i))
  refine ⟨m, Q, c, qzero, hc, ?_⟩
  intro x hx p hpc hp
  obtain ⟨r, hr⟩ := repr p hpc hp
  rw [hr]
  simp [hx]

end TarskiDC.Reg
end
end
