import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GuardDeterminant
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedWide

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedShear.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (j : Fin n) (c : M)

def zPoly : Poly M (n+1) := X (.inl (Fin.last n)) + C c * X (.inl j.castSucc)
def restore : Poly M (n+1) := zPoly j c - X (.inr j.castSucc)
def shear : Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i.castSucc))
    (fun i => if i = j then zPoly j c else X (.inr i.castSucc)))

@[simp] theorem shear_X (i : Fin n) :
    shear j c (X (.inl i)) = X (.inl i.castSucc) := by simp [shear]
@[simp] theorem shear_Y (i : Fin n) :
    shear j c (X (.inr i)) = if i = j then zPoly j c else X (.inr i.castSucc) := by simp [shear]
@[simp] theorem shear_C (a : M) : shear j c (C a) = C a := by simp [shear]

theorem clean_restore (s : Fin n → Bool) (hj : s j = true) :
    Clean (append s false) (restore j c) := by simp [Clean,restore,zPoly,hj]

theorem clean_shear (s : Fin n → Bool) (hj : s j = true) {p : Poly M n} (hp : Clean s p) :
    Clean (append (off s j) false) (shear j c p) := by
  have h (q : Poly M n) :
      prune (append (off s j) false) (shear j c q) = shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i =>
        by_cases h : i = j
        · subst i; simp [hp,hj,zPoly]
        unfold off at hp; cases hi : s i <;> simp [hp,h,off,hi]
  rw [Clean,h,show prune s p = p from hp]

theorem active_shear (s : Fin n → Bool) (hj : s j = true) {p : Poly M n} (hp : Clean s p) :
    Clean (append s false) (shear j c p) := by
  have h (q : Poly M n) :
      prune (append s false) (shear j c q) = shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i =>
        by_cases h : i = j
        · subst i; simp [hp,hj,zPoly]
        cases hi : s i <;> simp [hp,h,hi]
  rw [Clean,h,show prune s p = p from hp]

def shearVec (x : Fin n → K) : Fin (n+1) → K := append x (d (x j) - f c * x j)

theorem ev_restore (y : Fin (n+1) → K) :
    ev f d (restore j c) y = ev f d (zPoly j c) y - d (y j.castSucc) := by
  simp [restore,ev,graph]

theorem shearVec_zero (x : Fin n → K) : ev f d (restore j c) (shearVec f d j c x) = 0 := by
  simp [restore,zPoly,ev,graph,shearVec]

variable {y : Fin (n+1) → K}
theorem ev_shear (h : ev f d (restore j c) y = 0) (p : Poly M n) :
    ev f d (shear j c p) y = ev f d p (baseVec y) := by
  rw [ev_restore,sub_eq_zero] at h
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp only [map_add,ev,eval₂_add] at *; rw [hp,hq]
  | mul_X p i hp =>
    have he : ev f d (shear j c (X i)) y = ev f d (X i) (baseVec y) := by
      cases i with
      | inl i => simp [baseVec]
      | inr i =>
        by_cases hi : i = j
        · subst i; simp [baseVec,h]
        simp [hi,baseVec]
    rw [map_mul]
    simp only [ev,eval₂_mul] at *
    rw [hp,he]

def slope (y : Fin (n+1) → K) := f c - d (y j.castSucc)

def dy (p : Poly M n) (x : Fin n → K) := ev f d (pderiv (.inr j) p) x

theorem dy_mul (p q : Poly M n) (x : Fin n → K) :
    dy f d j (p*q) x = dy f d j p x * ev f d q x + ev f d p x * dy f d j q x := by
  simp [dy,ev]
  ring

theorem dy_add (p q : Poly M n) (x : Fin n → K) :
    dy f d j (p+q) x = dy f d j p x + dy f d j q x := by
  simp [dy,ev]

theorem grad_shear_X (y : Fin (n+1) → K) (i : Coordinates n n) (k : Fin n) :
    grad f d (shear j c (X i)) y k.castSucc = grad f d (X i) (baseVec y) k +
      (if k = j then slope f d j c y else 0) * dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i => simp [dy,ev]
  | inr i =>
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j
      · subst k
        simp [zPoly,grad_add,grad_mul,dy,ev,slope,baseVec,(Fin.castSucc_ne_last j).symm]
      simp [zPoly,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]
    simp [hi,dy,ev,baseVec]

theorem grad_shear_X_last (y : Fin (n+1) → K) (i : Coordinates n n) :
    grad f d (shear j c (X i)) y (Fin.last n) = dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i => simp [dy,ev]
  | inr i =>
    by_cases hi : i = j
    · subst i; simp [zPoly,grad_add,grad_mul,dy,ev]
    simp [hi,dy,ev]

theorem grad_restore (y : Fin (n+1) → K) (k : Fin n) :
    grad f d (restore j c) y k.castSucc = if k = j then slope f d j c y else 0 := by
  by_cases hk : k = j
  · subst k
    simp [restore,zPoly,grad_sub,grad_add,grad_mul,slope,ev,(Fin.castSucc_ne_last j).symm]
  simp [restore,zPoly,grad_sub,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]

theorem grad_restore_last (y : Fin (n+1) → K) :
    grad f d (restore j c) y (Fin.last n) = 1 := by
  simp [restore,zPoly,grad_sub,grad_add,grad_mul]

end TarskiDC.Reg.Signed
end
end

-- SignedShearJac.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix TarskiGuard
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (d : K → K) (j : Fin n) (c : M)
    {y : Fin (n+1) → K}

theorem grad_shear (h : ev f d (restore j c) y = 0) (p : Poly M n) (k : Fin n) :
    grad f d (shear j c p) y k.castSucc = grad f d p (baseVec y) k +
      (if k = j then slope f d j c y else 0) * dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dy,ev]
  | add p q hp hq =>
    rw [map_add,grad_add,grad_add,dy_add,hp,hq]
    ring
  | mul_X p i hp =>
    rw [map_mul,grad_mul,grad_mul,dy_mul,hp,grad_shear_X,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]
    ring

theorem grad_shear_last (h : ev f d (restore j c) y = 0) (p : Poly M n) :
    grad f d (shear j c p) y (Fin.last n) = dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dy,ev]
  | add p q hp hq => rw [map_add,grad_add,dy_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,grad_mul,dy_mul,hp,grad_shear_X_last,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]

variable (P : Fin n → Poly M n)

def freed : Fin (n+1) → Poly M (n+1) :=
  append (fun i => shear j c (P i)) (X (.inl (Fin.last n)))

def extraCol (x : Fin n → K) := fun i => dy f d j (P i) x

def lowerA (y : Fin (n+1) → K) :=
  restored (jac f d P (baseVec y)) (extraCol f d j P (baseVec y)) j (slope f d j c y)

theorem freed_old (h : ev f d (restore j c) y = 0) (i k : Fin n) :
    grad f d (shear j c (P i)) y k.castSucc = lowerA f d j c P y i k := by
  rw [grad_shear _ _ _ _ h]
  by_cases hk : k = j
  · subst k; simp [lowerA,restored,jac,extraCol]
  simp [lowerA,restored,hk,jac]

theorem det_freed (h : ev f d (restore j c) y = 0) :
    (jac f d (freed j c P) y).det = (lowerA f d j c P y).det := by
  have hmat : (jac f d (freed j c P) y).submatrix (plusOne n) (plusOne n) =
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j 0 := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k => simp [jac,freed,withGraph,freed_old f d j c P h]
      | inr u => simp [jac,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u =>
      cases k with
      | inl k => simp [jac,freed,withGraph,(Fin.castSucc_ne_last k).symm]
      | inr v => simp [jac,freed,withGraph,Subsingleton.elim u v]
  rw [← Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,det_restored]
  simp

theorem inv_shear (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (z : K) :
    restored (restored A b j z) b j (-z) = A := by
  ext i k
  by_cases hk : k = j
  · subst k; simp [restored]
  simp [restored,hk]

theorem det_restore (h : ev f d (restore j c) y = 0) :
    ev f d (D (freed j c P) (Fin.last n) (restore j c)) y =
      ev f d (shear j c (detPoly P)) y := by
  let Q := Function.update (freed j c P) (Fin.last n) (restore j c)
  have hmat : (jac f d Q y).submatrix (plusOne n) (plusOne n) =
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j (-slope f d j c y) := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k => simp [jac,Q,freed,withGraph,freed_old f d j c P h]
      | inr u => simp [jac,Q,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u =>
      cases k with
      | inl k => simp [jac,Q,withGraph,grad_restore]
      | inr v => simp [jac,Q,withGraph,grad_restore_last,Subsingleton.elim u v]
  rw [D,ev_detPoly,← Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,
    lowerA,inv_shear,ev_shear _ _ _ _ h,ev_detPoly]

theorem det_initial (x : Fin n → K) :
    (jac f d (freed j c P) (shearVec f d j c x)).det =
    (jac f d P x).det + (f c - d (x j)) * ((jac f d P x).updateCol j (extraCol f d j P x)).det := by
  rw [det_freed f d j c P (shearVec_zero f d j c x),lowerA,det_restored]
  simp [shearVec,slope]

theorem choose_shear {x : Fin n → K} (hr : (jac f d P x).det ≠ 0) :
    ∃ c : M, (jac f d (freed j c P) (shearVec f d j c x)).det ≠ 0 := by
  by_cases h : (jac f d (freed j 0 P) (shearVec f d j 0 x)).det = 0
  · refine ⟨1,?_⟩
    rw [det_initial,map_zero] at h
    rw [det_initial,map_one]
    intro hn
    have hz : ((jac f d P x).updateCol j (extraCol f d j P x)).det = 0 := by
      linear_combination hn - h
    rw [hz,mul_zero,add_zero] at h
    exact hr h
  exact ⟨0,h⟩

theorem freed_clean {s : Fin n → Bool} (hj : s j = true) (hP : ∀ i, Clean s (P i)) :
    ∀ i, Clean (append (off s j) false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simp [freed,Clean]
  | cast i => rw [freed,append_old]; exact clean_shear j c s hj (hP i)

theorem freed_active {s : Fin n → Bool} (hj : s j = true) (hP : ∀ i, Clean s (P i)) :
    ∀ i, Clean (append s false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simp [freed,Clean]
  | cast i => rw [freed,append_old]; exact active_shear j c s hj (hP i)

theorem freed_curve {x : Fin n → K} (hx : ∀ i, ev f d (P i) x = 0) :
    shearVec f d j c x ∈ curve f d (freed j c P) (Fin.last n) := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast i =>
    rw [freed,append_old,ev_shear _ _ _ _ (shearVec_zero f d j c x),shearVec,baseVec_append,hx]

end TarskiDC.Reg.Signed
end
end

-- SignedProjection.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}

structure Projection (f : M →+* K) (d : K → K) (s : Fin n → Bool) (x : Fin n → K) where
  t : Fin (n+3) → Bool
  P : Fin (n+3) → Poly M (n+3)
  k : Fin (n+3)
  g : Poly M (n+3)
  y : Fin (n+3) → K
  ι : Fin n → Fin (n+3)
  fewer : slots t < slots s
  clean : ∀ i, Clean t (P i)
  coord : P k = X (.inl k)
  regular : ∀ z ∈ curve f d P k, (jac f d P z).det ≠ 0
  positive : ∀ z ∈ curve f d P k, ev f d g z = 0 → 0 < ev f d (D P k g) z
  mem : y ∈ curve f d P k
  zero : ev f d g y = 0
  lift : y ∘ ι = x
  active : ∃ u, slots u = slots s ∧ RegularOn f d u y

variable {f : M →+* K} {d : K → K} {s : Fin n → Bool} {x : Fin n → K}

theorem projection_exists (hs : 0 < slots s) (hx : RegularOn f d s x) :
    Nonempty (Projection f d s x) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hs
  have hj := (Finset.mem_filter.mp hj).2
  obtain ⟨P,hP,hz,hr⟩ := hx
  obtain ⟨c,hc⟩ := choose_shear f d j P hr
  let Q := freed j c P
  let q := shear j c (detPoly P)
  let y := shearVec f d j c x
  let v := guardedVec f d Q q y
  let k := Fin.last n
  let g := restore j c
  have hQ : Q k = X (.inl k) := by simp [Q,k,freed]
  have hq : ev f d q y ≠ 0 := by
    rw [show q = shear j c (detPoly P) from rfl,ev_shear _ _ _ _ (shearVec_zero f d j c x),
      shearVec,baseVec_append,ev_detPoly]
    exact hr
  have hy : y ∈ curve f d Q k := freed_curve f d j c P hz
  have hv : v ∈ curve f d (guarded Q q) (twice k) := guarded_curve f d Q k q hy hq hc
  have hg : ev f d (raise (raise g)) v = 0 := by
    rw [show v = guardedVec f d Q q y from rfl,ev_guardedVec]
    exact shearVec_zero f d j c x
  have hp : ∀ z ∈ curve f d (guarded Q q) (twice k), ev f d (raise (raise g)) z = 0 →
      0 < ev f d (D (guarded Q q) (twice k) (raise (raise g))) z :=
    guarded_restored f d Q k q g (fun _ h => det_restore f d j c P h)
  let s' := append (off s j) false
  refine ⟨⟨append (append s' false) false,guarded Q q,twice k,raise (raise g),v,
    fun i => twice i.castSucc,?_,?_,guarded_coord _ _ _ hQ,guarded_regular f d Q k q,hp,
    hv,hg,?_,?_⟩⟩
  · simp only [s',slots_append]
    exact slots_off s j hj
  · exact guarded_clean Q q (freed_clean j c P hj hP) (clean_shear j c s hj (clean_det s hP))
  · funext i
    simp [v,y,shearVec]
  · let u := append s false
    have hQ' : ∀ i, Clean u (Q i) := freed_active j c P hj hP
    have hq' : Clean u q := active_shear j c s hj (clean_det s hP)
    have hg' : Clean u g := clean_restore j c s hj
    refine ⟨append (append u false) false,by simp [slots_append,u],?_⟩
    exact replace_regular f d _ _ (guarded_clean Q q hQ' hq') hv
      (clean_raise _ (clean_raise _ hg')) hg (hp v hv hg).ne'

theorem projected_curve (hs : 0 < slots s) (hx : RegularOn f d s x) :
    ∃ (t : Fin (n+3) → Bool) (P : Fin (n+3) → Poly M (n+3)) (k : Fin (n+3))
      (y : Fin (n+3) → K) (ι : Fin n → Fin (n+3)),
      slots t < slots s ∧ (∀ i, Clean t (P i)) ∧ P k = X (.inl k) ∧
      (∀ z ∈ curve f d P k, (jac f d P z).det ≠ 0) ∧ y ∈ curve f d P k ∧ y ∘ ι = x := by
  obtain ⟨p⟩ := projection_exists hs hx
  exact ⟨p.t,p.P,p.k,p.y,p.ι,p.fewer,p.clean,p.coord,p.regular,p.mem,p.lift⟩

end TarskiDC.Reg.Signed
end
end
