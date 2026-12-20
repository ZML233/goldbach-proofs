import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDaggerOps

/- GrDExact -/
section
/-!
# Graph projection and its vertical kernel
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

variable {A : Base (Option I) N} {B : Base (V I) M} {P Q : Pol I} {a : K}

theorem YQ (A : Base (Option I) N) (Q : Pol I) (x : N) :
    A.mul Y (A.mul (ins Q) x) = x - A.mul (rel Q) x := by
  rw [A.mul_mul, rel, map_sub, LinearMap.sub_apply, A.mul_one, sub_sub_cancel]

theorem locMk_Y_zero (A : Base (Option I) N) (Q : Pol I) (x : N) :
    locMk A Q (A.mul Y x) = 0 ↔ locMk A Q x = 0 := by
  rw [locMk_zero, locMk_zero]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨A.mul (ins Q) w + x, ?_⟩
    rw [map_add, A.mul_comm, hw, A.mul_comm (ins Q), YQ, sub_add_cancel]
  · rintro ⟨w,rfl⟩
    exact ⟨A.mul Y w, A.mul_comm ..⟩

namespace Straightening
variable (S : Straightening B a P Q) (E : Substitution A B P)

def projection : M →ₗ[K] Loc A Q :=
  (locMk A Q).comp ((A.mul Y).comp (E.ev.comp S.phi.toLinearMap))

theorem projection_apply (x : M) : S.projection E x =
    locMk A Q (A.mul Y (E.ev (S.phi x))) := rfl

theorem projection_surj : Function.Surjective (S.projection E) := by
  intro x
  obtain ⟨t,rfl⟩ := locMk_surj A Q x
  obtain ⟨w,hw⟩ := E.surj (A.mul (ins Q) t)
  refine ⟨S.phi.symm w, ?_⟩
  rw [projection_apply, LinearEquiv.apply_symm_apply, hw, YQ, map_sub, locMk_rel, sub_zero]

theorem projection_horiz (i : I) (x : M) :
    S.projection E (B.twist a (graph P Q) (some (some i)) x) =
      rational A a P Q i (S.projection E x) := by
  rw [projection_apply, projection_apply, S.x, E.ev_conn_Y, rational_mk]

include S in
theorem z_injective (h : Function.Injective (B.mul (ins (rel Q)))) :
    Function.Injective (B.twist a (graph P Q) none) := by
  intro x y hxy
  apply S.phi.injective
  apply S.H.injective
  apply h
  rw [← S.z, ← S.z, hxy]

theorem z_range (x : M) :
    (∃ z, B.twist a (graph P Q) none z = x) ↔
    ∃ t, B.mul (ins (rel Q)) t = S.phi x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨S.H (S.phi z), (S.z z).symm⟩
  · rintro ⟨t,ht⟩
    refine ⟨S.phi.symm (S.H.symm t), S.phi.injective ?_⟩
    rw [S.z, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ht]

include S E in
theorem regular (ha : a ≠ 0) (x y : M)
    (h : B.twist a (graph P Q) (some none) x = B.twist a (graph P Q) none y) :
    ∃ z, B.twist a (graph P Q) none z = x := by
  have hh := congrArg S.phi h
  rw [S.y, S.z] at hh
  let w := a⁻¹ • (S.H (S.phi y) - S.phi (B.der (some none) x))
  have hw : B.mul (ins (rel Q)) w = B.mul (tail P Q) (S.phi x) := by
    unfold w
    rw [map_smul, map_sub, ← hh, add_sub_cancel_left, inv_smul_smul₀ ha]
  rw [S.z_range]
  refine ⟨E.div (B.mul Y (S.phi x) - B.mul (ins Y) w), ?_⟩
  rw [← E.div_mul, map_sub (B.mul _), B.mul_comm _ Y, B.mul_comm _ (ins Y), hw,
    B.mul_mul, B.mul_mul, ← LinearMap.sub_apply, ← map_sub, ← root_tail, E.div_root]

theorem projection_zero_sum (y z : M) :
    S.projection E (B.twist a (graph P Q) (some none) y + B.twist a (graph P Q) none z) = 0 := by
  rw [projection_apply, locMk_Y_zero, map_add, S.y, S.z]
  simp only [map_add, E.mul, map_smul, E.ev_tail, locMk_rel, smul_zero, add_zero]

theorem projection_zero_lift (ha : a ≠ 0) (x : M) (hx : S.projection E x = 0) :
    ∃ y z, B.twist a (graph P Q) (some none) y + B.twist a (graph P Q) none z = x := by
  rw [projection_apply, locMk_Y_zero, locMk_zero] at hx
  obtain ⟨t,ht⟩ := hx
  obtain ⟨u,hu⟩ := E.surj t
  let d := E.div (S.phi x - B.mul (ins (rel Q)) u)
  have hd : B.mul (root P) d = S.phi x - B.mul (ins (rel Q)) u := by
    apply E.kernel
    rw [map_sub, E.mul, hu, ht, sub_self]
  let y := S.phi.symm (a⁻¹ • (-B.mul (ins Y) d))
  have hy : a • B.mul (tail P Q) (S.phi y) = -B.mul (ins Y) (B.mul (tail P Q) d) := by
    unfold y
    rw [LinearEquiv.apply_symm_apply, map_smul, smul_inv_smul₀ ha, map_neg, B.mul_comm]
  have hz : ∃ z, B.twist a (graph P Q) none z = x - B.twist a (graph P Q) (some none) y := by
    rw [S.z_range]
    refine ⟨u + B.mul Y d - S.phi (B.der (some none) y), ?_⟩
    rw [root_tail, map_sub, LinearMap.sub_apply, ← B.mul_mul, ← B.mul_mul] at hd
    rw [map_sub, map_add, B.mul_comm (ins (rel Q)) Y, map_sub, S.y, hy]
    rw [← sub_add_cancel (S.phi x) (B.mul (ins (rel Q)) u), ← hd]
    abel
  obtain ⟨z,hz⟩ := hz
  exact ⟨y,z, by rw [hz, add_sub_cancel]⟩

theorem vertical (ha : a ≠ 0) (h : Function.Injective (B.mul (ins (rel Q)))) :
    Vertical (B.twist a (graph P Q)) (rational A a P Q) (S.projection E) where
  surj := S.projection_surj E
  inj := S.z_injective h
  regular := S.regular E ha
  kernel x := ⟨S.projection_zero_lift E ha x, by
    rintro ⟨y,z,rfl⟩
    exact S.projection_zero_sum E y z⟩
  horiz := S.projection_horiz E

end Straightening

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDStable -/
section
/-!
# Uniform growth for positive and negative powers of the derivative shift
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Shift

def Controlled (S : Base (Option I) (Poly A (Option I))) (a : K)
    (x : Poly A (Option I)) (c : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, Box ((L S a ^ m) x) c n

variable {a : K} {x : Poly A (Option I)} {c : ℝ} {n : ℕ}

theorem Controlled.box (hx : Controlled S a x c n) : Box x c n := hx 0

theorem Controlled.der (hx : Controlled S a x c n) : Controlled S a (L S a x) c n := by
  intro m
  rw [← mul_apply_eq_comp, ← pow_succ]
  exact hx _

theorem Controlled.shift (hx : Controlled S a x c n) : Controlled S a (H S a x) c n := by
  intro m
  rw [H_apply, map_add]
  exact (hx m).add (hx.der m)

theorem Controlled.translate (hx : Controlled S a x c n) (k : ℕ) :
    Controlled S a ((L S a ^ k) x) c n := by
  intro m
  rw [← mul_apply_eq_comp, ← pow_add]
  exact hx _

theorem Controlled.pow {U : Module.End K (Poly A (Option I))}
    (hU : ∀ x c n, Controlled S a x c n → Controlled S a (U x) c n)
    (hx : Controlled S a x c n) (k : ℕ) : Controlled S a ((U^k) x) c n := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hU _ _ _ ih

variable (h : Layer R S)
include h

theorem controlled_mono (ha : ‖a‖ = (2:ℝ)⁻¹) (j : ℕ) {f : Poly A I} (hf : Box f c n)
    (hc : 0 ≤ c) : Controlled S a (mono j f) (2*((↑(j+n):ℝ)+1)*c) (j+n) := by
  intro m
  rw [L_mono a h]
  apply ((hf.lift (j-m)).smul _).weak _ (by omega)
  refine mul_le_mul_of_nonneg_right ((norm_desc ha j m).trans ?_) hc
  gcongr
  omega

variable [Fintype A]

theorem box_of_shift (hx : Controlled S a (H S a x) c n) : Box x c n := by
  obtain ⟨m,hm⟩ := nil a h x
  induction m generalizing x with
  | zero =>
    change x = 0 at hm
    rw [hm]
    intro i
    exact Tame.zero (hx.box i).pos
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at hm
    have ht : Controlled S a (H S a (L S a x)) c n := by
      rw [← L_H]
      exact hx.der
    have h' := hx.box.sub (ih ht hm)
    rw [H_apply, add_sub_cancel_right] at h'
    exact h'

theorem controlled_inv (hx : Controlled S a x c n) : Controlled S a ((HE a h).symm x) c n := by
  intro m
  apply box_of_shift h (a:=a)
  rw [H_powL, ← HE_apply a h, LinearEquiv.apply_symm_apply]
  exact hx.translate m

theorem tame_shift {U : Module.End K (Poly A (Option I))} (ha : ‖a‖ = (2:ℝ)⁻¹)
    (hU : ∀ x c n, Controlled S a x c n → Controlled S a (U x) c n) : TameMap U := by
  apply tame_onMono 1 2 1
  intro j f b d hb hf
  apply (hU _ _ _ (controlled_mono h ha j hf hb)).box.weak
  · simp
  · omega

theorem tame_H (ha : ‖a‖ = (2:ℝ)⁻¹) : TameMap (H S a) :=
  tame_shift h ha fun _ _ _ hx => hx.shift

theorem tame_J (ha : ‖a‖ = (2:ℝ)⁻¹) : TameMap (HE a h).symm.toLinearMap :=
  tame_shift h ha fun _ _ _ hx => controlled_inv h hx

omit h
variable {T : Base (V I) (Poly A (V I))}

def diagonal (U : Module.End K (Poly A (V I))) : Module.End K (Poly A (V I)) :=
  onMono (fun j => onMono (fun k => (U^k).comp ((mono j).comp (mono k))))

theorem diagonal_atom (U : Module.End K (Poly A (V I))) (j k : ℕ) (f : Poly A I) :
    diagonal U (mono j (mono k f)) = (U^k) (mono j (mono k f)) := by
  rw [diagonal, onMono_apply, onMono_apply]
  rfl

theorem tame_diagonal (g : Layer S T)
    {U : Module.End K (Poly A (V I))} (ha : ‖a‖ = (2:ℝ)⁻¹)
    (hU : ∀ x c n, Controlled T a x c n → Controlled T a (U x) c n) :
    TameMap (diagonal U) := by
  apply tame_onMono 1 2 1
  intro j f b d hb hf
  rw [expand_mono f (height_le hf), map_sum, map_sum]
  refine Box.sum _ _ (by positivity) fun k hk => ?_
  rw [diagonal_atom]
  have hc := controlled_mono g ha j ((hf.slice' k).lift k) hb
  rw [Nat.add_sub_of_le (show k ≤ d by have := mem_range.mp hk; omega)] at hc
  exact (hc.pow hU k).box.weak (by simp) (by omega)

theorem tame_phi (g : Layer S T) (ha : ‖a‖ = (2:ℝ)⁻¹) :
    TameMap (diagonal (H T a)) :=
  tame_diagonal g ha fun _ _ _ hx => hx.shift

theorem tame_psi (g : Layer S T) (ha : ‖a‖ = (2:ℝ)⁻¹) :
    TameMap (diagonal (HE a g).symm.toLinearMap) :=
  tame_diagonal g ha fun _ _ _ hx => controlled_inv g hx

end Shift

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDAuto -/
section
/-!
# The polynomial conjugation is an automorphism
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical


open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Shift
variable [Fintype A] {T : Base (V I) (Poly A (V I))} (a : K)

theorem pow_commutes {M : Type} [AddCommGroup M] [Module K M]
    (F G : Module.End K M) (h : ∀ x, F (G x) = G (F x)) (k : ℕ) (x : M) :
    F ((G^k) x) = (G^k) (F x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem inverse_pow {M : Type} [AddCommGroup M] [Module K M]
    (F G : Module.End K M) (h : ∀ x, F (G x) = x) (k : ℕ) (x : M) :
    (F^k) ((G^k) x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ F, pow_succ' G, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

omit [Fintype A] in
theorem commute_H (U : Module.End K (Poly A (Option I)))
    (h : ∀ x, U (S.der none x) = S.der none (U x)) (x : Poly A (Option I)) :
    U (H S a x) = H S a (U x) := by
  rw [H_apply, H_apply, L_apply, L_apply, map_add, map_smul, h]

theorem commute_inv (g : Layer R S) (U : Module.End K (Poly A (Option I)))
    (h : ∀ x, U (H S a x) = H S a (U x)) (x : Poly A (Option I)) :
    U ((HE a g).symm x) = (HE a g).symm (U x) := by
  apply (HE a g).injective
  rw [LinearEquiv.apply_symm_apply, HE_apply, ← h, ← HE_apply a g, LinearEquiv.apply_symm_apply]

theorem diagonal_der_z (g : Layer S T) (U : Module.End K (Poly A (V I)))
    (h : ∀ x, T.der none (U x) = U (T.der none x)) (x : Poly A (V I)) :
    diagonal U (T.der none x) = T.der none (diagonal U x) := by
  induction x using atom_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [diagonal_atom, pow_commutes _ _ h]
    cases j with
    | zero => rw [g.d_zero, map_zero, map_zero]
    | succ j => rw [g.d_succ, map_smul, map_smul, diagonal_atom]

omit [Fintype A] in
theorem der_H (i : Option I) (x : Poly A (Option I)) :
    S.der i (H S a x) = H S a (S.der i x) :=
  commute_H a _ (S.comm i none) _

omit [Fintype A] in
theorem mul_H (p : Pol I) (x : Poly A (Option I)) :
    S.mul (ins p) (H S a x) = H S a (S.mul (ins p) x) := by
  apply commute_H
  intro y
  rw [S.leibniz, ins_nonder, map_zero, LinearMap.zero_apply, zero_add]

theorem phi_der_z (g : Layer S T) (x : Poly A (V I)) :
    diagonal (H T a) (T.der none x) = T.der none (diagonal (H T a) x) :=
  diagonal_der_z g _ (der_H a none) _

theorem phi_H (g : Layer S T) (x : Poly A (V I)) :
    diagonal (H T a) (H T a x) = H T a (diagonal (H T a) x) :=
  commute_H a _ (phi_der_z a g) _

theorem psi_H (g : Layer S T) (x : Poly A (V I)) :
    diagonal (HE a g).symm.toLinearMap (H T a x) =
      H T a (diagonal (HE a g).symm.toLinearMap x) :=
  commute_H a _ (diagonal_der_z g _ (commute_inv a g _ (der_H a none))) _

theorem phi_psi (g : Layer S T) (x : Poly A (V I)) :
    diagonal (H T a) (diagonal (HE a g).symm.toLinearMap x) = x := by
  induction x using atom_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => simp
  | h j k f =>
    have h : ∀ z, diagonal (H T a) ((HE a g).symm.toLinearMap z) =
        (HE a g).symm.toLinearMap (diagonal (H T a) z) :=
      commute_inv a g _ (phi_H a g)
    rw [diagonal_atom, pow_commutes _ _ h, diagonal_atom]
    exact inverse_pow _ _ (fun y => (HE a g).symm_apply_apply y) _ _

theorem psi_phi (g : Layer S T) (x : Poly A (V I)) :
    diagonal (HE a g).symm.toLinearMap (diagonal (H T a) x) = x := by
  induction x using atom_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [diagonal_atom, pow_commutes _ _ (psi_H a g), diagonal_atom]
    exact inverse_pow _ _ (fun y => (HE a g).apply_symm_apply y) _ _

def phiE (g : Layer S T) : Poly A (V I) ≃ₗ[K] Poly A (V I) :=
  { diagonal (H T a) with
    invFun := diagonal (HE a g).symm.toLinearMap
    left_inv := psi_phi a g
    right_inv := phi_psi a g }

theorem phiE_apply (g : Layer S T) (x : Poly A (V I)) :
    phiE a g x = diagonal (H T a) x := rfl

end Shift

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDConjugate -/
section
/-!
# Commutation identities for the graph conjugation
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical


open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Shift
variable [Fintype A] {T : Base (V I) (Poly A (V I))} (a : K)

omit [Fintype A] in
theorem H_Z (x : Poly A (V I)) :
    H T a (T.mul Y x) = T.mul Y (H T a x) + a⁻¹ • x := by
  rw [H_apply, H_apply, L_apply, T.leibniz, Y, pderiv_X_self, T.mul_one,
    map_add, L_apply, map_smul, smul_add]
  abel

omit [Fintype A] in
theorem pow_Z (k : ℕ) (x : Poly A (V I)) :
    (H T a ^ (k+1)) (T.mul Y x) = T.mul Y ((H T a ^ (k+1)) x) +
      a⁻¹ • ((↑(k+1):K) • ((H T a ^ k) x)) := by
  induction k with
  | zero =>
    rw [pow_one, pow_zero, Nat.cast_one, one_smul]
    exact H_Z a _
  | succ k ih =>
    rw [pow_succ' _ (k+1), mul_apply_eq_comp, ih, map_add, map_smul, map_smul,
      H_Z, mul_apply_eq_comp, Nat.cast_succ (k+1), add_smul, one_smul, smul_add,
      ← mul_apply_eq_comp (H T a) (H T a ^ k), ← pow_succ']
    abel

variable (h : Layer R S) (g : Layer S T)
include h g

theorem phi_mul (p : Pol I) (x : Poly A (V I)) :
    diagonal (H T a) (T.mul (ins (ins p)) x) =
      T.mul (ins (ins p)) (diagonal (H T a) x) := by
  induction x using atom_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [diagonal_atom, pow_commutes _ _ (mul_H a (ins p)), g.mul_mono, h.mul_mono,
      diagonal_atom]

theorem phi_der_x (i : I) (x : Poly A (V I)) :
    diagonal (H T a) (T.der (some (some i)) x) =
      T.der (some (some i)) (diagonal (H T a) x) := by
  induction x using atom_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [diagonal_atom, pow_commutes _ _ (der_H a (some (some i))), g.der_mono,
      h.der_mono, diagonal_atom]

theorem phi_Y (x : Poly A (V I)) :
    diagonal (H T a) (T.mul (ins Y) x) = T.mul (ins Y) (H T a (diagonal (H T a) x)) := by
  induction x using atom_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [g.mul_mono, h.Y_mono, diagonal_atom, diagonal_atom, ← mul_apply_eq_comp (H T a),
      ← pow_succ', pow_commutes _ _ (mul_H a Y), g.mul_mono, h.Y_mono]

theorem phi_der_y (x : Poly A (V I)) :
    H T a (diagonal (H T a) (T.der (some none) x)) =
      T.der (some none) (diagonal (H T a) x) := by
  induction x using atom_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j k f =>
    rw [diagonal_atom, pow_commutes _ _ (der_H a (some none)), g.der_mono]
    cases k with
    | zero => simp [h.d_zero]
    | succ k =>
      rw [h.d_succ, map_smul, map_smul, map_smul, map_smul, diagonal_atom, pow_succ',
        mul_apply_eq_comp]

theorem phi_Z (x : Poly A (V I)) :
    diagonal (H T a) (T.mul Y x) = T.mul Y (diagonal (H T a) x) +
      a⁻¹ • T.mul (ins Y) (diagonal (H T a) (T.der (some none) x)) := by
  induction x using atom_ind with
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    abel
  | zero => simp
  | h j k f =>
    rw [g.Y_mono, diagonal_atom, diagonal_atom, g.der_mono]
    cases k with
    | zero =>
      rw [pow_zero, h.d_zero, map_zero, map_zero, map_zero, smul_zero, add_zero,
        ← g.Y_mono]
      rfl
    | succ k =>
      rw [h.d_succ, map_smul, map_smul, map_smul, diagonal_atom,
        pow_commutes _ _ (mul_H a Y), g.mul_mono, h.Y_mono, ← g.Y_mono, pow_Z]

theorem phi_tail (P Q : Pol I) (x : Poly A (V I)) :
    diagonal (H T a) (T.mul (tail P Q) x) = T.mul (tail P Q) (diagonal (H T a) x) -
      a⁻¹ • T.mul (ins (Y * ins Q)) (diagonal (H T a) (T.der (some none) x)) := by
  rw [tail, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, phi_mul a h g,
    mul_comm Y (ins (ins Q)), ← T.mul_mul, ← T.mul_mul, phi_mul a h g, phi_Z a h g,
    map_add, map_smul, T.mul_comm (ins (ins Q)) (ins Y), T.mul_mul (ins Y),
    ← map_mul, sub_add_eq_sub_sub]

omit h g [Fintype A] in
theorem H_tail (P Q : Pol I) (x : Poly A (V I)) :
    H T a (T.mul (tail P Q) x) = T.mul (tail P Q) (H T a x) -
      a⁻¹ • T.mul (ins (ins Q)) x := by
  rw [tail, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
    ← mul_H, ← T.mul_mul, H_Z, ← mul_H, ← T.mul_mul, sub_add_eq_sub_sub]

end Shift

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDStraighten -/
section
/-!
# The conjugated graph differential in polynomial coordinates
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical


open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Shift
variable [Fintype A] {T : Base (V I) (Poly A (V I))} (a : K)

variable (h : Layer R S) (g : Layer S T) (P Q : Pol I)
include h g

theorem phi_rel (x : Poly A (V I)) :
    diagonal (H T a) (T.mul (ins (rel Q)) x) =
      diagonal (H T a) x - T.mul (ins (Y * ins Q)) (H T a (diagonal (H T a) x)) := by
  rw [rel, map_sub, map_one, map_sub, LinearMap.sub_apply, T.mul_one, map_sub,
    map_mul, ← T.mul_mul, phi_Y a h g, phi_mul a h g, ← mul_H, T.mul_mul]

theorem phi_z (ha : a ≠ 0) (x : Poly A (V I)) :
    diagonal (H T a) (T.twist a (graph P Q) none x) =
      T.mul (ins (rel Q)) (a • H T a (diagonal (H T a) x)) := by
  rw [Base.twist_apply, pderiv_z_graph, map_add, map_smul, phi_der_z a g, phi_rel a h g,
    rel, map_sub, map_one, map_sub, LinearMap.sub_apply, T.mul_one, map_smul, smul_sub]
  have hscale (v : Poly A (V I)) : a • H T a v = a • v + T.der none v := by
    rw [H_apply, L_apply, smul_add, smul_inv_smul₀ ha]
  rw [hscale]
  abel

theorem phi_y (ha : a ≠ 0) (x : Poly A (V I)) :
    diagonal (H T a) (T.twist a (graph P Q) (some none) x) =
      T.mul (ins (rel Q)) (diagonal (H T a) (T.der (some none) x)) +
        a • T.mul (tail P Q) (diagonal (H T a) x) := by
  rw [Base.twist_apply, pderiv_y_graph, map_add, map_smul, phi_tail a h g,
    smul_sub, smul_inv_smul₀ ha, rel, map_sub, map_one, map_sub,
    LinearMap.sub_apply, T.mul_one]
  abel

theorem phi_delta (P Q : Pol I) (x : Poly A (V I)) :
    diagonal (H T a) (T.mul (ins Y * tail P Q) x) =
      T.mul (ins Y * tail P Q) (H T a (diagonal (H T a) x)) -
        a⁻¹ • T.mul (ins (Y * ins Q)) (diagonal (H T a) x) -
        a⁻¹ • T.mul (ins (Y^2 * ins Q)) (T.der (some none) (diagonal (H T a) x)) := by
  rw [← T.mul_mul, phi_Y a h g, phi_tail a h g, map_sub, H_tail, map_smul,
    ← mul_H, phi_der_y a h g, map_sub, map_sub, map_smul, map_smul,
    T.mul_mul, T.mul_mul, T.mul_mul, ← map_mul, ← map_mul, ← mul_assoc, ← sq]

theorem phi_x (ha : a ≠ 0) (i : I) (x : Poly A (V I)) :
    diagonal (H T a) (T.twist a (graph P Q) (some (some i)) x) =
      conn T a P Q i (diagonal (H T a) x) := by
  simp only [Base.twist_apply, pderiv_x_graph, deltaX, conn, delta,
    LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply]
  rw [map_add, map_smul, phi_der_x a h g, phi_delta a h g, H_apply, L_apply,
    map_add, map_smul, smul_sub, smul_sub, smul_add, smul_inv_smul₀ ha, smul_inv_smul₀ ha,
    smul_inv_smul₀ ha]
  abel

def polynomial (h : Layer R S) (g : Layer S T) (ha : a ≠ 0) :
    Straightening T a P Q where
  phi := phiE a g
  H := (HE a g).trans (LinearEquiv.smulOfNeZero _ _ _ ha)
  z := phi_z a h g P Q ha
  y := phi_y a h g P Q ha
  x := phi_x a h g P Q ha

end Shift

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDSubstitution -/
section
/-!
# Polynomial substitution and division in a tagged chart
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Eval
variable [Fintype A] (R S) (r : Pol I)

def atRoot : Poly A (Option I) →ₗ[K] Poly A I :=
  onMono (fun j => R.mul (r^j))

def col : ℕ → Poly A I →ₗ[K] Poly A (Option I)
  | 0 => 0
  | j+1 => mono j + (col j).comp (R.mul r)

def quotient : Module.End K (Poly A (Option I)) := onMono (col R r)

theorem atRoot_mono (j : ℕ) (f : Poly A I) :
    atRoot R r (mono j f) = R.mul (r^j) f := onMono_apply _ _ _

theorem atRoot_zero (f : Poly A I) : atRoot R r (mono 0 f) = f := by
  rw [atRoot_mono, pow_zero, R.mul_one]

theorem quotient_mono (j : ℕ) (f : Poly A I) :
    quotient R r (mono j f) = col R r j f := onMono_apply _ _ _

theorem quotient_zero (f : Poly A I) : quotient R r (mono 0 f) = 0 := by
  rw [quotient_mono, col, LinearMap.zero_apply]

theorem quotient_succ (j : ℕ) (f : Poly A I) :
    quotient R r (mono (j+1) f) = mono j f + quotient R r (mono j (R.mul r f)) := by
  rw [quotient_mono, quotient_mono, col]
  rfl

variable {R S}
variable (h : Layer R S)
include h

theorem ev_mul (q : Pol I) (x : Poly A (Option I)) :
    atRoot R r (S.mul (ins q) x) = R.mul q (atRoot R r x) := by
  induction x using mono_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | zero => simp
  | h j f => rw [h.mul_mono, atRoot_mono, atRoot_mono, R.mul_comm]

theorem ev_Y (x : Poly A (Option I)) : atRoot R r (S.mul Y x) = R.mul r (atRoot R r x) := by
  induction x using mono_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | zero => simp
  | h j f => rw [h.Y_mono, atRoot_mono, atRoot_mono, R.mul_mul, pow_succ']

theorem ev_der (i : I) (x : Poly A (Option I)) :
    R.der i (atRoot R r x) = atRoot R r (S.der (some i) x) +
      R.mul (pderiv i r) (atRoot R r (S.der none x)) := by
  induction x using mono_ind with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | zero => simp
  | h j f =>
    cases j with
    | zero => rw [atRoot_zero, h.der, atRoot_zero, h.d_zero, map_zero, map_zero, add_zero]
    | succ j =>
      rw [atRoot_mono, R.leibniz, h.der_mono, h.d_succ, map_smul, map_smul,
        atRoot_mono, atRoot_mono, pderiv_pow, Nat.succ_sub_one,
        show (↑(j+1) : Pol I) = C (↑(j+1) : K) by rw [map_natCast],
        mul_assoc, ← R.mul_mul, R.mul_C, R.mul_mul, mul_comm (r^j), add_comm]

theorem div_mul (q : Pol I) (x : Poly A (Option I)) :
    quotient R r (S.mul (ins q) x) = S.mul (ins q) (quotient R r x) := by
  induction x using mono_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | zero => simp
  | h j f =>
    induction j generalizing f with
    | zero => rw [h.mul, quotient_zero, quotient_zero, map_zero]
    | succ j ih =>
      rw [h.mul_mono, quotient_succ, quotient_succ, map_add, h.mul_mono, ← ih,
        h.mul_mono, R.mul_comm]

theorem div_root (x : Poly A (Option I)) :
    quotient R r (S.mul (Y - ins r) x) = x := by
  induction x using mono_ind with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => simp
  | h j f =>
    rw [map_sub, LinearMap.sub_apply, h.Y_mono, h.mul_mono, map_sub, quotient_succ]
    abel

theorem decomposition (x : Poly A (Option I)) :
    S.mul (Y - ins r) (quotient R r x) = x - mono 0 (atRoot R r x) := by
  induction x using mono_ind with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | zero => simp
  | h j f =>
    induction j generalizing f with
    | zero => rw [quotient_zero, map_zero, atRoot_zero, sub_self]
    | succ j ih =>
      rw [quotient_succ, map_add, ih, map_sub, LinearMap.sub_apply, h.Y_mono,
        h.mul_mono, atRoot_mono, atRoot_mono, R.mul_mul, pow_succ]
      abel

theorem kernel (x : Poly A (Option I)) (hx : atRoot R r x = 0) :
    S.mul (Y - ins r) (quotient R r x) = x := by
  rw [decomposition r h, hx, map_zero, sub_zero]

omit h in
theorem tame_eval {d : ℕ} (hR : Bounded R) (hr : Tame r 1 d) :
    TameMap (atRoot R r) := by
  apply tame_onMono (d+1) 1 0
  intro j f c n hc hf
  rw [atRoot_mono]
  exact (hR (hr.pow j) hf).weak (by simp) (by nlinarith)

omit h in
theorem box_div {d : ℕ} (hR : Bounded R) (hr : Tame r 1 d)
    (j : ℕ) (f : Poly A I) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hf : Box f c n) :
    Box (quotient R r (mono j f)) c ((d+1)*j+n) := by
  induction j generalizing f n with
  | zero => rw [quotient_zero]; exact Box.zero hc
  | succ j ih =>
    rw [quotient_succ]
    refine ((hf.lift j).weak le_rfl (by nlinarith)).add ?_
    exact (ih _ _ (show Box (R.mul r f) c (d+n) by simpa using hR hr hf)).weak
      le_rfl (by nlinarith)

omit h in
theorem tame_div {d : ℕ} (hR : Bounded R) (hr : Tame r 1 d) :
    TameMap (quotient R r) := by
  apply tame_onMono (d+1) 1 0
  intro j f c n hc hf
  exact (box_div r hR hr j f n c hc hf).weak (by simp) (by nlinarith)

end Eval

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDInjective -/
section
/-!
# Injectivity of the localization relation in the vertical complex
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {A B I J : Type}

open Dwork TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Narrow
open TgfqtLongProof.Polar.Forms (expn expn_at)
variable [Fintype A] [Fintype I]

theorem vanish_coord (F : Module.End K (Space A I)) (hF : Regular F) (u : Index I)
    (h : ∀ x a, ((F (embed A I x) a).val u) = 0) (x : Space A I) (a : A) :
    (F x a).val u = 0 := by
  obtain ⟨r,w,rfl⟩ := stage_exists x
  obtain ⟨s,U,hU⟩ := hF r
  let P : Stage A I s →L[K] Stage A I s :=
    ContinuousLinearMap.pi fun b =>
      ((WeightedC0.coordCLM u).comp (ContinuousLinearMap.proj b)).smulRight (basic 2 s u)
  have hn : P.comp U = 0 := by
    apply stage_ext
    intro b v
    funext e
    change U (enter r (atom b v)) e u • basic 2 s u = 0
    have hv : U (enter r (atom b v)) e u = 0 := by
      change (Gysin.insert s (U (enter r (atom b v))) e).val u = 0
      rw [hU, insert_enter]
      exact h _ _
    rw [hv, zero_smul]
  rw [← hU w]
  change U w a u = 0
  have hz : U w a u • basic 2 s u = 0 :=
    congrFun (DFunLike.congr_fun hn w) a
  have hz' := DFunLike.congr_fun hz u
  simpa [basic, WeightedC0.single_apply] using hz'

omit [Fintype A] [Fintype I] in
theorem coeff_large_power (p : Pol I) (u : I →₀ ℕ) (i : I) (n : ℕ) (hn : u i < n) :
    (X i ^ n * p).coeff u = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun m hm => ?_
  rw [coeff_X_pow]
  split
  · rename_i h
    rw [HasAntidiagonal.mem_antidiagonal, ← h] at hm
    have h' := DFunLike.congr_fun hm i
    rw [Finsupp.add_apply,Finsupp.single_eq_same] at h'
    omega
  · rw [zero_mul]

variable (t : I) (α : A → K) (hα : ∀ a, ‖α a‖ ≤ 1)

omit [Fintype I] in
theorem pp_layer : Layer (ppPoly t α) (ppPoly (some t) α) where
  y f a := ppPoly_mul_X_ne α (by simp : (none : Option I) ≠ some t) f a
  dy f a := ppPoly_der_ne α (by simp : (none : Option I) ≠ some t) f a
  mul q f := by
    have h : mono 0 f = fun a => ins (f a) := funext (mono_zero_apply _)
    funext a
    rw [h, ppPoly_mul_ins, mono_zero_apply]
  der i f := by
    have h : mono 0 f = fun a => ins (f a) := funext (mono_zero_apply _)
    funext a
    rw [h, ppPoly_der_ins, mono_zero_apply]

omit [Fintype I] in
include hα in
theorem pp_bounded : Bounded (ppPoly t α) := by
  intro q c n f b m hq hf
  exact ppPoly_mul_tame hα hq hf

variable {t}
omit [Fintype I] in
theorem pp_power {i : I} (hi : i ≠ t) (n : ℕ) (x : Poly (Option A) I) (a : Option A) :
    (ppPoly t α).mul (X i ^ n) x a = X i ^ n * x a := by
  induction n with
  | zero => rw [pow_zero, (ppPoly t α).mul_one, one_mul]
  | succ n ih => rw [pow_succ', ← (ppPoly t α).mul_mul, ppPoly_mul_X_ne α hi, ih, mul_assoc]

theorem pp_high {i : I} (hi : i ≠ t) (u : Index I) (n : ℕ) (hn : u i < n)
    (x : Space (Option A) I) (a : Option A) :
    ((pp t α hα).mul (X i ^ n) x a).val u = 0 := by
  refine vanish_coord _ (pp_mul_regular _ _ _ _) u ?_ x a
  intro p tag
  rw [pp_mul_embed, embed_apply, pp_power α hi]
  exact coeff_large_power _ _ _ _ hn

theorem pp_injective {i : I} (hi : i ≠ t) (q : Pol I) :
    Function.Injective ((pp t α hα).mul (1 - X i * q)) := by
  let B := pp t α hα
  have hz (x : Space (Option A) I) (hx : B.mul (1 - X i * q) x = 0) : x = 0 := by
    rw [map_sub, LinearMap.sub_apply, B.mul_one, sub_eq_zero] at hx
    have he (n : ℕ) : x = B.mul ((X i*q)^n) x := by
      induction n with
      | zero => rw [pow_zero, B.mul_one]
      | succ n ih => rw [pow_succ', ← B.mul_mul, ← ih, ← hx]
    funext a
    apply Subtype.ext
    funext u
    rw [he (u i + 1), mul_pow, ← B.mul_mul]
    exact pp_high α hα hi _ _ (Nat.lt_succ_self _) _ _
  intro x y hxy
  exact sub_eq_zero.mp (hz _ (by rw [map_sub (B.mul _), show B.mul _ x = B.mul _ y from hxy,
    sub_self]))

theorem pp_rel_injective (t : I) (Q : Pol I) :
    Function.Injective ((pp (some (some t)) α hα).mul (ins (rel Q))) := by
  rw [rel, map_sub, map_one, map_mul, show ins (Y (I:=I)) = X (some none) from rename_X _ _]
  exact pp_injective α hα (by simp) _

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDExtend -/
section
/-!
# Dagger substitution at the graph and division by its equation
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {A B I J : Type}

variable [Fintype A] [Fintype I] [Fintype J]

omit [Fintype A] in
theorem regular_sub {F G : Space A I →ₗ[K] Space B J} (hF : Regular F)
    (hG : Regular G) : Regular (F-G) := by
  have he : F-G = F + (-1:K) • G := by module
  rw [he]
  exact hF.add (hG.smul _)

theorem regular_eq {F G : Space A I →ₗ[K] Space B J} (hF : Regular F)
    (hG : Regular G) (h : ∀ f, F (embed A I f) = G (embed A I f)) (x : Space A I) :
    F x = G x := DFunLike.congr_fun (hF.ext hG fun _ _ => h _) x

theorem extend_inverse {F G : Module.End K (Poly A I)}
    (hF : TameMap F) (hG : TameMap G) (h : ∀ f, F (G f) = f) (x : Space A I) :
    hF.extend (hG.extend x) = x := by
  refine regular_eq (hF.regular.comp hG.regular) Regular.id ?_ x
  intro f
  simp only [LinearMap.comp_apply, TameMap.extend_embed, h, LinearMap.id_apply]

def extendEquiv {F G : Module.End K (Poly A I)}
    (hF : TameMap F) (hG : TameMap G) (h : ∀ f, F (G f) = f) (k : ∀ f, G (F f) = f) :
    Space A I ≃ₗ[K] Space A I :=
  { hF.extend with
    invFun := hG.extend
    left_inv := extend_inverse hG hF k
    right_inv := extend_inverse hF hG h }

variable (t : I) (α : A → K) (hα : ∀ a, ‖α a‖ ≤ 1)
variable (P : Pol I) {d : ℕ} (hP : Tame P 1 d)

omit [Fintype I] in
include hP in
theorem tame_root : Tame (Y * ins P) 1 (1 + d) := by
  simpa only [one_mul, Y] using (Tame.variable' none).mul (tame_ins hP)

def substitution (hP : Tame P 1 d) :
    Substitution (pp (some t) α hα) (pp (some (some t)) α hα) P := by
  let s := some t
  let r := Y * ins P
  let h := pp_layer s α
  let he := Eval.tame_eval r (pp_bounded s α hα) (tame_root P hP)
  let hd := Eval.tame_div r (pp_bounded s α hα) (tame_root P hP)
  let hm := tame_mono (I:=Option I) (A:=Option A) 0
  let v := pp_mul_regular s α hα
  let w := pp_mul_regular (some s) α hα
  let dv := pp_der_regular s α hα
  let dw := pp_der_regular (some s) α hα
  refine ⟨he.extend, hd.extend, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨hm.extend x, regular_eq (he.regular.comp hm.regular) Regular.id ?_ x⟩
    intro f
    simp only [LinearMap.comp_apply, TameMap.extend_embed, Eval.atRoot_zero, LinearMap.id_apply]
  · intro q x
    refine regular_eq (he.regular.comp (w (ins q))) ((v q).comp he.regular) ?_ x
    intro f
    simp only [LinearMap.comp_apply, TameMap.extend_embed, pp_mul_embed, Eval.ev_mul r h]
  · intro x
    refine regular_eq (he.regular.comp (w Y)) ((v r).comp he.regular) ?_ x
    intro f
    simp only [LinearMap.comp_apply, TameMap.extend_embed, pp_mul_embed, Eval.ev_Y r h]
  · intro i x
    refine regular_eq ((dv i).comp he.regular)
      ((he.regular.comp (dw (some i))).add
        ((v (pderiv i r)).comp (he.regular.comp (dw none)))) ?_ x
    intro f
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TameMap.extend_embed, pp_mul_embed,
      pp_der_embed, Eval.ev_der r h, map_add]
  · intro x hx
    have hz : (pp (some s) α hα).mul (root P) (hd.extend x) = x - hm.extend (he.extend x) := by
      refine regular_eq ((w (root P)).comp hd.regular)
        (regular_sub Regular.id (hm.regular.comp he.regular)) ?_ x
      intro f
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        TameMap.extend_embed, pp_mul_embed]
      change embed _ _ ((ppPoly (some s) α).mul (Y - ins r) _) = _
      rw [Eval.decomposition r h, map_sub]
    rw [hx, map_zero, sub_zero] at hz
    exact hz
  · intro x
    refine regular_eq (hd.regular.comp (w (root P))) Regular.id ?_ x
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, TameMap.extend_embed, pp_mul_embed]
    change embed _ _ (Eval.quotient _ r ((ppPoly (some s) α).mul (Y - ins r) f)) = _
    rw [Eval.div_root r h]
  · intro q x
    refine regular_eq (hd.regular.comp (w (ins q))) ((w (ins q)).comp hd.regular) ?_ x
    intro f
    simp only [LinearMap.comp_apply, TameMap.extend_embed, pp_mul_embed, Eval.div_mul r h]

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDDagger -/
section
/-!
# Straightening the two graph directions on the overconvergent module
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {A B I J : Type}

variable [Fintype A] [Fintype I]
variable (t : I) (α : A → K) (hα : ∀ a, ‖α a‖ ≤ 1) (a : K)

theorem twist_regular (F : Pol I) (i : I) : Regular ((pp t α hα).twist a F i) :=
  (pp_der_regular t α hα i).add ((pp_mul_regular t α hα _).smul a)

theorem twist_embed (F : Pol I) (i : I) (f : Poly (Option A) I) :
    (pp t α hα).twist a F i (embed _ _ f) = embed _ _ ((ppPoly t α).twist a F i f) := by
  rw [Base.twist_apply, Base.twist_apply, pp_der_embed, pp_mul_embed, map_add, map_smul]

theorem conn_regular (t : V I) (P Q : Pol I) (i : I) :
    Regular (conn (pp t α hα) a P Q i) := by
  let m := pp_mul_regular t α hα
  let d := pp_der_regular t α hα
  exact regular_sub (((regular_sub (d _) ((m _).comp (d _))).add
    ((m _).comp (d _))).add ((m _).smul a)) (m _)

theorem conn_embed (t : V I) (P Q : Pol I) (i : I) (f : Poly (Option A) (V I)) :
    conn (pp t α hα) a P Q i (embed _ _ f) =
      embed _ _ (conn (ppPoly t α) a P Q i f) := by
  simp only [conn, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, pp_der_embed, pp_mul_embed, map_add, map_sub, map_smul]

variable {a}
theorem norm_ne (ha : ‖a‖ = (2:ℝ)⁻¹) : a ≠ 0 := by
  rintro rfl
  norm_num at ha

open Shift

set_option maxHeartbeats 1000000 in
def straighten (P Q : Pol I) (ha : ‖a‖ = (2:ℝ)⁻¹) :
    Straightening (pp (some (some t)) α hα) a P Q := by
  let v := some (some t)
  let h := pp_layer t α
  let g := pp_layer (some t) α
  let hm := pp_mul_regular v α hα
  let hd := pp_der_regular v α hα
  let ht := twist_regular v α hα a (graph P Q)
  let hp := tame_phi g ha
  let hi := tame_psi g ha
  let hh := tame_H g ha
  let hj := tame_J g ha
  let φ := extendEquiv hp hi (phi_psi a g) (psi_phi a g)
  let u := extendEquiv hh hj (fun x => (HE a g).apply_symm_apply x)
    (fun x => (HE a g).symm_apply_apply x)
  let mul := LinearEquiv.smulOfNeZero K (Space (Option A) (V I)) a (norm_ne ha)
  refine ⟨φ, u.trans mul, ?_, ?_, ?_⟩
  · intro x
    refine regular_eq (hp.regular.comp (ht none))
      ((hm (ins (rel Q))).comp ((hh.regular.comp hp.regular).smul a)) ?_ x
    intro f
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, twist_embed, TameMap.extend_embed]
    rw [phi_z a h g P Q (norm_ne ha), ← map_smul (embed _ _), pp_mul_embed]
  · intro x
    refine regular_eq (hp.regular.comp (ht (some none)))
      (((hm (ins (rel Q))).comp (hp.regular.comp (hd (some none)))).add
        (((hm (tail P Q)).comp hp.regular).smul a)) ?_ x
    intro f
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      twist_embed, TameMap.extend_embed, pp_der_embed, pp_mul_embed]
    rw [phi_y a h g P Q (norm_ne ha), map_add, map_smul]
  · intro i x
    refine regular_eq (hp.regular.comp (ht (some (some i))))
      ((conn_regular α hα a v P Q i).comp hp.regular) ?_ x
    intro f
    simp only [LinearMap.comp_apply, twist_embed, TameMap.extend_embed, conn_embed]
    rw [phi_x a h g P Q (norm_ne ha)]

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrD -/
section
/-!
# Reduction of the localized graph complex to the rational connection
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {A I : Type} [Fintype A] [Fintype I] (t : I)
    (α : A → K) (hα : ∀ a, ‖α a‖ ≤ 1) {a : K} (P Q : Pol I) {n : ℕ}

theorem graph_vertical (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n) :
    ∃ L, Vertical ((pp (some (some t)) α hα).twist a (graph P Q))
      (rational (pp (some t) α hα) a P Q) L :=
  ⟨_, (straighten t α hα P Q ha).vertical (substitution t α hα P hP)
    (norm_ne ha) (pp_rel_injective α hα t Q)⟩

theorem graph_low [LinearOrder I] (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    (h : Low (rational (pp (some t) α hα) a P Q)) :
    Low ((pp (some (some t)) α hα).twist a (graph P Q)) := by
  obtain ⟨_,hv⟩ := graph_vertical t α hα P Q ha hP
  exact hv.low ((pp _ _ _).twist_comm _ _) h

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDRelative -/
section
/-!
# Relative vertical reduction and the parameter connection
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem Vertical.restrict {J : Type} {D : V I → Module.End K M}
    {d : I → Module.End K N} {L : M →ₗ[K] N} (h : Vertical D d L) (e : J → I) :
    Vertical (D ∘ Option.map (Option.map e)) (d ∘ e) L where
  surj := h.surj
  inj := h.inj
  regular := h.regular
  kernel := h.kernel
  horiz i := h.horiz (e i)

variable {A : Type} [Fintype A] [LinearOrder I] [Fintype I]
    (α : A → K) (hα : ∀ a, ‖α a‖ ≤ 1) {a : K} (P Q : Pol (Option I)) {n : ℕ}

theorem graph_low_rel (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    (h : Low (rational (pp (some none) α hα) a P Q ∘ some)) :
    Low ((pp (some (some none)) α hα).twist a (graph P Q) ∘
      Option.map (Option.map some)) := by
  obtain ⟨_,hv⟩ := graph_vertical none α hα P Q ha hP
  exact (hv.restrict some).low (fun _ _ => (pp _ _ _).twist_comm _ _ _ _) h

theorem graph_horizontal (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    {B : ℕ} (h : Horizontal (rational (pp (some none) α hα) a P Q ∘ some)
      (rational (pp (some none) α hα) a P Q none) B) :
    Horizontal ((pp (some (some none)) α hα).twist a (graph P Q) ∘
      Option.map (Option.map some))
      ((pp (some (some none)) α hα).twist a (graph P Q) (some (some none))) B := by
  obtain ⟨_,hv⟩ := graph_vertical none α hα P Q ha hP
  exact (hv.restrict some).horizontal _ _ (hv.horiz none) h

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDOne -/
section
/-!
# Vanishing in the two lowest degrees of an affine graph complex
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin TgfqtLongProof.EvalSum.Affine
open TgfqtLongProof.Polar.Forms (Form Tame exterior)

namespace Tag
variable {I : Type} [Fintype I] (t : I)

def empty : Empty → K := Empty.elim

theorem empty_norm : ∀ a, ‖empty a‖ ≤ 1 := fun a => a.elim

omit [Fintype I] in
theorem empty_mul (P : Pol I) (f : Poly (Option Empty) I) :
    (ppPoly t empty).mul P f none = P * f none := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [Base.mul_C, Pi.smul_apply, C_mul']
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, add_mul]
  | mul_X p i hp =>
    rw [← Base.mul_mul, hp, mul_assoc]
    by_cases hi : i = t
    · subst i
      rw [ppPoly_X, ppX_none]
      simp
    · rw [ppPoly_mul_X_ne _ hi]

omit [Fintype I] in
theorem empty_der (i : I) (f : Poly (Option Empty) I) :
    (ppPoly t empty).der i f none = pderiv i (f none) := by
  by_cases hi : i = t
  · subst i
    exact ppD_none _ _
  · exact ppPoly_der_ne _ hi _ _

def diag (U : Module.End K (Dagger I)) : Module.End K (Space (Option Empty) I) :=
  LinearMap.pi fun a => U.comp (LinearMap.proj a)

theorem regular_diag (U : Module.End K (Dagger I)) (hu : AtRadius U) :
    Regular (diag U) := by
  intro r
  obtain ⟨M,hM⟩ := hu r
  exact ⟨r, ContinuousLinearMap.pi (fun i => M.comp (ContinuousLinearMap.proj i)),
    fun x => funext fun i => hM _⟩

theorem empty_twist (a : K) (F : Pol I) (i : I) :
    (pp t empty empty_norm).twist a F i = diag ((regularBase I).twist a F i) := by
  have hr : AtRadius ((regularBase I).twist a F i) :=
    (regularBase_der_radius i).add ((regularBase_mul_radius _).smul a)
  refine (twist_regular _ _ _ _ _ _).ext (regular_diag _ hr) ?_
  intro tag u
  let p := atom tag u
  rw [twist_embed]
  funext b
  cases b with
  | some e => exact e.elim
  | none =>
    change polyInput I ((ppPoly t empty).twist a F i p none) =
      (regularBase I).twist a F i (polyInput I (p none))
    rw [Base.twist_apply, Base.twist_apply, Pi.add_apply, Pi.smul_apply, empty_der,
      empty_mul, regular_der, regular_mul, map_add, map_smul]

def put (I : Type) [Fintype I] : Dagger I →ₗ[K] Space (Option Empty) I :=
  LinearMap.pi fun _ => LinearMap.id

def get (I : Type) [Fintype I] : Space (Option Empty) I →ₗ[K] Dagger I :=
  LinearMap.proj none

theorem up (a : K) (F : Pol I) (i : I) (x : Dagger I) :
    put I ((regularBase I).twist a F i x) =
      (pp t empty empty_norm).twist a F i (put I x) := by
  rw [empty_twist]
  rfl

theorem down (a : K) (F : Pol I) (i : I) (x : Space (Option Empty) I) :
    get I ((pp t empty empty_norm).twist a F i x) =
      (regularBase I).twist a F i (get I x) := by
  rw [empty_twist]
  rfl

end Tag

open Tag
variable {I : Type} [Fintype I] [LinearOrder I]

theorem graph_lower (t : I) {a : K} {n : ℕ} (P Q : Pol I)
    (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n) (f : Form (V I) (Dagger (V I)))
    (hf : ∀ S, 2 ≤ S.card → f S = 0)
    (hc : exterior ((regularBase _).twist a (graph P Q)) f = 0) :
    ∃ y, exterior ((regularBase _).twist a (graph P Q)) y = f := by
  let D := (regularBase _).twist a (graph P Q)
  let F := (pp (some (some t)) Tag.empty empty_norm).twist a (graph P Q)
  let g := put _ ∘ f
  have hg : exterior F g = 0 := by
    funext S
    unfold g
    rw [← exterior_map D F (put _) (up _ _ _ ) f S]
    change exterior D f = 0 at hc
    rw [hc, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hs : Split.hi (Split.hi g) = 0 := by
    funext S
    unfold Split.hi g
    rw [Function.comp_apply, hf, map_zero, Pi.zero_apply]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _),
      card_insert_of_notMem (by simp)]
    omega
  obtain ⟨_,hv⟩ := graph_vertical t Tag.empty empty_norm P Q ha hP
  obtain ⟨y,hy⟩ := hv.lower ((pp _ _ _).twist_comm _ _) g hs hg
  refine ⟨get _ ∘ y,?_⟩
  funext S
  rw [← exterior_map F D (get _) (down _ _ _) y S]
  change exterior F y = g at hy
  rw [hy]
  rfl

theorem graph_one {a : K} {n : ℕ} (P Q : Pol (Fin 1))
    (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    (f : Form (V (Fin 1)) (Dagger (V (Fin 1))))
    (hf : ∀ S, 2 ≤ S.card → f S = 0)
    (hc : exterior ((regularBase _).twist a (graph P Q)) f = 0) :
    ∃ y, exterior ((regularBase _).twist a (graph P Q)) y = f :=
  graph_lower 0 P Q ha hP f hf hc

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end
