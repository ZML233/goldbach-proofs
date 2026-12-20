import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFlagDelta
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLiftBaseMonic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDExact

/- GrDBridgeDefs -/
section
/-!
# Identifying relative coordinates with the rational graph quotient
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

namespace Family
variable (A : Family n K N)

def q : RingPoly n := ∏ j, A.L j

def p : RingPoly n := ∑ j, A.γ j • ∏ k ∈ univ.erase j, A.L k

abbrev BridgeVar (n : ℕ) := Option (Var n)
abbrev BridgePoly (n N : ℕ) := Poly (MonicBase.Tag N) (BridgeVar n)
abbrev BridgeSpace (n N : ℕ) := Space (MonicBase.Tag N) (BridgeVar n)
abbrev ambient := A.base.baseD (some (none : Var n))
abbrev dst := GD.Loc A.ambient A.q
def dstDiff (i : Fin n) := GD.rational A.ambient (dworkGamma 2) A.p A.q (some i)

/-- Coordinate change with a regular lift before taking the quotient. -/
structure Realization (H : A.Comparison) where
  equiv : A.ScalarD ≃ₗ[ℂ_[2]] A.dst
  sec : A.ScalarD →ₗ[ℂ_[2]] BridgeSpace n N
  reg : Regular sec
  lift : ∀ x, GD.locMk A.ambient A.q (sec x) = equiv x
  parameter : ∀ x, sec (A.mulT x) = A.ambient.mul (X (some none)) (sec x)
  conn : ∀ i x, equiv (A.diffScalar H i x) = A.dstDiff i (equiv x)

variable {C : Type} [Fintype C]
    (α : C → ℂ_[2]) (hα : ∀ i, ‖α i‖ ≤ 1)

abbrev ChartBridge := BaseD.Bridge (pp (some (none : Var n)) α hα) A.ambient
abbrev ScalarBridge := BaseD.Bridge (pp () α hα) (A.base.baseD ())

def Assembled (R : ℕ) : Prop :=
  GD.Low (GD.rational (pp (some (none : Var n)) α hα) (dworkGamma 2) A.p A.q ∘ some) ∧
    Generated α hα (dworkGamma 2) A.p A.q R

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeTransfer -/
section
/-!
# Transport between the monic and principal-part base coordinates
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

namespace Transport
variable {I M W : Type} [AddCommGroup M] [Module ℂ_[2] M]
    [AddCommGroup W] [Module ℂ_[2] W]
    {U : GD.Base (Option I) M} {B : GD.Base (Option I) W}

def change (L : M ≃ₗ[ℂ_[2]] W)
    (hm : ∀ q x, L (U.mul q x) = B.mul q (L x)) (Q : Pol 2 I) :
    GD.Loc U Q →ₗ[ℂ_[2]] GD.Loc B Q :=
  (GD.locRel U Q).mapQ _ L.toLinearMap (by
    rintro _ ⟨x,rfl⟩
    exact ⟨L x,(hm _ _).symm⟩)

theorem change_mk (L : M ≃ₗ[ℂ_[2]] W)
    (hm : ∀ q x, L (U.mul q x) = B.mul q (L x)) (Q : Pol 2 I) (x : M) :
    change L hm Q (GD.locMk U Q x) = GD.locMk B Q (L x) := rfl

variable [Fintype I] {A C : Type} [Fintype A] [Fintype C]
    {R : GD.Base (Option I) (Space A (Option I))}
    {S : GD.Base (Option I) (Space C (Option I))} (B : BaseD.Bridge R S)

omit [Fintype A] [Fintype C] in
theorem change_rational (a : ℂ_[2]) (P Q : Pol 2 I) (i : I) (x : GD.Loc R Q) :
    change B.equiv B.mul Q (GD.rational R a P Q i x) =
      GD.rational S a P Q i (change B.equiv B.mul Q x) := by
  obtain ⟨y,rfl⟩ := GD.locMk_surj _ _ x
  rw [GD.rational_mk, change_mk, change_mk, GD.rational_mk, GD.rationalRep_apply,
    GD.rationalRep_apply]
  change GD.locMk S Q (B.equiv.toLinearMap (_ + _)) = _
  rw [map_add, map_sub, map_smul]
  simp only [LinearEquiv.coe_coe, B.der, B.mul]

omit [Fintype A] [Fintype C] in
theorem mul_inv (q : Pol 2 (Option I)) (x : Space C (Option I)) :
    B.equiv.symm (S.mul q x) = R.mul q (B.equiv.symm x) := by
  apply B.equiv.injective
  rw [B.mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def equiv (Q : Pol 2 I) : GD.Loc R Q ≃ₗ[ℂ_[2]] GD.Loc S Q :=
  { change B.equiv B.mul Q with
    invFun := change B.equiv.symm (mul_inv B) Q
    left_inv := by
      intro x
      obtain ⟨y,rfl⟩ := GD.locMk_surj _ _ x
      exact congrArg (GD.locMk R Q) (B.equiv.symm_apply_apply y)
    right_inv := by
      intro x
      obtain ⟨y,rfl⟩ := GD.locMk_surj _ _ x
      exact congrArg (GD.locMk S Q) (B.equiv.apply_symm_apply y) }

omit [Fintype A] [Fintype C] in
theorem equiv_mk (Q : Pol 2 I) (x : Space A (Option I)) :
    equiv B Q (GD.locMk R Q x) = GD.locMk S Q (B.equiv x) := rfl

omit [Fintype A] [Fintype C] in
theorem equiv_rational (a : ℂ_[2]) (P Q : Pol 2 I) (i : I) (x : GD.Loc R Q) :
    equiv B Q (GD.rational R a P Q i x) =
      GD.rational S a P Q i (equiv B Q x) :=
  change_rational B a P Q i x

end Transport

namespace Family
variable {A : Family n K N} {H : A.Comparison} (E : A.Realization H)
    {C : Type} [Fintype C] {α : C → ℂ_[2]} {hα : ∀ i, ‖α i‖ ≤ 1}

namespace Realization
variable (B : A.ChartBridge α hα) (B₀ : A.ScalarBridge α hα)

abbrev rep (_A : Family n K N) (α : C → ℂ_[2]) (hα : ∀ i, ‖α i‖ ≤ 1) :=
  pp (some (none : Var n)) α hα

def out : A.ScalarD ≃ₗ[ℂ_[2]] GD.Loc (rep A α hα) A.q :=
  E.equiv.trans (Transport.equiv B A.q).symm

theorem out_apply (x : A.ScalarD) :
    Transport.equiv B A.q (E.out B x) = E.equiv x :=
  (Transport.equiv B A.q).apply_symm_apply _

theorem out_conn (i : Fin n) (x : A.ScalarD) :
    E.out B (A.diffScalar H i x) =
      GD.rational (rep A α hα) (dworkGamma 2) A.p A.q (some i) (E.out B x) := by
  apply (Transport.equiv B A.q).injective
  rw [E.out_apply, Transport.equiv_rational, E.out_apply, E.conn]
  rfl

include E B in
theorem low (h : GD.Low (A.diffScalar H)) :
    GD.Low (GD.rational (rep A α hα) (dworkGamma 2) A.p A.q ∘ some) := by
  let D := GD.rational (rep A α hα) (dworkGamma 2) A.p A.q ∘ some
  intro x hx hc
  let f := (E.out B).symm ∘ x
  have hf : (E.out B).toLinearMap ∘ f = x := funext fun _ => (E.out B).apply_symm_apply _
  have he : exterior (A.diffScalar H) f = 0 := by
    funext S
    apply (E.out B).injective
    change (E.out B).toLinearMap _ = (E.out B).toLinearMap _
    rw [GD.exterior_map _ D _ (E.out_conn B), hf]
    change exterior D x = 0 at hc
    simp only [hc, Pi.zero_apply, map_zero]
  obtain ⟨g,hg⟩ := h f (by rw [show f univ = (E.out B).symm (x univ) by rfl, hx]; exact (E.out B).symm.map_zero) he
  refine ⟨(E.out B).toLinearMap ∘ g, ?_⟩
  funext S
  rw [← GD.exterior_map (A.diffScalar H) D _ (E.out_conn B), hg]
  exact congrFun hf _

def shift (L : Space (MonicBase.Tag N) Unit →ₗ[ℂ_[2]] A.ScalarD) :=
  B.shift B₀ (E.sec.comp L)

theorem shift_mk (L : Space (MonicBase.Tag N) Unit →ₗ[ℂ_[2]] A.ScalarD)
    (x : Space (MonicBase.Tag N) Unit) :
    GD.locMk (rep A α hα) A.q (E.shift B B₀ L (B₀.equiv.symm x)) = E.out B (L x) := by
  apply (Transport.equiv B A.q).injective
  rw [Transport.equiv_mk, E.out_apply, shift, BaseD.Bridge.shift]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, E.lift]

include E B B₀ in
theorem generated {R : ℕ} (h : A.GeneratedScalar H R) :
    Generated α hα (dworkGamma 2) A.p A.q R := by
  obtain ⟨L,hL,ht,hg⟩ := h
  refine ⟨fun i => E.shift B B₀ (L i), fun i => B.shift_regular B₀ (E.reg.comp (hL i)), ?_, ?_⟩
  · intro i x
    exact B.shift_mul B₀ (f:=E.sec.comp (L i)) (some none)
      (fun y => by rw [LinearMap.comp_apply, ht, E.parameter, LinearMap.comp_apply]) x
  · intro x
    obtain ⟨w,rfl⟩ := (E.out B).surjective x
    obtain ⟨c,y,hy⟩ := hg w
    refine ⟨fun i => B₀.equiv.symm (c i), (E.out B).toLinearMap ∘ y, ?_⟩
    let D := GD.rational (rep A α hα) (dworkGamma 2) A.p A.q ∘ some
    change E.out B w = (∑ i, GD.locMk (rep A α hα) A.q
      (E.shift B B₀ (L i) (B₀.equiv.symm (c i)))) +
        exterior D ((E.out B).toLinearMap ∘ y) univ
    simp only [E.shift_mk]
    rw [← GD.exterior_map (A.diffScalar H) D _ (E.out_conn B), hy]
    change (E.out B).toLinearMap (_ + _) = _
    rw [map_add, map_sum]
    rfl

end Realization

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeBase -/
section
/-!
# Adding a polynomial variable over the monic base
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

namespace MonicBase
open GD (Y ins mono Layer)
variable {I : Type} [Fintype I] (B : MonicBase N) (t : I)

def raiseRat : FieldOf 2 I →+* FieldOf 2 (Option I) :=
  IsFractionRing.map (j:=(ins (I:=I)).toRingHom)
    (rename_injective _ (Option.some_injective _))

omit [Fintype I] in
theorem raise_put (p : Pol 2 I) : raiseRat (put p) = put (ins p) := by
  change IsFractionRing.map _ (algebraMap (Pol 2 I) (FieldOf 2 I) p) =
    algebraMap (Pol 2 (Option I)) (FieldOf 2 (Option I)) (ins p)
  unfold IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

omit [Fintype I] in
theorem raise_smul (a : ℂ_[2]) (x : FieldOf 2 I) :
    raiseRat (a • x) = a • raiseRat x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← Ratio.putC, raise_put, ins, rename_C,
    Ratio.putC]

omit [Fintype I] in
theorem raise_der (i : I) (x : FieldOf 2 I) :
    Ratio.diff (some i) (raiseRat x) = raiseRat (Ratio.diff i x) := by
  obtain ⟨p,q,_,h⟩ := IsFractionRing.div_surjective (Pol 2 I) x
  change put p / put q = x at h
  rw [← h, map_div₀, raise_put, raise_put, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul, Ratio.apply_put, GD.ins_der, map_mul, map_pow, map_sub,
    map_inv₀, raise_put]

omit [Fintype I] in
theorem raise_nonder (x : FieldOf 2 I) : Ratio.diff none (raiseRat x) = 0 := by
  obtain ⟨p,q,_,h⟩ := IsFractionRing.div_surjective (Pol 2 I) x
  change put p / put q = x at h
  rw [← h, map_div₀, raise_put, raise_put, Derivation.leibniz_div]
  simp [Ratio.apply_put, GD.ins_nonder]

def more (j : ℕ) (u : Index I) : Index (Option I)
  | none => j
  | some i => u i

theorem multi_more (j : ℕ) (u : Index I) :
    multi (X (R:=ℂ_[2])) (more j u) = Y ^ j * ins (multi X u) := by
  rw [multi, Fintype.prod_option, multi, map_prod]
  simp [more, Y, ins]

theorem mono_atom (j : ℕ) (a : Tag N) (u : Index I) :
    mono j (atom a u) = atom a (more j u) := by
  funext b
  rw [GD.mono_apply]
  by_cases h : b = a
  · simp [atom, h, multi_more]
  simp [atom, h]

omit [Fintype I] in
theorem ins_base : ins (B.atVar t) = B.atVar (some t) := by
  simp [atVar, Polynomial.aeval_eq_sum_range, ins]

theorem entry_more (j : ℕ) (a : Tag N) (u : Index I) :
    B.entry (some t) a (more j u) = put Y^j * raiseRat (B.entry t a u) := by
  have hi : idx (some t) a (more j u) = more j (idx t a u) := by
    funext b
    cases a with
    | none => rfl
    | some k =>
      cases b with
      | none => simp [idx, more]
      | some i => by_cases h : i = t <;> simp [idx, more, h]
  have hd : den (some t) a (more j u) = den t a u := by cases a <;> rfl
  rw [entry, entry, hd, hi, map_div₀, map_pow, raise_put, raise_put, ins_base,
    multi_more, map_mul, map_pow, mul_div_assoc]

theorem join_mono (j : ℕ) (f : V N I) :
    B.join (some t) (mono j f) = put Y^j * raiseRat (B.join t f) := by
  have hf : f = ∑ a, ∑ m ∈ (f a).support, (f a).coeff m • atom a (⇑m) :=
    on_columns (LinearMap.id (R:=ℂ_[2])) f
  rw [hf]
  simp only [map_sum, map_smul, mono_atom, join_atom, entry_more, raise_smul, mul_sum,
    mul_smul_comm]

theorem join_mono_zero (f : V N I) :
    B.join (some t) (mono 0 f) = raiseRat (B.join t f) := by
  rw [join_mono, pow_zero, one_mul]

theorem join_y (f : V N (Option I)) :
    B.mul (some t) Y f = fun a => Y * f a := by
  induction f using GD.mono_ind with
  | add x y hx hy =>
    rw [map_add, hx, hy]
    funext a
    simp only [Pi.add_apply, mul_add]
  | zero => simp; rfl
  | h j f =>
    have h : (fun a => Y * mono j f a) = mono (j+1) f := by
      funext a
      rw [GD.mono_apply, GD.mono_apply, pow_succ', mul_assoc]
    rw [h]
    apply B.join_inj (some t)
    rw [join_mul, join_mono, join_mono, pow_succ', mul_assoc]

theorem der_y (f : V N (Option I)) :
    B.der (some t) none f = fun a => pderiv none (f a) := by
  induction f using GD.mono_ind with
  | add x y hx hy =>
    rw [map_add, hx, hy]
    funext a
    simp only [Pi.add_apply, map_add]
  | zero => simp; rfl
  | h j f =>
    have h : (fun a => pderiv none (mono j f a)) =
        (j:ℂ_[2]) • mono (j-1) f := by
      funext a
      rw [Pi.smul_apply, GD.mono_apply, GD.mono_apply, pderiv_mul, GD.ins_nonder,
        pderiv_pow, Y, pderiv_X_self, mul_one, mul_zero, add_zero, mul_assoc,
        ← C_mul', map_natCast]
    rw [h]
    apply B.join_inj (some t)
    rw [join_der, join_mono, map_smul, join_mono, Derivation.leibniz, raise_nonder,
      smul_zero, zero_add, ← map_pow, Ratio.apply_put, pderiv_pow, Y, pderiv_X_self,
      mul_one, map_mul, map_pow]
    rw [show (↑j : Pol 2 (Option I)) = C (↑j : ℂ_[2]) by rw [map_natCast],
      Ratio.putC, smul_eq_mul, Algebra.smul_def]
    ring

theorem layer : Layer (B.baseP t) (B.baseP (some t)) where
  y f a := congrFun (B.join_y t f) a
  dy f a := congrFun (B.der_y t f) a
  mul q f := by
    apply B.join_inj (some t)
    change B.join _ (B.mul _ (ins q) (mono 0 f)) = B.join _ (mono 0 (B.mul _ q f))
    rw [join_mul, join_mono_zero, join_mono_zero, join_mul, map_mul, raise_put]
  der i f := by
    apply B.join_inj (some t)
    change B.join _ (B.der _ (some i) (mono 0 f)) = B.join _ (mono 0 (B.der _ i f))
    rw [join_der, join_mono_zero, join_mono_zero, join_der, raise_der]

end MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeEval -/
section
/-!
# Evaluation at the inverse of the product of the affine forms
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

open GD (mono)
namespace Family
variable (A : Family n K N)

abbrev raw := A.base.baseP (some (none : Var n))
abbrev base0 := A.base.baseP (none : Var n)

theorem q_ne : A.q ≠ 0 := prod_ne_zero_iff.mpr fun j _ => A.L_ne j
theorem put_q_ne : put A.q ≠ 0 := put_ne A.q_ne

theorem tame_q : Tame A.q 1 K := by
  simpa [q] using Tame.prod univ A.L (fun _ => 1) (fun j _ => A.linear_tame j)

theorem den_constant (m : ℕ) : A.den (fun _ => m) = A.q ^ m := by
  rw [den, q, multi, prod_pow]

theorem put_potential : A.potential = put A.p / put A.q := by
  rw [p, map_sum, sum_div, potential]
  refine sum_congr rfl fun j _ => ?_
  have he : A.q = A.L j * ∏ k ∈ univ.erase j, A.L k :=
    (mul_prod_erase _ A.L (mem_univ j)).symm
  rw [map_smul, smul_div_assoc]
  congr 1
  apply (eq_div_iff A.put_q_ne).mpr
  rw [he, map_mul, ← mul_assoc, inv_mul_cancel₀ (put_ne (A.L_ne j)), one_mul]

def value : BridgePoly n N →ₗ[ℂ_[2]] Rat n :=
  GD.onMono fun j => (LinearMap.mulRight ℂ_[2] (put A.q ^ j)⁻¹).comp (A.base.join none)

theorem value_mono (j : ℕ) (f : MonicBase.V N (Var n)) :
    A.value (mono j f) = A.base.join none f / put A.q ^ j := by
  rw [value, GD.onMono_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, div_eq_mul_inv]

theorem value_zero (f : MonicBase.V N (Var n)) :
    A.value (mono 0 f) = A.base.join none f := by rw [value_mono,pow_zero,div_one]

theorem value_inj (j : ℕ) {x y : MonicBase.V N (Var n)}
    (h : A.value (mono j x) = A.value (mono j y)) : x = y := by
  rw [value_mono,value_mono] at h
  exact A.base.join_inj none ((div_left_inj₀ (pow_ne_zero _ A.put_q_ne)).mp h)

theorem value_mul (p : RingPoly n) (x : BridgePoly n N) :
    A.value (A.raw.mul (GD.ins p) x) = put p * A.value x := by
  induction x using GD.mono_ind with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | zero => simp
  | h j f =>
    rw [(A.base.layer none).mul_mono, value_mono, value_mono]
    change A.base.join _ (A.base.mul _ p f) / _ = _
    rw [MonicBase.join_mul, mul_div_assoc]

theorem value_y (x : BridgePoly n N) :
    A.value (A.raw.mul GD.Y x) = A.value x / put A.q := by
  induction x using GD.mono_ind with
  | add x y hx hy => simp only [map_add, hx, hy, add_div]
  | zero => simp
  | h j f =>
    rw [(A.base.layer none).Y_mono, value_mono, value_mono, pow_succ, div_div]

theorem value_rel (x : BridgePoly n N) : A.value (A.raw.mul (GD.rel A.q) x) = 0 := by
  rw [GD.rel, map_sub, LinearMap.sub_apply, A.raw.mul_one, ← A.raw.mul_mul, map_sub,
    value_y, value_mul, mul_div_cancel_left₀ _ A.put_q_ne, sub_self]

theorem value_delta (i : Var n) (x : BridgePoly n N) :
    A.value (A.raw.mul (GD.delta A.q i) x) =
      (put (pderiv i A.q) / put A.q^2) * A.value x := by
  rw [GD.delta, sq, ← A.raw.mul_mul, ← A.raw.mul_mul, value_y, value_y, value_mul]
  ring

theorem value_pot (i : Var n) (x : BridgePoly n N) :
    A.value (A.raw.mul (GD.pd A.q i (GD.Y * GD.ins A.p)) x) =
      Ratio.diff i A.potential * A.value x := by
  rw [GD.pd_pot, map_sub, LinearMap.sub_apply, ← A.raw.mul_mul, ← A.raw.mul_mul,
    map_sub, value_y, value_mul, value_delta, value_mul, put_potential,
    Derivation.leibniz_div, Ratio.apply_put, Ratio.apply_put, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have h := A.put_q_ne
  field_simp

abbrev rawConn (i : Fin n) :=
  GD.rationalRep A.raw (dworkGamma 2) A.p A.q (some i)

theorem value_conn (i : Fin n) (x : BridgePoly n N) :
    A.value (A.rawConn i x) = A.conn i (A.value x) := by
  induction x using GD.mono_ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | zero => simp
  | h j f =>
    induction j with
    | zero =>
      rw [rawConn, GD.rationalRep_apply, (A.base.layer none).d_zero, map_zero,
        sub_zero, (A.base.layer none).der, map_add, map_smul, value_pot,
        value_zero, value_zero, conn, twist_at]
      change A.base.join _ (A.base.der _ _ f) + _ = _
      rw [MonicBase.join_der, smul_mul_assoc]
    | succ j ih =>
      rw [← (A.base.layer none).Y_mono, rawConn, GD.rationalRep_mul]
      have hd : GD.pd A.q (some i) GD.Y = -GD.delta A.q (some i) := by
        rw [GD.pd, GD.Y, pderiv_X_self, pderiv_X_of_ne (by simp), mul_one, zero_sub]
      rw [hd, map_neg, LinearMap.neg_apply, map_add, map_neg, value_delta, value_y,
        value_y, show GD.rationalRep A.raw (dworkGamma 2) A.p A.q (some i) = A.rawConn i
          from rfl, ih, conn, twist_at, twist_at, Derivation.leibniz_div,
        Ratio.apply_put, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h := A.put_q_ne
      field_simp
      ring

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeDecode -/
section
/-!
# Controlled expansion of polynomial inputs into fractions
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

open GD (mono Box)
namespace MonicBase
variable {I : Type} [Fintype I] (B : MonicBase N) (t : I)

theorem total_more (j : ℕ) (u : Index I) : total (more j u) = j + total u := by
  rw [total, Fintype.sum_option]
  rfl

omit [Fintype I] in
theorem exists_more (u : Index (Option I)) : ∃ j v, u = more j v := by
  refine ⟨u none,fun i => u (some i), ?_⟩
  funext i
  cases i <;> rfl

theorem box_mul {p : Pol 2 I} {d : ℕ} (hp : Tame p 1 d)
    {f : V N I} {b : ℝ} {m : ℕ} (hf : Box f b m) (hb : 0 ≤ b) :
    Box (B.mul t p f) b (d + 2*m + (N+1)) := by
  rw [on_columns]
  refine Box.sum _ _ hb fun a _ => Box.sum _ _ hb fun u hu => ?_
  have hdeg : total (⇑u) ≤ m := by
    have h := (hf a).order hu
    rwa [Finsupp.degree_eq_sum] at h
  rw [mul_eq, join_atom, entry, ← mul_div_assoc, ← map_mul]
  have hm := hp.leftmul (Tame.multi_good Tame.variable' (idx t a u))
  intro j
  rw [Pi.smul_apply]
  apply ((B.read_tame t _ hm j).smul _).mono (by rw [mul_one]; exact (hf a).size _)
  have h := idx_bound t a u
  change d + total (idx t a u) + den t a u ≤ _
  omega

end MonicBase

namespace Family
variable (A : Family n K N)

def decode : BridgePoly n N →ₗ[ℂ_[2]] A.ScalarP := A.repack.comp A.value

theorem value_atom (a : MonicBase.Tag N) (j : ℕ) (u : Index (Var n)) :
    A.value (atom a (MonicBase.more j u)) =
      A.fraction (multi X (MonicBase.idx none a u)) (MonicBase.den none a u) (fun _ => j) := by
  rw [← MonicBase.mono_atom, value_mono, MonicBase.join_atom, MonicBase.entry,
    fraction, den_constant, map_pow]

theorem decode_value (x : BridgePoly n N) : A.unpackScalar (A.decode x) = A.value x := by
  have h : A.unpackScalar.comp A.decode = A.value := by
    apply by_columns
    intro a u
    obtain ⟨j,v,rfl⟩ := MonicBase.exists_more u
    rw [LinearMap.comp_apply, decode, LinearMap.comp_apply, value_atom, unpack_repack]
  exact DFunLike.congr_fun h x

def decodeRate (N K : ℕ) : ℕ := 2 + (N+1)*K

theorem decode_bound (a : MonicBase.Tag N) (u : Index (BridgeVar n)) :
    Box (A.decode (atom a u)) 1 (decodeRate N K * total u + (N+1)) := by
  obtain ⟨j,v,rfl⟩ := MonicBase.exists_more u
  rw [decode, LinearMap.comp_apply, value_atom, MonicBase.total_more]
  intro z
  apply (A.repack_tame _ _ (Tame.multi_good Tame.variable' _) z).mono le_rfl
  have h := MonicBase.idx_bound none a v
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold decodeRate
  change total (MonicBase.idx none a v) + _ + _ ≤ _
  nlinarith [Nat.zero_le ((N+1)*K*total v)]

theorem decode_tame : TameMap A.decode := by
  apply columns_tame (r:=decodeRate N K) (s:=N+1) (p:=0)
  intro a u z
  apply (A.decode_bound a u z).mono _ le_rfl
  simp

theorem decode_rel (x : BridgePoly n N) :
    A.decode (A.raw.mul (GD.rel A.q) x) = 0 := by
  rw [decode, LinearMap.comp_apply, value_rel, map_zero]

theorem decode_conn (H : A.Comparison) (i : Fin n) (x : BridgePoly n N) :
    A.decode (A.rawConn i x) = H.coeffP i (A.decode x) := by
  apply A.unpackScalar_inj
  rw [A.decode_value, A.value_conn, H.unpack_coeff, A.decode_value]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeSection -/
section
/-!
# A bounded lift of relative coordinates with fixed parameter degree
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

open GD (mono Box)
namespace Family
variable (A : Family n K N)

variable (s : A.FaceT)

def level (u : Index (Var n)) : ℕ := (∑ i, u (some i)) + 1

theorem level_le (u : Index (Var n)) : level u ≤ total u + 1 := by
  rw [level,total,Fintype.sum_option]
  omega

theorem pole_level (u : Index (Var n)) (j : Fin K) : A.pole s u j ≤ level u := by
  have h : u (some ((A.chart s).pl j)) ≤ ∑ i, u (some i) :=
    single_le_sum (f:=fun i => u (some i)) (fun _ _ => Nat.zero_le _) (mem_univ _)
  unfold pole level
  split <;> omega

def clear (u : Index (Var n)) : RingPoly n :=
  A.den ((fun _ => level u) - A.pole s u)

theorem clear_eq (u : Index (Var n)) :
    A.clear s u * A.den (A.pole s u) = A.q ^ level u := by
  rw [clear, ← A.den_constant]
  unfold den
  rw [← multi_add, tsub_add_cancel_of_le (A.pole_level s u)]

theorem clear_tame (u : Index (Var n)) : Tame (A.clear s u) 1 (K * level u) := by
  apply (Tame.multi_good A.linear_tame _).mono le_rfl
  calc
    _ ≤ ∑ _ : Fin K, level u := sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = _ := by simp

theorem total_free (u : Index (Var n)) : total (A.free s u) ≤ total u := by
  apply sum_le_sum
  intro i _
  rw [free]
  split <;> omega

def encode : A.ScalarP →ₗ[ℂ_[2]] BridgePoly n N :=
  columns fun sa u => mono (level u)
    (A.base.mul none (A.clear sa.1 u) (atom sa.2 (A.free sa.1 u)))

theorem encode_atom (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.encode (atom (s,a) u) =
      mono (level u) (A.base.mul none (A.clear s u) (atom a (A.free s u))) :=
  columns_atom _ _ _

theorem value_encode_atom (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.value (A.encode (atom (s,a) u)) = A.scalar s a u := by
  rw [encode_atom, value_mono, MonicBase.join_mul, MonicBase.join_atom, scalar,
    ← map_pow, ← A.clear_eq, map_mul]
  change _ = _ / put (A.den (A.pole s u))
  have h : put (A.clear s u) ≠ 0 := by
    rw [clear, den]
    exact A.multi_ne _
  rw [mul_div_mul_left _ _ h]

theorem value_encode (x : A.ScalarP) : A.value (A.encode x) = A.unpackScalar x := by
  have h : A.value.comp A.encode = A.unpackScalar := by
    apply by_columns
    rintro ⟨s,a⟩ u
    rw [LinearMap.comp_apply, value_encode_atom, unpackScalar_atom]
  exact DFunLike.congr_fun h x

theorem decode_encode (x : A.ScalarP) : A.decode (A.encode x) = x := by
  rw [decode, LinearMap.comp_apply, value_encode, repack_unpack]

def encodeRate (N K : ℕ) := K+N+3

theorem encode_bound (a : A.Label) (u : Index (Var n)) :
    Box (A.encode (atom a u)) 1 (encodeRate N K * (total u + 1)) := by
  obtain ⟨s,a⟩ := a
  rw [encode_atom]
  have h := A.base.box_mul none (A.clear_tame s u) (atom_tame a (A.free s u)) zero_le_one
  refine (h.lift _).weak le_rfl ?_
  have h₁ := level_le u
  have h₂ := A.total_free s u
  unfold encodeRate
  nlinarith [Nat.mul_le_mul_left K h₁]

theorem encode_box {x : A.ScalarP} {m : ℕ} (h : Box x 1 m) :
    Box (A.encode x) 1 (encodeRate N K * (m+1)) := by
  rw [on_columns]
  refine Box.sum _ _ zero_le_one fun a _ => Box.sum _ _ zero_le_one fun u hu => ?_
  have ht : total (⇑u) ≤ m := by
    have he := (h a).order hu
    rwa [Finsupp.degree_eq_sum] at he
  exact ((A.encode_bound a u).smul _).weak (by rw [mul_one]; exact (h a).size _) (by gcongr)

theorem encode_tame : TameMap A.encode := by
  apply columns_tame (r:=encodeRate N K) (s:=encodeRate N K) (p:=0)
  intro a u z
  apply (A.encode_bound a u z).mono _ (by rw [mul_add,mul_one])
  simp [encodeRate]
  linarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeKernel -/
section
/-!
# Bounded division of the error by the graph relation
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

open GD (mono Box slice)
namespace Family
variable (A : Family n K N)

abbrev relation : Module.End ℂ_[2] (BridgePoly n N) := A.raw.mul (GD.rel A.q)

theorem relation_mono (j : ℕ) (f : MonicBase.V N (Var n)) :
    A.relation (mono j f) = mono j f - mono (j+1) (A.base.mul none A.q f) := by
  rw [relation, GD.rel, map_sub, LinearMap.sub_apply, A.raw.mul_one, ← A.raw.mul_mul,
    (A.base.layer none).mul_mono, (A.base.layer none).Y_mono]
  rfl

theorem push_mono {f : MonicBase.V N (Var n)} {m : ℕ} (hf : Box f 1 m) (j k : ℕ) :
    ∃ y : BridgePoly n N, Box y 1 (j+k+(K*k+2*m+(N+1))) ∧
      A.relation y = mono j f - mono (j+k) (A.base.mul none (A.q^k) f) := by
  induction k with
  | zero =>
    refine ⟨0,Box.zero zero_le_one,?_⟩
    rw [map_zero,pow_zero,Nat.add_zero]
    change _ = _ - mono j (A.base0.mul 1 f)
    rw [A.base0.mul_one, sub_self]
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    let v := A.base.mul none (A.q^k) f
    have hv : Box v 1 (K*k+2*m+(N+1)) :=
      A.base.box_mul _ (A.tame_q.pow k) hf zero_le_one
    refine ⟨y + mono (j+k) v, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (hy.weak le_rfl (by omega)).add ((hv.lift _).weak le_rfl (by omega))
    rw [map_add, he, relation_mono, pow_succ']
    have h : A.base.mul none A.q v = A.base.mul none (A.q * A.q^k) f :=
      A.base0.mul_mul A.q (A.q^k) f
    rw [h, Nat.add_succ]
    unfold v
    abel

theorem kernel_box {x : BridgePoly n N} {m : ℕ} (hx : Box x 1 m) (h : A.value x = 0) :
    ∃ y : BridgePoly n N, Box y 1 (m+(K*m+2*m+(N+1))) ∧ A.relation y = x := by
  choose y hy he using fun j => A.push_mono ((hx.slice' j).weak le_rfl
    (show m-j ≤ m from Nat.sub_le _ _)) j (m-j)
  let v := ∑ j ∈ range (m+1), y j
  have hv : Box v 1 (m+(K*m+2*m+(N+1))) := by
    refine Box.sum _ _ zero_le_one fun j hj => ?_
    apply (hy j).weak le_rfl
    have ht : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Nat.add_sub_of_le ht]
    gcongr
    exact Nat.sub_le _ _
  let w := ∑ j ∈ range (m+1), A.base.mul none (A.q^(m-j)) (slice j x)
  have hw : A.relation v = x - mono m w := by
    unfold v w
    rw [map_sum, map_sum]
    conv_rhs => lhs; rw [GD.expand_mono x (GD.height_le hx)]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [he, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  have hz : w = 0 := by
    apply A.value_inj m
    have hv' : A.value (A.relation v) = 0 := A.value_rel v
    rw [hw, map_sub, h, zero_sub, neg_eq_zero] at hv'
    rw [hv', map_zero, map_zero]
  exact ⟨v,hv,by rw [hw,hz,map_zero,sub_zero]⟩

def errorSize (K N m : ℕ) := m + encodeRate N K * (decodeRate N K * m + (N+1)+1)

theorem atom_kernel (a : MonicBase.Tag N) (u : Index (BridgeVar n)) :
    ∃ y : BridgePoly n N, Box y 1 ((K+3)*errorSize K N (total u)+(N+1)) ∧
      A.relation y = atom a u - A.encode (A.decode (atom a u)) := by
  let m := errorSize K N (total u)
  have hb : Box (atom a u - A.encode (A.decode (atom a u))) 1 m :=
    (show Box (atom a u) 1 (total u) from atom_tame _ _).weak le_rfl
      (show total u ≤ m by unfold m errorSize; omega) |>.sub
      ((A.encode_box (A.decode_bound a u)).weak le_rfl (by unfold m errorSize; omega))
  have h : A.value (atom a u - A.encode (A.decode (atom a u))) = 0 := by
    rw [map_sub, value_encode, decode_value, sub_self]
  simpa only [show m + (K*m+2*m+(N+1)) = (K+3) * m + (N+1) by ring]
    using A.kernel_box hb h

theorem primitive_exists :
    ∃ U : Module.End ℂ_[2] (BridgePoly n N), TameMap U ∧
      ∀ x, A.relation (U x) = x - A.encode (A.decode x) := by
  choose y hy he using A.atom_kernel
  refine ⟨columns y, ?_, ?_⟩
  · apply columns_tame (r:=(K+3)*(1 + encodeRate N K * decodeRate N K))
      (s:=(K+3)*encodeRate N K*(N+2)+(N+1)) (p:=0)
    intro a u b
    rw [columns_atom,pow_zero,mul_one]
    apply (hy a u b).mono
    · exact_mod_cast (show 1 ≤ (K+3)*encodeRate N K*(N+2)+(N+1) by omega)
    · unfold errorSize
      exact le_of_eq (by ring)
  have h : A.relation.comp (columns y) = LinearMap.id - A.encode.comp A.decode := by
    apply by_columns
    intro a u
    rw [LinearMap.comp_apply, columns_atom, he]
    rfl
  exact fun x => DFunLike.congr_fun h x

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridgeParameter -/
section
/-!
# The lift commutes with multiplication by the base parameter
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

open MonicBase (idx den raiseRat)
namespace Family
variable (A : Family n K N)

variable (s : A.FaceT)

def focus (f : MonicBase.V N (Var n)) : A.ScalarP :=
  fun p => if p.1 = s then f p.2 else 0

def focusMap : MonicBase.V N (Var n) →ₗ[ℂ_[2]] A.ScalarP where
  toFun := A.focus s
  map_add' f g := by funext p; by_cases h : p.1 = s <;> simp [focus,h]
  map_smul' c f := by funext p; by_cases h : p.1 = s <;> simp [focus,h]

theorem focus_atom (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.focusMap s (atom a u) = atom (s,a) u := by
  funext p
  by_cases h : p.1 = s <;> by_cases k : p.2 = a <;>
    simp [focusMap, focus, atom, Pi.single_apply, Prod.ext_iff, h, k]

def masked (u : Index (Var n)) : Index (Var n) :=
  fun i => if i ∈ A.normal s then u i else 0

theorem split_idx (a : MonicBase.Tag N) (u : Index (Var n)) :
    idx none a u = A.masked s u + idx none a (A.free s u) := by
  funext i
  rw [Pi.add_apply,masked]
  by_cases hi : i ∈ A.normal s
  · rw [ite_eq_left hi, A.normal_idx s a u hi, add_zero]
    exact idx_away a u (fun he => A.normal_t s (he ▸ hi))
  rw [ite_eq_right hi, zero_add]
  by_cases ht : i = none
  · subst i
    cases a <;> simp [idx,A.free_away s u hi]
  rw [idx_away _ _ ht, idx_away _ _ ht, A.free_away s u hi]

theorem split_entry (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.base.entry none a u =
      put (multi X (A.masked s u)) * A.base.entry none a (A.free s u) := by
  have hd : MonicBase.den none a u = MonicBase.den none a (A.free s u) := by
    cases a <;> simp [MonicBase.den,A.free_away s u (A.normal_t s)]
  rw [MonicBase.entry, MonicBase.entry, hd, A.split_idx, multi_add, map_mul, mul_div_assoc]

def factorY (u : Index (Var n)) : FieldOf 2 (BridgeVar n) :=
  put GD.Y ^ level u * raiseRat (put (A.clear s u) / put (multi X (A.masked s u)))

theorem factor_eq {u v : Index (Var n)} (h : ∀ i, i ≠ none → u i = v i) :
    A.factorY s u = A.factorY s v := by
  have hm : A.masked s u = A.masked s v := by
    funext i
    unfold masked
    split
    · rename_i hi
      exact h i (fun he => A.normal_t s (he ▸ hi))
    · rfl
  have hl : level u = level v := by
    unfold level
    rw [sum_congr rfl (show ∀ i ∈ (univ : Finset (Fin n)), u (some i) = v (some i) from
      fun i _ => h _ (by simp))]
  have hp : A.pole s u = A.pole s v := by
    funext j
    unfold pole
    rw [h (some _) (by simp)]
  rw [factorY, factorY, hm, hl, clear, clear, hl, hp]

theorem join_encode (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.base.join (some none) (A.encode (atom (s,a) u)) =
      A.factorY s u * raiseRat (A.base.join none (atom a u)) := by
  have hm : put (multi (X (R:=ℂ_[2])) (A.masked s u)) ≠ 0 :=
    put_ne (multi_nonzero (fun _ => X_ne_zero _) _)
  rw [encode_atom, MonicBase.join_mono, MonicBase.join_mul, MonicBase.join_atom,
    MonicBase.join_atom, A.split_entry s a u, factorY, mul_assoc, ← map_mul,
    ← mul_assoc (_ / _), div_mul_cancel₀ _ hm]

theorem join_focus (u : Index (Var n)) (f : MonicBase.V N (Var n))
    (h : ∀ a, ∀ m ∈ (f a).support, ∀ i, i ≠ none → m i = u i) :
    A.base.join (some none) (A.encode (A.focusMap s f)) =
      A.factorY s u * raiseRat (A.base.join none f) := by
  have hf : f = ∑ a, ∑ m ∈ (f a).support, (f a).coeff m • atom a (⇑m) :=
    on_columns (LinearMap.id (R:=ℂ_[2])) f
  rw [hf]
  simp only [map_sum, map_smul, focus_atom, join_encode, MonicBase.raise_smul, mul_sum,
    mul_smul_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m hm => ?_
  rw [A.factor_eq s (h a m hm)]

theorem base_mul_off (a : MonicBase.Tag N) (u : Index (Var n)) (b : MonicBase.Tag N)
    (m : Var n →₀ ℕ) (hm : m ∈ (A.base.mul none (X none) (atom a u) b).support)
    (i : Var n) (hi : i ≠ none) : m i = u i := by
  have hs : X none * multi (X (R:=ℂ_[2])) (idx none a u) =
      multi X (shift none (idx none a u) 1) := by rw [← multi_shift,pow_one,mul_comm]
  rw [MonicBase.mul_eq,MonicBase.join_atom,MonicBase.entry,← mul_div_assoc,← map_mul,hs] at hm
  have h := (A.base.frac_multi none (shift none (idx none a u) 1)
    (MonicBase.den none a u)).off b m hm i hi
  rwa [shift_away _ _ _ hi,idx_away _ _ hi] at h

theorem encode_parameter (x : A.ScalarP) :
    A.encode (A.mulTP x) = A.raw.mul (X (some none)) (A.encode x) := by
  have he : A.encode.comp A.mulTP =
      (A.raw.mul (X (some none))).comp A.encode := by
    apply by_columns
    rintro ⟨s,a⟩ u
    have he : A.mulTP (atom (s,a) u) =
        A.focusMap s (A.base.mul none (X none) (atom a u)) := by
      rw [mulTP, blocks_atom]
      funext p
      by_cases k : p.1 = s <;> simp [focusMap,focus,k]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he]
    change A.encode (A.focusMap s (A.base.mul none (X none) (atom a u))) =
      A.base.mul (some none) (X (some none)) (A.encode (atom (s,a) u))
    apply A.base.join_inj (some none)
    rw [A.join_focus s u _ (A.base_mul_off a u), MonicBase.join_mul, MonicBase.join_mul,
      A.join_encode, map_mul, MonicBase.raise_put, GD.ins, rename_X]
    ring
  exact DFunLike.congr_fun he x

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- GrDBridge -/
section
/-!
# The relative analysis gives low vanishing and a finite list of top generators
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

namespace Family
variable (A : Family n K N)

abbrev forward := A.encode_tame.extend
abbrev backward := A.decode_tame.extend

theorem backward_forward (x : A.ScalarD) : A.backward (A.forward x) = x := by
  refine GD.regular_eq (A.decode_tame.regular.comp A.encode_tame.regular) Regular.id ?_ x
  intro f
  rw [LinearMap.comp_apply,TameMap.extend_embed,TameMap.extend_embed,decode_encode]
  rfl

theorem forward_parameter (x : A.ScalarD) :
    A.forward (A.mulT x) = A.ambient.mul (X (some none)) (A.forward x) := by
  refine GD.regular_eq (A.encode_tame.regular.comp A.mulT_regular)
    ((A.base.mul_tame _ (X (some none))).regular.comp A.encode_tame.regular) ?_ x
  intro f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulT, TameMap.extend_embed,
    TameMap.extend_embed, TameMap.extend_embed, TameMap.extend_embed, encode_parameter]
  rfl

theorem backward_rel (x : BridgeSpace n N) :
    A.backward (A.ambient.mul (GD.rel A.q) x) = 0 := by
  refine GD.regular_eq (A.decode_tame.regular.comp
    (A.base.mul_tame (some none) (GD.rel A.q)).regular) Regular.zero ?_ x
  intro f
  rw [LinearMap.comp_apply, TameMap.extend_embed, TameMap.extend_embed]
  change embed _ _ (A.decode (A.raw.mul (GD.rel A.q) f)) = 0
  rw [decode_rel,map_zero]

theorem forward_backward (x : BridgeSpace n N) :
    GD.locMk A.ambient A.q (A.forward (A.backward x)) = GD.locMk A.ambient A.q x := by
  obtain ⟨U,hU,he⟩ := A.primitive_exists
  have h : A.ambient.mul (GD.rel A.q) (hU.extend x) = x - A.forward (A.backward x) := by
    refine GD.regular_eq (((A.base.mul_tame (some none) (GD.rel A.q)).regular).comp hU.regular)
      (GD.regular_sub Regular.id (A.encode_tame.regular.comp A.decode_tame.regular)) ?_ x
    intro f
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      TameMap.extend_embed]
    change embed _ _ (A.relation (U f)) = _
    rw [he, map_sub]
  have h' := GD.locMk_rel A.ambient A.q (hU.extend x)
  rw [h,map_sub,sub_eq_zero] at h'
  exact h'.symm

abbrev ambientConn (i : Fin n) :=
  GD.rationalRep A.ambient (dworkGamma 2) A.p A.q (some i)

theorem ambient_reg (i : Fin n) : Regular (A.ambientConn i) := by
  let m := A.base.mul_tame (some (none : Var n))
  let d := A.base.der_tame (some (none : Var n))
  exact (GD.regular_sub (d _).regular ((m _).regular.comp (d _).regular)).add
    ((m _).regular.smul (dworkGamma 2))

theorem ambient_embed (i : Fin n) (f : BridgePoly n N) :
    A.ambientConn i (embed _ _ f) = embed _ _ (A.rawConn i f) := by
  rw [ambientConn, rawConn, GD.rationalRep_apply, GD.rationalRep_apply]
  simp only [ambient, MonicBase.baseD_der_embed, MonicBase.baseD_mul_embed,
    map_add, map_sub, map_smul]
  rfl

theorem backward_conn (H : A.Comparison) (i : Fin n) (x : BridgeSpace n N) :
    A.backward (A.ambientConn i x) = A.diffScalar H i (A.backward x) := by
  refine GD.regular_eq (A.decode_tame.regular.comp (A.ambient_reg i))
    ((H.coeff_tame i).regular.comp A.decode_tame.regular) ?_ x
  intro f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ambient_embed, TameMap.extend_embed,
    TameMap.extend_embed, TameMap.extend_embed, decode_conn]

def descend : A.dst →ₗ[ℂ_[2]] A.ScalarD :=
  (GD.locRel A.ambient A.q).liftQ A.backward (by
    rintro _ ⟨x,rfl⟩
    exact A.backward_rel x)

theorem descend_mk (x : BridgeSpace n N) :
    A.descend (GD.locMk A.ambient A.q x) = A.backward x := rfl

def coords : A.ScalarD ≃ₗ[ℂ_[2]] A.dst :=
  LinearEquiv.ofLinearMap ((GD.locMk A.ambient A.q).comp A.forward) A.descend
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := GD.locMk_surj _ _ x
      exact A.forward_backward y)
    (by
      apply LinearMap.ext
      exact A.backward_forward)

theorem coords_apply (x : A.ScalarD) :
    A.coords x = GD.locMk A.ambient A.q (A.forward x) := rfl

theorem coords_conn (H : A.Comparison) (i : Fin n) (x : A.ScalarD) :
    A.coords (A.diffScalar H i x) = A.dstDiff i (A.coords x) := by
  rw [coords_apply, coords_apply, dstDiff, GD.rational_mk]
  have h : A.diffScalar H i x = A.backward (A.ambientConn i (A.forward x)) := by
    rw [backward_conn, backward_forward]
  rw [h,forward_backward]

def realization (H : A.Comparison) : A.Realization H where
  equiv := A.coords
  sec := A.forward
  reg := A.encode_tame.regular
  lift _ := rfl
  parameter := A.forward_parameter
  conn := A.coords_conn H

theorem assemble (H : A.Comparison) {C : Type} [Fintype C]
    (α : C → ℂ_[2]) (hα : ∀ i, ‖α i‖ ≤ 1) (B : A.ChartBridge α hα)
    (B₀ : A.ScalarBridge α hα) {R : ℕ}
    (h : GD.Low (A.diffScalar H) ∧ A.GeneratedScalar H R) : A.Assembled α hα R :=
  ⟨(A.realization H).low B h.1,(A.realization H).generated B B₀ h.2⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
