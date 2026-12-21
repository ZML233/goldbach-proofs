import Conjectures.Bsd.LfunctionRational.Part02
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.ZMod

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash -/
section
section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {N M : ℕ}



theorem gamma_le (h : N ∣ M) : Γ(M) ≤ Γ(N) := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Gamma_mem.mp hγ
  apply Gamma_mem.mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) <| And.intro (congrArg r h₃) (congrArg r h₄)

theorem gamma1_le (h : N ∣ M) : Gamma1 M ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃⟩ := (Gamma1_mem ..).mp hγ
  apply (Gamma1_mem ..).mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) (congrArg r h₃)

theorem gamma0_le (h : N ∣ M) : Gamma0 M ≤ Gamma0 N := by
  intro γ hγ
  exact Gamma0_mem.mpr <| by
    simpa using congrArg (ZMod.castHom h (ZMod N)) (Gamma0_mem.mp hγ)

theorem gamma_le_gamma1 (N : ℕ) : Γ(N) ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, -, h₃, h₄⟩ := Gamma_mem.mp hγ
  exact (Gamma1_mem ..).mpr ⟨h₁, h₄, h₃⟩


abbrev red (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem red_apply (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    red N γ i j = (γ i j : ZMod N) := rfl

theorem gamma_of_red_eq {γ δ : SL(2, ℤ)} (h : red N γ = red N δ) :
    γ * δ⁻¹ ∈ Γ(N) := by
  change red N _ = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]



abbrev qsl : SL(2, ℤ) →* G :=
  Matrix.SpecialLinearGroup.mapGL ℚ

theorem qsl_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    (qsl γ).val i j = γ i j := rfl

theorem toReal_apply (A : G) (i j : Fin 2) :
    (toReal A).val i j = A.val i j := by
  change algebraMap ℚ ℝ _ = _
  exact eq_ratCast _ _

theorem toReal_qsl (γ : SL(2, ℤ)) :
    toReal (qsl γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  rw [toReal_apply, qsl_apply, Rat.cast_intCast]
  rfl

theorem toReal_det (A : G) : (toReal A).det.val = (A.det.val : ℝ) := by
  simp [Matrix.det_fin_two]

theorem qsl_det (γ : SL(2, ℤ)) : (qsl γ).det.val = 1 := by
  simp [qsl]

scoped instance : SlashAction ℤ G (ℍ → ℂ) :=
  monoidHomSlashAction toReal

variable {k : ℤ} {A : G} {f g : ℍ → ℂ}

theorem slash_qsl (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[k] qsl γ = f ∣[k] γ := by
  change f ∣[k] toReal (qsl γ) = _
  rw [toReal_qsl]
  rfl

theorem slash_rat (k : ℤ) (f : ℍ → ℂ) (A : G) : f ∣[k] A = f ∣[k] toReal A := rfl

theorem toReal_pos (hA : 0 < A.det.val) : 0 < (toReal A).det.val := by
  rwa [toReal_det, Rat.cast_pos]

theorem sigma_apply (hA : 0 < A.det.val) (z : ℂ) : σ (toReal A) z = z := by
  rw [σ, ite_eq_left (toReal_pos hA)]
  rfl

theorem rat_smul_slash (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] A = c • f ∣[k] A := by
  rw [slash_rat, slash_rat, smul_slash, sigma_apply hA]

theorem num_toReal (A : G) (z : ℂ) :
    num (toReal A) z = A.val 0 0 * z + A.val 0 1 := by
  simp only [num, toReal_apply, Complex.ofReal_ratCast]

theorem denom_toReal (A : G) (z : ℂ) :
    denom (toReal A) z = A.val 1 0 * z + A.val 1 1 := by
  simp only [denom, toReal_apply, Complex.ofReal_ratCast]

theorem rat_slash_apply (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] A) z = f (toReal A • z) * (A.det.val : ℂ) ^ (k - 1) *
      denom (toReal A) z ^ (-k) := by
  rw [slash_rat, slash_apply, sigma_apply hA, abs_of_pos (toReal_pos hA),
    toReal_det, Complex.ofReal_ratCast]



def Deeper (M N : ℕ) (A : G) : Prop :=
  ∀ γ ∈ Γ(M), ∃ δ ∈ Γ(N), A * qsl γ = qsl δ * A

theorem exists_deeper (N : ℕ) [NeZero N] (A : G) :
    ∃ M : ℕ, NeZero M ∧ Deeper M N A := by
  obtain ⟨M, hM, h⟩ := exists_Gamma_le_conj A N
  refine ⟨M, ⟨hM⟩, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  exact ⟨δ, hδ, mul_inv_eq_iff_eq_mul.mp e.symm⟩


theorem deepen {ι : Type*} [Finite ι] (N : ℕ) [NeZero N] (A : ι → G) :
    ∃ M : ℕ, NeZero M ∧ ∀ i, Deeper M N (A i) := by
  choose M hM h using fun i => exists_deeper N (A i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i γ hγ => h i γ (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)) hγ)

def InvAt (k : ℤ) (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[k] γ = f

variable {Γ Δ : Subgroup SL(2, ℤ)}

theorem invAt (f : CuspForm Γ k) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

namespace InvAt

theorem mono (h : InvAt k Γ f) (hΓ : Δ ≤ Γ) : InvAt k Δ f :=
  fun γ hγ => h γ (hΓ hγ)

theorem qsl_slash (h : InvAt k Γ f) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) :
    f ∣[k] qsl γ = f := (slash_qsl ..).trans (h γ hγ)

theorem congr (h : InvAt k Γ f) {γ δ : SL(2, ℤ)} (hγ : γ * δ⁻¹ ∈ Γ) :
    f ∣[k] γ = f ∣[k] δ := by
  symm
  calc
    _ = (f ∣[k] (γ * δ⁻¹)) ∣[k] δ := by rw [h _ hγ]
    _ = _ := by rw [← SlashAction.slash_mul, inv_mul_cancel_right]

theorem congr_red (h : InvAt k Γ(N) f) {γ δ : SL(2, ℤ)} (e : red N γ = red N δ) :
    f ∣[k] γ = f ∣[k] δ :=
  h.congr (gamma_of_red_eq e)

theorem zero : InvAt k Γ 0 :=
  fun _ _ => SlashAction.zero_slash _ _

theorem add (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f + g) :=
  fun γ hγ => by rw [SlashAction.add_slash, hf γ hγ, hg γ hγ]

theorem smul (hf : InvAt k Γ f) (a : ℂ) : InvAt k Γ (a • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ]

theorem neg (hf : InvAt k Γ f) : InvAt k Γ (-f) := by simpa using hf.smul (-1)
theorem sub (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, InvAt k Γ (f i)) : InvAt k Γ (∑ i ∈ s, f i) :=
  fun γ hγ => by
    rw [SlashAction.sum_slash]
    exact Finset.sum_congr rfl (fun i hi => h i hi γ hγ)

theorem slash (hf : InvAt k Γ f)
    (h : ∀ γ ∈ Δ, ∃ δ ∈ Γ, A * qsl γ = qsl δ * A) :
    InvAt k Δ (f ∣[k] A) := by
  intro γ hγ
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  rw [← slash_qsl, ← SlashAction.slash_mul, e, SlashAction.slash_mul, hf.qsl_slash δ hδ]

theorem slash_SL (hf : InvAt k Γ(N) f) (δ : SL(2, ℤ)) : InvAt k Γ(N) (f ∣[k] δ) := by
  rw [← slash_qsl]
  apply hf.slash
  intro γ hγ
  refine ⟨δ*γ*δ⁻¹, (Gamma_normal N).conj_mem γ hγ δ, ?_⟩
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_right]

end InvAt



open scoped ModularGroup Manifold


structure Global (k : ℤ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  cusp {c : OnePoint ℝ} : IsCusp c 𝒮ℒ → c.IsZeroAt f k
  inv : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f

open Subgroup.IsArithmetic

theorem of_arithmetic {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic]
    (f : CuspForm H k) (h : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f) :
    Global k f where
  holo := f.holo'
  cusp hc := f.zero_at_cusps' ((isCusp_iff_isCusp_SL2Z H).mpr hc)
  inv := h

theorem of_cusp (hΓ : IsCongruenceSubgroup Γ) (f : CuspForm Γ k) : Global k f := by
  have := hΓ.finiteIndex
  obtain ⟨N, hN, h⟩ := hΓ
  exact of_arithmetic f ⟨N, ⟨hN⟩, (invAt f).mono h⟩

theorem of_gamma [NeZero N] (f : CuspForm Γ(N) k) : Global k f :=
  of_cusp (Gamma_is_cong_sub N) f

theorem of_gamma1 [NeZero N] (f : CuspForm (Gamma1 N) k) : Global k f :=
  of_cusp (Gamma1_is_congruence N) f

namespace Global


def bundle (h : Global k f) (hΓ : InvAt k Γ f) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hΓ γ hγ
  holo' := h.holo
  zero_at_cusps' hc := h.cusp <| hc.mono <| by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩

theorem coe_bundle (h : Global k f) (hΓ : InvAt k Γ f) :
    ⇑(h.bundle hΓ) = f := rfl

theorem common {ι : Type*} [Finite ι] {F : ι → ℍ → ℂ}
    (h : ∀ i, Global k (F i)) : ∃ N : ℕ, NeZero N ∧ ∀ i, InvAt k Γ(N) (F i) := by
  choose M hM hi using fun i => (h i).inv
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i => (hi i).mono (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)))

theorem common₂ (hf : Global k f) (hg : Global k g) :
    ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f ∧ InvAt k Γ(N) g := by
  obtain ⟨N, hN, h⟩ := common (k := k) (F := fun b => cond b f g) (by rintro (_|_) <;> assumption)
  exact ⟨N, hN, h true, h false⟩

theorem zero : Global k 0 := of_gamma (N := 1) (k := k) 0

theorem add (hf : Global k f) (hg : Global k g) : Global k (f + g) := by
  obtain ⟨N, hN, hf', hg'⟩ := hf.common₂ hg
  exact of_gamma (hf.bundle hf' + hg.bundle hg')

theorem smul (hf : Global k f) (a : ℂ) : Global k (a • f) := by
  obtain ⟨N, hN, hf'⟩ := hf.inv
  exact of_gamma (a • hf.bundle hf')

theorem neg (hf : Global k f) : Global k (-f) := by simpa using hf.smul (-1)
theorem sub (hf : Global k f) (hg : Global k g) : Global k (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Global k (f i)) : Global k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

open ConjAct
open scoped Pointwise in
theorem slash (hf : Global k f) (A : G) : Global k (f ∣[k] A) := by
  obtain ⟨N, hN, h⟩ := hf.inv
  obtain ⟨M, hM, d⟩ := exists_deeper N A
  have ar : (toConjAct (toReal A)⁻¹ • (Γ(N) : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ A⁻¹
  exact of_arithmetic (CuspForm.translate (hf.bundle h) (toReal A)) ⟨M, hM, h.slash d⟩

theorem slash_SL (hf : Global k f) (γ : SL(2, ℤ)) : Global k (f ∣[k] γ) := by
  rw [← slash_qsl]
  exact hf.slash _

end Global




def forgetLevel (h : Δ ≤ Γ) : CuspForm Γ k →ₗ[ℂ] CuspForm Δ k where
  toFun f := {
    toFun := f
    slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ
      (Subgroup.map_mono h hγ)
    holo' := f.holo'
    zero_at_cusps' hc := f.zero_at_cusps' (hc.mono (Subgroup.map_mono h))
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def raise (h : N ∣ M) : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 M) k :=
  forgetLevel (gamma1_le h)

theorem coe_raise (h : N ∣ M) (f : CuspForm (Gamma1 N) k) :
    ⇑(raise h f) = ⇑f := rfl


def atGamma : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm Γ(N) k :=
  forgetLevel (gamma_le_gamma1 N)

theorem coe_atGamma (f : CuspForm (Gamma1 N) k) : ⇑(atGamma f) = ⇑f := rfl


def Deeper.slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    CuspForm Γ(M) k :=
  ((of_gamma f).slash A).bundle ((invAt f).slash h)

theorem Deeper.coe_slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    ⇑(h.slash f) = (f : ℍ → ℂ) ∣[k] A := rfl


def slashSL [NeZero N] (γ : SL(2, ℤ)) : CuspForm Γ(N) k →ₗ[ℂ] CuspForm Γ(N) k where
  toFun f := ((of_gamma f).slash_SL γ).bundle ((invAt f).slash_SL γ)
  map_add' f g := DFunLike.coe_injective (SlashAction.add_slash k γ (⇑f) (⇑g))
  map_smul' a f := DFunLike.coe_injective (SL_smul_slash k γ f a)

theorem coe_slashSL [NeZero N] (γ : SL(2, ℤ)) (f : CuspForm Γ(N) k) :
    ⇑(slashSL γ f) = (f : ℍ → ℂ) ∣[k] γ := rfl



open Matrix

theorem gl_val {m : Matrix (Fin 2) (Fin 2) ℚ} (h : m.det ≠ 0) :
    (gl m).val = m := by
  rw [gl, dite_eq_left h]
  rfl

theorem val_qsl (γ : SL(2, ℤ)) :
    (qsl γ).val = !![(γ 0 0 : ℚ), γ 0 1; γ 1 0, γ 1 1] :=
  Matrix.eta_fin_two _

theorem congr_two {α : Type*} {a b c d a' b' c' d' : α}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

def Bmat (a b d : ℚ) := gl !![a, b; 0, d]
def Umat (b : ℚ) := Bmat 1 b 1
def Vmat (n : ℕ) := Bmat n 0 1
def Zmat (a : ℚ) := Bmat a 0 a

section Upper
variable {a d : ℚ}

theorem val_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).val = !![a, b; 0, d] :=
  gl_val (by simpa using h.ne')

theorem det_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).det.val = a * d := by
  simp [val_B h]

theorem pos_B (h : 0 < a * d) (b : ℚ) : 0 < (Bmat a b d).det.val := by rwa [det_B h]

theorem smul_B (h : 0 < a * d) (b : ℚ) (z : ℍ) :
    ((toReal (Bmat a b d) • z : ℍ) : ℂ) = (a * (z : ℂ) + b) / d := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_B h b)), num_toReal, denom_toReal, val_B h]
  simp

theorem slash_B (h : 0 < a * d) (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Bmat a b d) z = f (toReal (Bmat a b d) • z) * (a : ℂ) ^ (k-1) / d := by
  rw [rat_slash_apply (pos_B h b), denom_toReal, det_B h, val_B h]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul h.ne')
  simp only [of_apply, cons_val_zero, cons_val_one,
    Rat.cast_zero, zero_mul, zero_add, Rat.cast_mul]
  rw [mul_zpow, ← mul_assoc, mul_assoc _ ((d : ℂ) ^ _), ← zpow_add₀ hd,
    show k-1 + -k = -1 by omega, show (d : ℂ) ^ (-1 : ℤ) = (d : ℂ)⁻¹ by simp, div_eq_mul_inv]

end Upper

theorem val_Z {a : ℚ} (ha : a ≠ 0) : (Zmat a).val = !![a, 0; 0, a] :=
  val_B (mul_self_pos.mpr ha) _

theorem smul_Z {a : ℚ} (ha : a ≠ 0) (z : ℍ) : toReal (Zmat a) • z = z := by
  apply UpperHalfPlane.ext
  rw [Zmat, smul_B (mul_self_pos.mpr ha), Rat.cast_zero, add_zero]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast ha)

theorem slash_Z {a : ℚ} (ha : a ≠ 0) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] Zmat a = ((a : ℂ) ^ (k - 2)) • f := by
  funext z
  rw [Zmat, slash_B (mul_self_pos.mpr ha), ← Zmat, smul_Z ha,
    Pi.smul_apply, smul_eq_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [show k-2 = (k-1)-1 by omega, zpow_sub₀ ha' (k-1), zpow_one]
  ring

theorem val_U (b : ℚ) : (Umat b).val = !![1, b; 0, 1] :=
  val_B (by simp) _

theorem det_U (b : ℚ) : (Umat b).det.val = 1 := by simp [val_U]
theorem pos_U (b : ℚ) : 0 < (Umat b).det.val := by rw [det_U]; exact one_pos

theorem smul_U (b : ℚ) (z : ℍ) :
    ((toReal (Umat b) • z : ℍ) : ℂ) = (z : ℂ) + b := by
  rw [Umat, smul_B (by simp)]
  simp

theorem slash_U (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Umat b) z = f (toReal (Umat b) • z) := by
  rw [Umat, slash_B (by simp)]
  simp

theorem U_zero : Umat 0 = 1 := by
  apply Units.ext
  rw [val_U, Units.val_one, one_fin_two]

theorem U_add (a b : ℚ) : Umat (a+b) = Umat a * Umat b := by
  apply Units.ext
  rw [Units.val_mul, val_U, val_U, val_U, mul_fin_two]
  simp [add_comm]

theorem U_neg (a : ℚ) : Umat (-a) = (Umat a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← U_add, neg_add_cancel, U_zero])

theorem qsl_T_zpow (n : ℤ) : qsl (ModularGroup.T ^ n) = Umat n := by
  apply Units.ext
  rw [val_qsl, ModularGroup.coe_T_zpow, val_U]
  simp

theorem T_zpow_mem (N : ℕ) (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  simp [ModularGroup.coe_T_zpow]

theorem InvAt.slash_U_int (h : InvAt k (Gamma1 N) f) (n : ℤ) :
    f ∣[k] Umat n = f := by
  rw [← qsl_T_zpow]
  exact h.qsl_slash _ (T_zpow_mem ..)

section V
variable {n : ℕ}

private theorem vpos (hn : 0 < n) : 0 < (n : ℚ) * 1 := by positivity

theorem val_V (hn : 0 < n) : (Vmat n).val = !![(n:ℚ), 0; 0, 1] :=
  val_B (vpos hn) _

theorem det_V (hn : 0 < n) : (Vmat n).det.val = n := by simp [val_V hn]
theorem pos_V (hn : 0 < n) : 0 < (Vmat n).det.val := by rw [det_V hn]; positivity

theorem smul_V (hn : 0 < n) (z : ℍ) :
    ((toReal (Vmat n) • z : ℍ) : ℂ) = n * (z : ℂ) := by
  rw [Vmat, smul_B (vpos hn)]
  simp

theorem slash_V (hn : 0 < n) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] Vmat n) z = f (toReal (Vmat n) • z) * (n : ℂ)^(k - 1) := by
  rw [Vmat, slash_B (vpos hn)]
  simp

end V

section Fricke

theorem val_W (h : 0 < N) : (W N).val = !![(0:ℚ), -1; N, 0] :=
  gl_val (by simpa using h.ne')

theorem det_W (h : 0 < N) : (W N).det.val = N := by simp [val_W h]
theorem pos_W (h : 0 < N) : 0 < (W N).det.val := by rw [det_W h]; positivity

theorem smul_W (h : 0 < N) (z : ℍ) :
    ((toReal (W N) • z : ℍ) : ℂ) = -1 / (N * (z : ℂ)) := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_W h)), num_toReal, denom_toReal, val_W h]
  simp

theorem W_eq (h : 0 < N) : W N = qsl ModularGroup.S * Vmat N := by
  apply Units.ext
  rw [val_W h, Units.val_mul, val_V h, val_qsl, ModularGroup.coe_S, mul_fin_two]
  simp

theorem W_mulV (hN : 0 < N) (hM : 0 < M) : W N * Vmat M = W (N*M) := by
  apply Units.ext
  rw [Units.val_mul, val_W hN, val_V hM, val_W (by positivity), mul_fin_two]
  simp

theorem W_mul_self (h : 0 < N) : W N * W N = Zmat (-N) := by
  apply Units.ext
  rw [Units.val_mul, val_W h, val_Z (neg_ne_zero.mpr (by positivity)), mul_fin_two]
  simp

theorem slash_W_twice (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (f ∣[k] W N) ∣[k] W N = ((-N : ℂ) ^ (k - 2)) • f := by
  rw [← SlashAction.slash_mul, W_mul_self h, slash_Z (neg_ne_zero.mpr (by positivity)),
    Rat.cast_neg, Rat.cast_natCast]



theorem factor_qsl (a b c d : ℤ) {A B : G}
    (h : A.det.val = B.det.val)
    (e : A.val = !![(a:ℚ), b; c, d] * B.val) :
    ∃ δ : SL(2, ℤ), A = qsl δ * B ∧ δ.val = !![a, b; c, d] := by
  change A.val.det = B.val.det at h
  rw [e, Matrix.det_mul] at h
  let m := !![a, b; c, d]
  have em : m.map Int.cast = !![(a:ℚ), b; c, d] := Matrix.eta_fin_two _
  have md : (m.det : ℚ) = 1 := by
    rw [Int.cast_det, em]
    exact mul_right_cancel₀ B.det_ne_zero (h.trans (one_mul _).symm)
  let δ : SL(2, ℤ) := ⟨m, by exact_mod_cast md⟩
  refine ⟨δ, Units.ext ?_, rfl⟩
  rw [Units.val_mul, show (qsl δ).val = _ from em]
  exact e

theorem gamma0_dvd {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : (N : ℤ) ∣ γ 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)

theorem gamma0_ad {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * γ 1 1 = 1 := by
  have h := congrArg (fun t : ℤ => (t : ZMod N)) γ.property
  rw [Matrix.det_fin_two] at h
  simpa only [Int.cast_sub, Int.cast_mul, Gamma0_mem.mp hγ, mul_zero, sub_zero, Int.cast_one]
    using h

theorem gamma1_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (h : (γ 1 1 : ZMod N) = 1) : γ ∈ Gamma1 N := by
  exact (Gamma1_mem ..).mpr ⟨by simpa only [h, mul_one] using gamma0_ad hγ,
    h, Gamma0_mem.mp hγ⟩

theorem det_mul_qsl (A : G) (γ : SL(2, ℤ)) :
    (A * qsl γ).det.val = A.det.val := by
  rw [map_mul, Units.val_mul, qsl_det, mul_one]

theorem W_conj (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ ∈ Gamma0 N, W N * qsl γ = qsl δ * W N ∧ δ 1 1 = γ 0 0 := by
  obtain ⟨x, hx⟩ := gamma0_dvd hγ
  obtain ⟨δ, e, d⟩ := factor_qsl (γ 1 1) (-x) (-N * γ 0 1) (γ 0 0) (det_mul_qsl (W N) γ) (by
    rw [Units.val_mul, val_W h, val_qsl, mul_fin_two, mul_fin_two, hx]
    push_cast
    apply congr_two <;> ring)
  refine ⟨δ, Gamma0_mem.mpr ?_, e, ?_⟩ <;> rw [d] <;> simp

theorem W_conj1 (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ δ ∈ Gamma1 N, W N * qsl γ = qsl δ * W N := by
  obtain ⟨δ, hδ, e, d⟩ := W_conj h (Gamma1_in_Gamma0 N hγ)
  exact ⟨δ, gamma1_of_gamma0 hδ (by rw [d]; exact ((Gamma1_mem ..).mp hγ).1), e⟩

theorem InvAt.slash_W (hf : InvAt k (Gamma1 N) f) (h : 0 < N) :
    InvAt k (Gamma1 N) (f ∣[k] W N) :=
  hf.slash fun _ => W_conj1 h


def frickeSlash (N : ℕ) [NeZero N] (k : ℤ) :
    CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 N) k where
  toFun f := ((of_gamma1 f).slash (W N)).bundle ((invAt f).slash_W (NeZero.pos N))
  map_add' _ _ := DFunLike.coe_injective (SlashAction.add_slash k (W N) _ _)
  map_smul' a f := DFunLike.coe_injective (rat_smul_slash (pos_W (NeZero.pos N)) k f a)

theorem coe_frickeSlash [NeZero N] (f : CuspForm (Gamma1 N) k) :
    ⇑(frickeSlash N k f) = (f : ℍ → ℂ) ∣[k] W N := rfl

theorem slash_W_preimage (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (((-N : ℂ) ^ (k-2))⁻¹ • (f ∣[k] W N)) ∣[k] W N = f := by
  rw [rat_smul_slash (pos_W h), slash_W_twice h,
    inv_smul_smul₀ (zpow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast h.ne' : (N : ℂ) ≠ 0)))]

theorem frickeSlash_surjective (N : ℕ) [NeZero N] (k : ℤ) :
    Function.Surjective (frickeSlash N k) :=
  fun f => ⟨((-N : ℂ) ^ (k-2))⁻¹ • frickeSlash N k f,
    DFunLike.coe_injective (slash_W_preimage (NeZero.pos N) k f)⟩

theorem InvAt.slash_V (hf : InvAt k (Gamma1 N) f) (hN : 0 < N) (hM : 0 < M) :
    InvAt k (Gamma1 (N*M)) (f ∣[k] Vmat M) := by
  rw [← slash_W_preimage hN k f, ← SlashAction.slash_mul, W_mulV hN hM]
  exact (((hf.slash_W hN).smul _).mono (gamma1_le (dvd_mul_right ..))).slash_W
    (Nat.mul_pos hN hM)

end Fricke

end OAI.NumberTheory.Transcendence.MixedTate.Modular
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveWeak -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups Modular
open scoped Manifold

structure Weak (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  fixed : InvAt k Γ(N) f
  holo : MDiff f
  expansions (γ : SL(2, ℤ)) : Expands N (f ∣[k] γ)

variable {N M : ℕ} {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f g : ℍ → ℂ}

def slashBundle (h : InvAt k Γ f) : SlashInvariantForm Γ k :=
  ⟨f, by
    rintro _ ⟨γ, hγ, rfl⟩
    exact h γ hγ⟩

lemma period_of_gamma (h : InvAt k Γ(N) f) : Period N f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)

lemma period_of_gamma1 (h : InvAt k (Gamma1 N) f) : Period 1 f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma1, Nat.cast_one]; exact AddSubgroup.mem_zmultiples _)

lemma slash_weight_zero (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    (f ∣[(0 : ℤ)] γ) z = f (γ • z) := by simp [SL_slash_apply]

lemma one_slash (γ : SL(2, ℤ)) : (1 : ℍ → ℂ) ∣[(0 : ℤ)] γ = 1 := by
  funext z; rw [slash_weight_zero]; rfl

lemma inv_slash (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) :
    f⁻¹ ∣[-k] γ = (f ∣[k] γ)⁻¹ := by
  simpa only [zero_sub, one_div, one_slash] using div_slash_SL2 0 k γ 1 f

namespace Weak

lemma period (hf : Weak N k f) : Period N f := period_of_gamma hf.fixed

lemma slash (hf : Weak N k f) (γ : SL(2, ℤ)) : Weak N k (f ∣[k] γ) where
  fixed := hf.fixed.slash_SL γ
  holo := hf.holo.slash k γ
  expansions δ := by rw [← SlashAction.slash_mul]; exact hf.expansions _

lemma expands (hf : Weak N k f) : Expands N f := by
  simpa only [SlashAction.slash_one] using hf.expansions 1

lemma has (hf : Weak N k f) : HasExpansion N f (expansion N f) := hf.expands.has

lemma hasSum [NeZero N] (hf : Weak N k f) (z : ℍ) :
    LaurentSeries.HasSumAt (expansion N f) (q N z) (f z) :=
  hf.has.hasSum hf.period hf.holo z

lemma ext [NeZero N] (hf : Weak N k f) (hg : Weak N l g) (e : expansion N f = expansion N g) :
    f = g := by
  funext z
  exact (hf.hasSum z).unique (e.symm ▸ hg.hasSum z)

lemma zero : Weak N k 0 where
  fixed := .zero
  holo := mdifferentiable_const
  expansions _ := by rw [SlashAction.zero_slash]; exact HasExpansion.zero.expands

lemma one : Weak N 0 1 where
  fixed γ _ := one_slash γ
  holo := mdifferentiable_const
  expansions _ := by rw [one_slash]; exact HasExpansion.one.expands

lemma add (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f + g) where
  fixed := hf.fixed.add hg.fixed
  holo := hf.holo.add hg.holo
  expansions γ := by rw [SlashAction.add_slash]; exact (hf.expansions γ).add (hg.expansions γ)

lemma smul (hf : Weak N k f) (c : ℂ) : Weak N k (c • f) where
  fixed := hf.fixed.smul c
  holo := mdifferentiable_const.mul hf.holo
  expansions γ := by rw [SL_smul_slash]; exact (hf.expansions γ).smul _

lemma neg (hf : Weak N k f) : Weak N k (-f) := by simpa using hf.smul (-1)

lemma const (c : ℂ) : Weak N 0 (fun _ => c) := by
  convert! one.smul c
  simp

lemma sub (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Weak N k f) (hg : Weak N l g) : Weak N (k + l) (f * g) where
  fixed γ hγ := by rw [mul_slash_SL2, hf.fixed γ hγ, hg.fixed γ hγ]
  holo := hf.holo.mul hg.holo
  expansions γ := by rw [mul_slash_SL2]; exact (hf.expansions γ).mul (hg.expansions γ)

lemma pow (hf : Weak N k f) (n : ℕ) : Weak N (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using (one (N := N))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, Weak N k (f i)) :
    Weak N k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma cast (hf : Weak N k f) (e : k = l) : Weak N l f := e ▸ hf

lemma slash_level_one (hf : Weak 1 k f) (γ : SL(2, ℤ)) : f ∣[k] γ = f :=
  hf.fixed γ (mem_Gamma_one γ)

variable [NeZero N]

lemma inv (hf : Weak N k f) (hne : ∀ z, f z ≠ 0) : Weak N (-k) f⁻¹ where
  fixed γ hγ := by rw [inv_slash, hf.fixed γ hγ]
  holo := hf.holo.inv hne
  expansions γ := by rw [inv_slash]; exact (hf.expansions γ).inv

lemma div (hf : Weak N k f) (hg : Weak N l g) (hne : ∀ z, g z ≠ 0) :
    Weak N (k - l) (f / g) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul (hg.inv hne)

lemma zpow (hf : Weak N k f) (n : ℤ) (hne : ∀ z, f z ≠ 0) :
    Weak N (k * n) (f ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    convert! (hf.pow (n+1)).inv (fun z => pow_ne_zero _ (hne z)) using 1
    exact mul_neg k ((n+1 : ℕ) : ℤ)

lemma mkSlow (h : InvAt k Γ(N) f) (hd : MDiff f)
    (hs : ∀ γ : SL(2, ℤ), Slow (f ∣[k] γ)) : Weak N k f :=
  ⟨h, hd, fun γ => (hs γ).expands (period_of_gamma (h.slash_SL γ)) (hd.slash k γ)⟩

lemma level [NeZero M] (hf : Weak N k f) (h : InvAt k Γ(M) f) : Weak M k f :=
  mkSlow h hf.holo fun γ => (hf.expansions γ).slow

lemma mono [NeZero M] (hf : Weak N k f) (h : N ∣ M) : Weak M k f :=
  hf.level (hf.fixed.mono (gamma_le h))

lemma of_one (hf : Weak 1 k f) : Weak N k f := hf.mono (one_dvd N)

end Weak



def Bounded (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)

def Decays (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] γ)

open scoped ModularGroup

lemma leSL (Γ : Subgroup SL(2, ℤ)) : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩

def bundle (h : InvAt k Γ f) (hd : MDiff f) (hb : Bounded k f) : ModularForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

def bundleCusp (h : InvAt k Γ f) (hd : MDiff f) (hb : Decays k f) : CuspForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

lemma Bounded.infty (hb : Bounded k f) : IsBoundedAtImInfty f := by
  simpa only [SlashAction.slash_one] using hb 1

lemma Decays.bounded (hb : Decays k f) : Bounded k f :=
  fun γ => (hb γ).isBoundedAtImInfty

lemma Bounded.weak [NeZero N] (hb : Bounded k f) (h : InvAt k Γ(N) f) (hd : MDiff f) :
    Weak N k f where
  fixed := h
  holo := hd
  expansions γ := (hasExpansion_qExpansion (period_of_gamma (h.slash_SL γ))
    (hd.slash k γ) (hb γ)).expands

section forms

variable {F : Type*} [FunLike F ℍ ℂ] {H : Subgroup (GL (Fin 2) ℝ)}

lemma fixed [SlashInvariantFormClass F Γ k] (f : F) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

lemma bounded [ModularFormClass F H k] [H.IsArithmetic] (f : F) : Bounded k f :=
  fun γ => ModularFormClass.bdd_at_infty_slash f γ

lemma decays [CuspFormClass F H k] [H.IsArithmetic] (f : F) : Decays k f :=
  fun γ => CuspFormClass.zero_at_infty_slash f γ

lemma weak_level_one [ModularFormClass F 𝒮ℒ k] (f : F) : Weak 1 k f :=
  (bounded f).weak (fun γ _ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
    (ModularFormClass.holo f)

lemma has_level_one [ModularFormClass F 𝒮ℒ k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (weak_level_one f).period (ModularFormClass.holo f) (bounded f).infty

variable [NeZero N]

lemma weak_gamma [ModularFormClass F Γ(N) k] (f : F) : Weak N k f :=
  (bounded f).weak (fixed f) (ModularFormClass.holo f)

lemma weak_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) : Weak N k f :=
  (bounded f).weak ((fixed f).mono (gamma_le_gamma1 N)) (ModularFormClass.holo f)

lemma has_gamma [ModularFormClass F Γ(N) k] (f : F) :
    HasExpansion N f (qExpansion N f) :=
  hasExpansion_qExpansion (weak_gamma f).period (ModularFormClass.holo f) (bounded f).infty

lemma has_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (period_of_gamma1 (fixed f)) (ModularFormClass.holo f) (bounded f).infty

end forms

def Weak.bundleOne (hf : Weak 1 k f) (hb : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k :=
  (bundle hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm

def Weak.bundleOneCusp (hf : Weak 1 k f) (hb : IsZeroAtImInfty f) : CuspForm 𝒮ℒ k :=
  (bundleCusp hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm



abbrev Deck (N : ℕ) := SL(2, ZMod N)

def rep (α : Deck N) : SL(2, ℤ) :=
  Classical.epsilon fun γ => red N γ = α

lemma red_rep (α : Deck N) : red N (rep α) = α :=
  Classical.epsilon_spec (SL2_surjective_mod _ _)

def act (k : ℤ) (α : Deck N) (f : ℍ → ℂ) : ℍ → ℂ :=
  f ∣[k] rep α

lemma act_mul (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k + l) α (f * g) = act k α f * act l α g := mul_slash_SL2 ..

lemma act_div (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k - l) α (f / g) = act k α f / act l α g := div_slash_SL2 ..

lemma act_add (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f + g) = act k α f + act k α g := SlashAction.add_slash ..

lemma act_sub (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f - g) = act k α f - act k α g := by
  unfold act; rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, sub_eq_add_neg]

lemma act_ne_zero (hf : ∀ z, f z ≠ 0) (k : ℤ) (α : Deck N) (z : ℍ) :
    act k α f z ≠ 0 := by
  rw [act, SL_slash_apply]
  exact mul_ne_zero (hf _) (zpow_ne_zero _ (denom_ne_zero _ z))

namespace Weak

lemma acted (hf : Weak N k f) (α : Deck N) : Weak N k (act k α f) :=
  hf.slash _

lemma act_red (hf : Weak N k f) (γ : SL(2, ℤ)) :
    act k (red N γ) f = f ∣[k] γ :=
  hf.fixed.congr_red (red_rep _)

lemma act_act (hf : Weak N k f) (α β : Deck N) :
    act k β (act k α f) = act k (α * β) f := by
  simpa only [map_mul, red_rep, SlashAction.slash_mul] using! (hf.act_red (rep α * rep β)).symm

lemma act_one (hf : Weak N k f) : act k (1 : Deck N) f = f := by
  simpa only [map_one, SlashAction.slash_one] using hf.act_red 1

end Weak

lemma Weak.trace [NeZero N] (hf : Weak N k f) :
    Weak 1 k (∑ α : Deck N, act k α f) := by
  apply (sum fun α _ => hf.acted α).level
  intro γ _
  rw [SlashAction.sum_slash]
  simp_rw [← (hf.acted _).act_red, hf.act_act]
  exact Equiv.sum_comp (Equiv.mulRight (red N γ)) (fun α => act k α f)



structure Closed (P : ℤ → (ℍ → ℂ) → Prop) : Prop where
  zero {k : ℤ} : P k 0
  sub {k : ℤ} {f g : ℍ → ℂ} : P k f → P k g → P k (f - g)
  mul {k l : ℤ} {f g : ℍ → ℂ} : P k f → P l g → P (k + l) (f * g)
  const (c : ℂ) : P 0 (fun _ => c)

namespace Closed

variable {P : ℤ → (ℍ → ℂ) → Prop}

lemma one (h : Closed P) : P 0 1 := h.const 1

lemma add (h : Closed P) (hf : P k f) (hg : P k g) : P k (f + g) := by
  simpa using h.sub hf (h.sub h.zero hg)

lemma smul (h : Closed P) (c : ℂ) (hf : P k f) : P k (c • f) :=
  zero_add k ▸ h.mul (h.const c) hf

lemma pow (h : Closed P) (hf : P k f) (n : ℕ) : P (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact h.mul ih hf



set_option maxHeartbeats 800000 in
theorem generate (h : Closed P) [NeZero N]
    (base : ∀ k f, Weak 1 k f → P k f)
    (sep : ∀ α : Deck N, α ≠ 1 → ∃ l g, Weak N l g ∧ P l g ∧
      ∀ z, g z ≠ act l α g z)
    (hf : Weak N k f) : P k f := by
  
  have mask (S : Finset (Deck N)) (hne : 1 ∉ S) :
      ∃ w : Deck N → ℍ → ℂ, w 1 = 1 ∧ (∀ α ∈ S, w α = 0) ∧
        ∀ k f, Weak N k f → P k (∑ β, w β * act k β f) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, rfl, by simp, fun k f hf => ?_⟩
      simpa only [one_mul] using base _ _ hf.trace
    | @insert α S _ ih =>
      simp only [Finset.mem_insert, not_or] at hne
      obtain ⟨w, one, zero, hw⟩ := ih hne.2
      obtain ⟨l, g, hg, pg, nz⟩ := sep α⁻¹ (by simpa using Ne.symm hne.1)
      let g' := act l α⁻¹ g
      let d := g - g'
      have hg' : Weak N l g' := hg.acted _
      have hd : Weak N l d := hg.sub hg'
      have dn : ∀ z, d z ≠ 0 := fun z => sub_ne_zero.mpr (nz z)
      refine ⟨fun β => w β * ((g - act l β g') / act l β d), ?_, ?_, fun k f hf => ?_⟩
      · dsimp only
        rw [one, hg'.act_one, hd.act_one, one_mul]
        exact funext fun z => div_self (dn z)
      · intro β hβ
        dsimp only
        rcases Finset.mem_insert.mp hβ with rfl | hβ
        · dsimp only [g']
          rw [hg.act_act, inv_mul_cancel, hg.act_one, sub_self, div_eq_mul_inv, zero_mul, mul_zero]
        · rw [zero β hβ, zero_mul]
      · 
        have h₁ := hf.div hd dn
        have p := h.sub (h.mul pg (hw _ _ h₁)) (hw _ _ (hg'.mul h₁))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at p
        convert! p using 1
        · omega
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only
        rw [act_mul, act_div]
        simp only [div_eq_mul_inv]
        ring
  obtain ⟨w, one, zero, hw⟩ := mask (Finset.univ.erase 1) (by simp)
  have p := hw _ _ hf
  rw [Finset.sum_eq_single 1] at p
  · simpa only [one, one_mul, hf.act_one] using p
  · intro β _ hβ
    rw [zero β (by simp [hβ]), zero_mul]
  · simp

end Closed

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.X -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open LaurentSeries UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

abbrev Series := HahnSeries ℚ ℂ


def expn (N : ℕ) : ℤ →+ ℚ where
  toFun i := i / (N : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [add_div]

lemma expn_apply (N : ℕ) (i : ℤ) : expn N i = i / (N : ℚ) := rfl

lemma expn_strictMono (N : ℕ) [NeZero N] : StrictMono (expn N) := by
  intro i j h
  rw [expn_apply, expn_apply]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (Nat.cast_pos.mpr (NeZero.pos N))

def widen (N : ℕ) [NeZero N] : ℂ⸨X⸩ →ₐ[ℂ] Series :=
  HahnSeries.embDomainAlgHom (expn N)
    (expn_strictMono N).injective (fun _ _ => (expn_strictMono N).le_iff_le)



def palette (N : ℕ) : Set Series :=
  {s | ∃ M : ℕ, ∃ _ : NeZero M, M ∣ N ∧
    ∃ f : ℍ → ℂ, Weak M 0 f ∧ widen M (expansion M f) = s}


def chart (N : ℕ) : IntermediateField ℂ Series :=
  IntermediateField.adjoin ℂ (palette N)

lemma chart_mono {N M : ℕ} (h : N ∣ M) : chart N ≤ chart M := by
  apply IntermediateField.adjoin.mono
  rintro s ⟨m, hm, d, h'⟩
  exact ⟨m, hm, d.trans h, h'⟩

lemma chart_cover {s : Series} (hs : s ∈ chart 0) :
    ∃ N : ℕ, 0 < N ∧ s ∈ chart N := by
  unfold chart at hs
  induction hs using IntermediateField.adjoin_induction with
  | mem s h =>
      obtain ⟨m, hm, _, h⟩ := h
      exact ⟨m, NeZero.pos m, IntermediateField.subset_adjoin _ _
        (show s ∈ palette m from ⟨m, hm, dvd_rfl, h⟩)⟩
  | algebraMap x => exact ⟨1, Nat.one_pos, (chart 1).algebraMap_mem x⟩
  | inv x _ ih =>
      obtain ⟨m, hm, hx⟩ := ih
      exact ⟨m, hm, inv_mem hx⟩
  | add x y _ _ ih jh =>
      obtain ⟨m, hm, hx⟩ := ih
      obtain ⟨n, hn, hy⟩ := jh
      refine ⟨m*n, Nat.mul_pos hm hn, add_mem ?_ ?_⟩
      · exact chart_mono (dvd_mul_right ..) hx
      · exact chart_mono (dvd_mul_left ..) hy
  | mul x y _ _ ih jh =>
      obtain ⟨m, hm, hx⟩ := ih
      obtain ⟨n, hn, hy⟩ := jh
      refine ⟨m*n, Nat.mul_pos hm hn, mul_mem ?_ ?_⟩
      · exact chart_mono (dvd_mul_right ..) hx
      · exact chart_mono (dvd_mul_left ..) hy


private lemma nonempty_stopDelta {α : Sort*} (x : α) : Nonempty {y : α // y = x} := ⟨⟨x, rfl⟩⟩
def stopDeltaWithEq {α : Sort*} (x : α) : {y : α // y = x} := Classical.choice (nonempty_stopDelta x)

def stopDelta {α : Sort*} (x : α) : α := (stopDeltaWithEq x).1

lemma stopDelta_eq {α : Sort*} (x : α) : stopDelta x = x :=
  (stopDeltaWithEq x).2


structure Charted where
  sort : Type
  [fld : Field sort]
  [alg : Algebra ℂ sort]
  incl : sort →ₐ[ℂ] Series
  range_iff (s : Series) : s ∈ Set.range incl ↔ s ∈ chart 0

private lemma nonempty_chosen : Nonempty Charted :=
  ⟨{ sort := ↥(chart 0)
     incl := (chart 0).val
     range_iff := fun s => by
       constructor
       · rintro ⟨x, rfl⟩
         exact x.prop
       · exact fun h => ⟨⟨s, h⟩, rfl⟩ }⟩
def chosen : Charted := Classical.choice nonempty_chosen

end FieldChart

open FieldChart
open scoped LaurentSeries


def X := chosen.sort

instance : Field X := chosen.fld
instance : Algebra ℂ X := chosen.alg

abbrev constX : ℂ →+* X := algebraMap ℂ X

instance : CharZero X where
  cast_injective := fun m n h => Nat.cast_injective (R := ℂ) (constX.injective (by
    simpa only [map_natCast] using h))


def qxp : X →ₐ[ℂ] Series := chosen.incl

lemma range_qxp (s : Series) : s ∈ Set.range qxp ↔ s ∈ chart 0 :=
  chosen.range_iff s

lemma qxp_constX (c : ℂ) : qxp (constX c) = HahnSeries.C c :=
  qxp.commutes c


def full : ℕ → Subfield X :=
  stopDelta (fun N => (chart N).toSubfield.comap qxp.toRingHom)

lemma mem_full {N : ℕ} {f : X} : f ∈ full N ↔ qxp f ∈ chart N := by
  rw [full, stopDelta_eq]; rfl

lemma full_mono {N M : ℕ} (h : N ∣ M) : full N ≤ full M :=
  fun _ hf => mem_full.mpr (chart_mono h (mem_full.mp hf))

lemma full_cover (f : X) : ∃ N, 0 < N ∧ f ∈ full N := by
  obtain ⟨N, h, h'⟩ := chart_cover ((range_qxp (qxp f)).mp ⟨f, rfl⟩)
  exact ⟨N, h, mem_full.mpr h'⟩

lemma full_zero : full 0 = ⊤ := by
  apply top_unique
  intro f _
  exact mem_full.mpr ((range_qxp (qxp f)).mp ⟨f, rfl⟩)

lemma constX_mem_full (N : ℕ) (c : ℂ) : constX c ∈ full N := by
  rw [mem_full, qxp_constX]
  exact (chart N).algebraMap_mem c

namespace FieldChart

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R S : Type*} [CommSemiring R] [CommSemiring S]


def mapH (f : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := HahnSeries.map_add f.toAddMonoidHom

lemma coeff_mapH (f : R →+* S) (x : HahnSeries Γ R) (g : Γ) :
    (mapH f x).coeff g = f (x.coeff g) := rfl

end FieldChart


def based : Subfield ℂ → Subfield X :=
  stopDelta (fun K => (mapH K.subtype).fieldRange.comap qxp.toRingHom)

lemma mem_based {K : Subfield ℂ} {f : X} :
    f ∈ based K ↔ ∀ g, (qxp f).coeff g ∈ K := by
  rw [based, stopDelta_eq]
  change (∃ s : HahnSeries ℚ K, mapH K.subtype s = qxp f) ↔ _
  constructor
  · rintro ⟨s, hs⟩ g
    rw [← hs, coeff_mapH]
    exact (s.coeff g).property
  · intro h
    refine ⟨⟨fun g => ⟨_, h g⟩, ?_⟩, ?_⟩
    · refine (qxp f).isPWO_support'.mono ?_
      exact fun _ hg hg' => hg (Subtype.ext hg')
    · ext; rfl

lemma constX_mem_based {K : Subfield ℂ} {c : ℂ} :
    constX c ∈ based K ↔ c ∈ K := by
  rw [mem_based, qxp_constX, HahnSeries.C_apply]
  constructor
  · intro h
    simpa only [HahnSeries.coeff_single_same] using h 0
  intro h g
  rw [HahnSeries.coeff_single]
  split
  · exact h
  · exact zero_mem _

lemma based_mono {K L : Subfield ℂ} (h : K ≤ L) : based K ≤ based L :=
  fun _ hf => mem_based.mpr (fun g => h (mem_based.mp hf g))

lemma based_top : based ⊤ = ⊤ := by
  apply top_unique
  intro f _
  exact mem_based.mpr (fun _ => trivial)


def fiber (N : ℕ) (K : Subfield ℂ) : Subfield X := full N ⊓ based K

lemma mem_fiber {N : ℕ} {K : Subfield ℂ} {f : X} :
    f ∈ fiber N K ↔ f ∈ full N ∧ f ∈ based K := Iff.rfl

lemma constX_mem_fiber {N : ℕ} {K : Subfield ℂ} {c : ℂ} :
    constX c ∈ fiber N K ↔ c ∈ K := by
  rw [mem_fiber]; exact ⟨fun h => constX_mem_based.mp h.2, fun h => ⟨constX_mem_full N c, constX_mem_based.mpr h⟩⟩

lemma fiber_mono {N M : ℕ} {K L : Subfield ℂ} (d : N ∣ M) (h : K ≤ L) :
    fiber N K ≤ fiber M L :=
  inf_le_inf (full_mono d) (based_mono h)




structure XPlace (v : AbsoluteValue X ℝ) : Prop where
  nonarch : IsNonarchimedean v
  trivial (a : ℂ) (ha : a ≠ 0) : v (constX a) = 1
  nontriv : ∃ f : X, 1 < v f



structure Horiz (L : Subfield X) (n : ℕ) (f : X) : Prop where
  mem : f ∈ L
  ne : f ≠ 0
  unit (v) (hv : XPlace v) : ∃ z ∈ L, v (f / z^n) = 1

namespace Horiz

variable {L L' : Subfield X} {n : ℕ} {f g : X}

theorem mono (hf : Horiz L n f) (h : L ≤ L') : Horiz L' n f := by
  refine ⟨h hf.mem, hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  exact ⟨z, h hz, h₁⟩

theorem nth (hf : f ∈ L) (hf' : f ≠ 0) : Horiz L n (f^n) := by
  refine ⟨pow_mem hf _, pow_ne_zero _ hf', fun v _ => ⟨_, hf, ?_⟩⟩
  rw [div_self (pow_ne_zero _ hf'), map_one]

theorem one : Horiz L n 1 := by
  simpa only [one_pow] using nth (n := n) (one_mem L) one_ne_zero

theorem mul (hf : Horiz L n f) (hg : Horiz L n g) : Horiz L n (f*g) := by
  refine ⟨mul_mem hf.mem hg.mem, mul_ne_zero hf.ne hg.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  obtain ⟨w, hw, h₂⟩ := hg.unit v hv
  refine ⟨_, mul_mem hz hw, ?_⟩
  rw [mul_pow, ← div_mul_div_comm, map_mul, h₁, h₂, one_mul]

theorem inv (hf : Horiz L n f) : Horiz L n f⁻¹ := by
  refine ⟨inv_mem hf.mem, inv_ne_zero hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  refine ⟨_, inv_mem hz, ?_⟩
  rw [inv_pow, ← inv_div', map_inv₀, h₁, inv_one]

theorem div (hf : Horiz L n f) (hg : Horiz L n g) : Horiz L n (f/g) :=
  (div_eq_mul_inv f g).symm ▸ hf.mul hg.inv

theorem raise (hf : Horiz L n f) (r : ℕ) : Horiz L (n*r) (f^r) := by
  refine ⟨pow_mem hf.mem _, pow_ne_zero _ hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  exact ⟨_, hz, by rw [pow_mul, ← div_pow, map_pow, h₁, one_pow]⟩

end Horiz
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Prime -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
end OAI.NumberTheory.RankCircuits.XL
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Residue -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (n : ℕ)


abbrev residue : ℤ_[p] →+* ZMod (p.val ^ n) := PadicInt.toZModPow n


lemma residue_eq_zero_iff (x : ℤ_[p]) :
    residue p n x = 0 ↔ (p.val : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, residue, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma residue_eq_iff (x y : ℤ_[p]) :
    residue p n x = residue p n y ↔ (p.val : ℤ_[p]) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

lemma residue_eq_iff_norm (x y : ℤ_[p]) :
    residue p n x = residue p n y ↔ ‖x - y‖ ≤ (p.val : ℝ) ^ (-n : ℤ) := by
  rw [residue_eq_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

lemma continuous_residue : Continuous (residue p n) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Metric.ball_mem_nhds x
    (show 0 < (p.val : ℝ) ^ (-n : ℤ) by exact zpow_pos (by exact_mod_cast p.property.pos) _)] with y hy
  rw [residue_eq_iff_norm, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

lemma castHom_residue {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    ZMod.castHom (pow_dvd_pow p.val h) _ (residue p n x) = residue p m x :=
  PadicInt.cast_toZModPow m n h x

lemma padic_isUnit_natCast :
    IsUnit (n : ℤ_[p]) ↔ ¬ p.val ∣ n := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, p.property.coprime_iff_not_dvd]

lemma padic_isUnit_prime {p q : Primes} (h : p ≠ q) :
    IsUnit (q.val : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
    Nat.coprime_primes p.property q.property]
  exact fun e => h (Subtype.ext e)

lemma padic_not_isUnit (x : ℤ_[p]) : ¬IsUnit x ↔ (p.val : ℤ_[p]) ∣ x := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd]

lemma toZMod_eq_zero (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p.val : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma padic_isUnit (x : ℤ_[p]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, toZMod_eq_zero, ← padic_not_isUnit, not_not]

lemma castHom_residue_prime (h : n ≠ 0) (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self p.val h) _ (residue p n x) = PadicInt.toZMod x := by
  let a := (residue p n x).val
  have e : residue p n x = residue p n (a : ℤ_[p]) := by simp [a]
  have e' : PadicInt.toZMod x = PadicInt.toZMod (a : ℤ_[p]) := by
    rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero]
    exact (dvd_pow_self _ h).trans ((residue_eq_iff p n _ _).mp e)
  rw [e, e', map_natCast, map_natCast, map_natCast]

lemma isUnit_residue (h : n ≠ 0) (x : ℤ_[p]) :
    IsUnit (residue p n x) ↔ IsUnit x := by
  refine ⟨fun u => ?_, fun u => u.map _⟩
  rw [padic_isUnit, ← castHom_residue_prime p n h]
  exact (u.map _).ne_zero

lemma continuous_toZMod :
    Continuous (PadicInt.toZMod : ℤ_[p] →+* ZMod p.val) := by
  simp_rw [show ⇑PadicInt.toZMod = fun x : ℤ_[p] =>
    ZMod.castHom (dvd_pow_self p.val (one_ne_zero (α := ℕ))) (ZMod p.val) (residue p 1 x)
    from funext fun x => (castHom_residue_prime p 1 one_ne_zero x).symm]
  exact Continuous.comp continuous_of_discreteTopology (continuous_residue p 1)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Primary -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace Primary
open Nat (Primes)
open Auto

variable {p : Primes} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

open Filter

variable (p) in
lemma nsmul_congr {x : M} {k m n : ℕ}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : (m : ZMod (p.val ^ k)) = ↑n) : m • x = n • x := by
  rw [nsmul_eq_nsmul_iff_modEq]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)

lemma exists_module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
          Nonempty (Module ℤ_[p] M) := by
        have ex (x : M) : ∀ᶠ k : ℕ in atTop, (p.val ^ k : ℕ) • x = 0 := by
          obtain ⟨k, hx⟩ := h x
          filter_upwards [eventually_ge_atTop k] with j hj
          rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at hx ⊢
          exact hx.trans (pow_dvd_pow _ hj)
        have sm (a : ℤ_[p]) (x : M) :
            ∃ y : M, ∀ᶠ k : ℕ in atTop, y = (residue p k a).val • x := by
          obtain ⟨k, hx⟩ := h x
          refine ⟨(residue p k a).val • x, ?_⟩
          filter_upwards [eventually_ge_atTop k] with j hj
          apply nsmul_congr p hx
          rw [ZMod.natCast_zmod_val, ← castHom_residue p hj]
          exact ZMod.cast_eq_val _
        choose s hs using sm
        refine ⟨{
          smul := s
          mul_smul := fun a b x => by
            change s (a*b) x = s a (s b x)
            obtain ⟨k, e, e', e'', hx⟩ := ((hs (a*b) x).and
              ((hs a (s b x)).and ((hs b x).and (ex x)))).exists
            rw [e, e', e'', ← mul_smul]
            exact nsmul_congr p hx (by simp)
          one_smul := fun x => by
            obtain ⟨k, e, hk⟩ := ((hs 1 x).and (eventually_gt_atTop 0)).exists
            refine e.trans ?_
            have : Fact (1 < p.val ^ k) := ⟨one_lt_pow₀ p.property.one_lt hk.ne'⟩
            rw [map_one, ZMod.val_one, one_smul]
          smul_zero := fun a => by
            obtain ⟨k, e⟩ := (hs a 0).exists
            exact e.trans (smul_zero _)
          smul_add := fun a x y => by
            change s a (x+y) = s a x + s a y
            obtain ⟨k, e, e', e''⟩ := ((hs a (x+y)).and ((hs a x).and (hs a y))).exists
            rw [e, e', e'', smul_add]
          zero_smul := fun x => by
            obtain ⟨k, e⟩ := (hs 0 x).exists
            exact e.trans (by simp)
    /- -/ add_smul := fun a b x => by
            change s (a+b) x = s a x + s b x
            obtain ⟨k, e, e', e'', hx⟩ := ((hs (a+b) x).and
              ((hs a x).and ((hs b x).and (ex x)))).exists
            rw [e, e', e'', ← add_smul]
            exact nsmul_congr p hx (by simp)
        }⟩


abbrev module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    Module ℤ_[p] M := Classical.choice (exists_module p h)

variable [Module ℤ_[p] M] [Module ℤ_[p] N]

variable (p) in
lemma smul_congr {x : M} {k : ℕ} {a b : ℤ_[p]}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : residue p k a = residue p k b) : a • x = b • x := by
  obtain ⟨c, hc⟩ := (residue_eq_iff ..).mp h
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma smul_eq_residue {x : M} {k : ℕ} (a : ℤ_[p]) (hx : (p.val ^ k : ℕ) • x = 0) :
    a • x = (residue p k a).val • x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact smul_congr p hx (by simp)

lemma map_smul {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (a : ℤ_[p]) {x : M} (hx : ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    f (a • x) = a • f x := by
  obtain ⟨k, hx⟩ := hx
  rw [smul_eq_residue a hx, map_nsmul]
  exact (smul_eq_residue a (by rw [← map_nsmul, hx, map_zero])).symm

end Primary
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Kummer -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Nat (Primes)

namespace Radicals


abbrev Ω := AlgebraicClosure X
abbrev liftX := algebraMap X Ω
def liftUnits := Units.map liftX.toMonoidHom
abbrev Bulk := Additive (Ωˣ ⧸ liftUnits.range)

def classOf (x : Ωˣ) : Bulk := Additive.ofMul (QuotientGroup.mk x)


lemma classOf_zero {x : Ωˣ} : classOf x = 0 ↔ ∃ f, liftX f = ↑x := by
  change (QuotientGroup.mk x : Ωˣ ⧸ liftUnits.range) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨f, hf⟩
    have hn : f ≠ 0 := by
      rintro rfl
      exact x.ne_zero (hf.symm.trans (map_zero _))
    exact ⟨Units.mk0 f hn, Units.ext hf⟩

lemma classOf_one : classOf 1 = 0 := rfl
lemma classOf_mul (x y) : classOf (x*y) = classOf x + classOf y := rfl
lemma classOf_inv (x) : classOf x⁻¹ = -classOf x := rfl
lemma classOf_pow (x) (n : ℕ) : classOf (x^n) = n • classOf x := rfl

def Has (n : ℕ) (w : Bulk) (f : X) : Prop :=
  ∃ x : Ωˣ, classOf x = w ∧ (x : Ω) ^ n = liftX f

namespace Has

variable {n : ℕ} {u v : Bulk} {f g : X}

lemma ne (h : Has n u f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨x, _, e⟩ := h
  exact pow_ne_zero _ x.ne_zero (e.trans (map_zero _))

lemma kill (h : Has n u f) : n • u = 0 := by
  obtain ⟨x, rfl, e⟩ := h
  rw [← classOf_pow, classOf_zero]
  exact ⟨f, by rw [Units.val_pow_eq_pow_val, e]⟩

lemma add (h : Has n u f) (h' : Has n v g) : Has n (u+v) (f*g) := by
  obtain ⟨x, rfl, e⟩ := h
  obtain ⟨y, rfl, e'⟩ := h'
  exact ⟨x*y, classOf_mul .., by rw [Units.val_mul, mul_pow, e, e', map_mul]⟩

lemma neg (h : Has n u f) : Has n (-u) f⁻¹ := by
  obtain ⟨x, rfl, e⟩ := h
  exact ⟨x⁻¹, classOf_inv .., by rw [Units.val_inv_eq_inv_val, inv_pow, e, map_inv₀]⟩

lemma nth (n : ℕ) (hf : f ≠ 0) : Has n 0 (f^n) := by
  exact ⟨Units.mk0 (liftX f) ((map_ne_zero _).mpr hf), classOf_zero.mpr ⟨_, rfl⟩, (map_pow ..).symm⟩

lemma one : Has n 0 1 := by
  simpa only [one_pow] using nth n (one_ne_zero (α := X))

lemma of_zero (h : Has n 0 f) : ∃ g, g ^ n = f := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨g, hg⟩ := classOf_zero.mp hx
  exact ⟨g, liftX.injective (by rw [map_pow, hg, e])⟩

lemma of_one (h : Has n u 1) (hn : n ≠ 0) : u = 0 := by
  obtain ⟨x, rfl, e⟩ := h
  have alg : (x : Ω) ∈ algebraicClosure ℂ Ω := by
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (by rw [e, map_one]; exact isAlgebraic_one)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ω)] at alg
  obtain ⟨c, hc⟩ := alg
  exact classOf_zero.mpr ⟨constX c, (IsScalarTower.algebraMap_apply ℂ X Ω c).symm.trans hc⟩

lemma raise (h : Has n u f) (r : ℕ) : Has (n*r) u (f^r) := by
  obtain ⟨x, rfl, e⟩ := h
  exact ⟨x, rfl, by rw [pow_mul, e, map_pow]⟩

lemma exists_has (hn : n ≠ 0) (hf : f ≠ 0) : ∃ w, Has n w f := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (liftX f) (Nat.pos_of_ne_zero hn)
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact (map_ne_zero _).mpr hf (hx.symm.trans (zero_pow hn))
  exact ⟨_, Units.mk0 x hx₀, rfl, hx⟩

end Has


def onFull (p : Primes) (N : ℕ) : AddSubgroup Bulk where
        carrier := {w | ∃ (k : ℕ) (f : X),
          Has (p.val ^ k) w f ∧ Horiz (full N) (p.val ^ k) f}
        zero_mem' := ⟨0, 1, Has.one, Horiz.one⟩
        neg_mem' := by
          rintro x ⟨k, f, hx, hf⟩
          exact ⟨k, f⁻¹, hx.neg, hf.inv⟩
  /- -/ add_mem' := by
          rintro x y ⟨k, f, hx, hf⟩ ⟨l, g, hy, hg⟩
          refine ⟨k+l, f ^ (p.val ^ l) * g ^ (p.val ^ k), ?_⟩
          rw [pow_add]
          refine ⟨(hx.raise _).add ?_, (hf.raise _).mul ?_⟩ <;> rw [Nat.mul_comm]
          · exact hy.raise _
          · exact hg.raise _

lemma onFull_mono {p : Primes} {N M : ℕ} (h : N ∣ M) : onFull p N ≤ onFull p M := by
  rintro x ⟨k, f, hx, hf⟩
  exact ⟨k, f, hx, hf.mono (full_mono h)⟩

def horizontal (p : Primes) : AddSubgroup Bulk where
        carrier := {w | ∃ (N : ℕ), 0 < N ∧ w ∈ onFull p N}
        zero_mem' := ⟨1, Nat.one_pos, zero_mem _⟩
        neg_mem' := by
          rintro x ⟨N, h, hx⟩
          exact ⟨N, h, neg_mem hx⟩
  /- -/ add_mem' := by
          rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
          exact ⟨m*n, Nat.mul_pos hm hn, add_mem (onFull_mono (dvd_mul_right ..) hx)
            (onFull_mono (dvd_mul_left ..) hy)⟩


structure Model (p : Primes) where
  sort : Type
  [grp : AddCommGroup sort]
  into : sort →+ Bulk
  inj : Function.Injective into
  rng : ∀ x, x ∈ Set.range into ↔ x ∈ horizontal p

private lemma nonempty_model (p : Primes) : Nonempty (Model p) :=
  ⟨{ sort := ↥(horizontal p)
     into := (horizontal p).subtype
     inj := Subtype.val_injective
     rng := fun x => ⟨by rintro ⟨y, rfl⟩; exact y.prop, fun h => ⟨⟨x, h⟩, rfl⟩⟩ }⟩
def model (p : Primes) : Model p := Classical.choice (nonempty_model p)

end Radicals
open Radicals


def V (p : Primes) := (model p).sort

instance (p : Primes) : AddCommGroup (V p) := (model p).grp

variable {p : Primes}

namespace Radicals

def forget : V p →+ Bulk := (model p).into

lemma forget_injective : Function.Injective (forget (p := p)) :=
  (model p).inj

lemma forget_range (x) : x ∈ Set.range (forget (p := p)) ↔ x ∈ horizontal p :=
  (model p).rng x

end Radicals


def Rep : ℕ → V p → X → Prop :=
  FieldChart.stopDelta (fun n w => Has n (forget w))


def At (N : ℕ) (w : V p) : Prop :=
  ∃ (k : ℕ) (f : X), Rep (p.val ^ k) w f ∧ Horiz (full N) (p.val ^ k) f

variable {n k N : ℕ} {u v : V p} {f g : X}

lemma Radicals.rep_iff : Rep n u f ↔ Has n (forget u) f := by
  rw [Rep, FieldChart.stopDelta_eq]

lemma Radicals.at_iff : At N u ↔ forget u ∈ onFull p N := by
  simp_rw [At, rep_iff]; rfl

namespace Rep

lemma ne (h : Rep n u f) : f ≠ 0 := (rep_iff.mp h).ne

lemma kill (h : Rep n u f) : n • u = 0 := by
  apply forget_injective
  rw [map_nsmul, map_zero]
  exact (rep_iff.mp h).kill

lemma nth (n : ℕ) (hf : f ≠ 0) : Rep n (0 : V p) (f ^ n) := by
  rw [rep_iff, map_zero]
  exact Has.nth _ hf

lemma one : Rep n (0 : V p) 1 := by
  rw [rep_iff, map_zero]
  exact Has.one

lemma add (h : Rep n u f) (h' : Rep n v g) : Rep n (u+v) (f*g) := by
  rw [rep_iff, map_add]
  exact (rep_iff.mp h).add (rep_iff.mp h')

lemma neg (h : Rep n u f) : Rep n (-u) f⁻¹ := by
  rw [rep_iff, map_neg]
  exact (rep_iff.mp h).neg

lemma sub (h : Rep n u f) (h' : Rep n v g) : Rep n (u-v) (f/g) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact h.add h'.neg

lemma nsmul (h : Rep n u f) (r : ℕ) : Rep n (r • u) (f^r) := by
  induction r with
  | zero => rw [zero_smul, pow_zero]; exact one
  | succ r ih => rw [succ_nsmul, pow_succ]; exact ih.add h

lemma raise (h : Rep n u f) (r : ℕ) : Rep (n*r) u (f^r) :=
  rep_iff.mpr ((rep_iff.mp h).raise r)

lemma lower {r : ℕ} (h : Rep (n*r) u f) : Rep n (r • u) f := by
  obtain ⟨x, hx, e⟩ := rep_iff.mp h
  rw [rep_iff, map_nsmul, ← hx]
  refine ⟨x^r, classOf_pow .., ?_⟩
  rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm r, e]

lemma of_zero (h : Rep n (0 : V p) f) : ∃ g, g ^ n = f := by
  rw [rep_iff, map_zero] at h
  exact h.of_zero

lemma of_one (h : Rep n u 1) (hn : n ≠ 0) : u = 0 := by
  apply forget_injective
  rw [map_zero]
  exact (rep_iff.mp h).of_one hn

lemma unique (h : Rep n u f) (h' : Rep n v f) (hn : n ≠ 0) : u = v := by
  have hh := h.sub h'
  rw [div_self h.ne] at hh
  exact sub_eq_zero.mp (hh.of_one hn)

lemma shift (h : Rep n u f) (hg : g ≠ 0) : Rep n u (f * g ^ n) := by
  simpa only [add_zero] using h.add (nth n hg)

lemma zero_iff (h : Rep n u f) (hn : n ≠ 0) : u = 0 ↔ ∃ g, g ^ n = f := by
  constructor
  · rintro rfl; exact h.of_zero
  · rintro ⟨g, rfl⟩
    exact h.unique (nth _ (by rintro rfl; exact h.ne (zero_pow hn))) hn

lemma eq_iff (h : Rep n u f) (h' : Rep n v g) (hn : n ≠ 0) :
    u = v ↔ ∃ z, z ^ n = f/g :=
  sub_eq_zero.symm.trans ((h.sub h').zero_iff hn)

lemma gives_at (h : Rep (p.val ^ k) u f)
    (hf : Horiz (full N) (p.val ^ k) f) : At N u := ⟨_, _, h, hf⟩

lemma at_prime (h : Rep p.val u f)
    (hf : Horiz (full N) p.val f) : At N u :=
  gives_at (k := 1) (by rw [pow_one]; exact h) (by rw [pow_one]; exact hf)

end Rep

lemma Horiz.exists_rep (p : Primes) (hf : Horiz (full N) (p.val ^ k) f) (hN : 0 < N) :
    ∃ u : V p, Rep (p.val ^ k) u f := by
  obtain ⟨x, hx⟩ := Has.exists_has (pow_ne_zero k p.property.ne_zero) hf.ne
  have hm : x ∈ horizontal p := ⟨N, hN, k, f, hx, hf⟩
  obtain ⟨u, rfl⟩ := (forget_range x).mpr hm
  exact ⟨u, rep_iff.mpr hx⟩

lemma Horiz.exists_prime (p : Primes) (hf : Horiz (full N) p.val f) (hN : 0 < N) :
    ∃ u : V p, Rep p.val u f := by
  simpa only [pow_one] using exists_rep (k := 1) (f := f) p (by rw [pow_one]; exact hf) hN

lemma at_cover (u : V p) : ∃ N, 0 < N ∧ At N u := by
  obtain ⟨N, hN, h⟩ := (forget_range (p := p) (forget u)).mp ⟨u, rfl⟩
  exact ⟨N, hN, at_iff.mpr h⟩

lemma V.torsion (u : V p) : ∃ k : ℕ, (p.val ^ k : ℕ) • u = 0 := by
  obtain ⟨N, _, k, f, h, _⟩ := at_cover u
  exact ⟨k, h.kill⟩

instance : Module ℤ_[p] (V p) := Primary.module p V.torsion

namespace At

lemma mono (hu : At N u) {M : ℕ} (d : N ∣ M) : At M u :=
  at_iff.mpr (onFull_mono d (at_iff.mp hu))

lemma zero : At N (0 : V p) := ⟨0, 1, Rep.one, Horiz.one⟩

lemma add (hu : At N u) (hv : At N v) : At N (u+v) := by
  rw [at_iff, map_add]
  exact add_mem (at_iff.mp hu) (at_iff.mp hv)

lemma neg (hu : At N u) : At N (-u) := by
  rw [at_iff, map_neg]
  exact neg_mem (at_iff.mp hu)

lemma sub (hu : At N u) (hv : At N v) : At N (u-v) :=
  (sub_eq_add_neg u v).symm ▸ hu.add hv.neg

lemma nsmul (hu : At N u) (r : ℕ) : At N (r • u) := by
  rw [at_iff, map_nsmul]
  exact nsmul_mem (at_iff.mp hu) _

lemma smul (hu : At N u) (a : ℤ_[p]) : At N (a • u) := by
  obtain ⟨k, h⟩ := V.torsion u
  rw [Primary.smul_eq_residue a h]
  exact hu.nsmul _

end At

def stage (p : Primes) (N : ℕ) : Submodule ℤ_[p] (V p) where
        carrier := {w | At N w}
        zero_mem' := At.zero
  /- -/ add_mem' := At.add
        smul_mem' := fun a _ h => At.smul h a

lemma mem_stage : u ∈ stage p N ↔ At N u := Iff.rfl

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.GL2 -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



def curtain {α : Sort*} (x : α) : α := Classical.choose (show ∃ y, y = x from ⟨x,rfl⟩)

lemma curtain_eq {α : Sort*} (x : α) : curtain x = x := Classical.choose_spec (show ∃ y, y = x from ⟨x,rfl⟩)


structure GL2 (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  unit : IsUnit (a * d - b * c)

theorem GL2.ext {R : Type*} [CommRing R] {x y : GL2 R}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; congr
theorem GL2.ext_iff {R : Type*} [CommRing R] {x y : GL2 R} :
    x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun h => GL2.ext h.1 h.2.1 h.2.2.1 h.2.2.2⟩


namespace GL2

variable {R S : Type*} [CommRing R] [CommRing S]
variable (X Y : GL2 R)

instance : One (GL2 R) := ⟨⟨1, 0, 0, 1, by simp⟩⟩


@[simp] lemma one_a : (1 : GL2 R).a = 1 := rfl
@[simp] lemma one_b : (1 : GL2 R).b = 0 := rfl
@[simp] lemma one_c : (1 : GL2 R).c = 0 := rfl
@[simp] lemma one_d : (1 : GL2 R).d = 1 := rfl

def product : GL2 R :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d, by
    convert X.unit.mul Y.unit using 1
    ring⟩

instance : Mul (GL2 R) := ⟨curtain product⟩

lemma mul_eq : X * Y = product X Y := by
  change curtain product X Y = _
  rw [curtain_eq]

@[simp] lemma mul_a : (X * Y).a = X.a * Y.a + X.b * Y.c := by rw [mul_eq]; rfl
@[simp] lemma mul_b : (X * Y).b = X.a * Y.b + X.b * Y.d := by rw [mul_eq]; rfl
@[simp] lemma mul_c : (X * Y).c = X.c * Y.a + X.d * Y.c := by rw [mul_eq]; rfl
@[simp] lemma mul_d : (X * Y).d = X.c * Y.b + X.d * Y.d := by rw [mul_eq]; rfl

instance : Monoid (GL2 R) where
  one_mul X := by apply GL2.ext <;> simp
  mul_one X := by apply GL2.ext <;> simp
  mul_assoc X Y Z := by apply GL2.ext <;> simp <;> ring


def det : GL2 R →* Rˣ where
  toFun X := X.unit.unit
  map_one' := Units.ext (by change 1 * 1 - 0 * 0 = (1 : R); simp)
  map_mul' X Y := Units.ext (by simp; ring)

lemma val_det : (det X : R) = X.a * X.d - X.b * X.c := rfl

def inverse : GL2 R :=
  let v := (det X)⁻¹
  ⟨v * X.d, (v : R) * (-X.b), (v : R) * (-X.c), (v : R) * X.a, by
    convert (v.isUnit.mul v.isUnit).mul X.unit using 1
    ring⟩

instance : Inv (GL2 R) := ⟨curtain inverse⟩

lemma inv_eq : X⁻¹ = inverse X := by
  change curtain inverse X = _
  rw [curtain_eq]

lemma inv_a : (X⁻¹).a = ↑((det X)⁻¹) * X.d := by rw [inv_eq]; rfl
lemma inv_b : (X⁻¹).b = ↑((det X)⁻¹) * (-X.b) := by rw [inv_eq]; rfl
lemma inv_c : (X⁻¹).c = ↑((det X)⁻¹) * (-X.c) := by rw [inv_eq]; rfl
lemma inv_d : (X⁻¹).d = ↑((det X)⁻¹) * X.a := by rw [inv_eq]; rfl

instance : Group (GL2 R) where
  inv_mul_cancel X := by
    have e : (↑((det X)⁻¹) : R) * (X.a * X.d - X.b * X.c) = 1 := Units.inv_mul _
    apply GL2.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d,
      one_a, one_b, one_c, one_d]
    · linear_combination e
    · ring
    · ring
    · linear_combination e



variable (f : R →+* S)


def map : GL2 R →* GL2 S where
  toFun X :=
    ⟨f X.a, f X.b, f X.c, f X.d, by simpa using X.unit.map f⟩
  map_one' := by apply GL2.ext <;> simp
  map_mul' X Y := by apply GL2.ext <;> simp

@[simp] lemma map_a : (map f X).a = f X.a := rfl
@[simp] lemma map_b : (map f X).b = f X.b := rfl
@[simp] lemma map_c : (map f X).c = f X.c := rfl
@[simp] lemma map_d : (map f X).d = f X.d := rfl

@[simp] lemma det_map : det (map f X) = Units.map f (det X) := by
  ext
  simp [val_det]

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y h
  simpa [GL2.ext_iff, hf.eq_iff] using h

lemma map_comp {T : Type*} [CommRing T] (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := rfl



variable (u : Rˣ) (x y : R)


def scalar : Rˣ →* GL2 R where
  toFun u := ⟨u, 0, 0, u, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by apply GL2.ext <;> simp

@[simp] lemma scalar_a : (scalar u).a = u := rfl
@[simp] lemma scalar_b : (scalar u).b = 0 := rfl
@[simp] lemma scalar_c : (scalar u).c = 0 := rfl
@[simp] lemma scalar_d : (scalar u).d = u := rfl
@[simp] lemma det_scalar : det (scalar u) = u ^ 2 := by ext; simp [val_det, pow_two]

@[simp] lemma map_scalar : map f (scalar u) = scalar (Units.map f u) := by
  apply GL2.ext <;> simp


def diagA : Rˣ →* GL2 R where
  toFun u := ⟨u, 0, 0, 1, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by apply GL2.ext <;> simp

@[simp] lemma diagA_a : (diagA u).a = u := rfl
@[simp] lemma diagA_b : (diagA u).b = 0 := rfl
@[simp] lemma diagA_c : (diagA u).c = 0 := rfl
@[simp] lemma diagA_d : (diagA u).d = 1 := rfl
@[simp] lemma det_diagA : det (diagA u) = u := by ext; simp [val_det]

@[simp] lemma map_diagA : map f (diagA u) = diagA (Units.map f u) := by
  apply GL2.ext <;> simp


def diagD : Rˣ →* GL2 R where
  toFun u := ⟨1, 0, 0, u, by simp⟩
  map_one' := rfl
  map_mul' _ _ := by apply GL2.ext <;> simp

@[simp] lemma diagD_a : (diagD u).a = 1 := rfl
@[simp] lemma diagD_b : (diagD u).b = 0 := rfl
@[simp] lemma diagD_c : (diagD u).c = 0 := rfl
@[simp] lemma diagD_d : (diagD u).d = u := rfl
@[simp] lemma det_diagD : det (diagD u) = u := by ext; simp [val_det]

@[simp] lemma map_diagD : map f (diagD u) = diagD (Units.map f u) := by
  apply GL2.ext <;> simp


def upper : GL2 R := ⟨1, x, 0, 1, by simp⟩

@[simp] lemma upper_a : (upper x).a = 1 := rfl
@[simp] lemma upper_b : (upper x).b = x := rfl
@[simp] lemma upper_c : (upper x).c = 0 := rfl
@[simp] lemma upper_d : (upper x).d = 1 := rfl
@[simp] lemma det_upper : det (upper x) = 1 := by ext; simp [val_det]
@[simp] lemma upper_zero : upper (0 : R) = 1 := rfl
lemma upper_add : upper (x + y) = upper x * upper y := by
  apply GL2.ext <;> simp [add_comm]
lemma upper_neg : upper (-x) = (upper x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← upper_add]
  simp

@[simp] lemma map_upper : map f (upper x) = upper (f x) := by
  apply GL2.ext <;> simp


def lower : GL2 R := ⟨1, 0, x, 1, by simp⟩

@[simp] lemma lower_a : (lower x).a = 1 := rfl
@[simp] lemma lower_b : (lower x).b = 0 := rfl
@[simp] lemma lower_c : (lower x).c = x := rfl
@[simp] lemma lower_d : (lower x).d = 1 := rfl
@[simp] lemma det_lower : det (lower x) = 1 := by ext; simp [val_det]
@[simp] lemma lower_zero : lower (0 : R) = 1 := rfl
lemma lower_add : lower (x + y) = lower x * lower y := by
  apply GL2.ext <;> simp
lemma lower_neg : lower (-x) = (lower x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← lower_add]
  simp

@[simp] lemma map_lower : map f (lower x) = lower (f x) := by
  apply GL2.ext <;> simp


def turn : GL2 R := ⟨0, -1, 1, 0, by simp⟩

@[simp] lemma turn_a : (turn : GL2 R).a = 0 := rfl
@[simp] lemma turn_b : (turn : GL2 R).b = -1 := rfl
@[simp] lemma turn_c : (turn : GL2 R).c = 1 := rfl
@[simp] lemma turn_d : (turn : GL2 R).d = 0 := rfl
@[simp] lemma det_turn : det (turn : GL2 R) = 1 := by ext; simp [val_det]
@[simp] lemma map_turn : map f turn = turn := by apply GL2.ext <;> simp

lemma diagA_mul_diagD : diagA u * diagD u = scalar u := by apply GL2.ext <;> simp

lemma scalar_commute : Commute (scalar u) X := by
  unfold Commute SemiconjBy
  apply GL2.ext <;> simp [mul_comm]

instance [Finite R] : Finite (GL2 R) :=
  Finite.of_injective (fun X => (X.a, X.b, X.c, X.d)) (by
    intro X Y h
    simpa [GL2.ext_iff] using h)



open scoped Matrix

def mat : GL2 R →* Matrix (Fin 2) (Fin 2) R where
  toFun X := !![X.a, X.b; X.c, X.d]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma mat_00 : mat X 0 0 = X.a := rfl
@[simp] lemma mat_01 : mat X 0 1 = X.b := rfl
@[simp] lemma mat_10 : mat X 1 0 = X.c := rfl
@[simp] lemma mat_11 : mat X 1 1 = X.d := rfl
@[simp] lemma det_mat : (mat X).det = det X := by simp [Matrix.det_fin_two, val_det]

lemma mat_eq : mat X = !![X.a, X.b; X.c, X.d] := rfl


def ofGL : Matrix.GeneralLinearGroup (Fin 2) R →* GL2 R where
  toFun M :=
    ⟨M 0 0, M 0 1, M 1 0, M 1 1, by
      simpa [Matrix.det_fin_two] using M.det.isUnit⟩
  map_one' := by apply GL2.ext <;> simp
  map_mul' _ _ := by apply GL2.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable (M : Matrix.GeneralLinearGroup (Fin 2) R)

@[simp] lemma ofGL_a : (ofGL M).a = M 0 0 := rfl
@[simp] lemma ofGL_b : (ofGL M).b = M 0 1 := rfl
@[simp] lemma ofGL_c : (ofGL M).c = M 1 0 := rfl
@[simp] lemma ofGL_d : (ofGL M).d = M 1 1 := rfl

@[simp] lemma mat_ofGL : mat (ofGL M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp


def toGL : GL2 R ≃* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun X := (mat (R := R)).toHomUnits X
  map_mul' X Y := Units.ext (map_mul mat X Y)
  invFun := ofGL
  left_inv _ := rfl
  right_inv M := Units.ext (mat_ofGL M)

@[simp] lemma val_toGL : (toGL X).val = mat X := rfl
@[simp] lemma ofGL_toGL : ofGL (toGL X) = X := rfl
@[simp] lemma symm_toGL : toGL.symm M = ofGL M := rfl
@[simp] lemma toGL_ofGL : toGL (ofGL M) = M := toGL.apply_symm_apply M

@[simp] lemma det_toGL : (toGL X).det = det X := Units.ext (det_mat X)
@[simp] lemma det_ofGL : det (ofGL M) = M.det := by rw [← det_toGL, toGL_ofGL]

lemma mat_injective : Function.Injective (mat (R := R)) := by
  intro X Y h
  exact toGL.injective (Units.ext h)

lemma mat_map : mat (map f X) = (mat X).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp


def ofSL : Matrix.SpecialLinearGroup (Fin 2) R →* GL2 R :=
  ofGL.comp Matrix.SpecialLinearGroup.toGL

variable (g : Matrix.SpecialLinearGroup (Fin 2) R)

@[simp] lemma mat_ofSL : mat (ofSL g) = g := mat_ofGL _

@[simp] lemma ofSL_a : (ofSL g).a = g 0 0 := rfl
@[simp] lemma ofSL_b : (ofSL g).b = g 0 1 := rfl
@[simp] lemma ofSL_c : (ofSL g).c = g 1 0 := rfl
@[simp] lemma ofSL_d : (ofSL g).d = g 1 1 := rfl

@[simp] lemma det_ofSL : det (ofSL g) = 1 := by simp [ofSL]

lemma ofSL_injective : Function.Injective (ofSL (R := R)) := by
  intro g h e
  exact Subtype.ext (by simpa using congrArg mat e)

lemma exists_ofSL (h : det X = 1) : ∃ g, ofSL g = X :=
  ⟨⟨mat X, by simp [h]⟩, rfl⟩

end GL2


abbrev SG := Matrix.SpecialLinearGroup (Fin 2) ℤ

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.QGroup -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



structure QG where
  m : GL2 ℚ
  pos : 0 < (m.det : ℚ)

theorem QG.ext {x y : QG} (hm : x.m = y.m) : x = y := by cases x; cases y; congr
theorem QG.ext_iff {x y : QG} : x = y ↔ x.m = y.m := ⟨fun h => h ▸ rfl, QG.ext⟩


namespace QG

instance : One QG := ⟨⟨1, by simp⟩⟩

instance : Mul QG :=
  ⟨fun x y => ⟨x.m * y.m, by simpa using mul_pos x.pos y.pos⟩⟩

instance : Inv QG :=
  ⟨fun x => ⟨x.m⁻¹, by simpa using x.pos⟩⟩

@[simp] lemma one_m : (1 : QG).m = 1 := rfl
@[simp] lemma mul_m (x y : QG) : (x * y).m = x.m * y.m := rfl
@[simp] lemma inv_m (x : QG) : (x⁻¹).m = x.m⁻¹ := rfl

instance : Group QG where
  one_mul _ := QG.ext (one_mul _)
  mul_one _ := QG.ext (mul_one _)
  mul_assoc _ _ _ := QG.ext (mul_assoc ..)
  inv_mul_cancel _ := QG.ext (inv_mul_cancel _)

def toGL2 : QG →* GL2 ℚ where
  toFun := m
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma toGL2_apply (x : QG) : toGL2 x = x.m := rfl

@[simp] lemma pow_m (x : QG) (n : ℕ) : (x ^ n).m = x.m ^ n := map_pow toGL2 _ _
@[simp] lemma zpow_m (x : QG) (n : ℤ) : (x ^ n).m = x.m ^ n := map_zpow toGL2 _ _



def of (a b c d : ℚ) (h : 0 < a * d - b * c) : QG :=
  ⟨⟨a,b,c,d,isUnit_iff_ne_zero.mpr h.ne'⟩, h⟩

@[simp] lemma of_a (a b c d : ℚ) (h) : (of a b c d h).m.a = a := rfl
@[simp] lemma of_b (a b c d : ℚ) (h) : (of a b c d h).m.b = b := rfl
@[simp] lemma of_c (a b c d : ℚ) (h) : (of a b c d h).m.c = c := rfl
@[simp] lemma of_d (a b c d : ℚ) (h) : (of a b c d h).m.d = d := rfl

def upper (x : ℚ) : QG := ⟨GL2.upper x, by simp⟩
@[simp] lemma upper_m (x : ℚ) : (upper x).m = GL2.upper x := rfl
lemma upper_add (x y : ℚ) : upper (x+y) = upper x * upper y :=
  QG.ext (GL2.upper_add ..)

def lower (x : ℚ) : QG := ⟨GL2.lower x, by simp⟩
@[simp] lemma lower_m (x : ℚ) : (lower x).m = GL2.lower x := rfl
lemma lower_add (x y : ℚ) : lower (x+y) = lower x * lower y :=
  QG.ext (GL2.lower_add ..)

def turn : QG := ⟨GL2.turn, by simp⟩
@[simp] lemma turn_m : turn.m = GL2.turn := rfl

def diagA (x : ℚ) (hx : 0 < x) : QG :=
  ⟨GL2.diagA (Units.mk0 x hx.ne'), by simpa⟩

@[simp] lemma diagA_m (x : ℚ) (hx) :
    (diagA x hx).m = GL2.diagA (Units.mk0 x hx.ne') := rfl

def diagD (x : ℚ) (hx : 0 < x) : QG :=
  ⟨GL2.diagD (Units.mk0 x hx.ne'), by simpa⟩

@[simp] lemma diagD_m (x : ℚ) (hx) :
    (diagD x hx).m = GL2.diagD (Units.mk0 x hx.ne') := rfl

def scalar : ℚˣ →* QG where
  toFun u := ⟨GL2.scalar u, by simpa using sq_pos_of_ne_zero u.ne_zero⟩
  map_one' := QG.ext (map_one _)
  map_mul' x y := QG.ext (map_mul GL2.scalar x y)

@[simp] lemma scalar_m (u : ℚˣ) : (scalar u).m = GL2.scalar u := rfl

end QG

section

variable (R : Type*) [CommRing R]


def sg : SG →* GL2 R :=
  (GL2.map (Int.castRingHom R)).comp GL2.ofSL

variable (γ : SG)

@[simp] lemma det_sg : (sg R γ).det = 1 := by simp [sg]

@[simp] lemma sg_a : (sg R γ).a = γ 0 0 := rfl
@[simp] lemma sg_b : (sg R γ).b = γ 0 1 := rfl
@[simp] lemma sg_c : (sg R γ).c = γ 1 0 := rfl
@[simp] lemma sg_d : (sg R γ).d = γ 1 1 := rfl

@[simp] lemma map_sg {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL2.map f (sg R γ) = sg S γ := by apply GL2.ext <;> simp

lemma sg_injective [CharZero R] : Function.Injective (sg R) :=
  (GL2.map_injective (Int.castRingHom R) (Int.cast_injective)).comp GL2.ofSL_injective

end


def sgQ : SG →* QG where
  toFun γ := ⟨sg ℚ γ, by simp⟩
  map_one' := QG.ext (map_one (sg ℚ))
  map_mul' x y := QG.ext (map_mul (sg ℚ) x y)

@[simp] lemma sgQ_m (γ : SG) : (sgQ γ).m = sg ℚ γ := rfl

lemma sgQ_injective : Function.Injective sgQ :=
  fun _ _ h => sg_injective ℚ (congrArg QG.m h)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.RealPlace -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto UpperHalfPlane MatrixGroups
open scoped Manifold

def atReal : QG →* GL (Fin 2) ℝ :=
  GL2.toGL.toMonoidHom.comp ((GL2.map (Rat.castHom ℝ)).comp QG.toGL2)

lemma atReal_00 (g : QG) : atReal g 0 0 = g.m.a := rfl
lemma atReal_01 (g : QG) : atReal g 0 1 = g.m.b := rfl
lemma atReal_10 (g : QG) : atReal g 1 0 = g.m.c := rfl
lemma atReal_11 (g : QG) : atReal g 1 1 = g.m.d := rfl

lemma atReal_det (g : QG) : (atReal g).det.val = ((g.m.det : ℚ) : ℝ) := by
  simp [atReal]

lemma atReal_pos (g : QG) : 0 < (atReal g).det.val := by
  rw [atReal_det]
  exact_mod_cast g.pos

lemma atReal_sgQ (γ : SG) : atReal (sgQ γ) = γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atReal_00, atReal_01, atReal_10, atReal_11]

scoped instance : MulAction QG ℍ := MulAction.compHom _ atReal

lemma smul_atReal (g : QG) (τ : ℍ) : g • τ = atReal g • τ := rfl

lemma sgQ_smul (γ : SG) (τ : ℍ) : sgQ γ • τ = γ • τ := by
  rw [smul_atReal, atReal_sgQ]; rfl

lemma coe_QG_smul (g : QG) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) =
      (g.m.a * (τ : ℂ) + (g.m.b : ℂ)) / (g.m.c * (τ : ℂ) + (g.m.d : ℂ)) := by
  rw [smul_atReal, coe_smul_of_det_pos (atReal_pos g)]
  simp [num, denom, atReal_00, atReal_01, atReal_10, atReal_11]

lemma mdiff_QG_smul (g : QG) : MDiff (fun τ : ℍ => g • τ) :=
  UpperHalfPlane.mdifferentiable_smul (atReal_pos g)

lemma tendsto_QG_smul {g : QG} (h : g.m.c = 0) :
    Filter.Tendsto (fun τ : ℍ => g • τ) atImInfty atImInfty :=
  tendsto_smul_atImInfty (g := atReal g) (by rw [atReal_10, h, Rat.cast_zero])

lemma scalar_QG_smul (u : ℚˣ) (τ : ℍ) : QG.scalar u • τ = τ := by
  have h : ((u : ℚ) : ℂ) ≠ 0 := by exact_mod_cast u.ne_zero
  ext
  simp [coe_QG_smul, mul_div_cancel_left₀ _ h]

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Width -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {M N : ℕ} [NeZero N] [NeZero M]

lemma widen_C (c : ℂ) :
    widen N (HahnSeries.C c) = HahnSeries.C c :=
  (widen N).commutes c

lemma widen_coeff (s : ℂ⸨X⸩) (i : ℤ) :
    (widen N s).coeff (expn N i) = s.coeff i :=
  HahnSeries.embDomain_coeff

lemma widen_out (s : ℂ⸨X⸩) {r : ℚ} (h : r ∉ Set.range (expn N)) :
    (widen N s).coeff r = 0 :=
  HahnSeries.embDomain_of_notMem_range h

lemma widen_orderTop (s : ℂ⸨X⸩) :
    (widen N s).orderTop = WithTop.map (expn N) s.orderTop :=
  HahnSeries.orderTop_embDomain

lemma widen_expand (s : ℂ⸨X⸩) (d : ℕ+) :
    widen (N * d) (LaurentSeries.expand d s) = widen N s := by
  have e (i : ℤ) : expn (N * d) (d * i) = expn N i := by
    simp only [expn_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_comm (N : ℚ), mul_div_mul_left _ _ (by positivity)]
  ext r
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i, rfl⟩ := hr
    rw [widen_coeff s, ← e, widen_coeff, LaurentSeries.coeff_expand_mul]
  rw [widen_out s hr]
  by_cases hr' : r ∈ Set.range (expn (N * d))
  · obtain ⟨i, rfl⟩ := hr'
    rw [widen_coeff]
    apply LaurentSeries.coeff_expand_of_not_dvd
    rintro ⟨j, rfl⟩
    exact hr ⟨j, (e j).symm⟩
  exact widen_out _ hr'

lemma widen_order (s : ℂ⸨X⸩) : (widen N s).order = expn N s.order := by
  by_cases hs : s = 0
  · simp [hs]
  apply WithTop.coe_eq_coe.mp
  rw [HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr hs),
    widen_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hs, WithTop.map_coe]

lemma widen_map (σ : ℂ →+* ℂ) (s : ℂ⸨X⸩) :
    widen N (LaurentSeries.mapHom σ s) = mapH σ (widen N s) := by
  ext r
  rw [coeff_mapH]
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i, rfl⟩ := hr
    rw [widen_coeff, widen_coeff, LaurentSeries.coeff_mapHom]
  rw [widen_out _ hr, widen_out s hr, map_zero]

lemma widen_eq {f : ℍ → ℂ} {s t : ℂ⸨X⸩}
    (hs : HasExpansion N f s) (ht : HasExpansion M f t) :
    widen N s = widen M t := by
  have up {L D : ℕ} [NeZero L] [NeZero D] {u} (h : HasExpansion L f u)
      (d : L ∣ D) :
      widen D (expansion D f) = widen L u := by
    obtain ⟨d, rfl⟩ := d
    let e : ℕ+ := ⟨d, Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (L*d)))⟩
    exact (congrArg (widen (L * e)) (h.expand e).eq).trans (widen_expand _ _)
  exact (up hs (dvd_mul_right N M)).symm.trans (up ht (dvd_mul_left ..))

lemma widen_lead (s : ℂ⸨X⸩) : (widen N s).leadingCoeff = s.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, widen_order, widen_coeff]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Shape -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane LaurentSeries OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve


def Works (f : ℍ → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ Weak N 0 f



def shape (f : ℍ → ℂ) : X :=
  Classical.epsilon fun x =>
    ∃ N : ℕ, ∃ _ : NeZero N, Weak N 0 f ∧ qxp x = widen N (expansion N f)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Paint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {N : ℕ} [NeZero N] {f g : ℍ → ℂ}

lemma shape_qxp (hf : Weak N 0 f) :
    qxp (shape f) = widen N (expansion N f) := by
  let t := widen N (expansion N f)
  have ht : t ∈ chart 0 :=
    IntermediateField.subset_adjoin _ _ (show t ∈ palette 0 from
      ⟨N, inferInstance, dvd_zero _, f, hf, rfl⟩)
  obtain ⟨x, hx⟩ := (range_qxp t).mpr ht
  have hh : ∃ x, ∃ M, ∃ _ : NeZero M, Weak M 0 f ∧ qxp x = widen M (expansion M f) :=
    ⟨x, N, inferInstance, hf, hx⟩
  obtain ⟨M, _, hw, e⟩ := Classical.epsilon_spec hh
  exact e.trans (widen_eq hw.has hf.has)

lemma shape_full (hf : Weak N 0 f) : shape f ∈ full N := by
  rw [mem_full, shape_qxp hf]
  exact IntermediateField.subset_adjoin _ _ (show _ ∈ palette N from
    ⟨N, inferInstance, dvd_rfl, f, hf, rfl⟩)

lemma works (hf : Weak N 0 f) : Works f := ⟨N, NeZero.pos N, hf⟩

lemma qxp_inj : Function.Injective qxp := qxp.injective

lemma widen_inj (N : ℕ) [NeZero N] : Function.Injective (widen N) :=
  (widen N).injective

namespace Works

lemma level (h : Works f) : ∃ N, ∃ _ : NeZero N, Weak N 0 f := by
  obtain ⟨m, hm, hf⟩ := h
  exact ⟨m, ⟨hm.ne'⟩, hf⟩

lemma pair (h : Works f) (h' : Works g) :
    ∃ N, ∃ _ : NeZero N, Weak N 0 f ∧ Weak N 0 g := by
  obtain ⟨m, _, hf⟩ := h.level
  obtain ⟨n, _, hg⟩ := h'.level
  exact ⟨m*n, inferInstance, hf.mono (dvd_mul_right ..), hg.mono (dvd_mul_left ..)⟩

lemma eq (h : Works f) (h' : Works g) (e : shape f = shape g) : f = g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact hf.ext hg (widen_inj m (by rw [← shape_qxp hf, ← shape_qxp hg, e]))

lemma const (c : ℂ) : Works (fun _ => c) :=
  works (Weak.const (N := 1) c)

lemma zero : Works 0 := const 0
lemma one : Works 1 := const 1

lemma add (h : Works f) (h' : Works g) : Works (f+g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.add hg)

lemma mul (h : Works f) (h' : Works g) : Works (f*g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.mul hg)

lemma pow (h : Works f) (n : ℕ) : Works (f^n) := by
  obtain ⟨m, _, hf⟩ := h.level
  exact works ((hf.pow n).cast (zero_mul _))

lemma sub (h : Works f) (h' : Works g) : Works (f-g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.sub hg)

lemma shape_add (h : Works f) (h' : Works g) : shape (f+g) = shape f + shape g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  apply qxp_inj
  rw [shape_qxp (hf.add hg), map_add, shape_qxp hf, shape_qxp hg,
    (hf.has.add hg.has).eq, map_add]

lemma shape_mul (h : Works f) (h' : Works g) : shape (f*g) = shape f * shape g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  apply qxp_inj
  rw [shape_qxp (hf.mul hg), map_mul, shape_qxp hf, shape_qxp hg,
    (hf.has.mul hg.has).eq, map_mul]

lemma shape_sub (h : Works f) (h' : Works g) : shape (f-g) = shape f - shape g := by
  rw [eq_sub_iff_add_eq, ← (h.sub h').shape_add h', sub_add_cancel]

end Works

lemma shape_const (c : ℂ) : shape (fun _ => c) = constX c := by
  apply qxp_inj
  rw [shape_qxp (Weak.const (N := 1) _), (HasExpansion.C c).eq, widen_C, qxp_constX]

lemma shape_zero : shape 0 = 0 := (shape_const _).trans (map_zero _)
lemma shape_one : shape 1 = 1 := (shape_const _).trans (map_one _)

lemma Works.shape_pow (h : Works f) (n : ℕ) : shape (f^n) = (shape f)^n := by
  induction n with
  | zero => simp only [pow_zero, shape_one]
  | succ n ih => rw [pow_succ, pow_succ, (h.pow n).shape_mul h, ih]

lemma Works.shape_ne (h : Works f) (hn : f ≠ 0) : shape f ≠ 0 :=
  fun e => hn (h.eq .zero (e.trans shape_zero.symm))


def Light (x : X) : Prop := ∃ f, Works f ∧ shape f = x

def face (x : X) : ℍ → ℂ := Classical.epsilon fun f => Works f ∧ shape f = x

lemma Works.light (h : Works f) : Light (shape f) := ⟨f, h, rfl⟩

namespace Light

variable {x y : X}

lemma works (h : Light x) : Works (face x) := (Classical.epsilon_spec h).1

lemma shape_face (h : Light x) : shape (face x) = x := (Classical.epsilon_spec h).2

lemma eq (h : Light x) (h' : Light y) (e : face x = face y) : x = y := by
  rw [← h.shape_face, e, h'.shape_face]

lemma const (c : ℂ) : Light (constX c) := ⟨_, .const _, shape_const _⟩
lemma zero : Light 0 := ⟨0, .zero, shape_zero⟩
lemma one : Light 1 := ⟨1, .one, shape_one⟩

lemma add (h : Light x) (h' : Light y) : Light (x+y) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨_, hu.add hv, hu.shape_add hv⟩

lemma mul (h : Light x) (h' : Light y) : Light (x*y) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨_, hu.mul hv, hu.shape_mul hv⟩

lemma face_add (h : Light x) (h' : Light y) : face (x+y) = face x + face y :=
  (h.add h').works.eq (h.works.add h'.works)
    (by rw [(h.add h').shape_face, h.works.shape_add h'.works, h.shape_face, h'.shape_face])

lemma face_mul (h : Light x) (h' : Light y) : face (x*y) = face x * face y :=
  (h.mul h').works.eq (h.works.mul h'.works)
    (by rw [(h.mul h').shape_face, h.works.shape_mul h'.works, h.shape_face, h'.shape_face])

end Light

lemma Works.face_shape (h : Works f) : face (shape f) = f :=
  h.light.works.eq h h.light.shape_face

lemma face_const (c : ℂ) : face (constX c) = fun _ => c := by
  rw [← shape_const]
  exact (Works.const c).face_shape

lemma face_zero : face 0 = 0 := by
  rw [← shape_zero]
  exact Works.zero.face_shape

lemma face_one : face 1 = 1 := by
  rw [← shape_one]
  exact Works.one.face_shape


def lightAlg : Subalgebra ℂ X where
        carrier := {x | Light x}
  /- -/ add_mem' := Light.add
        mul_mem' := Light.mul
        algebraMap_mem' := Light.const


def animate : lightAlg →ₐ[ℂ] (ℍ → ℂ) where
  toFun x := face x
  map_zero' := face_zero
  map_one' := face_one
  map_add' x y := Light.face_add x.prop y.prop
  map_mul' x y := Light.face_mul x.prop y.prop
  commutes' c := face_const c

namespace Light

variable {x y : X}

lemma pow (h : Light x) (n : ℕ) : Light (x^n) :=
  pow_mem (show x ∈ lightAlg from h) _

lemma sub (h : Light x) (h' : Light y) : Light (x-y) :=
  sub_mem (show x ∈ lightAlg from h) h'

lemma face_pow (h : Light x) (n : ℕ) : face (x^n) = (face x)^n :=
  map_pow animate ⟨x, h⟩ _

lemma face_sub (h : Light x) (h' : Light y) : face (x-y) = face x - face y :=
  map_sub animate ⟨x, h⟩ ⟨y, h'⟩

lemma face_ne (h : Light x) (hn : x ≠ 0) : face x ≠ 0 :=
  fun e => hn (h.eq .zero (e.trans face_zero.symm))

end Light



lemma full_induction {x} (hx : x ∈ full N)
    {P : X → Prop}
    (weak : ∀ f, Weak N 0 f → P (shape f))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y))
    (inv : ∀ x, P x → P x⁻¹) : P x := by
  have ex (s : Series) (hs : s ∈ chart N) : ∃ y, P y ∧ qxp y = s := by
    induction hs using IntermediateField.adjoin_induction with
    | mem t ht =>
        obtain ⟨m, _, d, f, hf, rfl⟩ := ht
        exact ⟨_, weak f (hf.mono d), shape_qxp hf⟩
    | algebraMap c =>
        exact ⟨_, weak _ (.const c), by rw [shape_const]; exact qxp.commutes c⟩
    | add _ _ _ _ h g =>
        obtain ⟨a, ha, rfl⟩ := h
        obtain ⟨b, hb, rfl⟩ := g
        exact ⟨_, add a b ha hb, map_add ..⟩
    | mul _ _ _ _ h g =>
        obtain ⟨a, ha, rfl⟩ := h
        obtain ⟨b, hb, rfl⟩ := g
        exact ⟨_, mul a b ha hb, map_mul ..⟩
    | inv _ _ h =>
        obtain ⟨a, ha, rfl⟩ := h
        exact ⟨_, inv a ha, map_inv₀ ..⟩
  obtain ⟨y, hy, e⟩ := ex _ (mem_full.mp hx)
  exact qxp_inj e ▸ hy

lemma light_fraction {x} (hx : x ∈ full N) :
    ∃ a ∈ full N, ∃ b ∈ full N, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  refine full_induction hx (P := fun x => ∃ a ∈ full N, ∃ b ∈ full N,
    Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x) ?_ ?_ ?_ ?_
  · exact fun f hf => ⟨_, shape_full hf, _, one_mem _, (works hf).light,
      .one, one_ne_zero, div_one _⟩
  · rintro _ _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩ ⟨c, cm, d, dm, hc, hd, dn, rfl⟩
    rw [div_add_div _ _ bn dn]
    exact ⟨_, add_mem (mul_mem am dm) (mul_mem bm cm), _, mul_mem bm dm,
      (ha.mul hd).add (hb.mul hc), hb.mul hd, mul_ne_zero bn dn, rfl⟩
  · rintro _ _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩ ⟨c, cm, d, dm, hc, hd, dn, rfl⟩
    exact ⟨_, mul_mem am cm, _, mul_mem bm dm, ha.mul hc, hb.mul hd, mul_ne_zero bn dn,
      (div_mul_div_comm ..).symm⟩
  · rintro _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩
    by_cases an : a = 0
    · exact ⟨a, am, b, bm, ha, hb, bn, by rw [an, zero_div, inv_zero]⟩
    exact ⟨b, bm, a, am, hb, ha, an, (inv_div ..).symm⟩

lemma light_surj (x : X) : ∃ a b, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, _, b, _, h⟩ := light_fraction hx
  exact ⟨a, b, h⟩

lemma fractionRing : IsFractionRing lightAlg X := by
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  obtain ⟨a, b, ha, hb, _, h⟩ := light_surj z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩

lemma lift_map {L : Type*} [Field L]
    (g : lightAlg →+* L) (hg : Function.Injective g) :
    ∃ φ : X →+* L, ∀ x : lightAlg, φ x = g x := by
  have := fractionRing
  exact ⟨IsFractionRing.lift hg, fun x =>
    IsFractionRing.lift_algebraMap (K := X) hg x⟩



lemma extend_abs (v : X → ℝ)
          (zero : v 0 = 0)
          (one : v 1 = 1)
          (pos : ∀ x, Light x → x ≠ 0 → 0 < v x)
          (mul : ∀ x y, Light x → Light y → v (x*y) = v x * v y)
          (add : ∀ x y, Light x → Light y → v (x+y) ≤ max (v x) (v y)) :
          ∃ w : AbsoluteValue X ℝ, IsNonarchimedean w ∧ ∀ x, Light x → w x = v x := by
        have ex (x : X) : ∃ r, ∀ a b, Light a → Light b → b ≠ 0 → a/b = x →
            r = v a / v b := by
          obtain ⟨c, d, hc, hd, dn, rfl⟩ := light_surj x
          refine ⟨v c / v d, fun a b ha hb bn h =>
            (div_eq_div_iff (pos _ hd dn).ne' (pos _ hb bn).ne').mpr ?_⟩
          rw [← mul c b hc hb, ← mul a d ha hd, (div_eq_div_iff dn bn).mp h.symm]
        choose w hw using ex
        have frac {a b} (ha : Light a) (hb : Light b) (bn : b ≠ 0) :
            w (a/b) = v a / v b := hw _ _ _ ha hb bn rfl
        have base x (h : Light x) : w x = v x := by
          simpa only [one, div_one] using frac h .one one_ne_zero
        have z := (base 0 .zero).trans zero
        have wp (x : X) (h : x ≠ 0) : 0 < w x := by
          obtain ⟨a, b, ha, hb, bn, rfl⟩ := light_surj x
          have an : a ≠ 0 := by rintro rfl; exact h (zero_div _)
          rw [frac ha hb bn]
          exact div_pos (pos a ha an) (pos b hb bn)
        have nn x : 0 ≤ w x := by
          by_cases h : x = 0
          · rw [h, z]
          exact (wp x h).le
        have na : IsNonarchimedean w := by
          intro x y
          obtain ⟨a, b, ha, hb, bn, rfl⟩ := light_surj x
          obtain ⟨c, d, hc, hd, dn, rfl⟩ := light_surj y
          rw [← mul_div_mul_right a b dn, ← mul_div_mul_left c d bn, ← add_div]
          have hf {r} (hr : Light r) := frac hr (hb.mul hd) (mul_ne_zero bn dn)
          have hp := (pos _ (hb.mul hd) (mul_ne_zero bn dn)).le
          rw [hf ((ha.mul hd).add (hb.mul hc)), hf (ha.mul hd), hf (hb.mul hc),
            max_div_div_right hp]
          exact div_le_div_of_nonneg_right (add _ _ (ha.mul hd) (hb.mul hc)) hp
        refine ⟨{
          toFun := w
          map_mul' := ?_
          nonneg' := nn
          eq_zero' := fun x =>
            ⟨fun e => by_contra (fun h => (wp x h).ne' e), fun e => e.symm ▸ z⟩
    /- -/ add_le' := fun x y => (na x y).trans (max_le
            (le_add_of_nonneg_right (nn y)) (le_add_of_nonneg_left (nn x)))
        }, na, base⟩
        intro x y
        obtain ⟨a, b, ha, hb, bn, rfl⟩ := light_surj x
        obtain ⟨c, d, hc, hd, dn, rfl⟩ := light_surj y
        rw [div_mul_div_comm, frac (ha.mul hc) (hb.mul hd) (mul_ne_zero bn dn),
          mul a c ha hc, mul b d hb hd, frac ha hb bn, frac hc hd dn,
          div_mul_div_comm]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.GL2Topology -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Topology

namespace GL2

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]


instance : TopologicalSpace (GL2 R) := .induced toGL inferInstance

lemma inducing_toGL : IsInducing (toGL (R := R)) := ⟨rfl⟩

lemma continuous_toGL : Continuous (toGL (R := R)) :=
  inducing_toGL.continuous

def homeomorph : GL2 R ≃ₜ Matrix.GeneralLinearGroup (Fin 2) R where
  toEquiv := toGL.toEquiv
  continuous_toFun := continuous_toGL
  continuous_invFun := inducing_toGL.continuous_iff.mpr (by
    simpa [Function.comp_def] using continuous_id')

lemma continuous_mat : Continuous (mat (R := R)) :=
  Units.continuous_val.comp continuous_toGL


instance [T2Space R] : T2Space (GL2 R) :=
  homeomorph.symm.t2Space

instance [IsTopologicalRing R] : IsTopologicalGroup (GL2 R) :=
  inducing_toGL.isTopologicalGroup toGL

instance [IsTopologicalRing R] [T1Space R] [CompactSpace R] :
    CompactSpace (GL2 R) := by
  let : CompactSpace (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → R))
  exact homeomorph.symm.compactSpace

instance [DiscreteTopology R] : DiscreteTopology (GL2 R) :=
  homeomorph.symm.discreteTopology

lemma continuous_a : Continuous (a (R := R)) := continuous_mat.matrix_elem 0 0
lemma continuous_b : Continuous (b (R := R)) := continuous_mat.matrix_elem 0 1
lemma continuous_c : Continuous (c (R := R)) := continuous_mat.matrix_elem 1 0
lemma continuous_d : Continuous (d (R := R)) := continuous_mat.matrix_elem 1 1


lemma continuous_of_entries {X : Type*} [TopologicalSpace X] {f : X → GL2 R}
    (ha : Continuous fun x => (f x).a)
    (hb : Continuous fun x => (f x).b)
    (hc : Continuous fun x => (f x).c)
    (hd : Continuous fun x => (f x).d)
    (ia : Continuous fun x => ((f x)⁻¹).a)
    (ib : Continuous fun x => ((f x)⁻¹).b)
    (ic : Continuous fun x => ((f x)⁻¹).c)
    (id : Continuous fun x => ((f x)⁻¹).d)
    : Continuous f := by
  rw [inducing_toGL.continuous_iff, Units.continuous_iff]
  simp only [Function.comp_def, ← map_inv, val_toGL]
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simpa

lemma continuous_det [IsTopologicalRing R] : Continuous (det (R := R)) := by
  simpa [Function.comp_def] using
    Matrix.GeneralLinearGroup.continuous_det.comp (continuous_toGL (R := R))

lemma continuous_hom {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    (f : G →* GL2 R)
    (ha : Continuous fun x => (f x).a)
    (hb : Continuous fun x => (f x).b)
    (hc : Continuous fun x => (f x).c)
    (hd : Continuous fun x => (f x).d)
    : Continuous f := by
  apply continuous_of_entries ha hb hc hd
  all_goals simp only [← map_inv]
  · exact ha.comp continuous_inv
  · exact hb.comp continuous_inv
  · exact hc.comp continuous_inv
  · exact hd.comp continuous_inv

lemma continuous_map [IsTopologicalRing R] {f : R →+* S} (hf : Continuous f) :
    Continuous (map f) :=
  continuous_hom _ (hf.comp continuous_a) (hf.comp continuous_b)
    (hf.comp continuous_c) (hf.comp continuous_d)

lemma continuous_upper [ContinuousNeg R] : Continuous (upper (R := R)) := by
  apply continuous_of_entries <;> simp [← upper_neg, continuous_const, continuous_neg, continuous_id']

lemma continuous_lower [ContinuousNeg R] : Continuous (lower (R := R)) := by
  apply continuous_of_entries <;> simp [← lower_neg, continuous_const, continuous_neg, continuous_id']

variable [IsTopologicalRing R]

lemma continuous_diagA : Continuous (diagA (R := R)) :=
  continuous_hom _ Units.continuous_val continuous_const continuous_const continuous_const

lemma continuous_diagD : Continuous (diagD (R := R)) :=
  continuous_hom _ continuous_const continuous_const continuous_const Units.continuous_val

lemma continuous_scalar : Continuous (scalar (R := R)) :=
  continuous_hom _ Units.continuous_val continuous_const continuous_const Units.continuous_val

end GL2

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Local -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (q : Primes)


abbrev Kq := GL2 ℤ_[q]


abbrev Gq := GL2 ℚ_[q]

def kin : Kq q →* Gq q := GL2.map (algebraMap ℤ_[q] ℚ_[q])

@[simp] lemma kin_a (k : Kq q) : (kin q k).a = ↑k.a := rfl
@[simp] lemma kin_b (k : Kq q) : (kin q k).b = ↑k.b := rfl
@[simp] lemma kin_c (k : Kq q) : (kin q k).c = ↑k.c := rfl
@[simp] lemma kin_d (k : Kq q) : (kin q k).d = ↑k.d := rfl

lemma kin_injective : Function.Injective (kin q) :=
  GL2.map_injective _ (fun _ _ h => PadicInt.ext h)

lemma continuous_kin : Continuous (kin q) :=
  GL2.continuous_map PadicInt.isOpenEmbedding_coe.continuous


def kinUnit : ℤ_[q]ˣ →* ℚ_[q]ˣ :=
  Units.map (algebraMap ℤ_[q] ℚ_[q])

@[simp] lemma val_kinUnit (u : ℤ_[q]ˣ) :
    (kinUnit q u : ℚ_[q]) = (u : ℤ_[q]) := rfl

lemma kinUnit_injective : Function.Injective (kinUnit q) :=
  fun _ _ h => Units.ext (PadicInt.ext (congrArg Units.val h))

@[simp] lemma norm_kinUnit (u : ℤ_[q]ˣ) : ‖(kinUnit q u : ℚ_[q])‖ = 1 :=
  PadicInt.norm_units u

@[simp] lemma det_kin (k : Kq q) :
    (kin q k).det = kinUnit q k.det := GL2.det_map _ _



lemma mem_kin_range (g : Gq q) :
    g ∈ (kin q).range ↔
      ‖g.a‖ ≤ 1 ∧ ‖g.b‖ ≤ 1 ∧ ‖g.c‖ ≤ 1 ∧ ‖g.d‖ ≤ 1 ∧
      ‖(g.det : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [det_kin, norm_kinUnit]
    exact ⟨k.a.property, k.b.property, k.c.property, k.d.property, rfl⟩
  · rintro ⟨ha,hb,hc,hd,he⟩
    exact ⟨⟨⟨_,ha⟩, ⟨_,hb⟩, ⟨_,hc⟩, ⟨_,hd⟩, PadicInt.isUnit_iff.mpr he⟩, rfl⟩

lemma isOpenEmbedding_kin : Topology.IsOpenEmbedding (kin q) := by
  refine ⟨((continuous_kin q).isClosedEmbedding (kin_injective q)).isEmbedding, ?_⟩
  have b : IsOpen {x : ℚ_[q] | ‖x‖ ≤ 1} := by
    simp only [← dist_zero_right]
    exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
  have d : IsOpen {x : ℚ_[q] | ‖x‖ = 1} := by
    simp only [← dist_zero_right]
    exact IsUltrametricDist.isOpen_sphere 0 one_ne_zero
  change IsOpen {g | g ∈ (kin q).range}
  simp_rw [mem_kin_range]
  exact (b.preimage GL2.continuous_a).inter ((b.preimage GL2.continuous_b).inter ((b.preimage GL2.continuous_c).inter ((b.preimage GL2.continuous_d).inter (d.preimage (Units.continuous_val.comp GL2.continuous_det)))))

@[simp] lemma kin_upper (x : ℤ_[q]) :
    kin q (GL2.upper x) = GL2.upper ↑x := GL2.map_upper _ _
@[simp] lemma kin_lower (x : ℤ_[q]) :
    kin q (GL2.lower x) = GL2.lower ↑x := GL2.map_lower _ _

@[simp] lemma kin_turn : kin q GL2.turn = GL2.turn := GL2.map_turn _

@[simp] lemma kin_diagA (u : ℤ_[q]ˣ) :
    kin q (GL2.diagA u) = GL2.diagA (kinUnit q u) := GL2.map_diagA _ _
@[simp] lemma kin_diagD (u : ℤ_[q]ˣ) :
    kin q (GL2.diagD u) = GL2.diagD (kinUnit q u) := GL2.map_diagD _ _
@[simp] lemma kin_scalar (u : ℤ_[q]ˣ) :
    kin q (GL2.scalar u) = GL2.scalar (kinUnit q u) := GL2.map_scalar _ _


def uniformizer : ℚ_[q]ˣ :=
  Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)

@[simp] lemma val_uniformizer : (uniformizer q : ℚ_[q]) = q.val := rfl

namespace Kq

variable (n : ℕ)


def res : Kq q →* GL2 (ZMod (q.val ^ n)) := GL2.map (residue q n)

@[simp] lemma res_a (k : Kq q) : (res q n k).a = residue q n k.a := rfl
@[simp] lemma res_b (k : Kq q) : (res q n k).b = residue q n k.b := rfl
@[simp] lemma res_c (k : Kq q) : (res q n k).c = residue q n k.c := rfl
@[simp] lemma res_d (k : Kq q) : (res q n k).d = residue q n k.d := rfl

lemma continuous_res : Continuous (res q n) := GL2.continuous_map (continuous_residue q n)

lemma res_surjective : Function.Surjective (res q n) := by
  intro x
  by_cases hn : n = 0
  · have : Subsingleton (ZMod (q.val ^ n)) := by rw [hn,pow_zero]; infer_instance
    exact ⟨1, by apply GL2.ext <;> exact Subsingleton.elim ..⟩
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective (residue q n) x.a
  obtain ⟨b,hb⟩ := ZMod.ringHom_surjective (residue q n) x.b
  obtain ⟨c,hc⟩ := ZMod.ringHom_surjective (residue q n) x.c
  obtain ⟨d,hd⟩ := ZMod.ringHom_surjective (residue q n) x.d
  have u : IsUnit (a*d - b*c) := by
    rw [← isUnit_residue q n hn, map_sub, map_mul, map_mul, ha,hb,hc,hd]
    exact x.unit
  exact ⟨⟨a,b,c,d,u⟩, GL2.ext ha hb hc hd⟩

lemma ext_res {x y : Kq q} (h : ∀ n, res q n x = res q n y) : x = y :=
  GL2.ext
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.a (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.b (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.c (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.d (h n))

end Kq

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Flag -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable (R : Type*) [CommRing R]


def borel : Subgroup (GL2 R) where
  carrier := {x | x.c = 0}
  one_mem' := rfl
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    simp [hx,hy]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x hx
    simp [inv_c,hx]


def mira : Subgroup (GL2 R) where
  carrier := {x | x.c = 0 ∧ x.d = 1}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    rintro x ⟨a,b⟩
    constructor
    · simp [inv_c,a]
    · simpa only [mul_d, a,b, zero_mul, one_mul, zero_add, one_d] using congrArg d (mul_inv_cancel x)

end GL2

variable (q : Primes) (n : ℕ)


def ball : Subgroup (Kq q) := (Kq.res q n).ker


def flag : Subgroup (Kq q) := (GL2.borel _).comap (Kq.res q n)


def flagOne : Subgroup (Kq q) := (GL2.mira _).comap (Kq.res q n)


instance : (ball q n).Normal := MonoidHom.normal_ker _

lemma mem_ball (k : Kq q) : k ∈ ball q n ↔ Kq.res q n k = 1 := Iff.rfl

lemma mem_flag (k : Kq q) : k ∈ flag q n ↔ residue q n k.c = 0 := Iff.rfl

lemma mem_flagOne (k : Kq q) :
    k ∈ flagOne q n ↔ residue q n k.c = 0 ∧ residue q n k.d = 1 := Iff.rfl

lemma mem_ball_entries (k : Kq q) :
    k ∈ ball q n ↔ residue q n k.a = 1 ∧ residue q n k.b = 0 ∧
      residue q n k.c = 0 ∧ residue q n k.d = 1 := by
  simp [mem_ball, GL2.ext_iff]

lemma ball_le_flagOne : ball q n ≤ flagOne q n :=
  fun k h => ((mem_ball_entries q n k).mp h).2.2

lemma flagOne_le_flag : flagOne q n ≤ flag q n := fun _ h => h.1

lemma ball_le_flag : ball q n ≤ flag q n := (ball_le_flagOne ..).trans (flagOne_le_flag ..)

@[simp] lemma ball_zero : ball q 0 = ⊤ := by
  have : Subsingleton (ZMod (q.val ^ 0)) := by rw [pow_zero]; infer_instance
  exact top_unique fun k _ => (mem_ball _ _ k).mpr (by apply GL2.ext <;> exact Subsingleton.elim ..)

@[simp] lemma flag_zero : flag q 0 = ⊤ := top_unique (by simpa using ball_le_flag q 0)

@[simp] lemma flagOne_zero : flagOne q 0 = ⊤ := top_unique (by simpa using ball_le_flagOne q 0)

lemma isOpen_ball : IsOpen (ball q n : Set (Kq q)) :=
  (isOpen_discrete {1}).preimage (Kq.continuous_res q n)

lemma isOpen_flag : IsOpen (flag q n : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_flag ..) (isOpen_ball ..)

lemma isOpen_flagOne : IsOpen (flagOne q n : Set (Kq q)) :=
  Subgroup.isOpen_mono (ball_le_flagOne ..) (isOpen_ball ..)

lemma Kq.cast_res {m n : ℕ} (h : m ≤ n) (k : Kq q) :
    GL2.map (ZMod.castHom (pow_dvd_pow q.val h) _) (Kq.res q n k) = Kq.res q m k := by
  apply GL2.ext <;> exact castHom_residue q h _

lemma ball_anti : Antitone (ball q) := by
  intro m n h k hk
  rw [mem_ball] at hk ⊢
  rw [← Kq.cast_res q h, hk, map_one]

lemma flag_anti : Antitone (flag q) := by
  intro m n h k hk
  rw [mem_flag] at hk ⊢
  rw [← castHom_residue q h, hk, map_zero]

lemma flagOne_anti : Antitone (flagOne q) := by
  intro m n h k hk
  rw [mem_flagOne] at hk ⊢
  rw [← castHom_residue q h, ← castHom_residue q h k.d, hk.1, hk.2,
    map_zero, map_one]
  exact ⟨rfl,rfl⟩

lemma upper_mem_flag (x : ℤ_[q]) :
    GL2.upper x ∈ flag q n := by simp [mem_flag]

lemma upper_mem_flagOne (x : ℤ_[q]) :
    GL2.upper x ∈ flagOne q n := by simp [mem_flagOne]

lemma diagA_mem_flag (x : ℤ_[q]ˣ) :
    GL2.diagA x ∈ flag q n := by simp [mem_flag]

lemma diagA_mem_flagOne (x : ℤ_[q]ˣ) :
    GL2.diagA x ∈ flagOne q n := by simp [mem_flagOne]

lemma diagD_mem_flag (x : ℤ_[q]ˣ) :
    GL2.diagD x ∈ flag q n := by simp [mem_flag]

lemma scalar_mem_flag (x : ℤ_[q]ˣ) :
    GL2.scalar x ∈ flag q n := by simp [mem_flag]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Hat -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


abbrev ZHat := ∀ p : Primes, ℤ_[p]


abbrev UnitHat := ∀ p : Primes, ℤ_[p]ˣ

namespace ZHat


lemma exists_res (N : ℕ) (h : N ≠ 0) :
    ∃ f : ZHat →+* ZMod N, Continuous f := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p n hp =>
    let q : Primes := ⟨p, hp⟩
    exact ⟨(residue q n).comp (Pi.evalRingHom _ q),
      (continuous_residue q n).comp (continuous_apply q)⟩
  | coprime a b ha hb hab ia ib =>
    obtain ⟨f,hf⟩ := ia (by omega)
    obtain ⟨g,hg⟩ := ib (by omega)
    let w := (ZMod.chineseRemainder hab).symm.toRingHom
    exact ⟨w.comp (f.prod g), (continuous_of_discreteTopology (f := w)).comp (hf.prodMk hg)⟩

variable (N : ℕ) [NeZero N]


def res : ZHat →+* ZMod N :=
  (exists_res N (NeZero.ne N)).choose

lemma continuous_res : Continuous (res N) :=
  (exists_res N (NeZero.ne N)).choose_spec

lemma res_surjective : Function.Surjective (res N) := ZMod.ringHom_surjective _

lemma prime_power_unique (p : Primes) (n : ℕ)
    (f : ZHat →+* ZMod (p.val ^ n)) (x : ZHat) :
    f x = residue p n (x p) := by
  let a := (residue p n (x p)).val
  have e : residue p n (x p) = residue p n (a : ℤ_[p]) := by simp [a]
  have dvd (q : Primes) :
      (p.val : ℤ_[q]) ^ n ∣ x q - (a : ℤ_[q]) := by
    rcases eq_or_ne q p with rfl|h
    · exact (residue_eq_iff _ _ _ _).mp e
    exact ((padic_isUnit_prime h).pow n).dvd
  choose y hy using dvd
  have E : x - (a : ZHat) = ((p.val ^ n : ℕ) : ZHat) * y := by
    funext q
    simpa using hy q
  rw [e, map_natCast, ← map_natCast f a, ← sub_eq_zero, ← map_sub, E,
    map_mul, map_natCast, ZMod.natCast_self, zero_mul]

lemma res_prime_power (p : Primes) (n : ℕ) (x : ZHat) :
    res (p.val ^ n) x = residue p n (x p) :=
  prime_power_unique p n _ _

lemma cast_res_prime_power (p : Primes) (n : ℕ)
    (h : p.val ^ n ∣ N) (x : ZHat) :
    ZMod.castHom h _ (res N x) = residue p n (x p) :=
  prime_power_unique p n ((ZMod.castHom h _).comp (res N)) _


def cut (p : Primes) : ZMod N →+* ZMod (p.val ^ N.factorization p.val) :=
  ZMod.castHom (Nat.ordProj_dvd N p.val) _

omit [NeZero N] in
lemma cut_hom (f : ZHat →+* ZMod N) (p : Primes) (x : ZHat) :
    cut N p (f x) = residue p _ (x p) :=
  prime_power_unique p _ ((cut N p).comp f) _

@[simp] lemma cut_res (p : Primes) (x : ZHat) :
    cut N p (res N x) = residue p _ (x p) := cut_hom N _ p x

lemma cut_ext {x y : ZMod N} (h : ∀ p : Primes, cut N p x = cut N p y) : x = y := by
  let a := (x - y).val
  have e : (a : ZMod N) = x - y := ZMod.natCast_zmod_val _
  rw [← sub_eq_zero, ← e, ZMod.natCast_eq_zero_iff]
  by_cases ha : a = 0
  · simp [ha]
  rw [← Nat.factorization_prime_le_iff_dvd (NeZero.ne N) ha]
  suffices ∀ p : Primes, p.val ^ N.factorization p.val ∣ a from
    fun p hp => (hp.pow_dvd_iff_le_factorization ha).mp (this ⟨p,hp⟩)
  intro p
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (cut N p), e, map_sub, h,
    sub_self]

lemma res_unique (f : ZHat →+* ZMod N) (x : ZHat) :
    f x = res N x := by
  apply cut_ext
  intro p
  rw [cut_hom, cut_res]

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (x : ZHat) :
    ZMod.castHom h (ZMod M) (res N x) = res M x :=
  res_unique M ((ZMod.castHom h _).comp (res N)) _

lemma res_prime (p : Primes) (x : ZHat) :
    res p.val x = PadicInt.toZMod (x p) :=
  (res_unique _ (PadicInt.toZMod.comp (Pi.evalRingHom _ p)) _).symm

lemma res_eq_iff (x y : ZHat) :
    res N x = res N y ↔ ∀ p : Primes,
      residue p (N.factorization p.val) (x p) = residue p (N.factorization p.val) (y p) := by
  simp_rw [← cut_res]
  exact ⟨fun h => by rw [h]; exact fun _ => rfl, cut_ext N⟩

lemma ext_res {x y : ZHat} (h : ∀ (N : ℕ) [NeZero N], res N x = res N y) :
    x = y := by
  funext p
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact (res_prime_power p n x).symm.trans ((h _).trans (res_prime_power p n y))

end ZHat

namespace UnitHat


def val : UnitHat →* ZHat where
  toFun u := fun p => u p
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma val_apply (u : UnitHat) (p : Primes) : val u p = u p := rfl

lemma val_injective : Function.Injective val :=
  fun _ _ h => funext fun p => Units.ext (congrFun h p)

lemma continuous_val : Continuous val :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_apply p)

variable (N : ℕ) [NeZero N]


def res : UnitHat →* (ZMod N)ˣ :=
  ((ZHat.res N).toMonoidHom.comp val).toHomUnits

lemma val_res (u : UnitHat) : (res N u : ZMod N) = ZHat.res N (val u) := rfl

lemma continuous_res : Continuous (res N) := by
  have c := (ZHat.continuous_res N).comp continuous_val
  rw [Units.continuous_iff]
  refine ⟨c, ?_⟩
  simp_rw [← map_inv]
  exact c.comp continuous_inv

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (u : UnitHat) :
    Units.map (ZMod.castHom h (ZMod M)) (res N u) = res M u :=
  Units.ext (ZHat.cast_res h (val u))

lemma res_prime_power (p : Primes) (n : ℕ) (u : UnitHat) :
    res (p.val ^ n) u = Units.map (residue p n) (u p) :=
  Units.ext (ZHat.res_prime_power p n (val u))

lemma res_prime (p : Primes) (u : UnitHat) :
    res p.val u = Units.map (PadicInt.toZMod (p := p.val)) (u p) :=
  Units.ext (ZHat.res_prime p (val u))

lemma ext_res {u v : UnitHat}
    (h : ∀ (N : ℕ) [NeZero N], res N u = res N v) : u = v :=
  val_injective (ZHat.ext_res fun N _ => congrArg Units.val (h N))

lemma res_surjective : Function.Surjective (res N) := by
  have lift (p : Primes) (n : ℕ) (x : ZMod (p.val ^ n)) (h : IsUnit x) :
      ∃ a : ℤ_[p]ˣ, residue p n a = x := by
    by_cases hn : n = 0
    · subst n
      have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
      exact ⟨1, Subsingleton.elim ..⟩
    obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (residue p n) x
    exact ⟨((isUnit_residue p n hn a).mp h).unit, rfl⟩
  intro x
  choose u hu using fun p => lift p _ (ZHat.cut N p x) (x.isUnit.map _)
  refine ⟨u, Units.ext (ZHat.cut_ext N fun p => ?_)⟩
  rw [val_res, ZHat.cut_res]
  exact hu p

end UnitHat

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Large -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL

open Filter

theorem large_iff {P : Nat.Primes → Prop} :
    (∀ᶠ q in cofinite, P q) ↔ ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val → P q := by
  have h : Function.Injective (fun q : Nat.Primes => q.val) := Nat.Primes.coe_nat_injective
  rw [← h.comap_cofinite_eq, Nat.cofinite_eq_atTop]
  exact (atTop_basis_Ioi.comap _).eventually_iff.trans (by simp only [true_and]; rfl)

theorem large_val (B : ℕ) : ∀ᶠ q : Nat.Primes in cofinite, B < q.val :=
  large_iff.mpr ⟨B, fun _ h => h⟩

end OAI.NumberTheory.RankCircuits.XL
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.PrimeFilter -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter

lemma frequently_primes {P : Primes → Prop} :
    (∃ᶠ q in cofinite, P q) ↔ ∀ B : ℕ, ∃ q : Primes, B < q.val ∧ P q := by
  rw [Filter.Frequently, large_iff]
  simp

lemma large_not_dvd {N : ℕ} (h : N ≠ 0) :
    ∀ᶠ q : Primes in cofinite, ¬ q.val ∣ N :=
  large_iff.mpr ⟨N, fun _ hq d => hq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)⟩


end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

