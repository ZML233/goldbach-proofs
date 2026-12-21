import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part18
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Group

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Tilt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix

section mat

variable {A B : Type*} [CommRing A] [CommRing B]

def turn (u : (Mat A)ˣ) : Mat A ≃ₐ[A] Mat A :=
  MulSemiringAction.toAlgEquiv A _ (ConjAct.toConjAct u)

def turnMap (f : A →+* B) : (Mat A)ˣ →* (Mat B)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

lemma turnMap_val (f : A →+* B) (u : (Mat A)ˣ) :
    (turnMap f u).val = f.mapMatrix u.val := rfl

variable (u : (Mat A)ˣ)

lemma turn_def (x : Mat A) : turn u x = u.val * x * (u⁻¹).val := rfl

lemma turn_mul (v : (Mat A)ˣ) (x : Mat A) :
    turn (u*v) x = turn u (turn v x) := by
  simp only [turn_def, mul_inv_rev, Units.val_mul, mul_assoc]

lemma turn_one (x : Mat A) : turn 1 x = x := by simp [turn_def]

lemma turn_inv (x : Mat A) : turn u⁻¹ (turn u x) = x := by
  rw [← turn_mul, inv_mul_cancel, turn_one]

lemma turn_det (x : Mat A) : (turn u x).det = x.det := Matrix.det_units_conj u x
lemma turn_trace (x : Mat A) : (turn u x).trace = x.trace := Matrix.trace_units_conj u x

lemma turn_continuous [TopologicalSpace A] [IsTopologicalRing A] : Continuous (turn u) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma map_turn (f : A →+* B) (x : Mat A) :
    f.mapMatrix (turn u x) = turn (turnMap f u) (f.mapMatrix x) := by
  rw [turn_def, turn_def, ← map_inv, map_mul, map_mul, turnMap_val, turnMap_val]

lemma turn_slide (x : Mat A) : turn u x * u.val = u.val * x := by
  rw [turn_def, mul_assoc, Units.inv_mul, mul_one]

lemma turn_eq (x y : Mat A) : turn u x = y ↔ u.val * x = y * u.val := by
  rw [← turn_slide, Units.mul_left_inj]

lemma turn_eq_one (x : Mat A) : turn u x = 1 ↔ x = 1 :=
  map_eq_one_iff _ (turn u).injective

lemma turn_eq_scalar (x : Mat A) (a : A) :
    turn u x = a • 1 ↔ x = a • 1 := by
  rw [← (turn u).injective.eq_iff (a := x), map_smul, map_one]

lemma turn_span (s : Set (Mat A)) :
    Submodule.span A (turn u '' s) = ⊤ ↔ Submodule.span A s = ⊤ := by
  change Submodule.span A ((turn u).toLinearEquiv.toLinearMap '' s) = ⊤ ↔ _
  rw [Submodule.span_image, Submodule.map_eq_top_iff]

end mat

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ}

namespace Resid

variable (r : Resid χ) (u : (Mat (ZMod p))ˣ)

def tilt : Resid χ where
  rho := (turn u).toMonoidHom.comp r.rho
  continuous := (turn_continuous u).comp r.continuous
  det g := (turn_det u _).trans (r.det g)

lemma tilt_rho (g : G) : (r.tilt u).rho g = turn u (r.rho g) := rfl

lemma tilt_tr (g : G) : (r.tilt u).tr g = r.tr g := turn_trace u _

lemma tilt_one : r.tilt 1 = r := ext fun _ => turn_one _

lemma tilt_mul (v : (Mat (ZMod p))ˣ) : r.tilt (u*v) = (r.tilt v).tilt u :=
  ext fun _ => turn_mul u v _

lemma tilt_inv : (r.tilt u).tilt u⁻¹ = r := ext fun _ => turn_inv u _

lemma tilt_irred : (r.tilt u).Irred ↔ r.Irred := by
  change Submodule.span (ZMod p) (Set.range (turn u ∘ r.rho)) = ⊤ ↔ _
  rw [Set.range_comp, turn_span]
  rfl

end Resid

namespace LRes

variable (r : LRes p q) (u : (Mat (ZMod p))ˣ)

lemma tilt_ur : Ur (r.tilt u) ↔ r.Ur := by
  simp only [Ur, Resid.tilt_rho, turn_eq_one]

lemma tilt_tame : Tame (r.tilt u) ↔ r.Tame := by
  simp only [Tame, Resid.tilt_rho, turn_eq_one]

lemma tilt_scalarI : ScalarI (r.tilt u) ↔ r.ScalarI := by
  simp only [ScalarI, Resid.tilt_rho, turn_eq_scalar]

lemma tilt_scalarW : ScalarW (r.tilt u) ↔ r.ScalarW := by
  simp only [ScalarW, Resid.tilt_rho, turn_eq_scalar]

lemma tilt_mild : Mild (r.tilt u) ↔ r.Mild := by
  simp only [Mild, tilt_scalarW, tilt_tame, Resid.tilt_tr]

end LRes

namespace GRes

variable (r : GRes p) (u : (Mat (ZMod p))ˣ)

lemma tilt_here (q : Nat.Primes) : here (r.tilt u) q = (r.here q).tilt u :=
  Resid.ext fun _ => rfl

lemma tilt_adequate : Adequate (r.tilt u) ↔ r.Adequate := by
  change Submodule.span (ZMod p) ((turn u ∘ r.rho) '' _) = ⊤ ↔ _
  rw [Set.image_comp, turn_span]
  rfl

lemma tilt_mild : Mild (r.tilt u) ↔ r.Mild := by
  simp only [Mild, tilt_here, LRes.tilt_mild]

end GRes


def baseRed (p : Nat.Primes) : (Mat ℤ_[p])ˣ →* (Mat (ZMod p))ˣ :=
  turnMap PadicInt.toZMod

lemma baseRed_val (u : (Mat ℤ_[p])ˣ) :
    (baseRed p u).val = PadicInt.toZMod.mapMatrix u.val := rfl

lemma mat_unit (m : Mat ℤ_[p]) :
    IsUnit m ↔ IsUnit (PadicInt.toZMod.mapMatrix m) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    padic_unit_iff, RingHom.map_det, isUnit_iff_ne_zero]

def matLift (m : Mat (ZMod p)) : Mat ℤ_[p] :=
  m.map fun a => (a.val : ℤ_[p])

lemma matLift_red (m : Mat (ZMod p)) :
    PadicInt.toZMod.mapMatrix (matLift m) = m := by
  apply Matrix.ext
  intro i j
  change PadicInt.toZMod ((m i j).val : ℤ_[p]) = _
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma baseRed_surjective (p : Nat.Primes) : Function.Surjective (baseRed p) := by
  intro u
  have h : IsUnit (matLift u.val) := by rw [mat_unit, matLift_red]; exact u.isUnit
  exact ⟨h.unit, Units.ext (matLift_red _)⟩

namespace GRep

variable (V : GRep p) (u : (Mat ℤ_[p])ˣ)

def tilt : GRep p where
  rho := (turn u).toMonoidHom.comp V.rho
  continuous := (turn_continuous u).comp V.continuous
  det g := (turn_det u _).trans (V.det g)

lemma tilt_rho (g : GQ) : (V.tilt u).rho g = turn u (V.rho g) := rfl

lemma tilt_tr (g : GQ) : (V.tilt u).tr g = V.tr g := turn_trace u _

lemma tilt_one : V.tilt 1 = V := ext fun _ => turn_one _

lemma tilt_mul (v : (Mat ℤ_[p])ˣ) : V.tilt (u*v) = (V.tilt v).tilt u :=
  ext fun _ => turn_mul u v _

lemma tilt_inv : (V.tilt u).tilt u⁻¹ = V := ext fun _ => turn_inv u _

lemma tilt_bar : (V.tilt u).bar = V.bar.tilt (baseRed p u) :=
  Resid.ext fun _ => map_turn u PadicInt.toZMod _

lemma tilt_ur (q : Nat.Primes) : (V.tilt u).Ur q ↔ V.Ur q := by
  simp only [Ur, tilt_rho, turn_eq_one]

lemma tilt_tame (q : Nat.Primes) : (V.tilt u).Tame q ↔ V.Tame q := by
  simp only [Tame, tilt_rho, turn_eq_one]

lemma tilt_finiteAt (q : Nat.Primes) : (V.tilt u).FiniteAt q ↔ V.FiniteAt q := by
  change (Set.range (turn u ∘ (fun g : inertia q => V.rho (loc q g)))).Finite ↔ _
  rw [Set.range_comp]
  exact Set.finite_image_iff (turn u).injective.injOn

lemma HasInv.tilt {V : GRep p} (h : V.HasInv q) : (V.tilt u).HasInv q := by
  rcases h with ⟨v, hv, e⟩
  refine ⟨u.val *ᵥ v, fun hz => hv ?_, fun g hg => ?_⟩
  · rw [← Matrix.one_mulVec v, ← Units.inv_mul u, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  · rw [tilt_rho, Matrix.mulVec_mulVec, turn_slide, ← Matrix.mulVec_mulVec, e g hg]

lemma tilt_hasInv (q : Nat.Primes) : (V.tilt u).HasInv q ↔ V.HasInv q :=
  ⟨fun h => by simpa only [tilt_inv] using h.tilt u⁻¹, fun h => h.tilt u⟩

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Dye -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix

section vectors

variable {A B : Type*} [CommRing A] [Field B]



lemma pull_vector (f : A →+* B) (hf : Function.Injective f)
    {I : Type*} (a b : I → A) {v : Fin 2 → B} (hv : v ≠ 0)
    (h : ∀ i, f (a i) * v 0 + f (b i) * v 1 = 0) :
    ∃ w : Fin 2 → A, w ≠ 0 ∧ ∀ i, a i * w 0 + b i * w 1 = 0 := by
  by_cases hz : ∀ i, a i = 0
  · refine ⟨![1,0], fun hw => ?_, fun i => by simp [hz]⟩
    have : (1 : A) = 0 := congrFun hw 0
    exact one_ne_zero (by simpa only [map_one, map_zero] using congrArg f this)
  push Not at hz
  rcases hz with ⟨i, hi⟩
  refine ⟨![-b i, a i], fun hw => hi (congrFun hw 1), fun j => ?_⟩
  apply hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, map_zero]
  by_contra hn
  apply hv
  funext k
  rw [Pi.zero_apply]
  apply mul_left_cancel₀ hn
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · linear_combination f (b j) * h i - f (b i) * h j
  · linear_combination f (a i) * h j - f (a j) * h i

lemma base_vector (f : A →+* B) (hf : Function.Injective f)
    {I : Type*} (m : I → Mat A) :
    (∃ v : Fin 2 → B, v ≠ 0 ∧ ∀ i, f.mapMatrix (m i) *ᵥ v = v) ↔
    (∃ v : Fin 2 → A, v ≠ 0 ∧ ∀ i, m i *ᵥ v = v) := by
  constructor
  · rintro ⟨v, hv, e⟩
    let a (k : Fin 2) (j : I × Fin 2) := (m j.1 - 1) j.2 k
    have h (j : I × Fin 2) : f (a 0 j) * v 0 + f (a 1 j) * v 1 = 0 := by
      have h : f.mapMatrix (m j.1 - 1) *ᵥ v = 0 := by
        rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, e, sub_self]
      have hj := congrFun h j.2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hj
      exact hj
    obtain ⟨w, hw, d⟩ := pull_vector f hf _ _ hv h
    refine ⟨w, hw, fun i => ?_⟩
    have : (m i - 1) *ᵥ w = 0 := by
      funext k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact d (i,k)
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
  · rintro ⟨v, hv, e⟩
    refine ⟨f ∘ v, fun hz => hv (funext fun k => hf ?_), fun i => ?_⟩
    · rw [Pi.zero_apply, map_zero]
      exact congrFun hz k
    · funext k
      exact (f.map_mulVec _ _ _).symm.trans (congrArg (fun w => f (w k)) (e i))

end vectors

variable {p : Nat.Primes}

lemma ink_map_injective (p : Nat.Primes) :
    Function.Injective ((ink p).mapMatrix : Mat ℤ_[p] → Mat (QL p)) :=
  Matrix.map_injective (ink_injective p)

namespace GRep

variable (V : GRep p) {r : GRes p} (h : V.bar = r)

def dye : Lifting r where
  rho := (ink p).mapMatrix.toMonoidHom.comp V.rho
  continuous := V.continuous.matrix_map (ink_continuous p)
  det g := by rw [← V.det, RingHom.map_det]; rfl
  reduction g := by subst r; exact MatRed.ink_map (V.rho g)

lemma dye_rho (g : GQ) : (V.dye h).rho g = (ink p).mapMatrix (V.rho g) := rfl

lemma dye_solid : (V.dye h).Solid := fun _ _ _ => isInk_ink _

lemma dye_tr (g : GQ) : (V.dye h).tr g = ink p (V.tr g) := (map_mat_trace _ _).symm

lemma dye_rho_eq_one (g : GQ) : (V.dye h).rho g = 1 ↔ V.rho g = 1 :=
  map_eq_one_iff _ (ink_map_injective p)

lemma dye_ur (q : Nat.Primes) : ((V.dye h).here q).Ur ↔ V.Ur q := by
  simp only [Ur, Lifting.Ur, Lifting.here_rho, dye_rho_eq_one]

lemma dye_tame (q : Nat.Primes) : ((V.dye h).here q).Tame ↔ V.Tame q := by
  simp only [Tame, Lifting.Tame, Lifting.here_rho, dye_rho_eq_one]

lemma dye_finiteAt (q : Nat.Primes) : ((V.dye h).here q).FinIn ↔ V.FiniteAt q := by
  change (Set.range ((ink p).mapMatrix ∘ (fun g : inertia q => V.rho (loc q g)))).Finite ↔ _
  rw [Set.range_comp]
  exact Set.finite_image_iff (ink_map_injective p).injOn

lemma dye_hasInv (q : Nat.Primes) : ((V.dye h).here q).HasInv ↔ V.HasInv q := by
  simp only [HasInv, Lifting.HasInv, Lifting.here_rho, dye_rho]
  simpa only [Subtype.forall] using
    base_vector (ink p) (ink_injective p) (fun g : inertia q => V.rho (loc q g))

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Two -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

namespace Two

section Ring

variable {R : Type*} [CommRing R]

lemma tr_one : (1 : Mat R).trace = 2 := by simp

lemma det_pencil (a b : R) (M : Mat R) :
    (a • M - b • 1).det = b ^ 2 - a * M.trace * b + a ^ 2 * M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

lemma det_sub_one {M : Mat R} (h : M.det = 1) :
    (M - 1).det = 2 - M.trace := by
  rw [← one_smul R M, ← one_smul R (1 : Mat R), det_pencil, h]
  simp only [one_smul]
  ring

open Polynomial in
lemma sq (M : Mat R) : M ^ 2 = M.trace • M - M.det • 1 := by
  nontriviality R
  rw [eq_sub_iff_add_eq, add_comm, ← sub_eq_zero, add_sub_assoc, add_comm]
  simpa only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C,
    Algebra.smul_def, mul_one] using Matrix.aeval_self_charpoly M

lemma tr_sq (M : Mat R) : (M ^ 2).trace = M.trace ^ 2 - 2 * M.det := by
  rw [sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, tr_one]
  simp only [smul_eq_mul]
  ring

lemma tr_two {M : Mat R} (h : M.det = 1) (t : M.trace = 2) :
    (M - 1)^2 = 0 := by
  rw [sq, det_sub_one h, Matrix.trace_sub, tr_one, t]
  simp

lemma det_add (A B : Mat R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

lemma anticommutator (A B : Mat R) :
    A * B + B * A =
      A.trace • B + B.trace • A + ((A * B).trace - A.trace * B.trace) • 1 := by
  calc
    _ = (A+B)^2 - A^2 - B^2 := by noncomm_ring
    _ = _ := by rw [sq, sq, sq, det_add, Matrix.trace_add]; module

lemma pow_unip {M : Mat R} (h : (M-1)^2 = 0) (n : ℕ) :
    M ^ n = 1 + (n : R) • (M-1) := by
  have : (M-1)*M = M-1 := by
    simpa [pow_two, mul_sub, sub_eq_zero] using h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, smul_mul_assoc, this, one_mul, Nat.cast_succ]; module

lemma tr_step {M : Mat R} (h : M.det = 1) (A : Mat R) :
    (M^2 * A).trace = M.trace * (M*A).trace - A.trace := by
  rw [sq, h, one_smul, sub_mul, smul_mul_assoc, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

end Ring

section Field

variable {K : Type*} [Field K]

lemma unit {M : Mat K} (h : M.det ≠ 0) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)

lemma tr_zero {N : Mat K} (h : N^2 = 0) : N.trace = 0 := by
  have hd : N.det = 0 := sq_eq_zero_iff.mp (by rw [← Matrix.det_pow, h, Matrix.det_zero])
  have hs := tr_sq N
  rw [h, Matrix.trace_zero, hd, mul_zero, sub_zero] at hs
  exact sq_eq_zero_iff.mp hs.symm

lemma edge {M N : Mat K} {k : K} (h : N ^ 2 = 0) (e : M*N = k • (N*M)) :
    (k+1) • (N*M) = M.trace • N := by
  have hs : (N*M)^2 = 0 := by
    rw [pow_two, ← mul_assoc, mul_assoc N M N, e, mul_smul_comm, ← mul_assoc, ← pow_two, h,
      zero_mul, smul_zero, zero_mul]
  have c := anticommutator N M
  rw [e, tr_zero h, tr_zero hs] at c
  rw [add_smul, one_smul, add_comm, c]
  module

lemma critical {M N : Mat K} {k : K} (h : N ^ 2 = 0) (hn : N ≠ 0)
    (e : M*N = k • (N*M)) : k * M.trace ^ 2 = (k+1)^2 * M.det := by
  have hd : ((k+1) • M - M.trace • 1).det = 0 := by
    by_contra hh
    apply hn
    apply (unit hh).mul_right_cancel
    rw [mul_sub, mul_smul_comm, edge h e, mul_smul_comm, mul_one, sub_self, zero_mul]
  rw [det_pencil] at hd
  linear_combination -hd

lemma double_root {M N : Mat K} (h : N^2 = 0) (hn : N ≠ 0)
    (e : M*N = N*M) (hd : M.det = 1) :
    M.trace = 2 ∨ M.trace = -2 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [hd, one_mul, mul_one, one_add_one_eq_two] using
    critical h hn (e.trans (one_smul K _).symm)

lemma signed {M : Mat K} (hd : M.det = 1) (hs : ∃ a : K, M = a • 1) :
    M = 1 ∨ M = -1 := by
  obtain ⟨a,rfl⟩ := hs
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
  rcases sq_eq_one_iff.mp hd with rfl|rfl <;> simp

lemma det_neg (M : Mat K) : (-M).det = M.det := by simp [Matrix.det_fin_two]

lemma finite_neg {M : Mat K} (f : IsOfFinOrder M) : IsOfFinOrder (-M) := by
  obtain ⟨n,hn,h⟩ := f.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2*n, by positivity, ?_⟩
  rw [pow_mul, neg_sq, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]

variable [CharZero K]

lemma finite_pos {M : Mat K} (hd : M.det = 1) (f : IsOfFinOrder M) (t : M.trace = 2) :
    M = 1 := by
  obtain ⟨n,hn,h⟩ := f.exists_pow_eq_one
  rw [pow_unip (tr_two hd t), add_eq_left] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))

lemma finite_minus {M : Mat K} (hd : M.det = 1) (f : IsOfFinOrder M) (t : M.trace = -2) :
    M = -1 := by
  rw [← neg_eq_iff_eq_neg]
  exact finite_pos ((det_neg _).trans hd) (finite_neg f) (by rw [Matrix.trace_neg, t, neg_neg])

lemma sq_one {M : Mat K} (hd : M.det = 1) (h : M^2 = 1) : M = 1 ∨ M = -1 := by
  have hf : IsOfFinOrder M := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩
  have t := tr_sq M
  rw [h, tr_one, hd] at t
  have : M.trace^2 = 2^2 := by linear_combination -t
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).imp (finite_pos hd hf) (finite_minus hd hf)

end Field
end Two
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Frames -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix
open Lode

variable {p : Nat.Primes}

namespace Frames

section

variable {A B : Type*} [CommRing A] [CommRing B]

def sign (A : Type*) [CommRing A] : Mat A := !![1,0;0,-1]

lemma map_sign (f : A →+* B) : f.mapMatrix (sign A) = sign B := by
  apply Matrix.ext
  intro i j
  change f (sign A i j) = _
  fin_cases i <;> fin_cases j <;> simp [sign]

lemma det_sign : (sign A).det = -1 := by simp [sign, Matrix.det_fin_two]

lemma sign_mul : sign A * sign A = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sign, Matrix.mul_apply, Fin.sum_univ_two]


def avg (x y : Mat A) : Mat A := y + sign A * y * x

lemma avg_mul {x : Mat A} (hx : x^2 = 1) (y : Mat A) :
    avg x y * x = sign A * avg x y := by
  rw [avg, add_mul, mul_assoc _ x x, ← pow_two, hx, mul_one,
    mul_add, ← mul_assoc, ← mul_assoc, sign_mul, one_mul, add_comm]

lemma avg_det_diff (x : Mat A) :
    (avg x 1).det - (avg x !![0,1;1,0]).det = 2 * (1 - x.det) := by
  simp only [avg, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [sign]
  ring


def rescale (a : Aˣ) : (Mat A)ˣ where
  val := !![1,0;0,a.val]
  inv := !![1,0;0,(a⁻¹).val]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma rescale_sign (a : Aˣ) : turn (rescale a) (sign A) = sign A := by
  rw [turn_eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rescale, sign, Matrix.mul_apply, Fin.sum_univ_two]

lemma rescale_upper (a : Aˣ) (x : Mat A) :
    turn (rescale a) x 0 1 = x 0 1 * (a⁻¹).val := by
  simp only [turn_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rescale]

lemma rescale_lower (a : Aˣ) (x : Mat A) :
    turn (rescale a) x 1 0 = a.val * x 1 0 := by
  simp only [turn_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rescale]

lemma rescale_map_one (f : A →+* B) {a : Aˣ} (h : f a.val = 1) :
    turnMap f (rescale a) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f ((rescale a).val i j) = (1 : Mat B) i j
  fin_cases i <;> fin_cases j <;> simp [rescale, h]

end

lemma two_ne (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  simpa using h

lemma invol_sign {K : Type*} [Field K] (ht : (2 : K) ≠ 0) {x : Mat K}
    (hx : x^2 = 1) (hd : x.det = -1) :
    ∃ u : (Mat K)ˣ, turn u x = sign K := by
  have : ∃ y, (avg x y).det ≠ 0 := by
    by_contra! h
    have e := avg_det_diff x
    rw [h, h, hd, sub_neg_eq_add, one_add_one_eq_two, sub_self] at e
    exact mul_ne_zero ht ht e.symm
  obtain ⟨y, hy⟩ := this
  exact ⟨(Two.unit hy).unit, (turn_eq ..).mpr (avg_mul hx y)⟩

section

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

lemma box (hr : r.Irred) (i j : Fin 2) : ∃ g, r.rho g i j ≠ 0 := by
  by_contra! h
  have all (m : Mat (ZMod p)) : m i j = 0 := by
    have hm : m ∈ Submodule.span (ZMod p) (Set.range r.rho) := hr.ge (Submodule.mem_top)
    induction hm using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨g, rfl⟩; exact h g
    | zero => rfl
    | add x y _ _ hx hy => rw [Matrix.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [Matrix.smul_apply, hx, smul_zero]
  exact one_ne_zero ((Matrix.single_apply_same ..).symm.trans (all (Matrix.single i j 1)))

lemma both (hr : r.Irred) : ∃ g, r.rho g 0 1 ≠ 0 ∧ r.rho g 1 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := box hr 0 1
  obtain ⟨h, hh⟩ := box hr 1 0
  by_cases eg : r.rho g 1 0 ≠ 0
  · exact ⟨g, hg, eg⟩
  by_cases eh : r.rho h 0 1 ≠ 0
  · exact ⟨h, eh, hh⟩
  push Not at eg eh
  have last (u : G) (e : r.rho u 0 1 * r.rho u 1 0 = 0) : r.rho u 1 1 ≠ 0 := by
    intro hz
    apply Matrix.det_ne_zero_of_left_inverse (A := r.rho u) (B := r.rho u⁻¹) ?_
    · rw [Matrix.det_fin_two, e, hz, mul_zero, sub_self]
    · rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨g*h, ?_, ?_⟩
  · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, eh, mul_zero, zero_add]
    exact mul_ne_zero hg (last h (by rw [eh, zero_mul]))
  · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, eg, zero_mul, zero_add]
    exact mul_ne_zero (last g (by rw [eg, mul_zero])) hh

end

lemma normalize (hp : 3 ≤ (p : ℕ)) (r : GRes p) (hr : r.Irred) :
    ∃ (a : Anchor p) (u : (Mat (ZMod p))ˣ), r.tilt u = a.bar := by
  obtain ⟨v, hv⟩ := invol_sign (two_ne hp) (x := r.rho conjInf)
    (by rw [← map_pow, conjInf_sq, map_one]) (by rw [r.det_rho, cycl₁_conjInf]; rfl)
  obtain ⟨g, hg, hk⟩ := both ((r.tilt_irred v).mpr hr)
  let b := Units.mk0 _ hg
  refine ⟨⟨r.tilt (rescale b * v), hp, (r.tilt_irred _).mpr hr, g, ?_, ?_, ?_⟩, _, rfl⟩
  · rw [Resid.tilt_rho, turn_mul, hv, rescale_sign]
    rfl
  · rw [Resid.tilt_rho, turn_mul, rescale_upper]
    exact Units.mul_inv b
  · rw [Resid.tilt_rho, turn_mul, rescale_lower]
    exact mul_ne_zero hg hk

lemma invol_lift (hp : 3 ≤ (p : ℕ)) {x : Mat ℤ_[p]} (hx : x^2 = 1)
    {u : (Mat (ZMod p))ˣ} (e : turn u (PadicInt.toZMod.mapMatrix x) = sign (ZMod p)) :
    ∃ v : (Mat ℤ_[p])ˣ, baseRed p v = u ∧ turn v x = sign ℤ_[p] := by
  let y := matLift ((2 : ZMod p)⁻¹ • u.val)
  have red : PadicInt.toZMod.mapMatrix (avg x y) = u.val := by
    rw [turn_eq] at e
    rw [avg, map_add, map_mul, map_mul, map_sign, matLift_red,
      mul_assoc, smul_mul_assoc, e, mul_smul_comm, ← mul_assoc, sign_mul, one_mul,
      ← add_smul, ← two_mul, mul_inv_cancel₀ (two_ne hp), one_smul]
  have h : IsUnit (avg x y) := by rw [mat_unit, red]; exact u.isUnit
  exact ⟨h.unit, Units.ext red, (turn_eq ..).mpr (avg_mul hx y)⟩

lemma normalize_lift {a : Anchor p} (V : GRep p) {u : (Mat (ZMod p))ˣ}
    (h : V.bar.tilt u = a.bar) :
    ∃ v : (Mat ℤ_[p])ˣ, baseRed p v = u ∧
      (V.tilt v).rho conjInf = sign ℤ_[p] ∧ (V.tilt v).rho a.h 0 1 = 1 := by
  have e : (V.bar.tilt u).rho conjInf = sign (ZMod p) := by rw [h]; exact a.sigma
  obtain ⟨w, hw, hs⟩ := invol_lift a.three_le (x := V.rho conjInf) (u := u)
    (by rw [← map_pow, conjInf_sq, map_one]) e
  have red : PadicInt.toZMod ((V.tilt w).rho a.h 0 1) = 1 := by
    rw [← GRep.bar_rho_apply, GRep.tilt_bar, hw, h, a.upper]
  let b := (padic_unit_iff.mpr (red.trans_ne one_ne_zero)).unit
  have hb : baseRed p (rescale b) = 1 := rescale_map_one _ red
  refine ⟨rescale b * w, by rw [map_mul, hb, one_mul, hw], ?_, ?_⟩
  · rw [V.tilt_rho, turn_mul, hs, rescale_sign]
  · rw [V.tilt_rho, turn_mul, rescale_upper]
    exact Units.mul_inv b

end Frames

variable {r : GRes p} {a : Anchor p} {V : GRep p} {z : Packet a}


structure Packet.Fits (z : Packet a) (V : GRep p) : Prop where
  solid : z.Solid
  tr (g) : z.tr g = ink p (V.tr g)
  ur (q) : z.Ur q ↔ V.Ur q
  tame (q) : z.Tame q ↔ V.Tame q
  finiteAt (q) : z.FiniteAt q ↔ V.FiniteAt q
  hasInv (q) : z.HasInv q ↔ V.HasInv q

lemma Packet.Fits.trFr (h : z.Fits V) (q) : z.trFr q = ink p (V.trFr q) := h.tr _



structure Anchor.Fits (a : Anchor p) (r : GRes p) : Prop where
  tr (g) : a.bar.tr g = r.tr g
  adequate : a.bar.Adequate ↔ r.Adequate
  mild : a.bar.Mild ↔ r.Mild
  ur (q) : a.bar.Ur q ↔ r.Ur q
  tame (q) : a.bar.Tame q ↔ r.Tame q
  scalarI (q) : a.bar.ScalarI q ↔ r.ScalarI q
  scalarW (q) : a.bar.ScalarW q ↔ r.ScalarW q
  packet (V : GRep p) : V.bar = r → ∃ z : Packet a, z.Fits V

lemma Anchor.Fits.trFr (h : a.Fits r) (q) : a.bar.trFr q = r.trFr q := h.tr _

theorem Anchor.fits_of_tilt {u : (Mat (ZMod p))ˣ} (h : r.tilt u = a.bar) : a.Fits r where
  tr g := by rw [← h]; exact r.tilt_tr u g
  adequate := by rw [← h]; exact r.tilt_adequate u
  mild := by rw [← h]; exact r.tilt_mild u
  ur q := by rw [← h]; exact (r.here q).tilt_ur u
  tame q := by rw [← h]; exact (r.here q).tilt_tame u
  scalarI q := by rw [← h]; exact (r.here q).tilt_scalarI u
  scalarW q := by rw [← h]; exact (r.here q).tilt_scalarW u
  packet V e := by
    subst r
    obtain ⟨v, hv, hs, hu⟩ := Frames.normalize_lift V h
    let W := V.tilt v
    have hb : W.bar = a.bar := (V.tilt_bar v).trans (by rw [hv, h])
    have hs' : (W.dye hb).rho conjInf = Frames.sign (QL p) := by
      rw [W.dye_rho, hs, Frames.map_sign]
    have hu' : (W.dye hb).rho a.h 0 1 = 1 := by
      change ink p ((V.tilt v).rho a.h 0 1) = 1
      rw [hu, map_one]
    refine ⟨⟨W.dye hb, hs', hu'⟩, W.dye_solid hb, fun g => ?_, ?_, ?_, ?_, ?_⟩
    · exact (W.dye_tr hb g).trans (congrArg _ (V.tilt_tr v g))
    · exact fun q => (W.dye_ur hb q).trans (V.tilt_ur v q)
    · exact fun q => (W.dye_tame hb q).trans (V.tilt_tame v q)
    · exact fun q => (W.dye_finiteAt hb q).trans (V.tilt_finiteAt v q)
    · exact fun q => (W.dye_hasInv hb q).trans (V.tilt_hasInv v q)



theorem GRes.exists_anchor (r : GRes p) (hp : 3 ≤ (p : ℕ)) (hr : r.Irred) :
    ∃ a : Anchor p, a.Fits r := by
  obtain ⟨a, u, h⟩ := Frames.normalize hp r hr
  exact ⟨a, Anchor.fits_of_tilt h⟩

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Current -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

structure Flow (b : Bay p) : Prop where
  diagnostic : Diagnostic p b.seed.trFr
  floats (x : b.H) : Floats p x
  spills {L : Level} (h : Calm p L) : Spills (b.pier L)
  es {q : Primes} (h : q ≠ p) {x : b.H} (hx : Sph q x) :
    b.tr (loc q (frob q)) x = Hec q x
  ringing : Ringing b.current (chi p)
  alt {q : Primes} {x : b.H} : Fiber.Inert q x → x ∈ Fiber.Alt q b.H
  spectral {S : Submodule ℤ_[p] b.H} (h : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ V, ∀ x ∈ Wave.overSub (QL p) S, x ≠ 0 → b.Eigen V x → x ∈ B) :
    Wave.overSub (QL p) S ≤ B

class Current : Prop where
  flow {p : Primes} (b : Bay p) : Flow b
  plays {p : Primes} {V : GRep p} {x} (h : Plays V x) :
    ∃ (b : Bay p) (W : b.packets) (y : b.sea),
      W.Fits V ∧ y ≠ 0 ∧ b.Eigen W y ∧ ∀ z, (y z).val = x z

namespace Bay

variable (b : Bay p)

lemma ice [Sea] {q : Primes} (h : q ≠ p) : ∃ n, Fiber.Case q b.H n :=
  (Sea.buoyant b).ice q h

variable [Current]

lemma flow : Flow b := Current.flow b

lemma tr_gq (g f : GQ) (x : b.H) :
    b.tr g (f • x) = f • b.tr g x := b.flow.ringing.move _ _ _

lemma tr_comm (g f : GQ) : Commute (b.tr g) (b.tr f) := b.flow.ringing.comm _ _

lemma lap_gq (g f : GQ) (x : b.sea) :
    b.lap g (f • x) = f • b.lap g x :=
  Wave.ext fun _ => b.tr_gq _ _ _

lemma lap_frob {q} (h : q ≠ p) {x : b.sea} (hx : Sph q x) :
    b.lap (loc q (frob q)) x = Hec q x :=
  Wave.ext fun z => by rw [lap_sample, Wave.hec_apply, b.flow.es h (Wave.sph.mp hx z)]

variable {b} {V : b.packets} {x : b.sea}

lemma Eigen.gq (hx : b.Eigen V x) (f : GQ) : b.Eigen V (f • x) :=
  fun _ => by rw [lap_gq, hx, smul_comm]

lemma Eigen.frob (hx : b.Eigen V x) {q} (h : q ≠ p) (hs : Sph q x) :
    Hec q x = V.trFr q • x := (b.lap_frob h hs).symm.trans (hx _)

variable {S : Submodule ℤ_[p] b.H}

lemma Post.spectral (hp : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ W, ∀ y ∈ Wave.overSub (QL p) S, y ≠ 0 → b.Eigen W y → y ∈ B) :
    Wave.overSub (QL p) S ≤ B := b.flow.spectral hp B hit

lemma Post.induct (hp : b.Post S) (P : b.sea → Prop)
          (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
          (hit : ∀ W, ∀ y ∈ Wave.overSub (QL p) S, y ≠ 0 → b.Eigen W y → P y)
          {y} (hy : y ∈ Wave.overSub (QL p) S) : P y := by
        let B : Submodule (QL p) b.sea := {
          carrier := {x | ∀ a : QL p, P (a • x)}
          zero_mem' := fun _ => by simpa
    /- -/ add_mem' := fun h k a => by rw [smul_add]; exact add _ _ (h a) (k a)
          smul_mem' := fun _ _ h _ => by rw [smul_smul]; exact h _
        }
        have le := hp.spectral B (fun W z hz _ e a => by
          by_cases h : a • z = 0
          · rwa [h]
          exact hit _ _ ((Wave.overSub _ S).smul_mem a hz) h (e.smul a))
        simpa using le hy 1

lemma Post.detect (hp : b.Post S) (hs : Spills S) (P : b.H → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hit : ∀ W, ∀ y ∈ Wave.overSub (QL p) S, y ≠ 0 → b.Eigen W y → P (y 1))
    {x} (hx : x ∈ S) : P x := by
  obtain ⟨_, hy, rfl⟩ := hs.envelope hx
  exact hp.induct (fun y => P (y 1)) zero (fun _ _ => add _ _) hit hy

lemma Post.vanish (hp : b.Post S) (hs : Spills S)
    (hit : ∀ W, ¬ b.Occurs S W) {x} (hx : x ∈ S) : x = 0 :=
  hp.detect hs (· = 0) rfl (by rintro _ _ rfl rfl; exact add_zero _)
    (fun W y hy n e => (hit W ⟨y,hy,n,e⟩).elim) hx

lemma Post.occurs (hp : b.Post S) (hs : Spills S) (n : S ≠ ⊥) :
    ∃ W, b.Occurs S W := by
  by_contra! h
  exact n (eq_bot_iff.mpr fun _ hx => hp.vanish hs h hx)
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Typhoon -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes} {a : Anchor p}

abbrev inertiaTone (V : Packet a) (q : Primes) : QL p :=
  V.tr (loc q (tau q))

structure Typhoon (T : Finset Primes) (L : Level) (f : Primes → QL p)
    (k : GQ) (V : Packet a) : Prop where
  three : p.val = 3
  away (q) : q ∈ T → q ≠ p
  calm : Calm p L
  pool (q) : q ∈ T → L q = Sys.pool q 1
  nonscalar (q) : q ∈ T → ¬ a.bar.ScalarI q
  ink (q) : q ∈ T → IsInk (inertiaTone V q)
  change (q) : q ∈ T →
    inertiaTone V q = f q ∨ (inertiaTone V q = -1 ∧ f q = 2)
  test (W : Packet a) : W.tr k = 0 ∨ W.tr k ^ 2 = 3
  zero : V.tr k = 0


def After (T : Finset Primes) (f : Primes → QL p) (k : GQ) (W : Packet a) : Prop :=
  (∀ q ∈ T, inertiaTone W q = f q) ∧ W.tr k = 0
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.TyphoonLaw -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}



structure Crosswind (b : Bay p) (q : Primes) (V : b.packets) (y : b.sea) : Prop where
  ur : Sph q y → V.Ur q
  st : New q 1 y → V.St q
  jewel_add : Stable q (ball q 1) y → hereK q (GL2.upper 1) • y = y →
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y

class TyphoonLaw : Prop where
  crosswind {p : Primes} {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}
    (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y) :
    Crosswind b q V y
  typhoon {p : Primes} {b : Bay p} {T : Finset Primes} {L : Level}
    {f : Primes → QL p} {k : GQ} {V : b.packets}
    (t : Typhoon T L f k V) (h : b.Hears L V) :
    ∃ W : b.packets, b.Hears L W ∧ After T f k W

namespace Bay

variable [TyphoonLaw] {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}

lemma Eigen.ur (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : Sph q y) : V.Ur q :=
  (TyphoonLaw.crosswind h n e).ur hy

lemma Eigen.st (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : New q 1 y) : V.St q :=
  (TyphoonLaw.crosswind h n e).st hy

lemma Eigen.jewel_add (e : b.Eigen V y) (h : q ≠ p) (hy : Stable q (ball q 1) y)
    (u : hereK q (GL2.upper 1) • y = y) :
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y := by
  rcases eq_or_ne y 0 with rfl|n
  · simp
  exact (TyphoonLaw.crosswind h n e).jewel_add hy u

lemma Hears.ur {L} (o : b.Hears L V) (h : q ≠ p) (l : L q = ⊤) : V.Ur q := by
  obtain ⟨_,f,n,e⟩ := hears_iff.mp o
  exact e.ur h n (f.sph l)
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Seal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

private def ice : ValuationSubring (QL p) where
        carrier := {x | ‖x‖ ≤ 1}
        zero_mem' := by simp
  /- -/ add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
        neg_mem' := by simp
        one_mem' := by simp
        mul_mem' := by
          intro x y hx hy
          rw [Set.mem_ofPred_eq, norm_mul]
          exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
        mem_or_inv_mem' x := by
          change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
          exact (le_total _ _).imp_right fun h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h


def OL : Type := ice p

instance : NormedCommRing (OL p) := inferInstanceAs (NormedCommRing (ice p).toSubring)
instance : IsDomain (OL p) := inferInstanceAs (IsDomain (ice p))
instance : ValuationRing (OL p) := inferInstanceAs (ValuationRing (ice p))
instance : Algebra (OL p) (QL p) := inferInstanceAs (Algebra (ice p) (QL p))
instance : IsFractionRing (OL p) (QL p) := inferInstanceAs (IsFractionRing (ice p) (QL p))
instance : Coe (OL p) (QL p) := ⟨algebraMap (OL p) (QL p)⟩

lemma norm_ratQL (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

lemma norm_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], norm_ratQL]
  rfl

lemma bound_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1 := by
  rw [norm_intQL]
  apply PadicInt.norm_le_one

lemma norm_p : ‖((p : ℕ) : QL p)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL, Padic.norm_p]

lemma norm_p_lt_one : ‖((p : ℕ) : QL p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL]
  exact Padic.norm_p_lt_one

instance : NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _ => by rw [Algebra.smul_def, norm_mul, norm_intQL]⟩

instance : Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra

instance : IsScalarTower ℤ_[p] (OL p) (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

namespace OL
variable {p}

def mk (x : QL p) (h : ‖x‖ ≤ 1) : OL p := ⟨x,h⟩

@[simp] lemma coe_mk (x : QL p) (h : ‖x‖ ≤ 1) : (mk x h : QL p) = x := by rfl

lemma coe_injective : Function.Injective ((↑) : OL p → QL p) := Subtype.val_injective

lemma ext {x y : OL p} : (x : QL p) = y → x = y := fun h => coe_injective h

@[simp] lemma norm_coe (x : OL p) : ‖(x : QL p)‖ = ‖x‖ := by rfl

lemma bound (x : OL p) : ‖(x : QL p)‖ ≤ 1 := x.2

lemma norm_le_one (x : OL p) : ‖x‖ ≤ 1 := x.2

lemma coe_int (x : ℤ_[p]) :
    (algebraMap _ (OL p) x : QL p) = algebraMap ℤ_[p] (QL p) x := by rfl

instance : CharZero (OL p) := by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h

instance : IsUltrametricDist (OL p) := inferInstanceAs (IsUltrametricDist (ice p))

instance : NormMulClass (OL p) :=
  ⟨fun x y => norm_mul (x : QL p) y⟩

instance : NormSMulClass ℤ_[p] (OL p) := ⟨fun a x => by
  rw [Algebra.smul_def, norm_mul, ← norm_coe (algebraMap _ _ a), coe_int, norm_intQL]⟩

instance : NormSMulClass (OL p) (QL p) :=
  ⟨fun a x => norm_mul (a : QL p) x⟩

lemma isometry_coe : Isometry ((↑) : OL p → QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe

lemma dvd_iff {x y : OL p} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx := eq_or_ne x 0
  · simp_all
  have hx' : (x : QL p) ≠ 0 := (map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y : QL p) / x) ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_coe, norm_coe]
    exact h
  · apply OL.ext
    rw [map_mul, coe_mk, mul_div_cancel₀ _ hx']

instance : NormOneClass (OL p) := NormMulClass.toNormOneClass

lemma isUnit_iff {x : OL p} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one, x.norm_le_one.ge_iff_eq]

end OL

open IsLocalRing


def kL : Type := ResidueField (OL p)

instance : Field (kL p) := inferInstanceAs (Field (ResidueField (OL p)))
instance : TopologicalSpace (kL p) := ⊥
instance : DiscreteTopology (kL p) := ⟨rfl⟩

instance : Algebra (OL p) (kL p) := (residue (OL p)).toAlgebra

abbrev red : OL p →+* kL p := algebraMap (OL p) (kL p)

lemma red_surjective : Surjective (red p) := residue_surjective

lemma red_zero_iff {x : OL p} : red p x = 0 ↔ ‖x‖ < 1 := by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x ↔ _
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm

lemma red_eq_iff {x y : OL p} : red p x = red p y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

instance : CharP (kL p) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p), red_zero_iff, ← OL.norm_coe, map_natCast]
  exact norm_p_lt_one p

instance : Algebra (ZMod p) (kL p) := ZMod.algebra _ _

lemma locally_red : IsLocallyConstant (red p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]

lemma continuous_red : Continuous (red p) := (locally_red p).continuous

lemma red_int (x : ℤ_[p]) :
    red p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp

instance : ContinuousSMul (OL p) (kL p) := continuousSMul_of_algebraMap _ _ (continuous_red p)


def small (x : QL p) : kL p := if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0

lemma small_coe (x : OL p) : small p x = red p x := by
  simp only [small, dite_eq_left x.bound]
  rfl

lemma small_of_bound {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = red p (OL.mk x hx) :=
  dite_eq_left hx

lemma small_out {x : QL p} (hx : ¬‖x‖ ≤ 1) : small p x = 0 := dite_eq_right hx

lemma small_zero_iff {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = 0 ↔ ‖x‖ < 1 := by
  rw [small_of_bound p hx, red_zero_iff]
  rfl

lemma small_ne_zero {x : QL p} : small p x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne, small_zero_iff p hx, not_lt, hx.ge_iff_eq]
  · simp [small_out p hx, (lt_of_not_ge hx).ne']

lemma small_eq_iff {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x = small p y ↔ ‖x - y‖ < 1 := by
  rw [small_of_bound p hx, small_of_bound p hy, red_eq_iff]
  rfl

lemma small_int (x : ℤ_[p]) :
    small p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  rw [← OL.coe_int, small_coe, red_int]

@[simp] lemma small_zero : small p 0 = 0 := by simpa using small_int p 0
@[simp] lemma small_one : small p 1 = 1 := by simpa using small_int p 1
@[simp] lemma small_natCast (n : ℕ) : small p n = n := by simpa using small_int p n
@[simp] lemma small_intCast (n : ℤ) : small p n = n := by simpa using small_int p n

lemma small_add {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y) = small p x + small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add, small_coe, small_coe, small_coe, map_add]

lemma small_sub {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y) = small p x - small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub, small_coe, small_coe, small_coe, map_sub]

lemma small_mul {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y) = small p x * small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul, small_coe, small_coe, small_coe, map_mul]

@[simp] lemma small_neg (x : QL p) : small p (-x) = -small p x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa using small_sub p (by simp : ‖(0 : QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx), small_out p hx, neg_zero]

@[simp] lemma small_pow (x : QL p) (n : ℕ) : small p (x^n) = small p x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow, small_coe, small_coe, map_pow]
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : 1 < ‖x^n‖ := by rw [norm_pow]; exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge, small_out p hx, zero_pow hn]

@[simp] lemma small_inv (x : QL p) : small p x⁻¹ = (small p x)⁻¹ := by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le, inv_mul_cancel₀, small_one]
    intro h; simp [h] at hx
  have h (x : QL p) : ‖x‖ ≠ 1 → small p x = 0 := by simpa using (small_ne_zero p (x := x)).not.mpr
  rw [h _ hx, h _ (by simpa using hx), inv_zero]

lemma small_of_close {x y : QL p} (h : ‖x - y‖ < 1) : small p x = small p y := by
  have trans (x y : QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy), small_out p hy]

lemma locally_small : IsLocallyConstant (small p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])

instance : IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))

lemma OL.norm_int (x : ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x

instance : IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x := by rw [OL.isUnit_iff, OL.norm_int, PadicInt.isUnit_iff]; exact id

open Polynomial

instance : IsIntegrallyClosed (OL p) := inferInstanceAs (IsIntegrallyClosed (ice p))

lemma integral_iff (x : QL p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have : IsIntegral (OL p) x := h.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have h := (spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x ≤ 1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, he, _, hf⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨f, hf, ?_⟩
  change aeval x f = 0
  rw [← aeval_map_algebraMap ℚ_[p], he, minpoly.aeval]

instance : Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x => (isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩

instance : IsAlgClosed (kL p) := by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl : f ∈ lifts (red p) := (lifts_iff_coeff_lifts _).mpr fun _ => red_surjective p _
  obtain ⟨g, he, hd, hg⟩ := lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := QL p) OL.coe_injective g
    (by rw [hd]; exact hir.degree_pos.ne')
  have hint : IsIntegral (OL p) x := ⟨g, hg, hx⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0 : g.eval x = 0 := by simpa using hx
  exact ⟨red p x, by rw [← he, eval_map, eval₂_at_apply, hx0, map_zero]⟩

instance : IsAlgClosure (ZMod p) (kL p) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x => (red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Air -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

instance : IsGalois (ZMod p) (kL p) := ⟨⟩


def OL.restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) : R →+* OL p where
  toFun x := OL.mk (f x) (hf x)
  map_zero' := by apply OL.ext; simp
  map_one' := by apply OL.ext; simp
  map_add' x y := by apply OL.ext; simp
  map_mul' x y := by apply OL.ext; simp

lemma OL.coe_restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) (x : R) :
    (OL.restrict p f hf x : QL p) = f x := OL.coe_mk _ _

def OL.act (g : GLoc p) : OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x => by change ‖g _‖ ≤ 1; rw [norm_gloc]; exact x.bound)

lemma OL.coe_act (g : GLoc p) (x : OL p) : (OL.act p g x : QL p) = g x := OL.coe_mk _ _

private def gust (g : GLoc p) : kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g), by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, red_zero_iff, ← OL.norm_coe, OL.coe_act,
      norm_gloc, OL.norm_coe, ← red_zero_iff]
    exact hx⟩

private lemma gust_red (g : GLoc p) (x : OL p) :
    gust p g (red p x) = red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma small_surjective : Surjective (small p) := by
  intro x
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact ⟨x, small_coe p x⟩

private lemma gust_small (g : GLoc p) (x : QL p) :
    gust p g (small p x) = small p (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, small_coe, gust_red, ← OL.coe_act, small_coe]
  rw [small_out p hx, small_out p (by rwa [norm_gloc]), map_zero]

private def galOf (e : kL p ≃+* kL p) : Gal(kL p/ZMod p) :=
  { e with
    commutes' := fun a => by
      change e _ = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast] }

def air : GLoc p →* Gal(kL p/ZMod p) where
  toFun g := galOf p
    { gust p g with
      invFun := gust p g⁻¹
      left_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small]
      right_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small] }
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    exact gust_small _ _ _
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    change gust _ _ _ = gust _ _ (gust _ _ _)
    simp [gust_small]

lemma air_red (g : GLoc p) (x : OL p) :
    air p g (red p x) = red p (OL.act p g x) := gust_red p g x

lemma air_small (g : GLoc p) (x : QL p) :
    air p g (small p x) = small p (g x) := gust_small p g x

lemma continuous_air : Continuous (air p) := by
  apply continuous_gal
  intro g x
  obtain ⟨x, rfl⟩ := small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small, air_small, hh]

def drift : Gal(kL p/ZMod p) := galOf p (frobeniusEquiv _ p)

lemma drift_apply (x : kL p) : drift p x = x ^ (p : ℕ) := by rfl

lemma air_eq_one {g : GLoc p} : air p g = 1 ↔ g ∈ inertia p := by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small, h]; rfl
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [air_red, AlgEquiv.one_apply, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act]
    exact h _ x.bound

lemma inertia_ker : inertia p = (air p).ker := Subgroup.ext fun _ => (air_eq_one p).symm

lemma air_eq_drift {g : GLoc p} : air p g = drift p ↔ Froben p g := by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx : ‖x ^ (p : ℕ)‖ ≤ 1)).mp
    rw [← air_small, h, drift_apply, small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := red_surjective p x
    rw [air_red, drift_apply, ← map_pow, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act, map_pow]
    exact h _ x.bound

lemma small_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : QL p) :
    small p (g x) = small p x := by
  rw [← air_small, (air_eq_one p).mpr hg]; rfl

lemma Froben.small_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (x : QL p) :
    small p (f x) = small p x ^ (p : ℕ) := by
  rw [← air_small, (air_eq_drift p).mpr hf, drift_apply]

section roots
variable {n : ℕ}

lemma norm_of_root (hn : n ≠ 0) {x : QL p} (hx : x ^ n = 1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow, hx, norm_one, one_pow])

lemma root_small_one {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = 1) : x = 1 := by
  let a := OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha : red p a = 1 := by rw [← small_coe, OL.coe_mk, h]
  have hm : a ^ n = 1 := by apply OL.ext; simpa [a] using hx
  have he := geom_sum_mul a n
  rw [hm, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh : (n : kL p) = 0 := by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hh)).elim
  · simpa [a] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)

lemma eq_root {x y : QL p} (hx : x ^ n = 1) (hy : y ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = small p y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have uy := norm_of_root p hn' hy
  have y0 : y ≠ 0 := by intro e; simp [e] at uy
  rw [← div_eq_one_iff_eq y0, div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow, hx, inv_pow, hy]; simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]), small_inv, h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]

lemma primitive_small {x : QL p} (hx : IsPrimitiveRoot x n) (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one := by rw [← small_pow, hx.pow_eq_one, small_one]
  dvd_of_pow_eq_one i hi := hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) hn (by rwa [small_pow]))

lemma inertia_root {g : GLoc p} (hg : g ∈ inertia p) {x : QL p}
    (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : g x = x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)

lemma Froben.root_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f)
    {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : f x = x ^ (p : ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])

lemma lift_root {a : kL p} (ha : a ^ n = 1) (hn : ¬(p : ℕ) ∣ n) :
    ∃ x, small p x = a ∧ x ^ n = 1 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  have hz := via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩ := (primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n) ^ i, small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩

end roots

section gal
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma finite_gal_range (x : L) : (Set.range fun g : Gal(L/K) => g x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete

lemma gal_period (g : Gal(L/K)) (x : L) : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x := by
  have := (finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization (fun g : Gal(L/K) => g x) (g^i))
  replace e : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
  wlog h : a < b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a, by omega, (g ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le h.le, e]

lemma whole_of_fixed (H : Subgroup Gal(L/K)) (hc : IsClosed (H : Set Gal(L/K)))
    (h : ∀ x : L, (∀ g ∈ H, g x = x) → ∃ k, algebraMap K L k = x) : H = ⊤ := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩ : ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  have hf : IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx => IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf, IntermediateField.fixingSubgroup_bot] at e
  exact e.symm

end gal

lemma drift_pow (n : ℕ) (x : kL p) : (drift p ^ n) x = x ^ (p : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, drift_apply, pow_succ (p : ℕ), pow_mul]

lemma tame_degree {d : ℕ} (hd : 0 < d) : ¬(p : ℕ) ∣ (p : ℕ)^d - 1 := by
  intro h
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  have := Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this

lemma residue_torsion {a : kL p} (ha : a ≠ 0) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ a ^ n = 1 := by
  obtain ⟨d,hd,e⟩ := gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_, tame_degree p hd, mul_right_cancel₀ ha ?_⟩
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ, Nat.sub_add_cancel hpos.le, e, one_mul]

lemma gloc_fixed {x : QL p} (h : ∀ g : GLoc p, g x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)

lemma gloc_fixed_int {x : QL p} (h : ∀ g : GLoc p, g x = x) (hx : ‖x‖ ≤ 1) :
    ∃ y, algebraMap ℤ_[p] (QL p) y = x := by
  obtain ⟨y,rfl⟩ := gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩, IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩

lemma surjective_air : Surjective (air p) := by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨n,hn,he⟩ := residue_torsion p ha
  obtain ⟨x,rfl,hx⟩ := lift_root p he hn
  have hx' : ‖x‖ = 1 := (small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩ := gloc_fixed_int p (fun g => eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small]; exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_, (small_int p y).symm⟩

lemma exists_froben : ∃ f, Froben p f := by
  obtain ⟨f,h⟩ := surjective_air p (drift p)
  exact ⟨f, (air_eq_drift p).mp h⟩

lemma drift_generates (H : Subgroup Gal(kL p/ZMod p))
    (hc : IsClosed (H : Set Gal(kL p/ZMod p))) (hf : drift p ∈ H) : H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha : a ∈ (⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p)) ≤ (algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha

theorem Froben.generates {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (H : Subgroup (GLoc p))
    (hc : IsClosed (H : Set (GLoc p))) (hi : inertia p ≤ H) (h : f ∈ H) : H = ⊤ := by
  have hall := drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩ := show air p g ∈ H.map (air p) by rw [hall]; trivial
  have hgv : g*v⁻¹ ∈ inertia p := (air_eq_one p).mp (by rw [map_mul, map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv

lemma Froben.fixed {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) {x : QL p}
    (hi : ∀ g ∈ inertia p, g x = x) (h : f x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x := by
  have he := hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg => hi g hg) h
  exact gloc_fixed p fun g => show g ∈ MulAction.stabilizer (GLoc p) x by rw [he]; trivial
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Chill -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

variable {p}
open IsUltrametricDist

def chill (f : GLoc p) (d : ℕ) (x : QL p) : QL p :=
  ∑ i ∈ Finset.range d, (f ^ i) x

lemma norm_chill (f : GLoc p) (d : ℕ) (x : QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_gloc _ x).le

variable {f : GLoc p} {d : ℕ} {x : QL p}

lemma inertia_fixed_map (h : ∀ g ∈ inertia p, g x = x) (k : GLoc p) :
    ∀ g ∈ inertia p, g (k x) = k x := by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))

lemma Froben.chill_mem (hf : Froben p f) (hi : ∀ g ∈ inertia p, g x = x) (h : (f ^ d) x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = chill f d x := by
  apply hf.fixed
  · intro g hg
    rw [chill, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inertia_fixed_map hi _ g hg
  rw [chill, map_sum]
  simpa only [pow_zero, AlgEquiv.one_apply, add_left_inj, AlgEquiv.mul_apply, Finset.sum_range_succ, h, pow_succ'] using
    (Finset.sum_range_succ' (fun i : ℕ => (f ^ i) x) d).symm


lemma chill_resolve (hd : 0 < d) {n : ℕ} {z : QL p}
    (hz : z ^ n = 1) (hz' : z ≠ 0)
    (hm : ∀ i < d, i ≠ 0 → (f ^ i) z ≠ z) (x : QL p) :
    ∑ j ∈ Finset.range n, chill f d (x * z ^ j) * z⁻¹ ^ j = x * n := by
  simp only [chill, Finset.sum_mul, map_mul, map_pow, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he : (f ^ i) z * z⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hz']; exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he, mul_pow, ← map_pow, inv_pow, hz, map_one, inv_one, one_mul,
      sub_self, zero_div, mul_zero]

lemma Froben.root_iter (hf : Froben p f) {n : ℕ} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) (i : ℕ) :
    (f ^ i) x = x ^ (p : ℕ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hf.root_action hx hn, map_pow, ih,
      pow_succ, pow_mul]

lemma Froben.cycle (hf : Froben p f) (hd : 0 < d) (hx : IsPrimitiveRoot x ((p : ℕ)^d - 1)) :
    (f ^ d) x = x ∧ ∀ i < d, i ≠ 0 → (f ^ i) x ≠ x := by
  have hgt (i : ℕ) (hi : i ≠ 0) : 1 < (p : ℕ)^i := one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ, hx.pow_eq_one, one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁ := pow_lt_pow_right₀ p.2.one_lt hi
  have h₂ := hgt i hi'
  exact (by omega : ¬ (p : ℕ)^d - 1 ≤ (p : ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ, Nat.sub_add_cancel h₂.le, h, one_mul])))

lemma norm_nat_unit (p : Nat.Primes) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : ‖(n : QL p)‖ = 1 := by
  rw [← small_ne_zero, small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hn

lemma unram_norm (h : ∀ g ∈ inertia p, g x = x) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨d,hd,e⟩ := gal_period _ f x
  let n := (p : ℕ)^d - 1
  have ht : ¬(p : ℕ) ∣ n := tame_degree p hd
  have hn : n ≠ 0 := mt (fun e => e.symm ▸ dvd_zero _) ht
  let z := via p (zeta n)
  have hz : IsPrimitiveRoot z n := via_primitive p hn
  obtain ⟨hp,hm⟩ := hf.cycle hd hz
  have hz1 := norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j => chill f d (x * z^j) * z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm, norm_mul, norm_nat_unit p ht, mul_one,
    norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one] at hj

  have hi : ∀ g ∈ inertia p, g (x*z^j) = x*z^j := by
    intro g hg
    rw [map_mul, map_pow, h g hg, inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩ := hf.chill_mem hi (d := d) (by rw [map_mul, map_pow, e, hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p, hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))

lemma norm_p_pos (p : Nat.Primes) : 0 < ‖((p : ℕ) : QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma unram_zpow (hx : x ≠ 0) (h : ∀ g ∈ inertia p, g x = x) :
    ∃ n : ℤ, ‖x‖ = ‖((p : ℕ) : QL p)‖ ^ n := by
  obtain ⟨y,hy⟩ := unram_norm h
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation, by rw [hy, Padic.norm_eq_zpow_neg_valuation hy0, zpow_neg, norm_p, inv_zpow]⟩

lemma unram_bound (h : ∀ g ∈ inertia p, g x = x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p : ℕ) : QL p)‖ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩ := unram_zpow h0 h
  have ha := zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have : 0 < n := by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1 ≤ n by omega)

lemma finite_orbit (H : Subgroup (GLoc p)) (x : QL p) :
    (Set.range fun g : H => (g : GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _ => ⟨_,rfl⟩)

lemma unram_orbit_norm (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ ^ (Set.range fun g : inertia p => (g : GLoc p) x).ncard = ‖((p : ℕ) : QL p)‖ ^ n := by
  classical
  let hs := finite_orbit (inertia p) x
  let s := hs.toFinset
  let y := ∏ z ∈ s, z
  have normz (z) (hz : z ∈ s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card := by
    rw [show y = ∏ z ∈ s, z from rfl, norm_prod, Finset.prod_congr rfl normz, Finset.prod_const]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact pow_pos (norm_pos_iff.mpr hx) _)

  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _ => rfl)
  rw [hs.mem_toFinset, hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a : GLoc p) x = g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a : GLoc p) x) = z by rw [ha]; simp⟩

lemma norm_rational (hx : x ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ ‖x‖^d = ‖((p : ℕ) : QL p)‖^m := by
  obtain ⟨m,hm⟩ := unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩

lemma orbit_lower {d : ℕ} (hx : ‖x‖^d = ‖((p : ℕ) : QL p)‖) :
    d ≤ (Set.range fun g : inertia p => (g : GLoc p) x).ncard := by
  obtain rfl | hd := eq_or_ne d 0
  · exact Nat.zero_le _
  have h0 : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩ := unram_orbit_norm h0

  let c := (Set.range fun g : inertia p => (g : GLoc p) x).ncard
  have hc : (c : ℤ) = m * d := by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, zpow_natCast, ← hm, pow_right_comm, hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d : ℤ) ∣ c from hc ▸ dvd_mul_left _ _
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Tide -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)



def hue (g : GLoc p) (x : QL p) : kL p := small p (g x / x)

variable {p} {x y : QL p} {g h : GLoc p}

private lemma norm_ratio (g : GLoc p) (x : QL p) : ‖g x / x‖ ≤ 1 := by
  rw [norm_div, norm_gloc]
  exact div_self_le_one _

lemma hue_ne_zero (g : GLoc p) (hx : x ≠ 0) : hue p g x ≠ 0 := by
  rw [hue, small_ne_zero, norm_div, norm_gloc, div_self (norm_ne_zero_iff.mpr hx)]

lemma hue_one_iff (hx : x ≠ 0) : hue p g x = 1 ↔ ‖g x - x‖ < ‖x‖ := by
  rw [hue, ← small_one p, small_eq_iff p (norm_ratio ..) (by simp),
    div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)]

lemma wild_iff_hue : g ∈ wild p ↔ ∀ x, x ≠ 0 → hue p g x = 1 := by
  rw [mem_wild_iff]
  exact forall₂_congr fun x hx => (hue_one_iff hx).symm

lemma hue_mul (g : GLoc p) (x y : QL p) : hue p g (x*y) = hue p g x * hue p g y := by
  unfold hue
  rw [map_mul, ← div_mul_div_comm, small_mul p (norm_ratio ..) (norm_ratio ..)]

lemma hue_pow (g : GLoc p) (x : QL p) (n : ℕ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_pow, ← div_pow, small_pow]

lemma hue_zpow (g : GLoc p) (x : QL p) (n : ℤ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_zpow₀, ← div_zpow]
  cases n <;> simp

lemma hue_congr (hg : g ∈ inertia p) (hxy : ‖x‖ = ‖y‖) : hue p g x = hue p g y := by
  obtain rfl | hy := eq_or_ne y 0
  · have : x = 0 := by simpa using hxy
    rw [this]
  have he : ‖x/y‖ = 1 := by rw [norm_div, hxy, div_self (norm_ne_zero_iff.mpr hy)]
  have hc : hue p g (x/y) = 1 :=
    (hue_one_iff (norm_pos_iff.mp (by rw [he]; exact one_pos))).mpr (by
      rw [he]; exact (mem_inertia_iff p).mp hg _ he.le)
  rw [← div_mul_cancel₀ x hy, hue_mul, hc, one_mul]

lemma hue_comp (g h : GLoc p) (x : QL p) :
    hue p (g*h) x = hue p g x * air p g (hue p h x) := by
  unfold hue
  rw [air_small, ← small_mul p (norm_ratio ..) (by rw [norm_gloc]; exact norm_ratio ..)]
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hx' : g x ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx
  rw [map_div₀, mul_comm, div_mul_div_cancel₀ hx']
  rfl

lemma hue_comp_of_inertia (hg : g ∈ inertia p) (h : GLoc p) (x : QL p) :
    hue p (g*h) x = hue p g x * hue p h x := by
  rw [hue_comp, (air_eq_one p).mpr hg]
  rfl

lemma hue_conj (hg : g ∈ inertia p) (f : GLoc p) (x : QL p) :
    hue p (f*g*f⁻¹) x = air p f (hue p g x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [hue]
  apply mul_right_cancel₀ (hue_ne_zero f hx)
  rw [← hue_comp_of_inertia ((inferInstance : (inertia p).Normal).conj_mem g hg f), inv_mul_cancel_right,
    hue_comp, mul_comm]

variable {n : ℕ}

lemma level_ne_zero (hn : ¬(p : ℕ) ∣ n) : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)

lemma p_cast_ne_zero (p : Nat.Primes) : ((p : ℕ) : QL p) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.2.ne_zero

lemma nonzero_radical (hn : n ≠ 0) (hx : x^n = (p : ℕ)) : x ≠ 0 :=
  fun e => p_cast_ne_zero p (hx.symm.trans (by rw [e,zero_pow hn]))

lemma exists_radical (p : Nat.Primes) (hn : n ≠ 0) : ∃ x : QL p, x^n = (p : ℕ) :=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hn)

lemma tame_action (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    g x = via p (zeta n) ^ (tame p n g).val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  have hx0 := nonzero_radical (level_ne_zero hn) hx
  have h : (g x / x)^n = 1 := by rw [div_pow, ← map_pow, hx, map_natCast, div_self (p_cast_ne_zero _)]
  have hz := via_primitive p (level_ne_zero hn)
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one h
  let P (a : ZMod n) := ∀ y : QL p, y^n = (p : ℕ) → g y = via p (zeta n)^a.val * y

  have hP : P i := by
    intro y hy
    have r : (y/x)^n = 1 := by rw [div_pow, hx, hy, div_self (p_cast_ne_zero _)]
    calc
      g y = g (y/x*x) := by rw [div_mul_cancel₀ _ hx0]
      _ = _ := by rw [map_mul, inertia_root p hg r hn, root_nat hz.pow_eq_one, hi]; ring
  rw [tame, ite_eq_left ⟨hn,hg⟩]
  exact Classical.epsilon_spec (show ∃ a, P a from ⟨_,hP⟩) x hx

lemma tame_inadmissible (g : GLoc p) (hd : (p : ℕ) ∣ n) : tame p n g = 0 := by
  simp [tame,hd]

lemma tame_eq_iff (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) {a : ZMod n} :
    tame p n g = a ↔ g x = via p (zeta n)^a.val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  rw [tame_action hg hn hx]
  exact ((root_injective (via_primitive p (level_ne_zero hn))).eq_iff.trans Iff.rfl).symm.trans
    (mul_left_inj' (nonzero_radical (level_ne_zero hn) hx)).symm

lemma hue_radical (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    hue p g x = small p (via p (zeta n)) ^ (tame p n g).val := by
  rw [hue, tame_action hg hn hx, mul_div_cancel_right₀ _ (nonzero_radical (level_ne_zero hn) hx),
    small_pow]

lemma primitive_small_zeta (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p (via p (zeta n))) n :=
  primitive_small p (via_primitive p (level_ne_zero hn)) hn

lemma hue_formula (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) {m : ℤ}
    (hx : ‖x‖^n = ‖((p : ℕ) : QL p)‖ ^ m) :
    hue p g x = (small p (via p (zeta n)) ^ (tame p n g).val) ^ m := by
  obtain ⟨y,hy⟩ := exists_radical p (level_ne_zero hn)
  rw [← hue_radical hg hn hy, ← hue_zpow]
  refine hue_congr hg ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (level_ne_zero hn)).mp ?_)
  rw [hx, ← norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast, hy, norm_zpow]

lemma tame_mul (hg : g ∈ inertia p) (hh : h ∈ inertia p) (n : ℕ) :
    tame p n (g*h) = tame p n g + tame p n h := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  have hz := primitive_small_zeta hd
  apply root_injective hz
  dsimp only
  rw [root_add hz.pow_eq_one, ← hue_radical hg hd hx, ← hue_radical hh hd hx,
    ← hue_comp_of_inertia hg, hue_radical (Subgroup.mul_mem _ hg hh) hd hx]

lemma tame_one (p : Nat.Primes) (n : ℕ) : tame p n 1 = 0 := by
  simpa using (tame_mul (inertia p).one_mem (inertia p).one_mem n).symm

lemma tame_inv (hg : g ∈ inertia p) (n : ℕ) : tame p n g⁻¹ = -tame p n g :=
  eq_neg_of_add_eq_zero_left (by rw [← tame_mul ((inertia p).inv_mem hg) hg, inv_mul_cancel, tame_one])

lemma tame_pow (hg : g ∈ inertia p) (n m : ℕ) : tame p n (g^m) = m * tame p n g := by
  induction m with
  | zero => simp [tame_one]
  | succ m ih => rw [pow_succ, tame_mul ((inertia p).pow_mem hg m) hg, ih,
      Nat.cast_succ, add_mul, one_mul]

lemma Froben.tame_conj {f : GLoc p} (hf : Froben p f) (hg : g ∈ inertia p) (n : ℕ) :
    tame p n (f*g*f⁻¹) = (p : ℕ) * tame p n g := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  have hz := primitive_small_zeta hd
  apply root_injective hz
  dsimp only
  rw [root_mul hz.pow_eq_one, root_nat hz.pow_eq_one, pow_right_comm,
    ← hue_radical hg hd hx, ← hue_radical ((inferInstance : (inertia p).Normal).conj_mem g hg f) hd hx,
    hue_conj hg, (air_eq_drift p).mpr hf, drift_apply]

lemma tame_cast (hn : ¬(p : ℕ) ∣ n) {m : ℕ} (d : m ∣ n) (g : GLoc p) :
    ZMod.castHom d (ZMod m) (tame p n g) = tame p m g := by
  by_cases hg : g ∈ inertia p
  swap
  · simp [tame,hg]
  have hm : ¬(p : ℕ) ∣ m := fun h => hn (h.trans d)
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨k,hk⟩ := d
  rw [mul_comm] at hk
  have hk0 : k ≠ 0 := fun e => level_ne_zero hn (hk.trans (by rw [e,zero_mul]))
  have hy : (x ^ k)^m = (p : ℕ) := by rw [← pow_mul, ← hk, hx]
  have hz : zeta n ^ k = zeta m := by rw [hk,zeta_pow hk0]
  symm
  rw [tame_eq_iff hg hm hy, map_pow, tame_action hg hn hx, mul_pow, pow_right_comm _ _ k,
    ← map_pow, hz, root_cast (via_primitive p (level_ne_zero hm)).pow_eq_one]

lemma locally_tame (p : Nat.Primes) (n : ℕ) : IsLocallyConstant (fun g : inertia p => tame p n g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_eval _ g.val x)] with h hh
  exact (tame_eq_iff h.2 hd hx).mpr (hh.trans (tame_action g.2 hd hx))

lemma tame_wild (hg : g ∈ wild p) (n : ℕ) : tame p n g = 0 := by
  by_cases hd : (p : ℕ) ∣ n
  · exact tame_inadmissible _ hd
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  apply root_injective (primitive_small_zeta hd)
  dsimp only
  rw [← hue_radical (wild_le_inertia p hg) hd hx, (wild_iff_hue.mp hg) x
      (nonzero_radical (level_ne_zero hd) hx)]
  simp

lemma wild_of_tame (hg : g ∈ inertia p)
    (h : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = 0) : g ∈ wild p := by
  refine wild_iff_hue.mpr fun x hx => ?_
  obtain ⟨d,m,hd,e⟩ := norm_rational hx
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p p.2.ne_one
  rw [pow_mul, ← norm_pow] at e
  apply iterateFrobenius_inj _ p a
  rw [map_one, iterateFrobenius_def, ← hue_pow, hue_formula hg hn e, h n hn]
  simp



lemma fills_orbit {ι : Type*} [Finite ι] {d : ℕ}
    (hx : ‖x‖ ^ d = ‖((p : ℕ) : QL p)‖) (f : ι → QL p) (hc : Nat.card ι ≤ d)
    (h : ∀ g ∈ inertia p, ∃ i, f i = g x) (i : ι) :
    ∃ g ∈ inertia p, g x = f i := by
  have ee : (Set.range fun g : inertia p => (g : GLoc p) x) = Set.range f := by
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun g => h g g.2)
      ?_ (Set.finite_range _)
    apply le_trans _ (hc.trans (orbit_lower hx))
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  obtain ⟨g,hg⟩ := ee.symm.subset (Set.mem_range_self i)
  exact ⟨g,g.2,hg⟩

lemma tame_onto (hn : ¬(p : ℕ) ∣ n) (a : ZMod n) : ∃ g ∈ inertia p, tame p n g = a := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨g,hg,e⟩ := fills_orbit (show ‖x‖^n = _ by rw [← norm_pow,hx])
    (fun a : ZMod n => via p (zeta n)^a.val * x) (by simp [Nat.card_eq_fintype_card])
    (fun g hg => ⟨_, (tame_action hg hn hx).symm⟩) a
  exact ⟨g,hg,(tame_eq_iff hg hn hx).mpr e⟩

lemma joint_tame {S : Set (GLoc p)} (hc : IsClosed S) (a : ∀ n : ℕ, ZMod n)
    (ha : ∀ n, ¬(p : ℕ) ∣ n → ∀ m (d : m ∣ n), ZMod.castHom d (ZMod m) (a n) = a m)
    (h : ∀ n, ¬(p : ℕ) ∣ n → ∃ g ∈ inertia p, g ∈ S ∧ tame p n g = a n) :
    ∃ g ∈ inertia p, g ∈ S ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = a n := by
  let I := {n : ℕ // ¬(p : ℕ) ∣ n}
  let o : I := ⟨1,p.2.not_dvd_one⟩
  have : Nonempty I := ⟨o⟩
  let T (i : I) : Set (inertia p) := {g | g.val ∈ S ∧ tame p i.1 g = a i.1}
  have htc (i) : IsClosed (T i) := (hc.preimage continuous_subtype_val).inter
    (isClosed_eq (locally_tame p i.1).continuous continuous_const)
  have mono (i j : I) (d : i.1 ∣ j.1) : T j ⊆ T i := fun g hg =>
    ⟨hg.1, by rw [← tame_cast j.2 d, hg.2, ha _ j.2]⟩

  have hd : Directed (· ⊇ ·) T := fun i j =>
    ⟨⟨i.1*j.1, by rw [p.2.dvd_mul]; exact not_or.mpr ⟨i.2,j.2⟩⟩,
      mono _ _ (dvd_mul_right ..), mono _ _ (dvd_mul_left ..)⟩
  have hne (i : I) : (T i).Nonempty := by
    obtain ⟨g,hg,hg'⟩ := h i.1 i.2
    exact ⟨⟨g,hg⟩,hg'⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hne (fun i => (htc i).isCompact) htc
  exact ⟨g,g.2,(Set.mem_iInter.mp hg o).1,
    fun n hn => (Set.mem_iInter.mp hg ⟨n,hn⟩).2⟩

lemma choose_tide (p : Nat.Primes) :
    ∃ t ∈ inertia p, ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1 := by
  simpa using joint_tame (p := p) isClosed_univ (fun _ => 1)
    (fun _ _ _ _ => map_one _) (fun n hn => by simpa using tame_onto hn 1)

lemma div_wild (hg : g ∈ inertia p) (hh : h ∈ inertia p)
    (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = tame p n h) : g / h ∈ wild p :=
  wild_of_tame ((inertia p).div_mem hg hh) fun n hn => by
    rw [div_eq_mul_inv, tame_mul hg ((inertia p).inv_mem hh), tame_inv hh, he _ hn, add_neg_cancel]

lemma generates_tide {t : GLoc p} (ht : t ∈ inertia p) (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1)
    (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p))) (hw : wild p ≤ H) (hm : t ∈ H) :
    inertia p ≤ H := by
  intro g hg
  obtain ⟨h,hi,hh,e⟩ := joint_tame hc (fun n => tame p n g)
    (fun _ hn _ d => tame_cast hn d g) (fun n hn => by
      have : NeZero n := ⟨level_ne_zero hn⟩
      exact ⟨t^(tame p n g).val, (inertia p).pow_mem ht _, H.pow_mem hm _,
        by rw [tame_pow ht, he _ hn, mul_one, ZMod.natCast_zmod_val]⟩)
  simpa using H.mul_mem (hw (div_wild hg hi (fun _ hn => (e _ hn).symm))) hh
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Squall -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section krull
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma gal_small_normal {S : Set Gal(L/K)} (h : S ∈ 𝓝 1) :
    ∃ H : OpenNormalSubgroup Gal(L/K), (H : Set Gal(L/K)) ⊆ S := by
  obtain ⟨E,hf,hn,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp h
  have : IsGalois K E := ⟨⟩
  exact ⟨⟨⟨E.fixingSubgroup,E.fixingSubgroup_isOpen⟩,inferInstanceAs E.fixingSubgroup.Normal⟩,he⟩

lemma gal_one_test [IsAlgClosed L] {S : Set Gal(L/K)} (h : S ∈ 𝓝 1) :
    ∃ x : L, ∀ g : Gal(L/K), g x = x → g ∈ S := by
  obtain ⟨E,hf,hn,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp h
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K E
  refine ⟨x, fun g hg => he ((E.mem_fixingSubgroup_iff g).mpr fun y hy => ?_)⟩
  have e := (Field.primitive_element_iff_algHom_eq_of_eval K L (fun _ => IsAlgClosed.splits _)
    x (g.toAlgHom.comp E.val)).mp hx E.val hg
  exact DFunLike.congr_fun e ⟨y,hy⟩

omit [IsGalois K L] in
lemma gal_pow_all {g : Gal(L/K)} {x : L} (h : g x = x) (n : ℕ) : (g^n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',AlgEquiv.mul_apply, ih,h]

end krull

variable {p} {g : GLoc p} {x : QL p}

lemma wild_fix (hg : g ∈ wild p) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) (hx : (g^n) x = x) : g x = x := by
  by_contra h
  let y := g x - x
  have het : ∑ i ∈ Finset.range n, (g^i) y = 0 := by
    simp only [y, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub (fun i => (g^i) x),hx,pow_zero,AlgEquiv.one_apply,sub_self]
  obtain ⟨i,_,hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr (level_ne_zero hn)) (fun i => (g^i) y - y)
  rw [Finset.sum_sub_distrib, het, zero_sub, norm_neg, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, norm_mul, norm_nat_unit p hn, one_mul] at hi
  exact hi.not_gt ((mem_wild_iff p).mp ((wild p).pow_mem hg i) y (sub_ne_zero.mpr h))

lemma wild_period (hg : g ∈ wild p) (x : QL p) : ∃ k : ℕ, (g ^ (p : ℕ)^k) x = x := by
  obtain ⟨d,hd,e⟩ := gal_period _ g x
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p p.2.ne_one
  rw [pow_mul] at e
  exact ⟨k,wild_fix ((wild p).pow_mem hg _) hn e⟩

lemma wild_tendsto (hg : g ∈ wild p) : Tendsto (fun k : ℕ => g ^ (p : ℕ)^k) atTop (𝓝 1) := by
  intro S hS
  obtain ⟨x,hx⟩ := gal_one_test hS
  obtain ⟨k,hk⟩ := wild_period hg x
  change ∀ᶠ m : ℕ in atTop, g ^ (p : ℕ)^m ∈ S
  filter_upwards [eventually_ge_atTop k] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hx _ (by rw [pow_add,pow_mul]; exact gal_pow_all hk _)

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

lemma wild_image_period (ρ : GLoc p →* G) (hc : Continuous ρ) (hg : g ∈ wild p) :
    ∃ k : ℕ, (ρ g) ^ (p : ℕ)^k = 1 := by
  obtain ⟨k,hk⟩ := ((hc.continuousAt.tendsto.comp (wild_tendsto hg)).eventually
    (show ∀ᶠ x in 𝓝 (ρ 1), x = ρ 1 by simp [nhds_discrete])).exists
  exact ⟨k, by simpa using hk⟩

lemma wild_image_pro_p (ρ : GLoc p →* G) (hc : Continuous ρ) :
    IsPGroup p ((wild p).map ρ) := by
  rintro ⟨_,g,hg,rfl⟩
  obtain ⟨k,hk⟩ := wild_image_period ρ hc hg
  exact ⟨k, Subtype.ext hk⟩

def Gentle (t : GLoc p) : Prop :=
  ∀ x : QL p, ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ (t ^ n) x = x

lemma Gentle.hit (hg : Gentle g) {S : Set (GLoc p)} (hS : S ∈ 𝓝 1) :
    ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ g ^ n ∈ S := by
  obtain ⟨x,hx⟩ := gal_one_test hS
  obtain ⟨n,hn,e⟩ := hg x
  exact ⟨n,hn,hx _ e⟩

lemma Gentle.image (hg : Gentle g) (ρ : GLoc p →* G) (hc : Continuous ρ) :
    ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ ρ g ^ n = 1 := by
  obtain ⟨n,hn,e⟩ := hg.hit (S := {h | ρ h = 1}) (hc.continuousAt.preimage_mem_nhds (show {1} ∈ 𝓝 (ρ 1) by simp))
  exact ⟨n,hn, by rw [← map_pow]; exact e⟩

lemma gentle_of_divisible (h : ∀ k : ℕ, ∃ t : GLoc p, t ^ (p : ℕ)^k = g) : Gentle g := by
  intro x
  obtain ⟨H,hH⟩ := gal_small_normal (S := {a : GLoc p | a x = x}) (eventually_eval _ 1 x)
  let Q := GLoc p ⧸ H.toSubgroup
  obtain ⟨k,n,hn,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := Q)).ne' p p.2.ne_one
  obtain ⟨t,rfl⟩ := h k
  refine ⟨n,hn,hH ((QuotientGroup.eq_one_iff (N := H.toSubgroup) _).mp ?_)⟩
  change QuotientGroup.mk' H.toSubgroup _ = 1
  rw [← pow_mul, ← e, map_pow, pow_card_eq_one']

lemma gentle_tide (p : Nat.Primes) :
    ∃ t ∈ inertia p, Gentle t ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1 := by
  let R (k : ℕ) := Set.range fun g : GLoc p => g ^ (p : ℕ)^k
  let T (k) := {g : inertia p | g.val ∈ R k ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = 1}
  have hr (k) : IsClosed (R k) := (isCompact_range (continuous_pow _)).isClosed
  have hc (k) : IsClosed (T k) := by
    unfold T; rw [Set.ofPred_and]
    refine ((hr k).preimage continuous_subtype_val).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq
      (locally_tame p n).continuous continuous_const

  have hne (k) : (T k).Nonempty := by
    have h (n : ℕ) (hn : ¬(p : ℕ) ∣ n) :
        ∃ g ∈ inertia p, g ∈ R k ∧ tame p n g = 1 := by
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime ((p : ℕ)^k)
        ((p.2.coprime_iff_not_dvd.mpr hn).pow_left k)
      obtain ⟨g,hg,he⟩ := tame_onto hn (u⁻¹ : (ZMod n)ˣ)
      refine ⟨g^((p : ℕ)^k), (inertia p).pow_mem hg _, ⟨g,rfl⟩, ?_⟩
      rw [tame_pow hg, he]
      exact u.mul_inv
    obtain ⟨g,hg,hg'⟩ := joint_tame (hr k) (fun _ => 1) (fun _ _ _ _ => map_one _) h
    exact ⟨⟨g,hg⟩,hg'⟩
  have hm (i) : T (i+1) ⊆ T i := by
    rintro t ⟨⟨g,hg⟩,h⟩
    exact ⟨⟨g ^ (p : ℕ), by dsimp only; rw [← pow_mul, ← pow_succ']; exact hg⟩, h⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hm hne (hc 0).isCompact hc
  rw [Set.mem_iInter] at ht
  exact ⟨t,t.2,gentle_of_divisible (fun k => (ht k).1), (ht 0).2⟩
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Steer -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section affine

private lemma prime_fixed {X : Type*} [Finite X] (f : X → X) {q : ℕ} (hq : q.Prime)
    (hp : f^[q] = id) (h : ¬q ∣ Nat.card X) : ∃ x, f x = x := by
  let := Fintype.ofFinite X
  let e : Equiv.Perm X :=
    ⟨f, f^[q-1], fun x => by rw [← iterate_succ_apply, Nat.succ_eq_add_one,Nat.sub_add_cancel hq.one_lt.le,hp]; rfl,
      fun x => by rw [← iterate_succ_apply' f, Nat.succ_eq_add_one,Nat.sub_add_cancel hq.one_lt.le,hp]; rfl⟩
  have hpe : e ^ q ^ 1 = 1 := by
    rw [pow_one]
    ext x
    rw [Equiv.Perm.coe_pow]
    exact congrFun hp x
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.exists_fixed_point_of_prime (by rwa [← Nat.card_eq_fintype_card]) hpe

variable {G : Type*} [Group G]

private lemma stable_card_dvd (S : Set G) (hs : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x * y⁻¹ * z ∈ S) : Nat.card S ∣ Nat.card G := by
  obtain ⟨b,hb⟩ := hs
  let H : Subgroup G :=
    { carrier := {x | x*b ∈ S}
      one_mem' := by simpa
      mul_mem' := by
        intro x y hx hy
        change x * y * b ∈ S
        convert h (x*b) hx b hb (y*b) hy using 1; group
      inv_mem' := by
        intro x hx
        change x⁻¹*b ∈ S
        convert h b hb (x*b) hx b hb using 1; group }

  let e : H ≃ S := (Equiv.mulRight b).subtypeEquiv (fun _ => Iff.rfl)
  rw [← Nat.card_congr e]
  exact H.card_subgroup_dvd_card

theorem coprime_affine_fixed [Finite G] (f : G → G) (n : ℕ)
    (h : ∀ x y z, f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z)
    (hn : 0 < n) (hp : f^[n] = id) (hc : n.Coprime (Nat.card G)) :
    ∃ x, f x = x := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    obtain rfl | h1 := eq_or_ne n 1
    · exact ⟨1, congrFun (by simpa using hp : f = id) 1⟩
    obtain ⟨q,hq,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    rw [Nat.coprime_mul_iff_left] at hc
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hqi (i : ℕ) (x y z) :
        f^[i] (x*y⁻¹*z) = f^[i] x * (f^[i] y)⁻¹ * f^[i] z := by
      induction i with
      | zero => rfl
      | succ i hi => simp only [iterate_succ_apply',hi,h]
    let S := {x | f^[q] x = x}
    have hs : S.Nonempty := ih m (lt_mul_of_one_lt_left hm hq.one_lt)
      _ (hqi q) hm ((iterate_mul f q m).symm.trans hp) hc.2

    have hd := stable_card_dvd S hs (fun x hx y hy z hz => by
      simp [S,hqi,show f^[q] x = x from hx,show f^[q] y = y from hy,
        show f^[q] z = z from hz])
    let k (x : S) : S :=
      ⟨f x, show f^[q] (f x) = f x by
        rw [← iterate_succ_apply, iterate_succ_apply', show f^[q] x = x from x.2]⟩
    have hpk : k^[q] = id := funext fun x => Subtype.ext
      (((show Semiconj Subtype.val k f from fun _ => rfl).iterate_right q x).trans x.2)
    obtain ⟨x,hx⟩ := prime_fixed k hq hpk (fun d => hq.coprime_iff_not_dvd.mp hc.1 (d.trans hd))
    exact ⟨x,congrArg Subtype.val hx⟩

lemma conjugate_coprime (H : Subgroup G) [Finite H] [H.Normal]
    (a b : G) (hd : a/b ∈ H) (n : ℕ) (hn : 0 < n) (ha : a^n = 1) (hb : b^n = 1)
    (hc : n.Coprime (Nat.card H)) : ∃ x ∈ H, x*b*x⁻¹ = a := by
  let f (x : H) : H := ⟨a * x.val * b⁻¹, by
    rw [show a * x.val * b⁻¹ = a/b * (b*x.val*b⁻¹) by rw [div_eq_mul_inv]; group]
    exact H.mul_mem hd ((inferInstance : H.Normal).conj_mem _ x.2 b)⟩

  have hf (x y z : H) : f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z := by
    ext
    dsimp [f]
    group
  have he (x : H) (i : ℕ) : (f^[i] x).val = a^i * x.val * (b^i)⁻¹ := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [iterate_succ_apply']
      change a * (f^[i] x).val * b⁻¹ = _
      rw [hi]
      group
  obtain ⟨x,hx⟩ := coprime_affine_fixed f n hf hn (funext fun x => Subtype.ext (by simp [he,ha,hb])) hc
  have e : a*x.val*b⁻¹ = x.val := congrArg Subtype.val hx
  exact ⟨x,x.2, by rw [← mul_inv_eq_iff_eq_mul.mp e]; group⟩

end affine

variable {p} {a b : GLoc p}

private lemma gentle_close (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p)
    (N : OpenNormalSubgroup (GLoc p)) :
    ∃ x ∈ wild p, (x*b*x⁻¹)/a ∈ N := by
  let ρ := QuotientGroup.mk' N.toSubgroup
  let H := (wild p).map ρ
  have : H.Normal := Subgroup.Normal.map inferInstance ρ (QuotientGroup.mk'_surjective _)
  have hc : Continuous ρ := QuotientGroup.continuous_mk
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (wild_image_pro_p ρ hc)
  obtain ⟨n,hn,hna⟩ := ha.image ρ hc
  obtain ⟨m,hm,hmb⟩ := hb.image ρ hc
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := conjugate_coprime H (ρ a) (ρ b)
    ⟨_,hd,map_div ρ a b⟩ (n*m)
    (Nat.mul_pos (Nat.pos_of_ne_zero (level_ne_zero hn)) (Nat.pos_of_ne_zero (level_ne_zero hm)))
    (by rw [pow_mul,hna,one_pow])
    (by rw [mul_comm,pow_mul,hmb,one_pow]) (by
      show Nat.Coprime (n*m) (Nat.card ((wild p).map ρ))
      rw [hk]
      apply Nat.Coprime.pow_right
      exact (p.2.coprime_iff_not_dvd.mpr (by rwa [p.2.dvd_mul,not_or, and_iff_left hm])).symm)
  refine ⟨x,hx,(QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp ?_⟩
  change ρ _ = 1
  rw [map_div,map_mul,map_mul,map_inv,e,div_eq_mul_inv,mul_inv_cancel]

lemma gentle_conjugate (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p) :
    ∃ x ∈ wild p, x*b*x⁻¹ = a := by
  let S := Set.range fun x : wild p => (x.val*b*x.val⁻¹)/a
  have hc : IsClosed S := (isCompact_range (by fun_prop)).isClosed
  have hone : (1 : GLoc p) ∈ S := by
    by_contra h
    obtain ⟨N,hN⟩ := gal_small_normal (hc.isOpen_compl.mem_nhds h)
    obtain ⟨x,hx,e⟩ := gentle_close ha hb hd N
    exact hN e ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hone
  exact ⟨x,x.2,div_eq_one.mp hx⟩

lemma Gentle.pow (ha : Gentle a) (m : ℕ) : Gentle (a^m) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha x
  exact ⟨n,hn,by rw [pow_right_comm]; exact gal_pow_all e m⟩

lemma Gentle.conj (ha : Gentle a) (f : GLoc p) : Gentle (f*a*f⁻¹) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha (f⁻¹ x)
  exact ⟨n,hn,by rw [conj_pow,AlgEquiv.mul_apply,AlgEquiv.mul_apply,e]; simp⟩

lemma pair_spec (p : Nat.Primes) : PairSpec p (frob p) (tau p) := by
  obtain ⟨t,ht,hg,he⟩ := gentle_tide p
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨x,hx,e⟩ := gentle_conjugate (hg.pow (p : ℕ)) (hg.conj f)
    (div_wild ((inertia p).pow_mem ht _) ((inferInstance : (inertia p).Normal).conj_mem t ht f)
      (fun n _ => by rw [tame_pow ht,hf.tame_conj ht]))
  apply pair_spec_of_exists
  refine ⟨x*f,t,?_,ht,hg,?_,?_⟩
  · apply (air_eq_drift p).mp
    rw [map_mul, (air_eq_one p).mpr (wild_le_inertia p hx),one_mul,(air_eq_drift p).mpr hf]
  · intro n hn y hy
    rw [tame_action ht hn hy,he n hn,
      root_one (via_primitive p (level_ne_zero hn)).pow_eq_one]
  · rw [← e]
    group
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Eddy -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

lemma primitive_dist_le {n : ℕ} (hn : n ≠ 0) {x y : QL p} (hx : IsPrimitiveRoot x n)
    (hy : y ^ n = 1) : ‖y-1‖ ≤ ‖x-1‖ := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i,_,rfl⟩ := hx.eq_pow_of_pow_eq_one hy
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by
    rw [norm_pow, norm_of_root p hn hx.pow_eq_one, one_pow]

open Polynomial

lemma primitive_norm_pow {n : ℕ} (hn : n ≠ 0) {z : QL p}
    (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    ‖z - 1‖ ^ Nat.totient ((p : ℕ)^n) = ‖((p : ℕ) : QL p)‖ := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [← hz.card_primitiveRoots, ← eval_one_cyclotomic_prime_pow k,
      cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod, norm_prod, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro y hy
    rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
    have ne := pow_ne_zero (k+1) p.2.ne_zero
    replace hy := (mem_primitiveRoots (Nat.pos_of_ne_zero ne)).mp hy
    exact le_antisymm (primitive_dist_le p ne hy hz.pow_eq_one)
      (primitive_dist_le p ne hz hy.pow_eq_one)

lemma cycl_onto_mod (n : ℕ) (a : (ZMod ((p : ℕ)^n))ˣ) :
    ∃ g ∈ inertia p,
      PadicInt.toZModPow n (cycl p (loc p g) : ℤ_[p]) = a := by
  obtain rfl | hn := eq_or_ne n 0
  · have : Subsingleton (ZMod ((p : ℕ)^0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Subgroup.one_mem _, Subsingleton.elim ..⟩
  let z := via p (zeta ((p : ℕ)^n))
  have hz : IsPrimitiveRoot z ((p : ℕ)^n) := via_primitive p (pow_ne_zero _ p.2.ne_zero)

  let f (a : (ZMod ((p : ℕ)^n))ˣ) := z ^ a.val.val - 1
  have h (g) (_ : g ∈ inertia p) : ∃ a, f a = g (z-1) := by
    rw [map_sub, map_one, cycl_pow_loc p p g hz.pow_eq_one]
    exact ⟨Units.map (PadicInt.toZModPow n).toMonoidHom (cycl p (loc p g)), rfl⟩
  obtain ⟨g,hg,e⟩ := fills_orbit (primitive_norm_pow p hn hz) f
    (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]) h a
  rw [map_sub, map_one, cycl_pow_loc p p g hz.pow_eq_one] at e
  exact ⟨g,hg,root_injective hz (sub_left_inj.mp e)⟩

lemma cycl_onto_inertia (x : ℤ_[p]ˣ) : ∃ g ∈ inertia p, cycl p (loc p g) = x := by
  let T (n : ℕ) := {g : inertia p |
    PadicInt.toZModPow n (cycl p (loc p g) : ℤ_[p]) = PadicInt.toZModPow n (x : ℤ_[p])}
  have hc (n) : IsClosed (T n) := isClosed_eq ((continuous_toZModPow n).comp
    (Units.continuous_val.comp ((continuous_cycl p).comp ((continuous_loc p).comp continuous_subtype_val))))
    continuous_const
  have hm : Antitone T := by
    intro m n d g (hg : _ = _)
    show _ = _
    rw [← PadicInt.cast_toZModPow m n d,hg,PadicInt.cast_toZModPow m n d]

  have hne (n) : (T n).Nonempty := by
    obtain ⟨g,hg,e⟩ := cycl_onto_mod p n (Units.map (PadicInt.toZModPow n).toMonoidHom x)
    exact ⟨⟨g,hg⟩,e⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hm.directed_ge
    hne (fun i => (hc i).isCompact) hc
  exact ⟨g,g.2, Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp hg))⟩

lemma small_root_p_one {z : QL p} (hz : z ^ (p : ℕ) = 1) : small p z = 1 := by
  apply frobenius_inj (kL p) p
  rw [map_one, frobenius_def, ← small_pow, hz, small_one]

lemma cycl₁_hue {z : QL p} (hz : IsPrimitiveRoot z p) (g : GLoc p) :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p g) : ZMod p) = hue p g (z - 1) := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one p.2.one_lt)
  let a := (cycl₁ p (loc p g) : ZMod p)
  have he : g (z-1) / (z-1) = ∑ i ∈ Finset.range a.val, z^i := by
    rw [div_eq_iff hn, map_sub, map_one, geom_sum_mul, cycl₁_pow_loc p p g hz.pow_eq_one]

  let Z := OL.mk z (norm_of_root p p.2.ne_zero hz.pow_eq_one).le
  have ze : (Z : QL p) = z := OL.coe_mk ..
  have redZ : red p Z = 1 := by rw [← small_coe, ze, small_root_p_one p hz.pow_eq_one]
  rw [hue, he, ← ze]
  simp only [← map_pow, ← map_sum]
  rw [small_coe]
  simp only [map_sum,map_pow,redZ,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [← map_natCast (algebraMap (ZMod p) (kL p)), ZMod.natCast_zmod_val]

lemma cycl₁_wild {g : GLoc p} (hg : g ∈ wild p) : cycl₁ p (loc p g) = 1 := by
  have hz := via_primitive p p.2.ne_zero
  refine Units.ext ((algebraMap (ZMod p) (kL p)).injective ?_)
  rw [Units.val_one,map_one,cycl₁_hue p hz]
  exact wild_iff_hue.mp hg _ (sub_ne_zero.mpr (hz.ne_one p.2.one_lt))

lemma cycl₁_inertia {g : GLoc p} (hg : g ∈ inertia p) :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p g) : ZMod p) =
      small p (via p (zeta ((p : ℕ)-1))) ^ (tame p ((p : ℕ)-1) g).val := by
  have hz := via_primitive p p.2.ne_zero
  have hn : ¬(p : ℕ) ∣ (p : ℕ)-1 := by simpa using tame_degree p (d := 1) one_pos
  rw [cycl₁_hue p hz, hue_formula hg hn (m := 1), zpow_one]

  simpa [Nat.totient_prime p.2] using primitive_norm_pow p (n := 1) one_ne_zero
    (z := via p (zeta p)) (by simpa)

variable {p} {q : Nat.Primes}

lemma other_ndvd (ne : p ≠ q) (n : ℕ) : ¬(q : ℕ) ∣ (p : ℕ)^n :=
  fun hd => ne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp (q.2.dvd_of_dvd_pow hd))).symm)

lemma cycl_unram (ne : p ≠ q) {g : GLoc q} (hg : g ∈ inertia q) : cycl p (loc q g) = 1 := by
  refine Units.ext (cycl_ext p _ 1 fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [map_one, root_one hz]
  apply (via q).injective
  rw [via_loc]
  exact inertia_root q hg (by rw [← map_pow,hz,map_one]) (other_ndvd ne n)

lemma Froben.cycl_action {g : GLoc q} (hg : Froben q g) (ne : p ≠ q) :
    (cycl p (loc q g) : ℤ_[p]) = (q : ℕ) := by
  refine cycl_ext p _ _ fun n => ?_
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  apply (via q).injective
  rw [via_loc,map_natCast,root_nat hz,map_pow]
  exact hg.root_action (by rw [← map_pow,hz,map_one]) (other_ndvd ne n)

lemma cycl₁_unram (ne : p ≠ q) {g : GLoc q} (hg : g ∈ inertia q) : cycl₁ p (loc q g) = 1 := by
  ext
  rw [cycl₁_val, cycl_unram ne hg, Units.val_one, map_one, Units.val_one]

lemma cycl₁_onto_inertia (p : Nat.Primes) (x : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, cycl₁ p (loc p g) = x := by
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective PadicInt.toZMod (x : ZMod p)
  have hu : IsUnit a := by
    by_contra h
    have hz : PadicInt.toZMod a = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact h
    exact x.ne_zero (ha.symm.trans hz)
  obtain ⟨g,hg,he⟩ := cycl_onto_inertia p hu.unit
  exact ⟨g,hg,Units.ext (by rw [cycl₁_val,he]; exact ha)⟩
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Current -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

lemma froben_frob : Froben p (frob p) := (pair_spec p).froben
lemma tau_mem : tau p ∈ inertia p := (pair_spec p).mem
lemma gentle_tau : Gentle (tau p) := (pair_spec p).period
lemma frob_mul_tau : frob p * tau p = tau p ^ (p : ℕ) * frob p := (pair_spec p).comm

lemma tau_root {n : ℕ} (hn : ¬(p : ℕ) ∣ n) {x : QL p} (hx : x^n = (p : ℕ)) :
    tau p x = via p (zeta n) * x := (pair_spec p).root n hn x hx

lemma tame_tau {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : tame p n (tau p) = 1 := by
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  rw [tame_eq_iff (tau_mem p) hn hx, tau_root p hn hx,
    root_one (via_primitive p (level_ne_zero hn)).pow_eq_one]

lemma inertia_generates (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p)))
    (hw : wild p ≤ H) (ht : tau p ∈ H) : inertia p ≤ H :=
  generates_tide (tau_mem p) (fun _ hn => tame_tau p hn) H hc hw ht

lemma gloc_generates (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p)))
    (hw : wild p ≤ H) (ht : tau p ∈ H) (hf : frob p ∈ H) : H = ⊤ :=
  (froben_frob p).generates H hc (inertia_generates p H hc hw ht) hf

lemma small_frob (x : QL p) : small p (frob p x) = small p x ^ (p : ℕ) :=
  (froben_frob p).small_action x

lemma cycl_frob {p q : Nat.Primes} (hne : p ≠ q) :
    (cycl p (loc q (frob q)) : ℤ_[p]) = (q : ℕ) := (froben_frob q).cycl_action hne

lemma cycl₁_frob {p q : Nat.Primes} (hne : p ≠ q) :
    (cycl₁ p (loc q (frob q)) : ZMod p) = (q : ℕ) := by
  rw [cycl₁_val, cycl_frob hne, map_natCast]

lemma cycl₁_tau :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p (tau p)) : ZMod p) =
      small p (via p (zeta ((p : ℕ)-1))) := by
  have hn : ¬(p : ℕ) ∣ (p : ℕ)-1 := by simpa using tame_degree p (d := 1) one_pos
  rw [cycl₁_inertia p (tau_mem p), tame_tau p hn, root_one (primitive_small_zeta hn).pow_eq_one]

lemma primitive_cycl₁_tau :
    IsPrimitiveRoot (cycl₁ p (loc p (tau p)) : ZMod p) ((p : ℕ)-1) := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ (algebraMap (ZMod p) (kL p)).injective
  rw [cycl₁_tau]
  exact primitive_small_zeta (by simpa using tame_degree p (d := 1) one_pos)

lemma cycl₁_tau_level_two :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p (tau p)) : ZMod p) =
      small p (via p (zeta ((p : ℕ)^2-1))) ^ ((p : ℕ)+1) := by
  have he := Nat.sq_sub_sq (p : ℕ) 1
  rw [one_pow] at he
  rw [cycl₁_tau, ← small_pow, ← map_pow, he, zeta_pow (Nat.succ_ne_zero _)]

lemma hue_tau {n : ℕ} (hn : ¬(p : ℕ) ∣ n) {m : ℤ} {x : QL p}
    (hx : ‖x‖^n = ‖((p : ℕ) : QL p)‖ ^ m) :
    hue p (tau p) x = small p (via p (zeta n)) ^ m := by
  rw [hue_formula (tau_mem p) hn hx, tame_tau p hn, root_one (primitive_small_zeta hn).pow_eq_one]
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Wind -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


variable {p q : Primes} {b : Bay p} {V : b.packets} {y : b.sea}

theorem tone_root [Inertia] (V : b.packets) (h : q ≠ p) :
    ∃ θ : QL p, θ ^ (q.val ^ 2 - 1) = 1 ∧ inertiaTone V q = θ + θ⁻¹ := by
  obtain ⟨θ,r,t,_⟩ := (Inertia.laws b.anchor.three_le h _).eigen (V.here q)
  exact ⟨θ,r,t⟩

theorem tone_trace (h : q ≠ p) (e : b.Eigen V y) :
    loc q (tau q) • y + (loc q (tau q))⁻¹ • y = inertiaTone V q • y := by
  have c : chi p (loc q (tau q)) = 1 :=
    congrArg Units.val (cycl_unram h.symm (tau_mem _))
  rw [inertiaTone,← e,Bay.lap_apply,c,one_smul]

private theorem fr_trace (h : q ≠ p) (e : b.Eigen V y) :
    loc q (frob q) • y + q.val • (loc q (frob q))⁻¹ • y =
      (V.here q).tr (frob q) • y := by
  have c : chi p (loc q (frob q)) = q.val := cycl_frob h.symm
  change _ = V.tr (loc q (frob q)) • y
  rw [← e,Bay.lap_apply,c,Nat.cast_smul_eq_nsmul]

variable [Current]

theorem extract (n : y ≠ 0) (e : b.Eigen V y)
    (S : Submodule (QL p) b.sea) (hy : y ∈ S)
    (m : ∀ g : GQ, ∀ x ∈ S, g • x ∈ S) :
    ∃ C : Column b.H V, ∀ v, C.f v ∈ S ∧ b.Eigen V (C.f v) := by
  obtain ⟨f,mem,inj,inter⟩ := Bay.copy (S ⊓ b.deck V)
    (fun g x hx => ⟨m g x hx.1,Bay.Eigen.gq hx.2 g⟩)
    (fun _ hx => hx.2)
    (fun z => n (show y ∈ (⊥ : Submodule (QL p) b.sea) from z ▸ And.intro hy e))
  exact ⟨⟨f,inj,fun g v => (inter g v).symm⟩,mem⟩


variable [Sea]

theorem snow (b : Bay p) (h : q ≠ p) : Snow q b.H :=
  ⟨b.ice h,fun _ => b.flow.alt⟩

theorem keyed (b : Bay p) (h : q ≠ p) : ∃ S : Strings q, Keyed p b.H S := by
  apply (snow b h).keyed (tau_mem _)
  
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]
  exact (primitive_cycl₁_tau q).eq_orderOf.symm



theorem ur (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : Sph q y) : V.Ur q := by
  obtain ⟨C,hC⟩ := extract n e (stableSpace _ _ q ⊤) u
    (fun g _ m => Stable.smul m g)
  exact C.ur (snow b h) fun v => (hC v).1


theorem higher (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    {r : ℕ} (hr : 2 ≤ r) (u : New q r y) : ¬ V.HasInv q := by
  obtain ⟨C,hC⟩ := extract n e (newSpace _ _ q r) u
    (fun g _ m => New.smul m g)
  exact C.high (snow b h) hr fun v => (hC v).1


variable [Inertia]


theorem diamond_sum (h : q ≠ p) (e : b.Eigen V y)
    (s : Stable q (ball q 1) y) (u : hereK q (upper 1) • y = y) :
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y := by
  obtain ⟨_,key⟩ := keyed b h
  obtain ⟨_,r,t⟩ := tone_root V h
  exact key.upper_rule r t (s.sup ((b.centered y).stable_center q)) u (tone_trace h e)


theorem sign (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : New q 1 y) (s : ℤˣ) (w : Wq q 1 • y = -(s : ℤ) • y) :
    V.StSign q s := by
  have two : inertiaTone V q = 2 := by
    have d : jewel q • y = y := u.stable _ (diamond_mem _)
    apply smul_left_injective _ n
    dsimp only
    rw [two_smul,← diamond_sum h e (u.stable.mono (ball_le_flag ..))
      (u.stable _ (upper_mem_flag ..)),d,inv_smul_eq_iff.mpr d.symm]
  let S : Submodule (QL p) b.sea :=
    { carrier := {x | New q 1 x ∧ Wq q 1 • x = -(s : ℤ) • x}
      zero_mem' := ⟨New.zero, by simp⟩
/- -/ add_mem' := fun hx hy => ⟨hx.1.add hy.1, by rw [smul_add,hx.2,hy.2,smul_add]⟩
      smul_mem' := fun a _ hx => ⟨hx.1.smul a, by rw [smul_comm,hx.2,smul_comm]⟩ }
  obtain ⟨C,hC⟩ := extract n e S ⟨u,w⟩ (fun g _ hx =>
    ⟨hx.1.smul g, by rw [smul_comm,hx.2,smul_comm]⟩)
  refine C.stSign h (snow b h) s (fun v => (hC v).1.1) (fun v => ?_) two
    (fun v => fr_trace h (hC v).2)
  rw [(hC v).1.1.up_one,(hC v).1.2,Int.cast_smul_eq_zsmul,neg_smul,neg_neg]

theorem st (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : New q 1 y) : V.St q := by
  have ww : Wq q 1 • Wq q 1 • y = y := by
    rw [u.stable.W_W,pow_one]
    exact b.centered y _ (Zq_mem_center _)
  by_cases w : Wq q 1 • y = y
  · exact ⟨-1, sign h n e u _ (by simpa)⟩
  · exact ⟨1, sign h (sub_ne_zero.mpr w) ((e.ga _).sub e) (u.W.sub u) _
      (by rw [smul_sub,ww]; change _ = (-1 : ℤ) • _; rw [neg_one_smul,neg_sub])⟩

theorem crosswind (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y) :
    Crosswind b q V y :=
  ⟨ur h n e,st h n e,diamond_sum h e⟩



theorem euler : Euler where
  clause {p V x} hy q h := by
    obtain ⟨b,W,y,fit,n,e,val⟩ := Current.plays hy
    have lift r (u : ∀ z, New q r (x z)) : New q r y :=
      Wave.new.mpr fun z => (SymH.new_val ..).mp (by rw [val]; exact u z)
    refine ⟨fun u => ?_,fun u s w => ?_,fun r hr u =>
      mt (fit.hasInv q).mpr (higher h n e hr (lift r u))⟩
    · have sph : Sph q y := Wave.sph.mpr
        (fun z => (SymH.sph_val ..).mp (by rw [val]; exact u z))
      refine ⟨(fit.ur q).mp (ur h n e sph),fun z => ?_⟩
      rw [← val,← SymH.val_Hec,← Wave.hec_apply,e.frob h sph,fit.trFr]
      rw [show ink p (V.trFr q) • y = V.trFr q • y from Wave.ink_smul .., ← map_smul]
      rfl
    · obtain ⟨profile,t⟩ := sign h n e (lift 1 u) s
        (Wave.ext fun z => SymH.ext (by
          rw [Wave.ga_apply,Wave.zsmul_apply,SymH.val_shift,map_zsmul,val,w]))
      refine ⟨(fit.hasInv q).mp ((Inertia.laws b.anchor.three_le h _).two_inv _ profile),?_⟩
      apply ink_injective p
      rw [← fit.trFr,map_mul,map_intCast,map_add,map_natCast,map_one]
      exact t

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Deck -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys


variable {p q : Primes}


structure Harp where
  L : Level
  slots : Finset Primes
  principal : ∀ q ∈ slots, L q = pool q 1

namespace Harp
variable (A : Harp)

def openL : Level := fun q => if q ∈ A.slots then ⊤ else A.L q

theorem le_openL : A.L ≤ A.openL := by intro q; unfold openL; split <;> simp

theorem calm_openL (h : Calm p A.L) (d : p ∉ A.slots) : Calm p A.openL := by
  refine ⟨⟨h.good.mono A.le_openL,h.central.mono A.le_openL⟩,fun q => ?_⟩
  rcases eq_or_ne q p with rfl | e
  · simpa [openL,d] using h.neat q
  rw [Level.neat_ne e]
  exact le_top

theorem conjugate {j} (hj : j ∈ A.openL.ka) (q) {k} (hk : k ∈ A.L q) :
    (j q)⁻¹ * k * (j q) ∈ A.L q := by
  by_cases d : q ∈ A.slots
  · rw [A.principal q d] at hk ⊢
    exact (pool_normal q).conj_mem' k hk _
  · have z : j q ∈ A.L q := by
      simpa [openL,d] using (Level.mem_ka ..).mp hj q
    exact mul_mem (mul_mem (inv_mem z) hk) z

def kernel : Subgroup A.openL.ka := A.L.ka.subgroupOf _


def π (q : Primes) : A.openL.ka →* G q where
  toFun j := red q (j.val q)
  map_one' := map_one _
  map_mul' _ _ := map_mul ..


def hush (q : Primes) : KA →* KA where
  toFun a l := if l = q then 1 else a l
  map_one' := by funext l; split <;> rfl
  map_mul' _ _ := by funext l; by_cases h : l = q <;> simp [h]

theorem hush_here (q) (a) : hush q a q = 1 := ite_eq_left rfl
theorem hush_away {l q} (d : l ≠ q) (a) : hush q a l = a l := ite_eq_right d

theorem hush_mem {L : Level} {a} (h : a ∈ L.ka) (q) : hush q a ∈ L.ka := by
  rw [Level.mem_ka] at *
  intro l
  rcases eq_or_ne l q with rfl | d
  · rw [hush_here]; exact one_mem _
  · rw [hush_away d]; exact h l

theorem factor (q) (a : KA) : hush q a * KA.single q (a q) = a := by
  funext l
  rcases eq_or_ne l q with rfl | d
  · simp [hush_here]
  · simp [hush_away d,d]

theorem hush_comm (q) (a) (g) : Commute (ig (hush q a)) (hereK q g) := by
  apply commute_hereG
  simp only [evG_ig,hush_here,map_one]
  exact Commute.one_left _

def quiet (q : Primes) : A.openL.ka →* A.openL.ka :=
  ((hush q).comp A.openL.ka.subtype).codRestrict _ (fun j => hush_mem j.prop q)


def lift (q : A.slots) (g : G q) : A.openL.ka :=
  ⟨KA.single q (rises g),by rw [Level.single_mem_ka]; simp [openL,q.prop]⟩

theorem quiet_lift (q : A.slots) (g : G q) : A.quiet q (A.lift q g) = 1 := by
  apply Subtype.ext
  change hush q (KA.single q (rises g)) = (1 : KA)
  funext l
  rcases eq_or_ne l q.val with rfl | d
  · exact hush_here ..
  · simp [hush_away d,d]

theorem π_lift (q : A.slots) (g : G q) : A.π q (A.lift q g) = g := by
  change red q (KA.single q (rises g) q) = g
  simp

theorem π_lift_ne {q l : A.slots} (d : q ≠ l) (g : G l) :
    A.π q (A.lift l g) = 1 := by
  change red q (KA.single l (rises g) q) = 1
  simp [show q.val ≠ l.val by exact fun e => d (Subtype.ext e)]

variable (R X : Type) [CommRing R] [AddCommGroup X] [Module R X]
    [DistribMulAction GA X] [SMulCommClass GA R X]

abbrev space := fixedSpace R X A.L

theorem stage (q : A.slots) : Principal q (A.space R X) :=
  .quarter (A.principal _ q.prop)



def deck : Representation R A.openL.ka (A.space R X) where
  toFun j := (DistribSMul.toLinearMap R X (ig j.val)).restrict
    (fun _ h => Fixed.shift_ig h _ (fun q _ hk => A.conjugate j.prop q hk))
  map_one' := by
    ext x
    change ig 1 • x.val = x.val
    rw [map_one,one_smul]
  map_mul' i j := by
    ext x
    change ig (i.val * j.val) • x.val = ig i.val • ig j.val • x.val
    rw [map_mul,mul_smul]

theorem val_deck (j x) :
    (A.deck R X j x).val = ig j.val • x.val := rfl

theorem deck_lift (q : A.slots) (g : G q) :
    A.deck R X (A.lift q g) = (A.stage R X q).rep g := by
  ext x
  rw [val_deck,lift,Principal.val_rep,loud]
  simp

section Slot
variable [AdSmooth X]

theorem deck_kernel (j) (h : j ∈ A.kernel) : A.deck R X j = 1 := by
  ext x
  exact Fixed.eq_ig x.prop h

def port (q : A.slots) : Slot A.kernel (A.deck R X) q where
  r := (A.stage R X q).rep
  π := A.π q
  rest := (A.deck R X).comp (A.quiet q)
  factor j := by
    ext x
    change ig j.val • x.val = ig (hush q j.val) •
      ((A.stage R X q).rep (red q (j.val q)) x).val
    rw [Principal.at_rep,← mul_smul,← ig_single,← map_mul,factor]
  commute j g := by
    unfold Commute SemiconjBy
    ext x
    change ig (hush q j.val) • hereK q (rises g) • x.val =
      hereK q (rises g) • ig (hush q j.val) • x.val
    rw [← mul_smul,(hush_comm ..).eq,mul_smul]
  central j hj := by
    have k : j.val q ∈ pool q 1 :=
      A.principal _ q.prop ▸ (Level.mem_ka A.L _).mp hj q
    obtain ⟨t,e⟩ := red_pool k
    exact ⟨t,e.symm⟩
  fixed j hj := A.deck_kernel R X (A.quiet q j) (hush_mem (L := A.L) hj q)
  full g := by
    refine ⟨_, A.π_lift q g, ?_⟩
    rw [MonoidHom.comp_apply,quiet_lift,map_one]

end Slot

variable {R}


def chordSpace (c : ∀ q : A.slots, G q → R) : Submodule R X :=
  A.space R X ⊓ ⨅ q, tuned X (c q)

variable {X}

theorem chord_le (c : ∀ q : A.slots, G q → R) :
    A.chordSpace X c ≤ A.space R X := inf_le_left

theorem mem_chord {c : ∀ q : A.slots, G q → R} {x : X} :
    x ∈ A.chordSpace X c ↔ x ∈ A.space R X ∧ ∀ q, x ∈ tuned X (c q) := by
  rw [chordSpace,Submodule.mem_inf,Submodule.mem_iInf]

theorem mem_chord_iff {c : ∀ q : A.slots, G q → R} {x : A.space R X} :
    x.val ∈ A.chordSpace X c ↔
      ∀ q, x ∈ choir (A.stage R X q).rep (c q) := by
  rw [mem_chord,and_iff_right x.prop]
  exact forall_congr' fun q => (A.stage R X q).tuned_iff x

theorem chord_map {c : ∀ q : A.slots, G q → R} (f : End R X)
    (e : ∀ (g : GA) x, f (g • x) = g • f x)
    {x : X} (hx : x ∈ A.chordSpace X c) :
    f x ∈ A.chordSpace X c := by
  rw [mem_chord] at hx ⊢
  exact ⟨Fixed.map hx.1 f e,fun q => tuned_map f e (hx.2 q)⟩


variable (R X)


def Pure : Prop := ∀ (q : A.slots) (x : A.space R X),
  Flat (A.stage R X q).rep x → x = 0

variable {R X}

theorem pure_of (h : ∀ (q : A.slots) (x : X), Fixed (A.L.set q (evenPool q)) x → x = 0) :
    A.Pure R X := fun q x f => Subtype.ext (h q _ (Fixed.set x.prop
      (((A.stage R X q).flat x).mp f)))

theorem chord_divides [AdSmooth X]
    (pure' : A.Pure R X) (split : SplitDeck A.kernel (A.deck R X))
    (unit : ∀ q : A.slots, IsUnit (q.val.val : R))
    {c : ∀ q : A.slots, G q → R} (e : ∀ q, Echo (c q))
    (p : R) (divides : ∀ x ∈ A.space R X, ∃ y ∈ A.space R X, p • y = x)
    (x) (hx : x ∈ A.chordSpace X c) :
    ∃ y ∈ A.chordSpace X c, p • y = x := by
  obtain ⟨f,hf,r⟩ := joint_projection (A.port R X) split
    (fun q l d g => ⟨A.lift l g,A.π_lift_ne d g,A.deck_lift R X l g⟩)
    unit pure' e
  obtain ⟨y,hy,rfl⟩ := divides x (A.chord_le c hx)
  let z : A.space R X := ⟨y,hy⟩
  have k := r (p • z) (A.mem_chord_iff.mp hx)
  rw [map_smul] at k
  exact ⟨(f z).val,A.mem_chord_iff.mpr (hf z),congrArg Subtype.val k⟩

end Harp
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

