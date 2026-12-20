import Conjectures.MathEncyclopedia.TransGammaReciprocal.Beta
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part095Systems

-- SPDX-License-Identifier: Apache-2.0
/-!
# The punctured Fermat curve

We localize the line at X(1-Xⁿ), then apply the Kummer construction
`EtRoot` to 1-Xⁿ. Only the two coordinates will be needed later.
-/

noncomputable section
namespace GammaReciprocal
open OAI.NumberTheory.Transcendence Curves

abbrev Points (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ] :=
  Sol (algebraMap k ℂ) A

structure Model (n : ℕ) (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ] where
  x : A
  y : A
  ux : IsUnit x
  uy : IsUnit y
  eq : x^n + y^n = 1
  lift {F : Type} [Field F] (ι : k →+* F) (z w : F) :
    z ≠ 0 → w ≠ 0 → z^n + w^n = 1 → ∃ p : Sol ι A, p x = z ∧ p y = w
  ext {p q : Points k A} : p x = q x → p y = q y → p = q
  cont (f : unitInterval → Points k A) :
    Continuous (fun t => f t x) → Continuous (fun t => f t y) → Continuous f

variable {n : ℕ} {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ]

namespace Model
variable (m : Model n k A)

def swap : Model n k A where
  x := m.y
  y := m.x
  ux := m.uy
  uy := m.ux
  eq := (add_comm ..).trans m.eq
  lift ι z w hz hw h := by
    obtain ⟨p,hp,hq⟩ := m.lift ι w z hw hz ((add_comm ..).trans h)
    exact ⟨p,hq,hp⟩
  ext hx hy := m.ext hy hx
  cont f hx hy := m.cont f hy hx

lemma nx (p : Points k A) : p m.x ≠ 0 := (m.ux.map p).ne_zero

lemma ny (p : Points k A) : p m.y ≠ 0 := (m.uy.map p).ne_zero

lemma sum (p : Points k A) : p m.x ^ n + p m.y ^ n = 1 := by
  rw [← map_pow, ← map_pow, ← map_add, m.eq, map_one]

lemma sub (p : Points k A) : 1 - p m.x ^ n = p m.y ^ n :=
  sub_eq_of_eq_add' (m.sum p).symm

end Model

open Polynomial

private lemma line_cont {L : Line k} (f : unitInterval → Points k L.R)
    (h : Continuous (fun t => f t L.t)) : Continuous f := by
  apply (Sol.awayHomeo L.R L.d).isEmbedding.continuous_iff.mpr
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (Sol.polynomialHomeo (algebraMap k ℂ)).isEmbedding.continuous_iff.mpr h

private lemma et_cont {L : Line k} (P : EtRoot L.R) (f : unitInterval → Points k
    (Cover.ofRing L P.Alg))
    (hx : Continuous (fun t => f t (Cover.ofRing L P.Alg).t))
    (hy : Continuous (fun t => f t P.root)) : Continuous f := by
  let B := Cover.ofRing L P.Alg
  have hc : Continuous (fun t => B.res (f t)) := line_cont _ hx
  refine (Sol.continuous_iff _).mpr fun a => ?_
  let g (t : unitInterval) : P.Alg →+* ℂ := (f t).toRingHom
  change P.Alg at a
  change Continuous (fun t => g t a)
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add]; exact hu.add hv
    | monomial i c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X,
        AdjoinRoot.mk_C]
      exact ((Sol.continuous_apply c).comp hc).mul (hy.pow i)

set_option maxHeartbeats 800000 in
theorem model_exists (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (hn : 0 < n) :
    ∃ (L : Line k) (B : Cover L), Nonempty (Model n k B) := by
  have hpoly : (1 : k[X]) - X^n ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ← sub_ne_zero]
    simpa using X_pow_sub_C_ne_zero hn (1:k)
  let L : Line k := ⟨X * (1-X^n), mul_ne_zero X_ne_zero hpoly⟩
  have hu : IsUnit (L.t * (1-L.t^n)) := by
    have h := L.d_unit
    change IsUnit (algebraMap k[X] L.R (X * (1-X^n))) at h
    rwa [map_mul, map_sub, map_one, map_pow] at h
  obtain ⟨hu₁,hu₂⟩ := (Commute.all _ _).isUnit_mul_iff.mp hu
  have hnu : IsUnit (n : L.R) := by
    rw [← map_natCast (algebraMap k L.R)]
    exact (Nat.cast_ne_zero.mpr hn.ne' : (n:k) ≠ 0).isUnit.map _
  let P : EtRoot L.R := ⟨n, hn.ne', 1-L.t^n, hu₂, hnu⟩
  let B := Cover.ofRing L P.Alg
  let y : B := P.root
  have hy : y ^ n = algebraMap L.R B (1-L.t^n) := P.root_pow
  refine ⟨L,B,⟨⟨B.t,y,hu₁.map (algebraMap L.R B),?_,?_,?_,?_,et_cont P⟩⟩⟩
  · rw [← isUnit_pow_iff hn.ne', hy]
    exact hu₂.map _
  · rw [hy, map_sub, map_one, map_pow]
    change B.t ^ n + (1 - B.t ^ n) = 1
    ring
  · intro F _ ι z w hz hw h
    have hd : IsUnit (L.d.eval₂ ι z) := by
      change IsUnit (eval₂ ι z (X * (1-X^n)))
      rw [eval₂_mul, eval₂_X, eval₂_sub, eval₂_one, eval₂_pow, eval₂_X,
        sub_eq_of_eq_add' h.symm]
      exact (mul_ne_zero hz (pow_ne_zero _ hw)).isUnit
    let s := L.eval ι z hd
    have ht : s L.t = z := L.eval_t ..
    have he : w^P.n = s.toRingHom P.t := by
      change w^n = s (1-L.t^n)
      rw [map_sub, map_one, map_pow, ht]
      exact (sub_eq_of_eq_add' h.symm).symm
    let q := P.lift s.toRingHom w he
    refine ⟨⟨q.toRingHom, ?_⟩,(q.commutes L.t).trans ht,P.lift_root _ _ he⟩
    intro a
    rw [IsScalarTower.algebraMap_apply k L.R B]
    exact (q.commutes _).trans (s.commutes a)
  · intro p q hx hy'
    have he : B.res p = B.res q := L.sol_ext hx
    have h : p.toRingHom = q.toRingHom :=
      AdjoinRoot.ringHom_ext (p := P.poly)
        (RingHom.ext (fun r => DFunLike.congr_fun he r)) hy'
    have H := DFunLike.congr_fun h
    exact Sol.ext H

end GammaReciprocal
