import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDefs

noncomputable section
namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k] {p : ℕ}


def redHom (p : ℕ) (e : R ≃+* RM.End j) : R →+* Matrix κ κ (ZMod p) :=
  (Int.castRingHom (ZMod p)).mapMatrix.comp ((RM.End j).subtype.comp e.toRingHom)

lemma red_mul (p : ℕ) (e : R ≃+* RM.End j) (r t : R) :
    redMat p e (r * t) = redMat p e r * redMat p e t :=
  map_mul (redHom p e) r t

lemma red_comm (p : ℕ) (e : R ≃+* RM.End j) (r t : R) :
    redMat p e r * redMat p e t = redMat p e t * redMat p e r := by
  rw [← red_mul, mul_comm r t, red_mul]

lemma red_one (p : ℕ) (e : R ≃+* RM.End j) :
    redMat p e 1 = 1 := map_one (redHom p e)

lemma red_sub (p : ℕ) (e : R ≃+* RM.End j) (r t : R) :
    redMat p e (r - t) = redMat p e r - redMat p e t :=
  map_sub (redHom p e) r t

variable {e : R ≃+* RM.End j} {π : RingOfIntegers L →+* k}

lemma red_stable (a : R) {x : κ → ZMod p} (hx : x ∈ fiber p e π) :
    redMat p e a *ᵥ x ∈ fiber p e π := by
  intro r hr
  rw [mulVec_mulVec, red_comm, ← mulVec_mulVec, hx r hr, Matrix.mulVec_zero]

lemma red_congr {a b : R} (he : π a.val = π b.val)
    {x : κ → ZMod p} (hx : x ∈ fiber p e π) :
    redMat p e a *ᵥ x = redMat p e b *ᵥ x := by
  have h := hx (a - b) (by change π (a.val - b.val) = 0; rw [map_sub, he, sub_self])
  rwa [red_sub, Matrix.sub_mulVec, sub_eq_zero] at h

lemma red_fix {a : R} (ha : π a.val = 1) {x : κ → ZMod p} (hx : x ∈ fiber p e π) :
    redMat p e a *ᵥ x = x := by
  have hr : π a.val = π (1 : R).val := by rw [ha, Subring.coe_one, map_one]
  rw [red_congr hr hx, red_one, one_mulVec]

theorem red_full (hs : Function.Surjective (fun r : R => π r.val))
    {δ : R} (hδ : π δ.val = 1) (lands : ∀ x, redMat p e δ *ᵥ x ∈ fiber p e π)
    (z : R) (hz : ∀ x, redMat p e z *ᵥ x ∈ fiber p e π) (hne : redMat p e z ≠ 0) :
    π z.val ≠ 0 ∧ ∀ y ∈ fiber p e π, ∃ x, redMat p e z *ᵥ x = y := by
  have hn : π z.val ≠ 0 := by
    intro h
    apply hne
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← red_fix hδ (hz x), mulVec_mulVec, red_comm, ← mulVec_mulVec, (lands x) z h,
      zero_mulVec]
  refine ⟨hn, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := hs (π z.val)⁻¹
  change π a.val = (π z.val)⁻¹ at ha
  refine ⟨redMat p e a *ᵥ y, ?_⟩
  rw [mulVec_mulVec, ← red_mul]
  exact red_fix (by rw [Subring.coe_mul, map_mul, ha, mul_inv_cancel₀ hn]) hy

namespace Residual

def onFiber (p : ℕ) (e : R ≃+* RM.End j) (π : RingOfIntegers L →+* k) :
    R →+* Module.End (ZMod p) (fiber p e π) where
  toFun r := ((redMat p e r).mulVecLin).restrict (fun _ hx => red_stable r hx)
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change redHom p e 0 *ᵥ x.val = 0
    rw [map_zero, zero_mulVec]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change redHom p e (a + b) *ᵥ x.val = redHom p e a *ᵥ x.val + redHom p e b *ᵥ x.val
    rw [map_add, add_mulVec]
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change redMat p e 1 *ᵥ x.val = x.val
    rw [red_one, one_mulVec]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change redMat p e (a * b) *ᵥ x.val = redMat p e a *ᵥ (redMat p e b *ᵥ x.val)
    rw [red_mul, mulVec_mulVec]

lemma factor_action (p : ℕ) (e : R ≃+* RM.End j)
    (hs : Function.Surjective (fun r : R => π r.val)) :
    ∃ ρ : k →+* Module.End (ZMod p) (fiber p e π), ∀ r : R, ρ (π r.val) = onFiber p e π r := by
  choose s h using hs
  let f := onFiber p e π
  have eq (x : R) : f (s (π x.val)) = f x := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (red_congr (h (π x.val)) u.property)
  let ρ : k →+* Module.End (ZMod p) (fiber p e π) :=
    { toFun := fun c => f (s c)
      map_zero' := by simpa only [Subring.coe_zero, map_zero] using eq 0
      map_one' := by simpa only [Subring.coe_one, map_one] using eq 1
      map_add' := by
        intro a b
        simpa only [Subring.coe_add, map_add, h] using eq (s a + s b)
      map_mul' := by
        intro a b
        simpa only [Subring.coe_mul, map_mul, h] using eq (s a * s b) }
  exact ⟨ρ, eq⟩

end Residual
end Large
end
