import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/API.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace
namespace PlaceTransport

noncomputable section
variable {K F : Type*} [Field K] [Field F] (e : K ≃+* F)

def push : Place K → Place F
  | .arch σ => .arch (σ.comp e.symm.toRingHom)
  | .fin ⟨p,v⟩ => .fin ⟨p, v.comp e.symm.toRingHom⟩

lemma back (v : Place K) : push e.symm (push e v) = v := by
  rcases v with σ | ⟨p,v⟩
  · change Place.arch _ = _
    congr 1
    ext x
    simp
  · simp only [push]
    congr 2
    ext x
    simp

def places : Place K ≃ Place F where
  toFun := push e
  invFun := push e.symm
  left_inv := back e
  right_inv := back e.symm

lemma abs_apply (v : Place K) (x : F) :
    (places e v).abs x = v.abs (e.symm x) := by
  rcases v with σ | ⟨p,v⟩ <;> rfl

end
end PlaceTransport

open Conjectures.Bsd.SeedPlace
namespace PlaceTransport

noncomputable section
variable {K F : Type*} [Field K] [Field F] (e : K ≃+* F)

def pull (a : Divisor F) : Divisor K where
  val v := a (places e v)
  cofinite := (places e).injective.tendsto_cofinite.eventually a.cofinite
  consistent := by
    intro v w hvw
    exact a.consistent (AbsoluteValue.ext (fun x => by rw [abs_apply, abs_apply, hvw]))
  realized := by
    rintro ⟨p,v⟩
    obtain ⟨x,hx⟩ := a.realized ⟨p, v.comp e.symm.toRingHom⟩
    exact ⟨e.symm x,hx⟩

variable [NumberField K] [NumberField F]

lemma degree (a : Divisor F) : (pull e a).deg = a.deg := by
  change (∑ᶠ v, a.val (places e v)) / (Module.finrank ℚ K : ℝ) = _
  rw [finsum_comp_equiv, e.toRatAlgEquiv.toLinearEquiv.finrank_eq]
  rfl

include e in
lemma cost : adelicCost K = adelicCost F := by
  unfold adelicCost rdLog
  rw [e.toRatAlgEquiv.toLinearEquiv.finrank_eq, NumberField.discr_eq_discr_of_ringEquiv K e]

end
end PlaceTransport


theorem Conjectures.Goldbach.BsdClosurePlaceDivisorSmall : (by classical exact ∀ {F : Type*} [Field F] [NumberField F] [Conjectures.Bsd.SeedPlace.PlaceAPI] (a : Conjectures.Bsd.SeedPlace.Divisor F), Conjectures.Bsd.SeedPlace.adelicCost F ≤ Conjectures.Bsd.SeedPlace.Divisor.deg a → ∃ x ≠ 0, ∀ v : Conjectures.Bsd.SeedPlace.Place F, (Conjectures.Bsd.SeedPlace.Place.abs v) x ≤ Real.exp (a v)) := by
  intro F _ _ hV a ha
  letI : Small.{0} F := small_of_injective (Module.finBasis ℚ F).equivFun.injective
  let K := Shrink.{0} F
  let e : K ≃+* F := Shrink.ringEquiv F
  letI : CharZero K := ⟨fun m n h => Nat.cast_injective (R:=F) (by simpa using congrArg e h)⟩
  letI : FiniteDimensional ℚ K := e.symm.toRatAlgEquiv.toLinearEquiv.finiteDimensional
  letI : NumberField K := NumberField.mk
  have hdeg : adelicCost K ≤ (PlaceTransport.pull e a).deg := by
    rw [PlaceTransport.degree, PlaceTransport.cost e]
    exact ha
  obtain ⟨x,hx,hy⟩ := PlaceAPI.approx (PlaceTransport.pull e a) hdeg (fun _ => 0)
    (Filter.Eventually.of_forall (fun _ => rfl)) (fun _ => rfl)
  refine ⟨e x, (map_ne_zero_iff e e.injective).mpr hx, ?_⟩
  intro v
  obtain ⟨w,rfl⟩ := (PlaceTransport.places e).surjective v
  rw [PlaceTransport.abs_apply, e.symm_apply_apply]
  exact (sub_zero x) ▸ (hy w)
