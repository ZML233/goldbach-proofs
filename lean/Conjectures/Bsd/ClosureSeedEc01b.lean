import Mathlib

noncomputable section

namespace Conjectures.Bsd.SeedEC

structure Curve where
  a : ℤ
  b : ℤ
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

namespace Curve

def aux : Curve := ⟨-1, 0, by decide⟩

variable (E : Curve)

def integral : WeierstrassCurve ℤ := ⟨0, 0, 0, E.a, E.b⟩

def weier (R : Type*) [CommRing R] : WeierstrassCurve R :=
  E.integral.map (Int.castRingHom R)

class Smooth (R : Type*) [CommRing R] : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  discr : IsUnit ((↑(4 * E.a ^ 3 + 27 * E.b ^ 2 : ℤ) : R))

theorem integral_delta :
    E.integral.Δ = -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) := by
  simp [integral, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

variable {R S : Type*} [CommRing R] [CommRing S]
variable {F : Type*} [Field F]

def Point (E : Curve) (F : Type*) [Field F] := (E.weier F).toAffine.Point

instance (E : Curve) (F : Type*) [Field F] : AddCommGroup (E.Point F) := by
  classical
  exact inferInstanceAs (AddCommGroup (E.weier F).toAffine.Point)

def pointEquiv (E : Curve) (F : Type*) [Field F] [d : DecidableEq F] :
    E.Point F ≃+ (E.weier F).toAffine.Point where
  toFun P := P
  invFun P := P
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := by
    obtain rfl : d = Classical.typeDecidableEq F := Subsingleton.elim _ _
    exact fun _ _ => rfl

end Curve

end Conjectures.Bsd.SeedEC

namespace Conjectures.Bsd

theorem ClosureSeedEc01b : (by
  classical
  exact
    ∀ (a b : ℤ) (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S),
      IsUnit (2 : R) → IsUnit (3 : R) →
      IsUnit ((↑(4 * a ^ 3 + 27 * b ^ 2 : ℤ) : R)) →
      IsUnit (2 : S) ∧ IsUnit (3 : S) ∧
        IsUnit ((↑(4 * a ^ 3 + 27 * b ^ 2 : ℤ) : S))) := by
  intro a b R S _ _ f h2 h3 hd
  refine ⟨by simpa only [map_ofNat] using h2.map f, by simpa only [map_ofNat] using h3.map f, ?_⟩
  simpa only [map_intCast] using hd.map f

end Conjectures.Bsd
