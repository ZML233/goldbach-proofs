import Conjectures.Cuts.Refute226942a27fae45fecd9017a3.Cover
noncomputable section
namespace AimBound
open Equiv
variable {A B : Type} [Mul A] [One A] [Laws A] [Mul B] [One B] [Laws B]

/-- An embedding of the translated permutation group transports commutation
of point stabilizers. Conjugating by a left translation moves the fixed point. -/
theorem moveBase (e : B ≃ A) (ha : AbelianInn A)
    (hl : ∀ x : B, e.permCongrHom (l x) ∈ Mlt A)
    (hr : ∀ x : B, e.permCongrHom (r x) ∈ Mlt A) : AbelianInn B := by
  let D := e.permCongrHom
  have hsub : Mlt B ≤ (Mlt A).comap D.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro g (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact hl x
    · exact hr x
  let k := l (e 1)
  have hk : k ∈ Mlt A := lmem _
  have h1 : k 1 = e 1 := mulO _
  have stable (g : Inn B) : k⁻¹ * D g.val * k ∈ Inn A := by
    refine ⟨(Mlt A).mul_mem ((Mlt A).mul_mem ((Mlt A).inv_mem hk) (hsub g.property.1)) hk,?_⟩
    have hg : g.val 1 = 1 := g.property.2
    change (k⁻¹ * D g.val * k) 1 = 1
    rw [Perm.mul_apply,h1,Perm.mul_apply,Perm.inv_eq_iff_eq,h1]
    change e (g.val (e.symm (e 1))) = e 1
    rw [e.symm_apply_apply,hg]
  intro u v
  have h := congrArg (fun s : Inn A => s.val) (ha ⟨_,stable u⟩ ⟨_,stable v⟩)
  change k⁻¹ * D u.val * k * (k⁻¹ * D v.val * k) =
      k⁻¹ * D v.val * k * (k⁻¹ * D u.val * k) at h
  simp only [mul_assoc, mul_inv_cancel_left] at h
  apply Subtype.ext
  change u.val * v.val = v.val * u.val
  apply D.injective
  rw [map_mul,map_mul]
  apply mul_right_cancel (b := k)
  rw [mul_assoc,mul_assoc]
  exact mul_left_cancel h

/-- The principal isotope with identity u*v. -/
structure Twist {A : Type} (u v : A) where
  val : A

namespace Twist
variable {u v : A}
def forget (u v : A) : Twist u v ≃ A :=
  ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance mul : Mul (Twist u v) where
  mul x y := ⟨s x.val v * b u y.val⟩
instance one : One (Twist u v) where
  one := ⟨u*v⟩

instance laws : Laws (Twist u v) where
  laws := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x
      apply (forget u v).injective
      change s (u*v) v * b u x.val = x.val
      rw [sMul,mulB]
    · intro x
      apply (forget u v).injective
      change s x.val v * b u (u*v) = x.val
      rw [bMul,mulS]
    · intro x
      exact ((forget u v).trans ((l u).symm.trans
        ((l (s x.val v)).trans (forget u v).symm))).bijective
    · intro x
      exact ((forget u v).trans ((r v).symm.trans
        ((r (b u x.val)).trans (forget u v).symm))).bijective

theorem abelian (u v : A) (ha : AbelianInn A) : AbelianInn (Twist u v) := by
  apply moveBase (forget u v) ha
  · intro x
    have eq : (forget u v).permCongrHom (l x) = l (s x.val v) * (l u)⁻¹ :=
      Equiv.Perm.ext (fun _ => rfl)
    rw [eq]
    exact (Mlt A).mul_mem (lmem (s x.val v)) ((Mlt A).inv_mem (lmem u))
  · intro x
    have eq : (forget u v).permCongrHom (r x) = r (b u x.val) * (r v)⁻¹ :=
      Equiv.Perm.ext (fun _ => rfl)
    rw [eq]
    exact (Mlt A).mul_mem (rmem (b u x.val)) ((Mlt A).inv_mem (rmem v))

end Twist
end AimBound
