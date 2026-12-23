import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.ClosureC08OrbitTr : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A : W.C.Ob} {x : Conjectures.Bsd.SeedC07.Z G → W.G.Cut} {z u : Conjectures.Bsd.SeedC07.Z G}, Φ.Orbit A x → Φ.tr A (x z) u = x (z * u)) := by
  intro W G Φ inst A x z u hx
  have uniq : ∀ x y, Φ.Orbit A x → Φ.Orbit A y → x 1 = y 1 → x = y := by
    intro x y hx hy he
    have left : ∀ z, x z ≤ y z := by
      intro z
      apply inf_eq_left.mp
      apply eq_of_len_eq inf_le_left
      calc
        len (x z ⊓ y z) = len (x 1 ⊓ y 1) := inst.length (inst.inf hx hy) z
        _ = len (x 1) := by rw [he, inf_idem]
        _ = len (x z) := (inst.length hx z).symm
    funext z
    exact eq_of_len_eq (left z) ((inst.length hx z).trans (by rw [he, inst.length hy z]))
  have ex : ∃ y, Φ.Orbit A y ∧ y 1 = x z := ⟨_, inst.shift hx z, by simp⟩
  have H : Φ.Orbit A (Φ.tr A (x z)) ∧ Φ.tr A (x z) 1 = x z :=
    Classical.epsilon_spec ex
  exact congrFun (uniq _ _ H.1 (inst.shift hx z) (by rw [H.2, mul_one])) u
