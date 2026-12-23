import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.ClosureC08OrbitUnique : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A : W.C.Ob} {x y : Conjectures.Bsd.SeedC07.Z G → W.G.Cut}, Φ.Orbit A x → Φ.Orbit A y → x 1 = y 1 → x = y) := by
  intro W G Φ basic A x y hx hy h
  funext z
  have hm := basic.length (basic.inf hx hy) z
  have ex := basic.length hx z
  have ey := basic.length hy z
  have mx : len (x z ⊓ y z) = len (x z) := by
    change len (x z ⊓ y z) = len (x 1 ⊓ y 1) at hm
    simpa only [ex, h, inf_idem] using hm
  have my : len (x z ⊓ y z) = len (y z) := mx.trans (ex.trans ((congrArg len h).trans ey.symm))
  exact (eq_of_len_eq inf_le_left mx).symm.trans (eq_of_len_eq inf_le_right my)
