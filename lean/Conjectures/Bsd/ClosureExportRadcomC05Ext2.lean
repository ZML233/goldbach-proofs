import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC05Ext
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureExportRadcomC10C13b

/-
BSD desk C05 extension 2 export: the remaining C05/Perm vocabulary over
C10C13b (PermObj, event, Shift, dispersion, pooledWidth, StackHelpers) and
C05Ext (PermCharge, Stack.diagSign/diagInd):
  * PermObj.GoodWidth  (positivity, Simple P.F, InCap bound, dispersion and width bounds)
  * PermObj.GoodSep    (GoodWidth + Shift bound)
  * HasPerm            (asymptotic existence of a good separating permutation object)
  * HasPerm.MapService (transport of HasPerm across a length-preserving map)
  * PermService        (class: a separating category yields HasPerm)
Dependencies: 5c (Coh.Core/Here), 5d (ShaFiniteness.Simple + evalBase), C05Ext,
C10C13b, C06Ext3, C06Ext8 (Cat.Length.MapDefs: Preserves/LengthPreserving; needed
only for HasPerm.MapService), C03ext family (InCap/anchor/pair, Sheet.Stack...).
Carrier: parity_add_left / parity_add_right (C05/Perm/Dispersion.lean:36-42)
inlined Mathlib-only (finite sum over ZMod 2 bits).
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators

namespace Conjectures.Bsd.SeedC10C13b

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC05
open Conjectures.Bsd.SeedC10C13

namespace PermObj

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*} {I : Type*} [Finite ι]
variable (P : PermObj C ι I)

variable [Fintype I] [DecidableEq I]

/-- Energy input conditions. -/
structure GoodWidth (K γ : ℝ) (n : ℕ) : Prop where
  pos : 0 < P.X.total.rk
  simple : Simple P.F
  bound : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) P.F
  dispersion_le : P.dispersion ≤ K ^ 2 * P.X.total.rk
  width_ge : γ * n * P.X.total.rk ≤ P.pooledWidth n

/-- Adds Shift bound, needed before recording. -/
structure GoodSep (K γ : ℝ) (n : ℕ) : Prop extends P.GoodWidth K γ n where
  shift : P.Shift (K * Real.sqrt n / Real.sqrt (Fintype.card I))

end PermObj

/-- Separation output for all sufficiently large n. -/
def HasPerm (C : Sheet) [C.Length] [C.Complete] : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (R : ℕ) (_ : 2 ≤ R) (ι : Type) (_ : Fintype ι) (P : PermObj C ι (Fin R)),
      P.GoodSep K γ n ∧ ∀ s, 0 < (P.X.part s).rk

/-- Transport of HasPerm across a length-preserving map. -/
class HasPerm.MapService : Prop where
  transfer {C D : Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving] :
    HasPerm C → HasPerm D

/-- A separating category yields HasPerm. -/
class PermService : Prop where
  hasPerm {C : Sheet} [C.Length] [C.Complete] [C.Linear ℚ] {D₀ : ℕ → ℕ} :
    Conjectures.Bsd.SeedC02.Sep.CatSep D₀ C → HasPerm C

end Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd

/-- Carrier: parity of a sum of left bit tests splits (source
`PermCharge.parity_add_left` / `parity_add_right`, C05/Perm/Dispersion.lean). -/
theorem ClosureExportRadcomC05Ext2 {I : Type*} [Fintype I] (π : Equiv.Perm I)
    (u v w : I → ZMod 2) :
    (∑ i, (u i + v i) * w (π i)) = (∑ i, u i * w (π i)) + (∑ i, v i * w (π i)) ∧
    (∑ i, u i * (v (π i) + w (π i))) = (∑ i, u i * v (π i)) + (∑ i, u i * w (π i)) := by
  constructor
  · simp [add_mul, Finset.sum_add_distrib]
  · simp [mul_add, Finset.sum_add_distrib]

end Conjectures.Bsd
