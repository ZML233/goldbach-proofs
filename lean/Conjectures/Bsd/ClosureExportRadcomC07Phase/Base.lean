import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomZFacts2
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Profile
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Box
import Conjectures.Bsd.ClosureExportRadcomCatDiagram
import Conjectures.Bsd.ClosureExportRadcomCatDiagramOps

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet
open Set
open scoped Sheet

namespace Conjectures.Bsd.SeedC07

/-- Restriction family enhanced with phase masks on the slots (generic projectors). -/
structure PhaseRF (W : Coh) (P : GoodSet) (G : QGroup) where
  fam : W.C.RF
  proj : Box → ℝ → Set (Z G) → W.G.Arr
  intensity : SeedC08.Intensity G
  proj_on (B w m) :
    Sheet.Arr.On (proj B w m) (W.η.ob (fam.S B w)) (W.η.ob (fam.S B w))

namespace PhaseRF
variable {W : Coh} {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

theorem src_proj (B w m) : (F.proj B w m).src = W.η.ob (F.fam.S B w) := (F.proj_on ..).1

theorem tgt_proj (B w m) : (F.proj B w m).tgt = W.η.ob (F.fam.S B w) := (F.proj_on ..).2

/-- Base phase-mask axioms: unit, complement, intersection, length, and
compatibility with slot restriction and radial arrows. -/
structure Base : Prop where
  ρ_pos : 0 < F.fam.ρ
  proj_univ (B w) : F.proj B w univ = (W.η.ob (F.fam.S B w)).id
  proj_compl (B w) {m} (hm : MeasurableSet m) :
    F.proj B w mᶜ = (W.η.ob (F.fam.S B w)).id - F.proj B w m
  proj_inter (B w) {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    F.proj B w (m ∩ n) = Sheet.Arr.comp (F.proj B w m) (F.proj B w n)
  len_proj (B w) {m} (hm : MeasurableSet m) :
    len (F.proj B w m) = F.fam.ρ * F.intensity.m (B.profile.piece m)
  proj_res (B A w) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.proj A w m) (W.η.arr (F.fam.res B A w)) =
      Sheet.Arr.comp (W.η.arr (F.fam.res B A w)) (F.proj B w m)
  proj_rad (B p u v) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.proj B v m) (W.η.arr ((F.fam.slot B).rad p u v)) =
      Sheet.Arr.comp (W.η.arr ((F.fam.slot B).rad p u v)) (F.proj B u m)

/-- RF morphism respecting phase masks. -/
structure IsHom (H : PhaseRF W P G) (f : SlotV → W.C.Arr) : Prop where
  fam : F.fam.IsHom H.fam f
  proj (B w) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (H.proj B w m) (W.η.arr (f (.slot B w))) =
      Sheet.Arr.comp (W.η.arr (f (.slot B w))) (F.proj B w m)

end PhaseRF

end Conjectures.Bsd.SeedC07
