import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase.Base

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet
open Set

namespace Conjectures.Bsd.SeedC07

/-- Phase relabeling preserving time. -/
structure Relabel (G H : QGroup) where
  toFun : Z G → Z H
  measurable : Measurable toFun
  time (z) : (toFun z).t = z.t

variable {G H : QGroup}

instance : CoeFun (Relabel G H) (fun _ => Z G → Z H) := ⟨Relabel.toFun⟩

theorem Relabel.ext {r s : Relabel G H} (h : ∀ z, r z = s z) : r = s := by
  cases r; cases s
  congr
  exact funext h

@[simp] theorem Relabel.time_apply (r : Relabel G H) (z : Z G) :
    (r z).t = z.t := r.time z

theorem measurable_prod {G : QGroup} :
    Measurable (fun x : Z G × ℝ => (x.1.t, x.2)) :=
  (Z.measurable_t.comp measurable_fst).prodMk measurable_snd

end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07

namespace Intensity

variable {G H : QGroup}

/-- Phase relabeling of an intensity (source C07/D/Ops.lean:31-36). -/
def relabel (i : Intensity G) (r : Relabel G H) : Intensity H where
  μ := i.μ.map (Prod.map r id)
  marginal := by
    rw [Measure.map_map measurable_prod (r.measurable.prodMap measurable_id)]
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, Relabel.time_apply, id_eq]
    exact i.marginal

end Intensity

end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.SeedC07
namespace PhaseRF

variable {W : Coh} {P : GoodSet} {G H : QGroup}

/-- Phase relabeling of a phase RF (source C07/D/Ops.lean). -/
def relabel (F : PhaseRF W P G) (r : Relabel G H) : PhaseRF W P H where
  fam := F.fam
  proj B w m := F.proj B w (r ⁻¹' m)
  intensity := SeedC08.Intensity.relabel F.intensity r
  proj_on B w m := F.proj_on B w (r ⁻¹' m)

end PhaseRF
end Conjectures.Bsd.SeedC07
