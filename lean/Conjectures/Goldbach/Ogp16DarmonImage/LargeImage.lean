import Conjectures.Goldbach.Ogp16DarmonImage.PlanePoints
import Conjectures.Goldbach.Ogp16DarmonImage.ImageGeom

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc

/-- A single threshold works for every residue field quotient and every full order
    that is the geometric endomorphism ring under the specified action. -/
theorem from_wild (wild : WildLaw) : ImageInput := by
  intro L _ _ _ d
  obtain ⟨N₁, index⟩ := RM.input L d
  obtain ⟨N₂, stat⟩ := static_bound L
  obtain ⟨N₃, dyn⟩ := column_bound L d 12
  refine ⟨max 5 (max N₁ (max N₂ N₃)), ?_⟩
  intro K _ _ _ degree A dim R full f e act p hp big k _ _ _ π onto
  let : Fact p.Prime := ⟨hp⟩
  have card : Fintype.card A.PeriodIndex = 2 * finrank ℚ L := by simp [dim, two_mul]
  have ord := index K degree A dim R full ⟨e⟩ p hp (by omega)
  have D := stat e card (p := p) (by omega) ord π onto
  have cols := dyn K degree A dim R full e p (by omega)
  obtain ⟨G,⟨c⟩,contains⟩ := plane wild full act (by omega : 5 < p) D cols
  exact transfer_plane act c contains

theorem of_group (wild : WildLaw) : ImageTarget := image_of_input (from_wild wild)

end Large
end
