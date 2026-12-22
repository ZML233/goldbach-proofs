import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Core
import Conjectures.Goldbach.FareyHyperbolaRectangles
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem analytic (ε : ℝ) (he : 0 < ε) : ∃ C, 0 < C ∧ Estimate ε C := by
  obtain ⟨C,hC,raw⟩ := HD8006.spectral_error ε he
  refine ⟨C,hC,?_⟩
  intro Q c hQ hc
  let _ : NeZero Q := ⟨hQ.ne'⟩
  refine ⟨?_,fun a b => HD8006.full_rectangle c a b hc⟩
  intro n a b hn
  have h := raw Q c hc (a:ℤ) 0 (Icc a b).card (Icc 0 n).card
    (by rw [Nat.card_Icc];omega)
  rw [← Int.natCast_zero, HD8006.rect_erase c 0 n a b hc] at h
  exact h

end
end Rhe
