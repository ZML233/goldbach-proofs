import Conjectures.TriangleLogSaving.Jg01.FourCheck
import Conjectures.TriangleLogSaving.Jg01.FourTransfer
namespace Conjectures.TriangleLogSaving.Jg01Four
open Jg01Data
theorem four_point :
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    let K := G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)
    (K.card < 2 ↔ ({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160}) ∧
    (K.card < 2 → K = {{56,100,110,159,174}}) := transfer allChecked
end Conjectures.TriangleLogSaving.Jg01Four
