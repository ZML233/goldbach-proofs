import Conjectures.Erdos.P114.M4268
import Conjectures.Erdos.P114.M4011
import Conjectures.Erdos.P114.M4269
noncomputable section
open Polynomial
open EHP.Certificates.SepticFineStrips
namespace EHP
theorem septic_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) :=
  septic_comparison_of_fine_strips SmallTop.heights SmallTop.cover
    LargeTop.heights LargeTop.cover p hp hd
end EHP
