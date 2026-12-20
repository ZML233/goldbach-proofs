import Conjectures.Erdos.P114.M3176
import Conjectures.Erdos.P114.M4199
import Conjectures.Erdos.P114.M4200
import Conjectures.Erdos.P114.M4201
import Conjectures.Erdos.P114.M4202
import Conjectures.Erdos.P114.M4203
import Conjectures.Erdos.P114.M4204
noncomputable section
open Polynomial
open EHP.Certificates.SexticProjectedPhase
namespace EHP
theorem sextic_affine_deficit_of_large_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : 3/5 ≤ ‖p.coeff 3‖)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u :=
  sextic_high_third_of_phase_covers F000_200.cover F200_350.cover F350_475.cover
    F475_575.cover F575_675.cover F675_750.cover p hp hd hc fourth third w u hu
end EHP
