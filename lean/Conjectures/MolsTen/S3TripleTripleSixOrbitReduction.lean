import Mathlib
import Conjectures.MolsTen.S3FullParatopyInvariance
import Conjectures.MolsTen.S3TripleTripleForcedFarAndArms
import Conjectures.MolsTen.S3TripleTripleStabilizerNormalization

/-! ## The 36-element stabiliser of the triple-triple anchor table

Each element is a full paratopy `(σ, π, τB, τC, sw)` mapping the nine anchors to themselves with
their prescribed cyclic values (found by exhaustive search over line permutations of the seven
active lines, axis permutations and small-symbol relabellings). -/

private def tBf : Fin 36 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![3, 1, 2, 0, 5, 4, 6, 7, 8, 9],
    ![3, 1, 2, 6, 4, 5, 0, 7, 8, 9],
    ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9],
    ![3, 4, 2, 6, 5, 1, 0, 7, 8, 9],
    ![3, 5, 2, 0, 4, 1, 6, 7, 8, 9],
    ![3, 5, 2, 6, 1, 4, 0, 7, 8, 9],
    ![6, 1, 2, 0, 4, 5, 3, 7, 8, 9],
    ![6, 1, 2, 3, 5, 4, 0, 7, 8, 9],
    ![6, 4, 2, 0, 5, 1, 3, 7, 8, 9],
    ![6, 4, 2, 3, 1, 5, 0, 7, 8, 9],
    ![6, 5, 2, 0, 1, 4, 3, 7, 8, 9],
    ![6, 5, 2, 3, 4, 1, 0, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![2, 1, 3, 0, 5, 4, 6, 7, 8, 9],
    ![2, 1, 3, 6, 4, 5, 0, 7, 8, 9],
    ![2, 1, 6, 0, 4, 5, 3, 7, 8, 9],
    ![2, 1, 6, 3, 5, 4, 0, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![2, 4, 3, 0, 1, 5, 6, 7, 8, 9],
    ![2, 4, 3, 6, 5, 1, 0, 7, 8, 9],
    ![2, 4, 6, 0, 5, 1, 3, 7, 8, 9],
    ![2, 4, 6, 3, 1, 5, 0, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9],
    ![2, 5, 3, 0, 4, 1, 6, 7, 8, 9],
    ![2, 5, 3, 6, 1, 4, 0, 7, 8, 9],
    ![2, 5, 6, 0, 1, 4, 3, 7, 8, 9],
    ![2, 5, 6, 3, 4, 1, 0, 7, 8, 9]]

private def tBi : Fin 36 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![3, 1, 2, 0, 5, 4, 6, 7, 8, 9],
    ![6, 1, 2, 0, 4, 5, 3, 7, 8, 9],
    ![3, 4, 2, 0, 1, 5, 6, 7, 8, 9],
    ![6, 5, 2, 0, 1, 4, 3, 7, 8, 9],
    ![3, 5, 2, 0, 4, 1, 6, 7, 8, 9],
    ![6, 4, 2, 0, 5, 1, 3, 7, 8, 9],
    ![3, 1, 2, 6, 4, 5, 0, 7, 8, 9],
    ![6, 1, 2, 3, 5, 4, 0, 7, 8, 9],
    ![3, 5, 2, 6, 1, 4, 0, 7, 8, 9],
    ![6, 4, 2, 3, 1, 5, 0, 7, 8, 9],
    ![3, 4, 2, 6, 5, 1, 0, 7, 8, 9],
    ![6, 5, 2, 3, 4, 1, 0, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![3, 1, 0, 2, 5, 4, 6, 7, 8, 9],
    ![6, 1, 0, 2, 4, 5, 3, 7, 8, 9],
    ![3, 1, 0, 6, 4, 5, 2, 7, 8, 9],
    ![6, 1, 0, 3, 5, 4, 2, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![3, 4, 0, 2, 1, 5, 6, 7, 8, 9],
    ![6, 5, 0, 2, 1, 4, 3, 7, 8, 9],
    ![3, 5, 0, 6, 1, 4, 2, 7, 8, 9],
    ![6, 4, 0, 3, 1, 5, 2, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9],
    ![3, 5, 0, 2, 4, 1, 6, 7, 8, 9],
    ![6, 4, 0, 2, 5, 1, 3, 7, 8, 9],
    ![3, 4, 0, 6, 5, 1, 2, 7, 8, 9],
    ![6, 5, 0, 3, 4, 1, 2, 7, 8, 9]]

private def tCf : Fin 36 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 4, 6, 2, 5, 1, 3, 7, 8, 9],
    ![0, 4, 6, 3, 1, 5, 2, 7, 8, 9],
    ![0, 5, 3, 6, 1, 4, 2, 7, 8, 9],
    ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9],
    ![0, 1, 6, 3, 5, 4, 2, 7, 8, 9],
    ![0, 1, 6, 2, 4, 5, 3, 7, 8, 9],
    ![0, 4, 3, 2, 1, 5, 6, 7, 8, 9],
    ![0, 4, 3, 6, 5, 1, 2, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 1, 3, 6, 4, 5, 2, 7, 8, 9],
    ![0, 1, 3, 2, 5, 4, 6, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 5, 6, 2, 1, 4, 3, 7, 8, 9],
    ![0, 5, 6, 3, 4, 1, 2, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![6, 1, 0, 3, 5, 4, 2, 7, 8, 9],
    ![6, 1, 0, 2, 4, 5, 3, 7, 8, 9],
    ![3, 1, 0, 6, 4, 5, 2, 7, 8, 9],
    ![3, 1, 0, 2, 5, 4, 6, 7, 8, 9],
    ![6, 4, 0, 2, 5, 1, 3, 7, 8, 9],
    ![6, 4, 0, 3, 1, 5, 2, 7, 8, 9],
    ![3, 4, 0, 2, 1, 5, 6, 7, 8, 9],
    ![3, 4, 0, 6, 5, 1, 2, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![3, 5, 0, 6, 1, 4, 2, 7, 8, 9],
    ![3, 5, 0, 2, 4, 1, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![6, 5, 0, 2, 1, 4, 3, 7, 8, 9],
    ![6, 5, 0, 3, 4, 1, 2, 7, 8, 9]]

private def tCi : Fin 36 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 5, 3, 6, 1, 4, 2, 7, 8, 9],
    ![0, 4, 6, 3, 1, 5, 2, 7, 8, 9],
    ![0, 4, 6, 2, 5, 1, 3, 7, 8, 9],
    ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9],
    ![0, 1, 6, 3, 5, 4, 2, 7, 8, 9],
    ![0, 1, 3, 6, 4, 5, 2, 7, 8, 9],
    ![0, 4, 3, 2, 1, 5, 6, 7, 8, 9],
    ![0, 5, 6, 2, 1, 4, 3, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 1, 6, 2, 4, 5, 3, 7, 8, 9],
    ![0, 1, 3, 2, 5, 4, 6, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 4, 3, 6, 5, 1, 2, 7, 8, 9],
    ![0, 5, 6, 3, 4, 1, 2, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![2, 1, 6, 3, 5, 4, 0, 7, 8, 9],
    ![2, 1, 3, 6, 4, 5, 0, 7, 8, 9],
    ![2, 1, 6, 0, 4, 5, 3, 7, 8, 9],
    ![2, 1, 3, 0, 5, 4, 6, 7, 8, 9],
    ![2, 5, 3, 6, 1, 4, 0, 7, 8, 9],
    ![2, 4, 6, 3, 1, 5, 0, 7, 8, 9],
    ![2, 4, 3, 0, 1, 5, 6, 7, 8, 9],
    ![2, 5, 6, 0, 1, 4, 3, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![2, 4, 6, 0, 5, 1, 3, 7, 8, 9],
    ![2, 5, 3, 0, 4, 1, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 4, 3, 6, 5, 1, 0, 7, 8, 9],
    ![2, 5, 6, 3, 4, 1, 0, 7, 8, 9]]

private def sgf : Fin 36 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![0, 2, 1],
    ![2, 0, 1],
    ![2, 1, 0],
    ![1, 2, 0],
    ![1, 0, 2],
    ![1, 0, 2],
    ![1, 2, 0],
    ![0, 2, 1],
    ![0, 1, 2],
    ![2, 1, 0],
    ![2, 0, 1],
    ![2, 0, 1],
    ![2, 1, 0],
    ![1, 2, 0],
    ![1, 0, 2],
    ![0, 1, 2],
    ![0, 2, 1],
    ![0, 2, 1],
    ![0, 1, 2],
    ![1, 2, 0],
    ![1, 0, 2],
    ![2, 1, 0],
    ![2, 0, 1],
    ![2, 1, 0],
    ![2, 0, 1],
    ![0, 1, 2],
    ![0, 2, 1],
    ![1, 0, 2],
    ![1, 2, 0],
    ![1, 0, 2],
    ![1, 2, 0],
    ![2, 0, 1],
    ![2, 1, 0],
    ![0, 2, 1],
    ![0, 1, 2]]

private def sgi : Fin 36 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![0, 2, 1],
    ![1, 2, 0],
    ![2, 1, 0],
    ![2, 0, 1],
    ![1, 0, 2],
    ![1, 0, 2],
    ![2, 0, 1],
    ![0, 2, 1],
    ![0, 1, 2],
    ![2, 1, 0],
    ![1, 2, 0],
    ![1, 2, 0],
    ![2, 1, 0],
    ![2, 0, 1],
    ![1, 0, 2],
    ![0, 1, 2],
    ![0, 2, 1],
    ![0, 2, 1],
    ![0, 1, 2],
    ![2, 0, 1],
    ![1, 0, 2],
    ![2, 1, 0],
    ![1, 2, 0],
    ![2, 1, 0],
    ![1, 2, 0],
    ![0, 1, 2],
    ![0, 2, 1],
    ![1, 0, 2],
    ![2, 0, 1],
    ![1, 0, 2],
    ![2, 0, 1],
    ![1, 2, 0],
    ![2, 1, 0],
    ![0, 2, 1],
    ![0, 1, 2]]

private def pif : Fin 36 → Fin 3 → Fin 10 → Fin 10 :=
  ![
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]]]

private def pii : Fin 36 → Fin 3 → Fin 10 → Fin 10 :=
  ![
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]]]

private def swv : Fin 36 → Bool :=
  ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]

private def imgK : Fin 36 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![0, 1, 2, 7, 8, 6, 5, 3, 4],
    ![0, 5, 7, 2, 4, 6, 1, 3, 8],
    ![0, 5, 7, 3, 8, 1, 6, 2, 4],
    ![0, 6, 3, 7, 4, 1, 5, 2, 8],
    ![0, 6, 3, 2, 8, 5, 1, 7, 4],
    ![4, 1, 7, 3, 0, 6, 5, 2, 8],
    ![4, 1, 7, 2, 8, 5, 6, 3, 0],
    ![4, 5, 3, 2, 0, 1, 6, 7, 8],
    ![4, 5, 3, 7, 8, 6, 1, 2, 0],
    ![4, 6, 2, 7, 0, 5, 1, 3, 8],
    ![4, 6, 2, 3, 8, 1, 5, 7, 0],
    ![8, 1, 3, 7, 0, 5, 6, 2, 4],
    ![8, 1, 3, 2, 4, 6, 5, 7, 0],
    ![8, 5, 2, 3, 0, 6, 1, 7, 4],
    ![8, 5, 2, 7, 4, 1, 6, 3, 0],
    ![8, 6, 7, 2, 0, 1, 5, 3, 4],
    ![8, 6, 7, 3, 4, 5, 1, 2, 0],
    ![2, 1, 0, 4, 3, 5, 6, 8, 7],
    ![2, 1, 0, 8, 7, 6, 5, 4, 3],
    ![7, 1, 4, 0, 3, 6, 5, 8, 2],
    ![7, 1, 4, 8, 2, 5, 6, 0, 3],
    ![3, 1, 8, 0, 7, 5, 6, 4, 2],
    ![3, 1, 8, 4, 2, 6, 5, 0, 7],
    ![7, 5, 0, 4, 2, 6, 1, 8, 3],
    ![7, 5, 0, 8, 3, 1, 6, 4, 2],
    ![3, 5, 4, 0, 2, 1, 6, 8, 7],
    ![3, 5, 4, 8, 7, 6, 1, 0, 2],
    ![2, 5, 8, 0, 3, 6, 1, 4, 7],
    ![2, 5, 8, 4, 7, 1, 6, 0, 3],
    ![3, 6, 0, 4, 7, 1, 5, 8, 2],
    ![3, 6, 0, 8, 2, 5, 1, 4, 7],
    ![2, 6, 4, 0, 7, 5, 1, 8, 3],
    ![2, 6, 4, 8, 3, 1, 5, 0, 7],
    ![7, 6, 8, 0, 2, 1, 5, 4, 3],
    ![7, 6, 8, 4, 3, 5, 1, 0, 2]]

private def s3Anc : Fin 9 → Fin 10 × Fin 10 :=
  ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]

private def s3Tab (x : Fin 9) : Fin 3 → Fin 10 :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def coordK (k : Fin 36) (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  if swv k then (tBf k p.2, tCf k p.1) else (tBf k p.1, tCf k p.2)

private theorem tB_l : ∀ k x, tBi k (tBf k x) = x := by decide
private theorem tB_r : ∀ k x, tBf k (tBi k x) = x := by decide
private theorem tC_l : ∀ k x, tCi k (tCf k x) = x := by decide
private theorem tC_r : ∀ k x, tCf k (tCi k x) = x := by decide
private theorem sg_l : ∀ k x, sgi k (sgf k x) = x := by decide
private theorem sg_r : ∀ k x, sgf k (sgi k x) = x := by decide
private theorem pi_l : ∀ k a x, pii k a (pif k a x) = x := by decide
private theorem pi_r : ∀ k a x, pif k a (pii k a x) = x := by decide

private def tB (k : Fin 36) : Equiv.Perm (Fin 10) := ⟨tBf k, tBi k, tB_l k, tB_r k⟩
private def tC (k : Fin 36) : Equiv.Perm (Fin 10) := ⟨tCf k, tCi k, tC_l k, tC_r k⟩
private def sg (k : Fin 36) : Equiv.Perm (Fin 3) := ⟨sgf k, sgi k, sg_l k, sg_r k⟩
private def pi (k : Fin 36) (a : Fin 3) : Equiv.Perm (Fin 10) :=
  ⟨pif k a, pii k a, pi_l k a, pi_r k a⟩

private theorem anchor_img : ∀ k x, coordK k (s3Anc x) = s3Anc (imgK k x) := by decide

private theorem table_img : ∀ k x a, pif k a (s3Tab (imgK k x) (sgf k a)) = s3Tab x a := by
  decide

private theorem pi_small : ∀ k a v, ((pif k a v).val < 3 ↔ v.val < 3) := by decide

/-! ## Boolean core: the six orbits as a function of nineteen far-bits -/

private def orbCore (f14 f15 f41 f45 f51 f54 f12 f42 f56 f43 f46 f53 f52 f13 f31 f34 f01 f64 f04 : Bool) : Bool :=
  ((!f14 && !f15 && !f41 && !f45 && !f51 && !f54 && !f12 && ((!f42 && f56) || (!f43 && !f56) || (!f46 && !f53))) || (f14 && !f15 && !f41 && !f45 && !f51 && !f54 && !f52) || (f14 && f15 && !f41 && !f45 && !f51 && !f54 && !f42) || ((f14 && !f15 && f41 && !f45 && !f51 && !f54 && !f52 && (f12 || (!f42 && (f13 || !f46)))) || (f14 && !f15 && !f41 && f45 && !f51 && !f54 && !f52)) || ((f14 && f15 && f41 && !f45 && !f51 && !f54 && !f52) || (f14 && f15 && !f41 && f45 && !f51 && !f54 && !f52) || (f14 && !f15 && !f41 && f45 && f51 && !f54 && f12 && (f42 || (f43 && f56) || (f46 && f53)))) || ((f14 && f15 && f41 && f45 && !f51 && !f54 && !f52 && (f31 || (!f34 && (f01 || !f64)))) || (f14 && f15 && f41 && !f45 && f51 && !f54 && f42) || (f14 && f15 && f41 && !f45 && !f51 && f54 && f42) || (f14 && f15 && f41 && f45 && f51 && !f54 && f52 && (f04 || f34)) || (f14 && f15 && f41 && f45 && f51 && f54)))

private def look (x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 : Bool)
    (p : Fin 10 × Fin 10) : Bool :=
    if p = (1,2) then x12 else
    if p = (1,3) then x13 else
    if p = (1,4) then x14 else
    if p = (1,5) then x15 else
    if p = (1,6) then x16 else
    if p = (4,1) then x41 else
    if p = (4,2) then x42 else
    if p = (4,3) then x43 else
    if p = (4,5) then x45 else
    if p = (4,6) then x46 else
    if p = (5,1) then x51 else
    if p = (5,2) then x52 else
    if p = (5,3) then x53 else
    if p = (5,4) then x54 else
    if p = (5,6) then x56 else
    if p = (0,1) then x01 else
    if p = (3,1) then x31 else
    if p = (6,1) then x61 else
    if p = (0,4) then x04 else
    if p = (3,4) then x34 else
    if p = (6,4) then x64 else
    if p = (0,5) then x05 else
    if p = (3,5) then x35 else
    if p = (6,5) then x65 else
    false

private def orbK (k : Fin 36) (x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 : Bool) : Bool :=
  orbCore (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (1,4))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (1,5))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (4,1))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (4,5))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (5,1))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (5,4))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (1,2))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (4,2))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (5,6))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (4,3))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (4,6))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (5,3))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (5,2))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (1,3))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (3,1))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (3,4))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (0,1))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (6,4))) (look x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 (coordK k (0,4)))

private def orbAll (x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 : Bool) : Bool :=
    orbCore x14 x15 x41 x45 x51 x54 x12 x42 x56 x43 x46 x53 x52 x13 x31 x34 x01 x64 x04 ||
    (orbCore x15 x14 x51 x54 x41 x45 x12 x52 x43 x56 x53 x46 x42 x16 x61 x65 x01 x35 x05 ||
    (orbCore x45 x41 x54 x51 x14 x15 x46 x56 x13 x52 x53 x12 x16 x42 x34 x35 x04 x65 x05 ||
    (orbCore x41 x45 x14 x15 x54 x51 x46 x16 x52 x13 x12 x53 x56 x43 x64 x61 x04 x31 x01 ||
    (orbCore x51 x54 x15 x14 x45 x41 x53 x13 x42 x16 x12 x46 x43 x56 x35 x31 x05 x61 x01 ||
    (orbCore x54 x51 x45 x41 x15 x14 x53 x43 x16 x42 x46 x12 x13 x52 x65 x64 x05 x34 x04 ||
    (orbCore x15 x14 x51 x54 x41 x45 x16 x56 x42 x53 x52 x43 x46 x13 x01 x05 x31 x65 x35 ||
    (orbCore x14 x15 x41 x45 x51 x54 x16 x46 x53 x42 x43 x52 x56 x12 x61 x64 x31 x04 x34 ||
    (orbCore x41 x45 x14 x15 x54 x51 x43 x13 x56 x12 x16 x52 x53 x42 x04 x01 x34 x61 x31 ||
    (orbCore x45 x41 x54 x51 x14 x15 x43 x53 x12 x56 x52 x16 x13 x46 x64 x65 x34 x05 x35 ||
    (orbCore x54 x51 x45 x41 x15 x14 x52 x42 x13 x46 x43 x16 x12 x56 x05 x04 x35 x64 x34 ||
    (orbCore x51 x54 x15 x14 x45 x41 x52 x12 x46 x13 x16 x43 x42 x53 x65 x61 x35 x01 x31 ||
    (orbCore x14 x15 x41 x45 x51 x54 x13 x43 x52 x46 x42 x56 x53 x16 x01 x04 x61 x34 x64 ||
    (orbCore x15 x14 x51 x54 x41 x45 x13 x53 x46 x52 x56 x42 x43 x12 x31 x35 x61 x05 x65 ||
    (orbCore x45 x41 x54 x51 x14 x15 x42 x52 x16 x53 x56 x13 x12 x43 x04 x05 x64 x35 x65 ||
    (orbCore x41 x45 x14 x15 x54 x51 x42 x12 x53 x16 x13 x56 x52 x46 x34 x31 x64 x01 x61 ||
    (orbCore x51 x54 x15 x14 x45 x41 x56 x16 x43 x12 x13 x42 x46 x52 x05 x01 x65 x31 x61 ||
    (orbCore x54 x51 x45 x41 x15 x14 x56 x46 x12 x43 x42 x13 x16 x53 x35 x34 x65 x04 x64 ||
    (orbCore x41 x51 x14 x54 x15 x45 x01 x04 x65 x34 x64 x35 x05 x31 x13 x43 x12 x46 x42 ||
    (orbCore x51 x41 x15 x45 x14 x54 x01 x05 x34 x65 x35 x64 x04 x61 x16 x56 x12 x53 x52 ||
    (orbCore x51 x41 x15 x45 x14 x54 x31 x35 x64 x05 x65 x04 x34 x01 x13 x53 x16 x52 x56 ||
    (orbCore x41 x51 x14 x54 x15 x45 x31 x34 x05 x64 x04 x65 x35 x61 x12 x42 x16 x43 x46 ||
    (orbCore x41 x51 x14 x54 x15 x45 x61 x64 x35 x04 x34 x05 x65 x01 x16 x46 x13 x42 x43 ||
    (orbCore x51 x41 x15 x45 x14 x54 x61 x65 x04 x35 x05 x34 x64 x31 x12 x52 x13 x56 x53 ||
    (orbCore x54 x14 x45 x15 x41 x51 x04 x05 x61 x35 x65 x31 x01 x34 x42 x52 x46 x53 x56 ||
    (orbCore x14 x54 x41 x51 x45 x15 x04 x01 x35 x61 x31 x65 x05 x64 x43 x13 x46 x12 x16 ||
    (orbCore x14 x54 x41 x51 x45 x15 x34 x31 x65 x01 x61 x05 x35 x04 x42 x12 x43 x16 x13 ||
    (orbCore x54 x14 x45 x15 x41 x51 x34 x35 x01 x65 x05 x61 x31 x64 x46 x56 x43 x52 x53 ||
    (orbCore x54 x14 x45 x15 x41 x51 x64 x65 x31 x05 x35 x01 x61 x04 x43 x53 x42 x56 x52 ||
    (orbCore x14 x54 x41 x51 x45 x15 x64 x61 x05 x31 x01 x35 x65 x34 x46 x16 x42 x13 x12 ||
    (orbCore x15 x45 x51 x41 x54 x14 x05 x01 x64 x31 x61 x34 x04 x35 x56 x16 x53 x12 x13 ||
    (orbCore x45 x15 x54 x14 x51 x41 x05 x04 x31 x64 x34 x61 x01 x65 x52 x42 x53 x46 x43 ||
    (orbCore x45 x15 x54 x14 x51 x41 x35 x34 x61 x04 x64 x01 x31 x05 x56 x46 x52 x43 x42 ||
    (orbCore x15 x45 x51 x41 x54 x14 x35 x31 x04 x61 x01 x64 x34 x65 x53 x13 x52 x16 x12 ||
    (orbCore x15 x45 x51 x41 x54 x14 x65 x61 x34 x01 x31 x04 x64 x05 x52 x12 x56 x13 x16 ||
    (orbCore x45 x15 x54 x14 x51 x41 x65 x64 x01 x34 x04 x31 x61 x35 x53 x43 x56 x42 x46)))))))))))))))))))))))))))))))))))

private theorem cross_decision :
    ∀ x12 x13 x14 x15 x16 : Bool, (if x12 = true then 1 else 0) + (if x13 = true then 1 else 0) + (if x14 = true then 1 else 0) + (if x15 = true then 1 else 0) + (if x16 = true then 1 else 0) = 2 →
    ∀ x41 x42 x43 x45 x46 : Bool, (if x41 = true then 1 else 0) + (if x42 = true then 1 else 0) + (if x43 = true then 1 else 0) + (if x45 = true then 1 else 0) + (if x46 = true then 1 else 0) = 2 →
    ∀ x51 x52 x53 x54 x56 : Bool, (if x51 = true then 1 else 0) + (if x52 = true then 1 else 0) + (if x53 = true then 1 else 0) + (if x54 = true then 1 else 0) + (if x56 = true then 1 else 0) = 2 →
    ∀ x01 x31 x61 : Bool, (if x01 = true then 1 else 0) + (if x31 = true then 1 else 0) + (if x41 = true then 1 else 0) + (if x51 = true then 1 else 0) + (if x61 = true then 1 else 0) = 2 →
    ∀ x04 x34 x64 : Bool, (if x04 = true then 1 else 0) + (if x14 = true then 1 else 0) + (if x34 = true then 1 else 0) + (if x54 = true then 1 else 0) + (if x64 = true then 1 else 0) = 2 →
    ∀ x05 x35 x65 : Bool, (if x05 = true then 1 else 0) + (if x15 = true then 1 else 0) + (if x35 = true then 1 else 0) + (if x45 = true then 1 else 0) + (if x65 = true then 1 else 0) = 2 →
    orbAll x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 = true := by
  decide +kernel

private theorem orbAll_exists (x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 : Bool)
    (h : orbAll x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 = true) :
    ∃ k : Fin 36, orbK k x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 = true := by
  have e : orbAll x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 =
      (orbK 0 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 1 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 2 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 3 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 4 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 5 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 6 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 7 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 8 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 9 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 10 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 11 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 12 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 13 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 14 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 15 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 16 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 17 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 18 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 19 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 20 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 21 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 22 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 23 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 24 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 25 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 26 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 27 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 28 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 29 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 30 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 31 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 32 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 33 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 34 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65 || (orbK 35 x12 x13 x14 x15 x16 x41 x42 x43 x45 x46 x51 x52 x53 x54 x56 x01 x31 x61 x04 x34 x64 x05 x35 x65)))))))))))))))))))))))))))))))))))) := rfl
  rw [e] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩
  · exact ⟨6, h⟩
  · exact ⟨7, h⟩
  · exact ⟨8, h⟩
  · exact ⟨9, h⟩
  · exact ⟨10, h⟩
  · exact ⟨11, h⟩
  · exact ⟨12, h⟩
  · exact ⟨13, h⟩
  · exact ⟨14, h⟩
  · exact ⟨15, h⟩
  · exact ⟨16, h⟩
  · exact ⟨17, h⟩
  · exact ⟨18, h⟩
  · exact ⟨19, h⟩
  · exact ⟨20, h⟩
  · exact ⟨21, h⟩
  · exact ⟨22, h⟩
  · exact ⟨23, h⟩
  · exact ⟨24, h⟩
  · exact ⟨25, h⟩
  · exact ⟨26, h⟩
  · exact ⟨27, h⟩
  · exact ⟨28, h⟩
  · exact ⟨29, h⟩
  · exact ⟨30, h⟩
  · exact ⟨31, h⟩
  · exact ⟨32, h⟩
  · exact ⟨33, h⟩
  · exact ⟨34, h⟩
  · exact ⟨35, h⟩


private theorem card_fin10 (P : Fin 10 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
      (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0) +
      (if P 6 then 1 else 0) + (if P 7 then 1 else 0) + (if P 8 then 1 else 0) +
      (if P 9 then 1 else 0) := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  omega

private theorem closed_cells : ∀ (k : Fin 36), ∀ q ∈ ({(1,4) , (1,5) , (4,1) , (4,5) , (5,1) , (5,4) , (1,2) , (4,2) , (5,6) , (4,3) , (4,6) , (5,3) , (5,2) , (1,3) , (3,1) , (3,4) , (0,1) , (6,4) , (0,4)} :
    Finset (Fin 10 × Fin 10)),
    coordK k q ∈ ({(1,2) , (1,3) , (1,4) , (1,5) , (1,6) , (4,1) , (4,2) , (4,3) , (4,5) , (4,6) , (5,1) , (5,2) , (5,3) , (5,4) , (5,6) , (0,1) , (3,1) , (6,1) , (0,4) , (3,4) , (6,4) , (0,5) , (3,5) , (6,5)} : Finset (Fin 10 × Fin 10)) := by
  decide +kernel

private abbrev farP (M : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) : Prop :=
  3 ≤ (M 0 p).val ∧ 3 ≤ (M 1 p).val ∧ 3 ≤ (M 2 p).val

private theorem armIff (M : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) :
    ((M 0 p).val < 3 ∨ (M 1 p).val < 3 ∨ (M 2 p).val < 3) ↔ ¬ farP M p := by
  simp only [farP]
  omega
theorem Conjectures.MolsTen.S3TripleTripleSixOrbitReduction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block66 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let armCode : Levels → Point → ℕ := fun L p =>
    if (L 0 p).val < 3 then (L 0 p).val
    else if (L 1 p).val < 3 then 3 + (L 1 p).val
    else 6 + (L 2 p).val
  let Row2Diag66 : Levels → Prop := fun L =>
    ∀ a : Axis,
      L a (2, 0) = 3 ∧ L a (2, 1) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 5) = 6 ∧
      L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9
  let Norm66Base : Levels → Prop := fun L =>
    IsArray L ∧
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) ∧
    Row2Diag66 L ∧
    armCode L (0, 7) < armCode L (0, 8) ∧
    armCode L (0, 8) < armCode L (0, 9) ∧
    (L 0 (7, 0)).val < (L 0 (8, 0)).val ∧
    (L 0 (8, 0)).val < (L 0 (9, 0)).val ∧
    (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block66 x) →
      L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)
  let Orb1 : Levels → Prop := fun L =>
    IsArm L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (1, 2) ∧
    ((IsArm L (4, 2) ∧ IsFar L (5, 6)) ∨ (IsArm L (4, 3) ∧ IsArm L (5, 6)) ∨ (IsArm L (4, 6) ∧ IsArm L (5, 3)))
  let Orb2 : Levels → Prop := fun L =>
    IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (5, 2)
  let Orb3 : Levels → Prop := fun L =>
    IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (4, 2)
  let Orb4 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2) ∧ (IsFar L (1, 2) ∨ (IsArm L (4, 2) ∧ (IsFar L (1, 3) ∨ IsArm L (4, 6))))) ∨
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2))
  let Orb5 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2)) ∨
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (1, 2) ∧ (IsFar L (4, 2) ∨ (IsFar L (4, 3) ∧ IsFar L (5, 6)) ∨ (IsFar L (4, 6) ∧ IsFar L (5, 3))))
  let Orb6 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2) ∧ (IsFar L (3, 1) ∨ (IsArm L (3, 4) ∧ (IsFar L (0, 1) ∨ IsArm L (6, 4))))) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (4, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsFar L (5, 4) ∧
      IsFar L (4, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (5, 2) ∧ (IsFar L (0, 4) ∨ IsFar L (3, 4))) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsFar L (5, 4))
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) →
    ∃ L' : Levels, Norm66Base L' ∧
      (Orb1 L' ∨ Orb2 L' ∨ Orb3 L' ∨ Orb4 L' ∨ Orb5 L' ∨ Orb6 L'))) := by
  classical
  intro Label Axis Point Levels IsArray z3Val s3Block66 IsFar IsArm armCode Row2Diag66 Norm66Base
    Orb1 Orb2 Orb3 Orb4 Orb5 Orb6 L hArray hAnchors
  -- orbit predicate ↔ Boolean core
  have orbIff (M : Levels) :
      (Orb1 M ∨ Orb2 M ∨ Orb3 M ∨ Orb4 M ∨ Orb5 M ∨ Orb6 M) ↔
        orbCore (decide (farP M (1,4))) (decide (farP M (1,5))) (decide (farP M (4,1))) (decide (farP M (4,5))) (decide (farP M (5,1))) (decide (farP M (5,4))) (decide (farP M (1,2))) (decide (farP M (4,2))) (decide (farP M (5,6))) (decide (farP M (4,3))) (decide (farP M (4,6))) (decide (farP M (5,3))) (decide (farP M (5,2))) (decide (farP M (1,3))) (decide (farP M (3,1))) (decide (farP M (3,4))) (decide (farP M (0,1))) (decide (farP M (6,4))) (decide (farP M (0,4))) = true := by
    simp only [Orb1, Orb2, Orb3, Orb4, Orb5, Orb6, IsArm, IsFar, armIff]
    simp only [orbCore, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, and_assoc, or_assoc]
  -- row/column far counts from the forced-far lemma
  obtain ⟨-, -, -, -, -, -, hR2, -, hC2, -⟩ :=
    Conjectures.MolsTen.S3TripleTripleForcedFarAndArms L hArray hAnchors
  have r1 := hR2 1 (Or.inl rfl)
  have r4 := hR2 4 (Or.inr (Or.inl rfl))
  have r5 := hR2 5 (Or.inr (Or.inr rfl))
  have c1 := hC2 1 (Or.inl rfl)
  have c4 := hC2 4 (Or.inr (Or.inl rfl))
  have c5 := hC2 5 (Or.inr (Or.inr rfl))
  rw [card_fin10] at r1 r4 r5 c1 c4 c5
  simp only [Fin.reduceEq, false_or, or_false, true_and, false_and, true_or, or_true,
    ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true,
    Nat.zero_add, Nat.add_zero] at r1 r4 r5 c1 c4 c5
  have hAll := cross_decision
    (decide (3 ≤ (L 0 (1,2)).val ∧ 3 ≤ (L 1 (1,2)).val ∧ 3 ≤ (L 2 (1,2)).val)) (decide (3 ≤ (L 0 (1,3)).val ∧ 3 ≤ (L 1 (1,3)).val ∧ 3 ≤ (L 2 (1,3)).val)) (decide (3 ≤ (L 0 (1,4)).val ∧ 3 ≤ (L 1 (1,4)).val ∧ 3 ≤ (L 2 (1,4)).val)) (decide (3 ≤ (L 0 (1,5)).val ∧ 3 ≤ (L 1 (1,5)).val ∧ 3 ≤ (L 2 (1,5)).val)) (decide (3 ≤ (L 0 (1,6)).val ∧ 3 ≤ (L 1 (1,6)).val ∧ 3 ≤ (L 2 (1,6)).val)) (by
        have r := r1
        by_cases h12 : (3 ≤ (L 0 (1,2)).val ∧ 3 ≤ (L 1 (1,2)).val ∧ 3 ≤ (L 2 (1,2)).val) <;> by_cases h13 : (3 ≤ (L 0 (1,3)).val ∧ 3 ≤ (L 1 (1,3)).val ∧ 3 ≤ (L 2 (1,3)).val) <;> by_cases h14 : (3 ≤ (L 0 (1,4)).val ∧ 3 ≤ (L 1 (1,4)).val ∧ 3 ≤ (L 2 (1,4)).val) <;> by_cases h15 : (3 ≤ (L 0 (1,5)).val ∧ 3 ≤ (L 1 (1,5)).val ∧ 3 ≤ (L 2 (1,5)).val) <;> by_cases h16 : (3 ≤ (L 0 (1,6)).val ∧ 3 ≤ (L 1 (1,6)).val ∧ 3 ≤ (L 2 (1,6)).val) <;>
          simp only [h12, h13, h14, h15, h16, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
    (decide (3 ≤ (L 0 (4,1)).val ∧ 3 ≤ (L 1 (4,1)).val ∧ 3 ≤ (L 2 (4,1)).val)) (decide (3 ≤ (L 0 (4,2)).val ∧ 3 ≤ (L 1 (4,2)).val ∧ 3 ≤ (L 2 (4,2)).val)) (decide (3 ≤ (L 0 (4,3)).val ∧ 3 ≤ (L 1 (4,3)).val ∧ 3 ≤ (L 2 (4,3)).val)) (decide (3 ≤ (L 0 (4,5)).val ∧ 3 ≤ (L 1 (4,5)).val ∧ 3 ≤ (L 2 (4,5)).val)) (decide (3 ≤ (L 0 (4,6)).val ∧ 3 ≤ (L 1 (4,6)).val ∧ 3 ≤ (L 2 (4,6)).val)) (by
        have r := r4
        by_cases h41 : (3 ≤ (L 0 (4,1)).val ∧ 3 ≤ (L 1 (4,1)).val ∧ 3 ≤ (L 2 (4,1)).val) <;> by_cases h42 : (3 ≤ (L 0 (4,2)).val ∧ 3 ≤ (L 1 (4,2)).val ∧ 3 ≤ (L 2 (4,2)).val) <;> by_cases h43 : (3 ≤ (L 0 (4,3)).val ∧ 3 ≤ (L 1 (4,3)).val ∧ 3 ≤ (L 2 (4,3)).val) <;> by_cases h45 : (3 ≤ (L 0 (4,5)).val ∧ 3 ≤ (L 1 (4,5)).val ∧ 3 ≤ (L 2 (4,5)).val) <;> by_cases h46 : (3 ≤ (L 0 (4,6)).val ∧ 3 ≤ (L 1 (4,6)).val ∧ 3 ≤ (L 2 (4,6)).val) <;>
          simp only [h41, h42, h43, h45, h46, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
    (decide (3 ≤ (L 0 (5,1)).val ∧ 3 ≤ (L 1 (5,1)).val ∧ 3 ≤ (L 2 (5,1)).val)) (decide (3 ≤ (L 0 (5,2)).val ∧ 3 ≤ (L 1 (5,2)).val ∧ 3 ≤ (L 2 (5,2)).val)) (decide (3 ≤ (L 0 (5,3)).val ∧ 3 ≤ (L 1 (5,3)).val ∧ 3 ≤ (L 2 (5,3)).val)) (decide (3 ≤ (L 0 (5,4)).val ∧ 3 ≤ (L 1 (5,4)).val ∧ 3 ≤ (L 2 (5,4)).val)) (decide (3 ≤ (L 0 (5,6)).val ∧ 3 ≤ (L 1 (5,6)).val ∧ 3 ≤ (L 2 (5,6)).val)) (by
        have r := r5
        by_cases h51 : (3 ≤ (L 0 (5,1)).val ∧ 3 ≤ (L 1 (5,1)).val ∧ 3 ≤ (L 2 (5,1)).val) <;> by_cases h52 : (3 ≤ (L 0 (5,2)).val ∧ 3 ≤ (L 1 (5,2)).val ∧ 3 ≤ (L 2 (5,2)).val) <;> by_cases h53 : (3 ≤ (L 0 (5,3)).val ∧ 3 ≤ (L 1 (5,3)).val ∧ 3 ≤ (L 2 (5,3)).val) <;> by_cases h54 : (3 ≤ (L 0 (5,4)).val ∧ 3 ≤ (L 1 (5,4)).val ∧ 3 ≤ (L 2 (5,4)).val) <;> by_cases h56 : (3 ≤ (L 0 (5,6)).val ∧ 3 ≤ (L 1 (5,6)).val ∧ 3 ≤ (L 2 (5,6)).val) <;>
          simp only [h51, h52, h53, h54, h56, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
    (decide (3 ≤ (L 0 (0,1)).val ∧ 3 ≤ (L 1 (0,1)).val ∧ 3 ≤ (L 2 (0,1)).val)) (decide (3 ≤ (L 0 (3,1)).val ∧ 3 ≤ (L 1 (3,1)).val ∧ 3 ≤ (L 2 (3,1)).val)) (decide (3 ≤ (L 0 (6,1)).val ∧ 3 ≤ (L 1 (6,1)).val ∧ 3 ≤ (L 2 (6,1)).val)) (by
        have r := c1
        by_cases h01 : (3 ≤ (L 0 (0,1)).val ∧ 3 ≤ (L 1 (0,1)).val ∧ 3 ≤ (L 2 (0,1)).val) <;> by_cases h31 : (3 ≤ (L 0 (3,1)).val ∧ 3 ≤ (L 1 (3,1)).val ∧ 3 ≤ (L 2 (3,1)).val) <;> by_cases h41 : (3 ≤ (L 0 (4,1)).val ∧ 3 ≤ (L 1 (4,1)).val ∧ 3 ≤ (L 2 (4,1)).val) <;> by_cases h51 : (3 ≤ (L 0 (5,1)).val ∧ 3 ≤ (L 1 (5,1)).val ∧ 3 ≤ (L 2 (5,1)).val) <;> by_cases h61 : (3 ≤ (L 0 (6,1)).val ∧ 3 ≤ (L 1 (6,1)).val ∧ 3 ≤ (L 2 (6,1)).val) <;>
          simp only [h01, h31, h41, h51, h61, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
    (decide (3 ≤ (L 0 (0,4)).val ∧ 3 ≤ (L 1 (0,4)).val ∧ 3 ≤ (L 2 (0,4)).val)) (decide (3 ≤ (L 0 (3,4)).val ∧ 3 ≤ (L 1 (3,4)).val ∧ 3 ≤ (L 2 (3,4)).val)) (decide (3 ≤ (L 0 (6,4)).val ∧ 3 ≤ (L 1 (6,4)).val ∧ 3 ≤ (L 2 (6,4)).val)) (by
        have r := c4
        by_cases h04 : (3 ≤ (L 0 (0,4)).val ∧ 3 ≤ (L 1 (0,4)).val ∧ 3 ≤ (L 2 (0,4)).val) <;> by_cases h14 : (3 ≤ (L 0 (1,4)).val ∧ 3 ≤ (L 1 (1,4)).val ∧ 3 ≤ (L 2 (1,4)).val) <;> by_cases h34 : (3 ≤ (L 0 (3,4)).val ∧ 3 ≤ (L 1 (3,4)).val ∧ 3 ≤ (L 2 (3,4)).val) <;> by_cases h54 : (3 ≤ (L 0 (5,4)).val ∧ 3 ≤ (L 1 (5,4)).val ∧ 3 ≤ (L 2 (5,4)).val) <;> by_cases h64 : (3 ≤ (L 0 (6,4)).val ∧ 3 ≤ (L 1 (6,4)).val ∧ 3 ≤ (L 2 (6,4)).val) <;>
          simp only [h04, h14, h34, h54, h64, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
    (decide (3 ≤ (L 0 (0,5)).val ∧ 3 ≤ (L 1 (0,5)).val ∧ 3 ≤ (L 2 (0,5)).val)) (decide (3 ≤ (L 0 (3,5)).val ∧ 3 ≤ (L 1 (3,5)).val ∧ 3 ≤ (L 2 (3,5)).val)) (decide (3 ≤ (L 0 (6,5)).val ∧ 3 ≤ (L 1 (6,5)).val ∧ 3 ≤ (L 2 (6,5)).val)) (by
        have r := c5
        by_cases h05 : (3 ≤ (L 0 (0,5)).val ∧ 3 ≤ (L 1 (0,5)).val ∧ 3 ≤ (L 2 (0,5)).val) <;> by_cases h15 : (3 ≤ (L 0 (1,5)).val ∧ 3 ≤ (L 1 (1,5)).val ∧ 3 ≤ (L 2 (1,5)).val) <;> by_cases h35 : (3 ≤ (L 0 (3,5)).val ∧ 3 ≤ (L 1 (3,5)).val ∧ 3 ≤ (L 2 (3,5)).val) <;> by_cases h45 : (3 ≤ (L 0 (4,5)).val ∧ 3 ≤ (L 1 (4,5)).val ∧ 3 ≤ (L 2 (4,5)).val) <;> by_cases h65 : (3 ≤ (L 0 (6,5)).val ∧ 3 ≤ (L 1 (6,5)).val ∧ 3 ≤ (L 2 (6,5)).val) <;>
          simp only [h05, h15, h35, h45, h65, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, not_true_eq_false, and_false, false_and] at r ⊢ <;> omega)
  obtain ⟨k, hk⟩ := orbAll_exists _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAll
  -- the transformed array
  let Lk : Levels := fun a p => pif k a (L (sgf k a) (coordK k p))
  have hPar := Conjectures.MolsTen.S3FullParatopyInvariance L (sg k) (pi k) (tB k) (tC k) (swv k)
  have hArrK : IsArray Lk := hPar.1 hArray
  have hAncK : ∀ x : Fin 9, ∀ a : Axis, Lk a (s3Block66 x) = z3Val x a := by
    intro x a
    have e1 : coordK k (s3Anc x) = s3Anc (imgK k x) := anchor_img k x
    have e2 : L (sgf k a) (s3Anc (imgK k x)) = s3Tab (imgK k x) (sgf k a) := hAnchors _ _
    show pif k a (L (sgf k a) (coordK k (s3Anc x))) = s3Tab x a
    rw [e1, e2]
    exact table_img k x a
  have farIff (p : Fin 10 × Fin 10) : farP Lk p ↔ farP L (coordK k p) := by
    have h0 := pi_small k 0 (L (sgf k 0) (coordK k p))
    have h1 := pi_small k 1 (L (sgf k 1) (coordK k p))
    have h2 := pi_small k 2 (L (sgf k 2) (coordK k p))
    have perm3 (P : Fin 3 → Prop) :
        (P (sgf k 0) ∧ P (sgf k 1) ∧ P (sgf k 2)) ↔ (P 0 ∧ P 1 ∧ P 2) := by
      have three (R : Fin 3 → Prop) : (∀ i, R i) ↔ (R 0 ∧ R 1 ∧ R 2) := by
        refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => ?_⟩
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      exact (three (fun i => P (sgf k i))).symm.trans
        ((sg k).surjective.forall.symm.trans (three P))
    have key := perm3 (fun a => 3 ≤ (L a (coordK k p)).val)
    simp only [farP, Lk]
    rw [← key]
    constructor
    · rintro ⟨a0, a1, a2⟩
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨a0, a1, a2⟩
      exact ⟨by omega, by omega, by omega⟩
  -- the Boolean orbit test transfers to Lk
  have lookOK : ∀ q : Fin 10 × Fin 10, q ∈ ({(1,2) , (1,3) , (1,4) , (1,5) , (1,6) , (4,1) , (4,2) , (4,3) , (4,5) , (4,6) , (5,1) , (5,2) , (5,3) , (5,4) , (5,6) , (0,1) , (3,1) , (6,1) , (0,4) , (3,4) , (6,4) , (0,5) , (3,5) , (6,5)} :
      Finset (Fin 10 × Fin 10)) →
      look (decide (3 ≤ (L 0 (1,2)).val ∧ 3 ≤ (L 1 (1,2)).val ∧ 3 ≤ (L 2 (1,2)).val)) (decide (3 ≤ (L 0 (1,3)).val ∧ 3 ≤ (L 1 (1,3)).val ∧ 3 ≤ (L 2 (1,3)).val)) (decide (3 ≤ (L 0 (1,4)).val ∧ 3 ≤ (L 1 (1,4)).val ∧ 3 ≤ (L 2 (1,4)).val)) (decide (3 ≤ (L 0 (1,5)).val ∧ 3 ≤ (L 1 (1,5)).val ∧ 3 ≤ (L 2 (1,5)).val)) (decide (3 ≤ (L 0 (1,6)).val ∧ 3 ≤ (L 1 (1,6)).val ∧ 3 ≤ (L 2 (1,6)).val)) (decide (3 ≤ (L 0 (4,1)).val ∧ 3 ≤ (L 1 (4,1)).val ∧ 3 ≤ (L 2 (4,1)).val)) (decide (3 ≤ (L 0 (4,2)).val ∧ 3 ≤ (L 1 (4,2)).val ∧ 3 ≤ (L 2 (4,2)).val)) (decide (3 ≤ (L 0 (4,3)).val ∧ 3 ≤ (L 1 (4,3)).val ∧ 3 ≤ (L 2 (4,3)).val)) (decide (3 ≤ (L 0 (4,5)).val ∧ 3 ≤ (L 1 (4,5)).val ∧ 3 ≤ (L 2 (4,5)).val)) (decide (3 ≤ (L 0 (4,6)).val ∧ 3 ≤ (L 1 (4,6)).val ∧ 3 ≤ (L 2 (4,6)).val)) (decide (3 ≤ (L 0 (5,1)).val ∧ 3 ≤ (L 1 (5,1)).val ∧ 3 ≤ (L 2 (5,1)).val)) (decide (3 ≤ (L 0 (5,2)).val ∧ 3 ≤ (L 1 (5,2)).val ∧ 3 ≤ (L 2 (5,2)).val)) (decide (3 ≤ (L 0 (5,3)).val ∧ 3 ≤ (L 1 (5,3)).val ∧ 3 ≤ (L 2 (5,3)).val)) (decide (3 ≤ (L 0 (5,4)).val ∧ 3 ≤ (L 1 (5,4)).val ∧ 3 ≤ (L 2 (5,4)).val)) (decide (3 ≤ (L 0 (5,6)).val ∧ 3 ≤ (L 1 (5,6)).val ∧ 3 ≤ (L 2 (5,6)).val)) (decide (3 ≤ (L 0 (0,1)).val ∧ 3 ≤ (L 1 (0,1)).val ∧ 3 ≤ (L 2 (0,1)).val)) (decide (3 ≤ (L 0 (3,1)).val ∧ 3 ≤ (L 1 (3,1)).val ∧ 3 ≤ (L 2 (3,1)).val)) (decide (3 ≤ (L 0 (6,1)).val ∧ 3 ≤ (L 1 (6,1)).val ∧ 3 ≤ (L 2 (6,1)).val)) (decide (3 ≤ (L 0 (0,4)).val ∧ 3 ≤ (L 1 (0,4)).val ∧ 3 ≤ (L 2 (0,4)).val)) (decide (3 ≤ (L 0 (3,4)).val ∧ 3 ≤ (L 1 (3,4)).val ∧ 3 ≤ (L 2 (3,4)).val)) (decide (3 ≤ (L 0 (6,4)).val ∧ 3 ≤ (L 1 (6,4)).val ∧ 3 ≤ (L 2 (6,4)).val)) (decide (3 ≤ (L 0 (0,5)).val ∧ 3 ≤ (L 1 (0,5)).val ∧ 3 ≤ (L 2 (0,5)).val)) (decide (3 ≤ (L 0 (3,5)).val ∧ 3 ≤ (L 1 (3,5)).val ∧ 3 ≤ (L 2 (3,5)).val)) (decide (3 ≤ (L 0 (6,5)).val ∧ 3 ≤ (L 1 (6,5)).val ∧ 3 ≤ (L 2 (6,5)).val)) q = decide (farP L q) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have cellEq (q : Fin 10 × Fin 10) (hq : q ∈ ({(1,4) , (1,5) , (4,1) , (4,5) , (5,1) , (5,4) , (1,2) , (4,2) , (5,6) , (4,3) , (4,6) , (5,3) , (5,2) , (1,3) , (3,1) , (3,4) , (0,1) , (6,4) , (0,4)} :
      Finset (Fin 10 × Fin 10))) :
      look (decide (3 ≤ (L 0 (1,2)).val ∧ 3 ≤ (L 1 (1,2)).val ∧ 3 ≤ (L 2 (1,2)).val)) (decide (3 ≤ (L 0 (1,3)).val ∧ 3 ≤ (L 1 (1,3)).val ∧ 3 ≤ (L 2 (1,3)).val)) (decide (3 ≤ (L 0 (1,4)).val ∧ 3 ≤ (L 1 (1,4)).val ∧ 3 ≤ (L 2 (1,4)).val)) (decide (3 ≤ (L 0 (1,5)).val ∧ 3 ≤ (L 1 (1,5)).val ∧ 3 ≤ (L 2 (1,5)).val)) (decide (3 ≤ (L 0 (1,6)).val ∧ 3 ≤ (L 1 (1,6)).val ∧ 3 ≤ (L 2 (1,6)).val)) (decide (3 ≤ (L 0 (4,1)).val ∧ 3 ≤ (L 1 (4,1)).val ∧ 3 ≤ (L 2 (4,1)).val)) (decide (3 ≤ (L 0 (4,2)).val ∧ 3 ≤ (L 1 (4,2)).val ∧ 3 ≤ (L 2 (4,2)).val)) (decide (3 ≤ (L 0 (4,3)).val ∧ 3 ≤ (L 1 (4,3)).val ∧ 3 ≤ (L 2 (4,3)).val)) (decide (3 ≤ (L 0 (4,5)).val ∧ 3 ≤ (L 1 (4,5)).val ∧ 3 ≤ (L 2 (4,5)).val)) (decide (3 ≤ (L 0 (4,6)).val ∧ 3 ≤ (L 1 (4,6)).val ∧ 3 ≤ (L 2 (4,6)).val)) (decide (3 ≤ (L 0 (5,1)).val ∧ 3 ≤ (L 1 (5,1)).val ∧ 3 ≤ (L 2 (5,1)).val)) (decide (3 ≤ (L 0 (5,2)).val ∧ 3 ≤ (L 1 (5,2)).val ∧ 3 ≤ (L 2 (5,2)).val)) (decide (3 ≤ (L 0 (5,3)).val ∧ 3 ≤ (L 1 (5,3)).val ∧ 3 ≤ (L 2 (5,3)).val)) (decide (3 ≤ (L 0 (5,4)).val ∧ 3 ≤ (L 1 (5,4)).val ∧ 3 ≤ (L 2 (5,4)).val)) (decide (3 ≤ (L 0 (5,6)).val ∧ 3 ≤ (L 1 (5,6)).val ∧ 3 ≤ (L 2 (5,6)).val)) (decide (3 ≤ (L 0 (0,1)).val ∧ 3 ≤ (L 1 (0,1)).val ∧ 3 ≤ (L 2 (0,1)).val)) (decide (3 ≤ (L 0 (3,1)).val ∧ 3 ≤ (L 1 (3,1)).val ∧ 3 ≤ (L 2 (3,1)).val)) (decide (3 ≤ (L 0 (6,1)).val ∧ 3 ≤ (L 1 (6,1)).val ∧ 3 ≤ (L 2 (6,1)).val)) (decide (3 ≤ (L 0 (0,4)).val ∧ 3 ≤ (L 1 (0,4)).val ∧ 3 ≤ (L 2 (0,4)).val)) (decide (3 ≤ (L 0 (3,4)).val ∧ 3 ≤ (L 1 (3,4)).val ∧ 3 ≤ (L 2 (3,4)).val)) (decide (3 ≤ (L 0 (6,4)).val ∧ 3 ≤ (L 1 (6,4)).val ∧ 3 ≤ (L 2 (6,4)).val)) (decide (3 ≤ (L 0 (0,5)).val ∧ 3 ≤ (L 1 (0,5)).val ∧ 3 ≤ (L 2 (0,5)).val)) (decide (3 ≤ (L 0 (3,5)).val ∧ 3 ≤ (L 1 (3,5)).val ∧ 3 ≤ (L 2 (3,5)).val)) (decide (3 ≤ (L 0 (6,5)).val ∧ 3 ≤ (L 1 (6,5)).val ∧ 3 ≤ (L 2 (6,5)).val)) (coordK k q) = decide (farP Lk q) := by
    rw [lookOK _ (closed_cells k q hq)]
    exact decide_eq_decide.mpr (farIff q).symm
  have hOrbK : orbCore (decide (farP Lk (1,4))) (decide (farP Lk (1,5))) (decide (farP Lk (4,1))) (decide (farP Lk (4,5))) (decide (farP Lk (5,1))) (decide (farP Lk (5,4))) (decide (farP Lk (1,2))) (decide (farP Lk (4,2))) (decide (farP Lk (5,6))) (decide (farP Lk (4,3))) (decide (farP Lk (4,6))) (decide (farP Lk (5,3))) (decide (farP Lk (5,2))) (decide (farP Lk (1,3))) (decide (farP Lk (3,1))) (decide (farP Lk (3,4))) (decide (farP Lk (0,1))) (decide (farP Lk (6,4))) (decide (farP Lk (0,4))) = true := by
    have hk' := hk
    simp only [orbK] at hk'
    rw [cellEq (1,4) (by decide)] at hk'
    rw [cellEq (1,5) (by decide)] at hk'
    rw [cellEq (4,1) (by decide)] at hk'
    rw [cellEq (4,5) (by decide)] at hk'
    rw [cellEq (5,1) (by decide)] at hk'
    rw [cellEq (5,4) (by decide)] at hk'
    rw [cellEq (1,2) (by decide)] at hk'
    rw [cellEq (4,2) (by decide)] at hk'
    rw [cellEq (5,6) (by decide)] at hk'
    rw [cellEq (4,3) (by decide)] at hk'
    rw [cellEq (4,6) (by decide)] at hk'
    rw [cellEq (5,3) (by decide)] at hk'
    rw [cellEq (5,2) (by decide)] at hk'
    rw [cellEq (1,3) (by decide)] at hk'
    rw [cellEq (3,1) (by decide)] at hk'
    rw [cellEq (3,4) (by decide)] at hk'
    rw [cellEq (0,1) (by decide)] at hk'
    rw [cellEq (6,4) (by decide)] at hk'
    rw [cellEq (0,4) (by decide)] at hk'
    exact hk'
  -- final normalisation keeps the far status of every active cell
  obtain ⟨L', hNorm, hFar⟩ :=
    Conjectures.MolsTen.S3TripleTripleStabilizerNormalization Lk hArrK hAncK
  refine ⟨L', hNorm, (orbIff L').mpr ?_⟩
  have same (b c : Fin 10) (hb : b.val ≤ 6) (hc : c.val ≤ 6) :
      decide (farP L' (b, c)) = decide (farP Lk (b, c)) :=
    decide_eq_decide.mpr (hFar b c hb hc)
  rw [same 1 4 (by decide) (by decide)]
  rw [same 1 5 (by decide) (by decide)]
  rw [same 4 1 (by decide) (by decide)]
  rw [same 4 5 (by decide) (by decide)]
  rw [same 5 1 (by decide) (by decide)]
  rw [same 5 4 (by decide) (by decide)]
  rw [same 1 2 (by decide) (by decide)]
  rw [same 4 2 (by decide) (by decide)]
  rw [same 5 6 (by decide) (by decide)]
  rw [same 4 3 (by decide) (by decide)]
  rw [same 4 6 (by decide) (by decide)]
  rw [same 5 3 (by decide) (by decide)]
  rw [same 5 2 (by decide) (by decide)]
  rw [same 1 3 (by decide) (by decide)]
  rw [same 3 1 (by decide) (by decide)]
  rw [same 3 4 (by decide) (by decide)]
  rw [same 0 1 (by decide) (by decide)]
  rw [same 6 4 (by decide) (by decide)]
  rw [same 0 4 (by decide) (by decide)]
  exact hOrbK
