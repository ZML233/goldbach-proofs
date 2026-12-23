import Conjectures.TriangleLogSaving.Jr13.G281Jr13PackedExits

namespace JR13

open Puncture (V)

def reducedExits : Fin 8 → V :=
  ![
    ![95192447,26133546,81297717,82566078],
    ![62649051,41756797,52211422,71904233],
    ![87932517,102193735,78953820,58795689],
    ![74497257,116692276,44577981,79993395],
    ![40791455,29751386,87044212,86588639],
    ![66477709,72757736,87802619,60060271],
    ![98048989,80529501,27444052,1394246],
    ![47795962,28423625,45585695,92217307]]

set_option maxHeartbeats 30000000 in
lemma reducedExits_spec :
    ∀ i : Fin 8, ∀ j : Fin 4,
      reducedExits i j = coefficient (1124 + i.val) j % TLS09.modulus := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end JR13
