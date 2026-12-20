import Conjectures.Erdos.P114.M0289
import Conjectures.Erdos.P114.M0016
namespace EHP.Certificates
def conditionalDescentCovers (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List ConditionalDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j<old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && conditionalDescentCovers line w n s.after steps
end EHP.Certificates
