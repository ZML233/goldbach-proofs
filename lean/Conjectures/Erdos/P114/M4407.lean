import Conjectures.Erdos.P114.M0279
import Conjectures.Erdos.P114.M0016
namespace EHP.Certificates
def descentCoversAt (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List DerivativeDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j<old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && descentCoversAt line w n s.after steps
abbrev descentCovers := descentCoversAt (49/60)
end EHP.Certificates
