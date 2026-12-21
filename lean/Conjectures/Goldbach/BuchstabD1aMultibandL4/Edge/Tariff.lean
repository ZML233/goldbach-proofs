import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Interface

/- Removing a factor at the bottom of the special interval forces
   the next factor into its top third if the residual weight is positive. -/
noncomputable section
namespace L4Edge

def upperThird (m : ℝ) : ℝ := m - span m / 3

def extra (m : ℝ) : ℝ :=
  1 / (1 - m) * (4 * span m / (9 * pivot m)) +
  (2/3) * (1 / (1 - 2*m)) * ((pivot m - floorExp m) / floorExp m) *
    ((m - upperThird m) / upperThird m) +
  (2 * delta / span m) * (1 / (1 - 2*m)) * ((m - pivot m) / pivot m) *
    ((m - pivot m) / pivot m)

end L4Edge
end
