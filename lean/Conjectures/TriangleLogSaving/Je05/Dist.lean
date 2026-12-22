import Conjectures.TriangleLogSaving.Je05.Defs

namespace Je05

def chkDist (a b : ℕ) : Bool := (List.range' a b).all fun x =>
  decide (((List.range 57).map (Kraw x)).Nodup) &&
  decide (((List.range' 57 58).map (Kraw x)).Nodup) &&
  decide (((List.range' 115 58).map (Kraw x)).Nodup)

theorem chkDist0 : chkDist 0 57 = true := by decide +kernel
theorem chkDist1 : chkDist 57 57 = true := by decide +kernel
theorem chkDist2 : chkDist 114 57 = true := by decide +kernel

end Je05
