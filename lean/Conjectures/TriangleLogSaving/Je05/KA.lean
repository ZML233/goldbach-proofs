import Conjectures.TriangleLogSaving.Je05.Defs

namespace Je05

theorem chkKA0 : chkKA 0 43 = true := by decide +kernel
theorem chkKA1 : chkKA 43 43 = true := by decide +kernel
theorem chkKA2 : chkKA 86 43 = true := by decide +kernel
theorem chkKA3 : chkKA 129 42 = true := by decide +kernel

end Je05
