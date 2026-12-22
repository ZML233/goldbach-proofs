import Conjectures.TriangleLogSaving.J05.Graph0
import Conjectures.TriangleLogSaving.J05.Graph1
import Conjectures.TriangleLogSaving.J05.Graph2

namespace JFive

def edges (i : ℕ) :=
  if i < 300 then fetch adj0 915 i
  else if i < 600 then fetch adj1 915 (i-300)
  else fetch adj2 915 (i-600)

end JFive
