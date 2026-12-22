import Conjectures.TriangleLogSaving.Je05.Data
import Conjectures.TriangleLogSaving.Je05.Kc0
import Conjectures.TriangleLogSaving.Je05.Kc1
import Conjectures.TriangleLogSaving.Je05.Kc2

namespace Je05

/-- `Delta * A_sq⁻¹ = K` (rows 57 and 115 dropped; their columns are 0). -/
def Delta : ℤ := 5849122

/-- packed column `i` of `K` -/
def Kcol (i : ℕ) : ℕ :=
  if i < 58 then Kcols0.getD i 0 else if i < 116 then Kcols1.getD (i-58) 0 else Kcols2.getD (i-116) 0

/-- raw slot (value `K x i + 2^27`) -/
def Kraw (x i : ℕ) : ℕ := (Kcol i >>> (32*x)) % 2^32

def K (x i : ℕ) : ℤ := (Kraw x i : ℤ) - 134217728

def cl (i : ℕ) : List ℕ := cellTab.getD i []

def cellT (i : ℕ) : Finset ℕ := (cl i).toFinset

def pt (y p : ℕ) : ℕ := (ptTab.getD y []).getD p 0

/-- partition index of a cell -/
def prt (i : ℕ) : ℕ := if i < 57 then 0 else if i < 115 then 1 else 2

def chkCells : Bool := (List.range 173).all fun i =>
  (cl i).all (fun x => decide (x < 171)) &&
  (List.range 171).all fun x =>
    (cl i).contains x == (List.range 3).any (fun j => byte i j == x+1)

def chkPt : Bool := (List.range 171).all fun y =>
  decide (pt y 0 < 57) && decide (57 ≤ pt y 1) && decide (pt y 1 < 115) &&
  decide (115 ≤ pt y 2) && decide (pt y 2 < 173) &&
  (List.range 173).all fun i =>
    (cl i).contains y == (i == pt y 0 || i == pt y 1 || i == pt y 2)

def chkKA (a b : ℕ) : Bool := (List.range' a b).all fun x =>
  (List.range 171).all fun y =>
    K x (pt y 0) + K x (pt y 1) + K x (pt y 2) == if x = y then Delta else 0

end Je05
