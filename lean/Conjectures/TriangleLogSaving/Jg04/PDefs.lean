import Conjectures.TriangleLogSaving.Jg04.AllTrees
import Conjectures.TriangleLogSaving.Jg04.Shapes
import Conjectures.TriangleLogSaving.Jg04.ZonesB

namespace JgFour
def pack (v : ℕ) : List CT → ℕ
 | [] => 0
 | t::T => Nat.bit (cHit v t) (pack v T)
def topCode (T : List CT) (z : ℕ) (basis : List ℕ) (v : ℕ) :=
 Nat.bit (!basis.contains (uDiff v z)) (pack v T)
def admits (T : List CT) (z : ℕ) (basis masks : List ℕ) (v : ℕ) : Bool :=
 let u := topCode T z basis v
 masks.any (fun m => u &&& m == u)
def oldLoss (b : ℕ) (t : CT) :=
 ((List.range 175).filter fun j => cKeep b j && cHit (uM j) t).length
def checkT (b : ℕ) (q : ℕ → ℕ) : List CT → Bool
 | [] => true
 | t::T => cGood t && decide (oldLoss b t + q 1 ≤ 2) && checkT b (fun i => q (i+1)) T
end JgFour
