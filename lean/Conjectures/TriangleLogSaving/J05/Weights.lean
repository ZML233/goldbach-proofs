import Conjectures.TriangleLogSaving.J05.Tape0
import Conjectures.TriangleLogSaving.J05.Tape1
import Conjectures.TriangleLogSaving.J05.Tape2
import Conjectures.TriangleLogSaving.J05.Tape3
import Conjectures.TriangleLogSaving.J05.Shape
namespace JFive
open Finset

abbrev V := Fin 4 → ℤ
def mkV (a b c d : ℤ) : V := ![a,b,c,d]

def colSum (x : ℕ) (f : ℕ → ℤ) := ((col x).map f).sum
def direction : V := mkV (-36099928964691207006515538155791) (10772650212301795431795248983856) (27308040093258579880603922282786) (-18656007086464639720879875391993)
def drift : V := mkV (970822825174387878940793149715165) (1229341159065007047144940476016520) (-121998319699489934641000498941595) (-983647162552580108909826041858995)
def scale (k : ℕ) : ℤ := if k < 895 then 0 else (-2:ℤ) ^ (1 + (k-895)/5)

def signedFetch (t i : ℕ) : ℤ := (fetch t 116 i : ℤ) - (2:ℤ)^115

def base (k : ℕ) : V := mkV (signedFetch coord0 k) (signedFetch coord1 k)
    (signedFetch coord2 k) (signedFetch coord3 k)

def amp (i : ℕ) : ℤ := scale (kind i) * (16:ℤ) ^ epoch i
def mu (i : ℕ) : V := base (kind i) + amp i • direction
def raw (i : ℕ) : V := base (kind i)
def coordB (x : ℕ) : Bool :=
  (if x < 896 then (List.range 4).all fun j =>
    decide (colSum x (fun k => mu k (Fin.ofNat 4 j)) = 0)
   else decide (colSum x amp = 0) && (List.range 4).all fun j =>
    decide (colSum x (fun k => raw k (Fin.ofNat 4 j)) = 0))
def periodB (j : ℕ) : Bool :=
  decide (((List.range 20).map (fun i => base (895+i) (Fin.ofNat 4 j))).sum =
    drift (Fin.ofNat 4 j))

end JFive
