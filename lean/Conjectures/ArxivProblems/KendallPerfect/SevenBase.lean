import Conjectures.ArxivProblems.KendallPerfect.Core
open Equiv Function Finset
namespace Kendall
noncomputable section
variable {n : ℕ}
def skel (w : W) : W := w.map fun x => if x.val = 2 then 2 else 0

def body (w : W) : W := w.filter (fun x => x.val != 2)

def indexB : W → ℕ
  | [] => 0
  | a::b => a.val + 2*indexB b

def dest : ℕ → W → ℕ
  | 0,a::b::_ => if a.val+b.val = 0 then 0 else 12
  | i+1,a::b => if a.val = 0 then dest i b + 1 else dest i b
  | _,_ => 12

def MList := rows 14 12 0 2
def BList := rows 12 6 6 0

def digit (v i : ℕ) := (v / 4194304^i) % 4194304

def rep := (4194304^4096 - 1) / 4194303
def bounded (v r : ℕ) : Bool := v &&& (r*rep) == v
def pat (i k : ℕ) : ℕ :=
  let s := 2^i
  ((4194304^4096 - 1)/(4194304^(4*s)-1)) * (4194304^s-1) * 4194304^(k*s)
def shuffle (i v : ℕ) : ℕ :=
  if i < 11 then
    let n := 4194304^(2^i)
    (v &&& (pat i 0 + pat i 3)) ||| (v*n &&& pat i 2) ||| (v/n &&& pat i 1)
  else v

def near (X : W → ℕ) (s : W) : ℕ :=
  X s + ((List.range 13).map fun i => shuffle (dest i s) (X (exch i s))).sum

def quotient7 (v : ℕ) : ℕ :=
  v * 383 / 131072 &&& (31*rep)

def check7 (X : W → ℕ) (s : W) : Bool :=
  let z := near X s
  let q := quotient7 z
  bounded (X s) 511 && bounded q 31 && (343*q == z) &&
  (List.range 13).all (fun i => bounded (shuffle (dest i s) (X (exch i s))) 511)
def baseCheck (i : ℕ) (b : W) : Bool :=
  let h := indexB b
  let x := indexB (exch i b)
  let m := 2^i
  ((digit (pat i 0 + pat i 3) h == if x = h then 4194303 else 0) &&
   (digit (pat i 1) h == if x = h+m then 4194303 else 0) &&
   (digit (pat i 2) h == if x+m = h then 4194303 else 0) &&
   (x == h || x == h+m || x+m == h))

def allBase := (List.range 11).all fun i => BList.all (baseCheck i)

end
end Kendall
