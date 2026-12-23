import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeSignSweep

/-! ### ExcessThreeBuckets -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit

def bucket (j : Seven) (l r : ℕ) : List (List Label) :=
  match j.val,l,r with
  | 0, 2, 4 => [[1,2,11],[1,10,19],[3,12,13],[4,13,16],[5,6,17],[6,9,18]]
  | 1, 2, 3 => [[0,5,17],[0,9,19],[2,9,16],[2,11,20],[5,6,17]]
  | 1, 3, 3 => [[2,10,20],[3,11,13],[3,11,15],[4,12,16],[5,13,17],[5,15,17],[6,8,18]]
  | 2, 2, 3 => [[6,13,19]]
  | 2, 3, 2 => [[1,3,11],[1,9,20],[2,3,11],[6,8,18],[6,12,20]]
  | 2, 3, 3 => [[3,11,20],[6,8,17],[8,13,19],[9,15,20]]
  | 3, 2, 2 => [[3,12,20],[6,9,17]]
  | 3, 3, 2 => [[3,9,16]]
  | 4, 2, 2 => [[0,13,19],[3,10,16]]
  | 4, 2, 3 => [[0,9,16]]
  | 5, 2, 3 => [[0,1,18],[1,6,18],[4,11,15],[4,13,19],[6,13,16]]
  | 5, 3, 2 => [[4,12,20]]
  | 5, 3, 3 => [[1,13,18],[4,10,15],[8,13,16],[12,15,20]]
  | 6, 3, 2 => [[1,9,16],[1,13,18],[4,5,10],[4,6,10],[6,12,16]]
  | 6, 3, 3 => [[1,13,17],[2,8,18],[2,18,20],[3,9,19],[4,8,10],[4,10,20],[5,11,15]]
  | _,_,_ => []

def plausible (j : Seven) (l r : ℕ) (Q X Y : Bits) : Bool :=
  !(X 0) && !(Y 0) && (l != 2 || !X 1) && (r != 2 || !Y 1) &&
  (l != 3 || !Q 0) && (r != 3 || !Q j) &&
  (if j = 0 then l == 2 && r == 4 && !Q 0 && !Y 1 && !Y 6
    else (l == 2 || l == 3) && (r == 2 || r == 3) &&
      (l != 2 || j != 6) && (r != 2 || j != 1)) &&
  ((hits Q).length + (hits X).length + (hits Y).length == 3)

def trial (j : Seven) (l r : ℕ) (a b c : Label) : Bool :=
  let N := [a,b,c]
  let Q := labels N qa
  let X := labels N xb
  let Y := labels N yc
  !(plausible j l r Q X Y) || !(test j l r Q X Y) || (bucket j l r).contains N

def Check (j : Seven) (l r : ℕ) : Prop :=
  ∀ a b c : Label, a ≤ b → b ≤ c → trial j l r a b c

instance instCheck (j : Seven) (l r : ℕ) : Decidable (Check j l r) := by unfold Check; infer_instance

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
lemma demo : Check 1 2 3 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBucketsA -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check024 : Check 0 2 4 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check133 : Check 1 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check222 : Check 2 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check223 : Check 2 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check232 : Check 2 3 2 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBucketsB -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check233 : Check 2 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check322 : Check 3 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check323 : Check 3 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check332 : Check 3 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check333 : Check 3 3 3 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBucketsC -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check422 : Check 4 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check423 : Check 4 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check432 : Check 4 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check433 : Check 4 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check522 : Check 5 2 2 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBucketsD -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check523 : Check 5 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check532 : Check 5 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check533 : Check 5 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check632 : Check 6 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma check633 : Check 6 3 3 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux
