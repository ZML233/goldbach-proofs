import Conjectures.Goldbach.TmInwardFactorScan.Leg
open Finset
namespace Inward

structure Rules (T : Table) (r w : Bool) : Prop where
  h14 : T 14 true = act false true 9
  h9 : T 9 true = act true true 1
  h1 : T 1 true = act true true 3
  h3 : T 3 true = act (!r) true 4
  h4 : T 4 true = act r true 8
  h8 : T 8 false = act w false 13
  h13 : T 13 r = act false false 0
  h0 : T 0 r = act true false 0
  h0b : T 0 (!r) = act false false 10
  h10 : T 10 false = act false true 9
  h9b : T 9 false = act false true 3

def Guard (q : Z) := q.1 ≠ 14 ∧ (q.1 = 10 → q.2.2 q.2.1 = false) ∧
  ((q.1 = 3 ∨ q.1 = 4) → q.2.2 q.2.1 = true)
def Good (b : ℤ) (n : ℕ) (q : Z) := Guard q ∧ b ≤ q.2.1 ∧ q.2.1 ≤ b+n+1
def steps (j x z s : ℕ) := ∑ i ∈ range s, (2*(z+i-((x+i)/j)) + 2*((x+i) % j) + 9)
def cut (r : Bool) (g : Tape) (t : ℤ) (j x m s : ℕ) : Z :=
  let h := t+(↑(0:ℕ):ℤ)+2
  let u := t+↑((x+s)/j)
  (8,h+s,fun i => if t-j-1 ≤ i ∧ i < h+m then
    if i < u then decide (i ≠ u-j-1 ∧ i < u-↑((x+s) % j)) else
    if i=u then !r else if i < h+s then r else true
    else g i)
def Scan (T : Table) (r : Bool) :=
  ∀ (g : Tape) (t : ℤ) (j x m : ℕ), 2 ≤ j → x < j →
    ∃ v : ℕ → Z, v 0 = cut r g t j x m 0 ∧ v (steps j x 0 m) = cut r g t j x m m ∧
      ∀ i < steps j x 0 m, (tick T (v i) = some (v (i+1)) ∧ Guard (v i)) ∧
        t-j-1 ≤ (v i).2.1 ∧ (v i).2.1 < t+(↑(0:ℕ):ℤ)+2+m

def band (b : ℤ) (f : Tape) (n : ℕ) (g : Tape) : Tape :=
  fun i => if b ≤ i ∧ i ≤ b+n+1 then g i else f i
def edge (b : ℤ) (n j : ℕ) := b+n-j+2
def qt (n j : ℕ) := (n-1)/j
def remn (n j : ℕ) := n-j*qt n j
def gap (n j : ℕ) := qt n j + 1 - j
def spot (b : ℤ) (n j : ℕ) := b+n-↑(qt n j)
def off (n j : ℕ) := j-remn n j
def dist (n j : ℕ) := if j=2 then n-4 else n/(j-1)-j
def ini (n j : ℕ) := j-(if j=2 then 2 else n % (j-1))
def fee (n j : ℕ) := steps j (ini n j) 0 (dist n j) + gap n j + 3
def time (n d : ℕ) := 5 + (∑ j ∈ Ico 2 d, (fee n j+4)) + fee n d
def surf (w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) := band b f n (fun i =>
  if edge b n j < i then w else decide ((i < spot b n j-↑(off n j) ∧ i ≠ spot b n j-j-1) ∨
    (spot b n j < i ∧ i < edge b n j)))
def cp (w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) : Z :=
  (10,spot b n j-1,surf w b f n j)
def out (r w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) : Z :=
  if n.Prime then
    if gap n j = 0 then (3,edge b n j,surf w b f n j)
    else (4,edge b n j,mark (surf w b f n j) (spot b n j+1) (!r))
  else cp w b f n j

def valid (n j : ℕ) := 2 ≤ j ∧ j*(j-1)<n
def more (n j : ℕ) := 2 ≤ j ∧ j*(j+1)<n ∧ ¬ j ∣ n
def tgt (n d : ℕ) := if n.Prime then d*(d-1)<n ∧ n<d*(d+1) ∧ gap n d ≤ 1 else d=n.minFac
def startAt (b : ℤ) (n j : ℕ) := edge b n j-1-↑(dist n j)
def common (w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) := band b f n (fun i =>
  if edge b n j+1 < i then w else decide (i ≠ startAt b n j-j-1 ∧ i ≤ edge b n j))
def beginAt (r w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) :=
  cut r (common w b f n j) (startAt b n j) j (ini n j) (dist n j) 0

end Inward
