import Mathlib
namespace FiveGrid
open Finset

def c : ℚ := 3768155/10000000
def r : ℚ := 1416483/10000000
def g (k : ℕ) : ℚ :=
  let t : ℚ := ((k : ℚ) + 1/2)/7200
  let m := max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/5)/2)
  if k+1 < 2700 then (⌊10000000 * (t*m-c*(t+m)+r)/(m-1/3)⌋ : ℤ) / (10000000 : ℚ) else 0

def G (k : ℕ) : ℕ := ⌊- g k * 10000000⌋₊
def top (j : ℕ) := min 3419 (min (4*(j+1)-7200) (min ((21600-2*j)/5)
  (max ((64800-14*j)/8) ((21600-j)/6))))
def bot (j : ℕ) := (7199+3*j)/5
def absDiff (x y : ℕ) := x-y+(y-x)
def J (v s t : ℕ) := absDiff
    (10000000*s*t + 1416483*7200^2 + 7200*v*(s-2400)) (3768155*7200*(s+t))
def num (i d : ℕ) := if i+1 ≤ 2*d then 1 else if 71*i ≤ 125*d then 1 else 71
def den (i d : ℕ) := if i+1 ≤ 2*d then i else if 71*i ≤ 125*d then i else 125*d
def val (j v i : ℕ) :=
  let d := 7198-2*j
  let b := 7198-2*i
  let p := 10^16*426*num i d*num j b*(J v i j + J v (i+1) j + J v i (j+1) + J v (i+1) (j+1))
  let q := den i d*den j b*125*d^2
  (p+q-1)/q

def acc (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f l n + f (l+n)
def row (j v : ℕ) := acc (val j v) (bot j) (top j + 1 - bot j)

def tally (j : ℕ) := row j (G j)
def chk (j : ℕ) := decide (g j = -(G j : ℚ) / 10000000)
def allOk (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allOk l n && chk (l+n)
end FiveGrid

