import Mathlib

namespace Je05

/-- floor key of the ratio `(fp - fn) / (gp - gn)` (integers), sign in the low bit -/
def keyN (fp fn gp gn : ℕ) : ℕ :=
  bif Nat.ble fn fp then
    (bif Nat.ble gn gp then 2 * (1152921504606846976 * (fp - fn) / (gp - gn))
     else 2 * (1152921504606846976 * (fp - fn) / (gn - gp)) + 1)
  else
    (bif Nat.ble gn gp then 2 * (1152921504606846976 * (fn - fp) / (gp - gn)) + 1
     else 2 * (1152921504606846976 * (fn - fp) / (gn - gp)))

/-- state: keys seen at least once / twice / three times, and no key seen four times -/
def step3 (s : ℕ × ℕ × ℕ × Bool) (b : ℕ) : ℕ × ℕ × ℕ × Bool :=
  bif Nat.testBit s.1 b then
    (bif Nat.testBit s.2.1 b then
      (bif Nat.testBit s.2.2.1 b then (s.1, s.2.1, s.2.2.1, false)
       else (s.1, s.2.1, s.2.2.1 ||| (1 <<< b), s.2.2.2))
     else (s.1, s.2.1 ||| (1 <<< b), s.2.2.1, s.2.2.2))
  else (s.1 ||| (1 <<< b), s.2.1, s.2.2.1, s.2.2.2)

def scan3 (l : List ℕ) : Bool := (l.foldl step3 (0, 0, 0, true)).2.2.2

end Je05
