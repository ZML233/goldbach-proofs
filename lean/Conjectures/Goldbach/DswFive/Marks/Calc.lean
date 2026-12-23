import Conjectures.TwinPrimes.OddtwinFiveGridCertificate
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveGridCertificate in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


def countHi (b i : ℕ) := 1 + min (min i ((21600-5*i)/2)) ((b*(i+1)-7200)/(b-2))

def leftUp (i d : ℕ) :=
  if i+1 ≤ 2*d then 1 else if 58*i+125 ≤ 125*d then 67 else 71

def leftDn (i d : ℕ) := if i+1 ≤ 2*d then i else 125*d

def rightUp (i j : ℕ) :=
  if 7*j+9 ≤ 14400+2*i then 1 else up j (7198-2*i)

def rightDn (i j : ℕ) :=
  if 7*j+9 ≤ 14400+2*i then j else dn j (7198-2*i)

def numer (b c k i j : ℕ) :=
  426*total b c k i j*leftUp i (7198-2*j)*rightUp i j*prec
def denom (i j : ℕ) :=
  125*scale*leftDn i (7198-2*j)*rightDn i j*(7198-2*j)^2*(if i=j then 2 else 1)
def cost (b c k i j : ℕ) := (numer b c k i j + denom i j - 1)/denom i j

def lineSum (b c k i : ℕ) := acc (cost b c k i) (bot i) (countHi b i - bot i)

end LatticeBound
