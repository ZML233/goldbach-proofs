import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Bridge
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Subband

namespace Above
open EightSecondProof Finset
open scoped Classical
noncomputable section

def Zc (n : ℕ) (I : Set ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := ∑ a ∈ S, mWt n m a
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) * (-1:ℝ)^Sᶜ.card else 0

def least (m : Multiset ℕ) : ℕ :=
  if hm : m.toFinset.Nonempty then m.toFinset.min' hm else 0

def marks (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun t => (t:ℝ)/n ∈ Set.Ico (240/1000 : ℝ) (309/1000)

def f (n t : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, (3099/10000 : ℝ)*n < (j:ℝ) then 0 else
  if m.card ≤ 4 ∧ t < least m ∧ n ≤ (least m - t)^2 then
    ((t:ℝ)/n - 425/1000) * Zc n (Set.Ico (240/1000) (309/1000)) m / 16
  else 0

def test (n : ℕ) (m r : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, (3099/10000 : ℝ)*n < (j:ℝ) then 0 else
  Zc n {u | u ∈ Set.Ico (240/1000) (309/1000) ∧
    ¬ ((least m:ℝ)-u*n)^2 < (n:ℝ) ∧ 0 < (least m:ℝ)-u*n} r *
  Zc n (Set.Ico (240/1000) (309/1000)) m

end
end Above
