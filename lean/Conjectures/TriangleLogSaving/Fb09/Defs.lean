import Mathlib

noncomputable section

namespace Fb09

open scoped Classical

def win (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n

def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x

def hit (n q : ℕ) : Prop :=
  ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2 ∧ p ∣ n - q

def scale (n : ℕ) : ℝ :=
  (n : ℝ) / (Real.log n) ^ 2

def keep (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => rough n (n - q)

def r (n : ℕ) (S : Finset ℕ) : ℝ :=
  ((keep n S).card : ℝ)

def hits (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (keep n S).filter (hit n)

def margin (n : ℕ) (S : Finset ℕ) : ℝ :=
  r n S - 4 * ((hits n S).card : ℝ)

def gap (n : ℕ) (S : Finset ℕ) : ℝ :=
  let a := ((hits n S).card : ℝ)
  let d := (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ)
  r n S + 30 * a - 10 * d

def X (k : ℕ) : ℕ := 2 ^ k

def L (k : ℕ) : ℝ := Real.log (X k : ℝ)

def H (k : ℕ) : ℕ := ⌈(L k) ^ 2⌉₊

def lo (k : ℕ) : ℝ := (X k : ℝ) / 2

def hi (k : ℕ) : ℝ := 3 * ((X k : ℝ) + 2 * (H k : ℝ)) / 4

def J (k : ℕ) : Finset ℕ :=
  (Finset.range (X k + 2 * H k)).filter fun q =>
    Odd q ∧ lo k < (q : ℝ) ∧ (q : ℝ) ≤ hi k

def w (k : ℕ) : ℕ := ⌊Real.log (L k)⌋₊

def W (k : ℕ) : ℕ := (Finset.Icc 1 (w k)).lcm id

def JW (k : ℕ) : Finset ℕ :=
  (J k).filter fun q => Nat.Coprime q (W k)

def qLo (k : ℕ) : ℕ := X k / 2

def qHi (k : ℕ) : ℕ := ⌊hi k⌋₊

def blkStep (k : ℕ) : ℕ := Nat.sqrt (X k)

def numBlks (k : ℕ) : ℕ := (qHi k - qLo k) / blkStep k

def blkLo (k j : ℕ) : ℕ := qLo k + j * blkStep k

def blkHi (k j : ℕ) : ℕ :=
  if j + 1 < numBlks k then qLo k + (j + 1) * blkStep k else qHi k

def blkLoR (k j : ℕ) : ℝ :=
  if j = 0 then lo k else (blkLo k j : ℝ)

def blkHiR (k j : ℕ) : ℝ :=
  if j + 1 < numBlks k then (blkHi k j : ℝ) else hi k

def B (k j : ℕ) : Finset ℕ :=
  (JW k).filter fun q => blkLo k j < q ∧ q ≤ blkHi k j

def Bja (k j a : ℕ) : Finset ℕ :=
  (B k j).filter fun q => q % W k = a

def p0 (k j a : ℕ) : ℝ :=
  ((∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / (Nat.totient (W k) : ℝ)) /
    ((Bja k j a).card : ℝ)

def Z0 (k : ℕ) : Finset ℕ :=
  (JW k).filter fun q =>
    q ∈ win (X k) ∧ rough (X k) (X k - q) ∧ (Nat.Prime (X k - q) ∨ hit (X k) q)

def N0 (k : ℕ) : Finset ℕ :=
  (JW k).filter fun q => ¬ rough (X k) (X k - q)

def B0 (k : ℕ) : Finset ℕ :=
  (JW k).filter fun q =>
    q ∈ win (X k) ∧ rough (X k) (X k - q) ∧ ¬ Nat.Prime (X k - q) ∧ ¬ hit (X k) q

def Z0ja (k j a : ℕ) : Finset ℕ :=
  (Bja k j a).filter fun q => q ∈ Z0 k

def N0ja (k j a : ℕ) : Finset ℕ :=
  (Bja k j a).filter fun q => q ∈ N0 k

def blkIdx (k q : ℕ) : ℕ :=
  min ((q - qLo k - 1) / blkStep k) (numBlks k - 1)

def bonus (k j a : ℕ) : ℝ :=
  p0 k j a * ((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ)

def pPrime (k q : ℕ) : ℝ :=
  if q ∈ Z0 k then 0
  else if q ∈ N0 k then p0 k (blkIdx k q) (q % W k) + bonus k (blkIdx k q) (q % W k)
  else p0 k (blkIdx k q) (q % W k)

def center (k h : ℕ) : ℕ := X k + 2 * h

def intervalFilter (Q : Finset ℕ) (d a : ℕ) (l t : ℝ) (e f : Bool) : Finset ℕ :=
  Q.filter fun q =>
    q % d = a ∧
      (l < (q : ℝ) ∨ (e = true ∧ l = (q : ℝ))) ∧
      ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))

def mainTerm (d a : ℕ) (l t : ℝ) : ℝ :=
  if Nat.Coprime a d then (∫ y in l..t, 1 / Real.log y) / (Nat.totient d : ℝ) else 0

lemma JW_subset_J (k : ℕ) : JW k ⊆ J k :=
  Finset.filter_subset _ _

lemma Z0_subset_JW (k : ℕ) : Z0 k ⊆ JW k :=
  Finset.filter_subset _ _

lemma N0_subset_JW (k : ℕ) : N0 k ⊆ JW k :=
  Finset.filter_subset _ _

lemma B0_subset_JW (k : ℕ) : B0 k ⊆ JW k :=
  Finset.filter_subset _ _

lemma disjoint_Z0_N0 (k : ℕ) : Disjoint (Z0 k) (N0 k) := by
  rw [Finset.disjoint_left]
  intro q hqZ hqN
  have h1 : rough (X k) (X k - q) := (Finset.mem_filter.mp hqZ).2.2.1
  have h2 : ¬ rough (X k) (X k - q) := (Finset.mem_filter.mp hqN).2
  exact h2 h1

lemma disjoint_B0_Z0 (k : ℕ) : Disjoint (B0 k) (Z0 k) := by
  rw [Finset.disjoint_left]
  intro q hqB hqZ
  have h1 := (Finset.mem_filter.mp hqB).2.2.2
  have h2 := (Finset.mem_filter.mp hqZ).2.2.2
  rcases h2 with hp | hh
  · exact h1.1 hp
  · exact h1.2 hh

lemma disjoint_B0_N0 (k : ℕ) : Disjoint (B0 k) (N0 k) := by
  rw [Finset.disjoint_left]
  intro q hqB hqN
  have h1 : rough (X k) (X k - q) := (Finset.mem_filter.mp hqB).2.2.1
  have h2 : ¬ rough (X k) (X k - q) := (Finset.mem_filter.mp hqN).2
  exact h2 h1

end Fb09
