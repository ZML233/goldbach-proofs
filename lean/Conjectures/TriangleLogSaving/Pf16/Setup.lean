import Conjectures.Goldbach.CentralPositiveDensity

-- Basic16
noncomputable section
namespace PF
open scoped Classical symmDiff
def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
def E (X : ℕ) := (Finset.Ico X (2*X)).filter Even
def pool (X n : ℕ) := (Finset.Icc 3 n).filter fun l =>
  Nat.Prime l ∧ (Real.log X)^2 < (l:ℝ) ∧ ¬ l ∣ n ∧ l^3 ≤ n
def a (l x : ℕ) := if jacobiSym (x:ℤ) l = -1 then (1:ℕ) else 0
def chi (U : Finset ℕ) (q : ℕ) := (-1:ℝ)^(∑ l ∈ U, a l q)
def window (X : ℕ) := Finset.range (2*X)
def ip (Q : Finset ℕ) (u v : ℕ → ℝ) := ∑ q ∈ Q, u q * v q
def effective (T V W : Finset ℕ) (n m : ℕ) :=
  T.filter (fun p => (p ∈ V ∪ W) ∧ ¬(p ∈ V ∩ W ∧ n % p = m % p))
end PF
end

-- VDBase
noncomputable section
open scoped Classical symmDiff
namespace PF

abbrev Roots := (p : ℕ) → Finset (ZMod p)
def signP (p : ℕ) (z : ZMod p) : ℝ :=
  if jacobiSym (z.val : ℤ) p = -1 then -1 else 1
def loc (p : ℕ) (S : Finset (ZMod p)) (x : ℕ) :=
  ∏ z ∈ S, signP p (z - x)
def modP (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
def fieldProd (P : Finset ℕ) (S : Roots) (x : ℕ) := ∏ p ∈ P, loc p (S p) x
def diffRoots (S : Roots) (h : ℕ) : Roots := fun p =>
  S p ∆ (S p).image (fun z => z - (h : ZMod p))
def pairRoots (n b : ℕ) (V W : Finset ℕ) : Roots := fun p =>
  (if p ∈ V then {(n : ZMod p)} else ∅) ∆ (if p ∈ W then {(b : ZMod p)} else ∅)
def penalty (S : Roots) (s D p : ℕ) : ℝ :=
  if (S p).Nonempty then (s:ℝ)/p + 14 * D / Real.sqrt p else 1
def LocalBound : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ A : Finset (ZMod p), A.Nonempty →
    |∑ x ∈ Finset.range p, loc p A x| ≤ 14 * A.card * Real.sqrt p
def Blocks (X H : ℕ) (P : Finset ℕ) : ℕ → Finset ℕ → Prop
  | 0, D => D = P
  | s+1, D => ∃ A B : Finset ℕ, Disjoint A B ∧ D = A ∪ B ∧ H * modP A ≤ X ∧ Blocks X H P s B
def Envelope (X H : ℕ) (P : Finset ℕ) (s D : ℕ) (S : Roots) : ℝ :=
  1 / (H:ℝ) + (modP P:ℝ) / X + ∏ p ∈ P, penalty S s D p
def scale (X l r : ℕ) (f : ℕ → ℝ) : ℝ :=
  |∑ x ∈ Finset.Ico l r, f x| / (48 * X)
end PF
end

-- B16
noncomputable section
namespace Six
open scoped Classical symmDiff
open Filter
open PF (a rough E pool window chi ip)
def R (n : ℕ) := (Finset.range n).filter fun x =>
  n ≤ 3*x ∧ 2*x < n ∧ rough n x ∧ rough n (n-x)
def k (n : ℕ) := ⌊Real.log (R n).card / Real.log 2⌋₊
def good (X n : ℕ) := 4 ≤ (R n).card ∧ k n ≤ (pool X n).card
def cols (X n : ℕ) := (pool X n).filter fun l => ((pool X n).filter fun p => p < l).card < k n
def signT (T : Finset ℕ) (x y : ℕ) := (-1:ℝ)^(∑ p ∈ T, a p x * a p y)
def sign (X n x : ℕ) := signT (cols X n) x (n-x)
def S (δ : ℝ) (X : ℕ) := (E X).filter fun n =>
  good X n ∧ δ*n/(Real.log n)^2 ≤ ((R n).card:ℝ) ∧
  ∀ t ∈ ({-1,1} : Finset ℝ), δ*(R n).card ≤ (((R n).filter fun x => sign X n x = t).card:ℝ)
def mean (n : ℕ) (f : ℕ → ℝ) := (∑ x ∈ R n, f x)/((R n).card:ℝ)
def u (x : ℕ) := if Nat.Prime x then (1:ℝ) else 0
def v (n x : ℕ) := u (n-x)
def J (X n : ℕ) := mean n fun x =>
  (sign X n x - mean n (sign X n))*(u x - mean n u)*(v n x - mean n (v n))
def Goal16 : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    c*(E X).card ≤ ((S δ X).card:ℝ) ∧ (∑ n ∈ S δ X, |J X n|) < ε*(S δ X).card
def domain (x y : ℕ) : Prop := y ≤ 2*x ∧ x < y
def row (T : Finset ℕ) (α β : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.range n, if domain x (n-x) then α x * β (n-x) * signT T x (n-x) else 0
def primes (X : ℕ) (T : Finset ℕ) := ∀ p ∈ T, Nat.Prime p ∧
    (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2
def size (X : ℕ) (T : Finset ℕ) := Real.log X / 2 ≤ (T.card:ℝ) ∧
  (T.card:ℝ) ≤ Real.log X / Real.log 2 + 2
def bilinear : Prop := ∀ᶠ X : ℕ in atTop, ∀ (T : Finset ℕ), primes X T → size X T →
  ∀ α β : ℕ → ℝ, (∀ x, |α x| ≤ 1) → (∀ y, |β y| ≤ 1) →
    (∑ n ∈ E X, |row T α β n|) ≤ (X:ℝ)^2 / (Real.log X)^12
def eta (X : ℕ) := (Real.log (Real.log X)) ^ (-(2/3:ℝ))
def minSize (X : ℕ) := ⌈Real.log X / Real.log (Real.log X)⌉₊
def bits (T : Finset ℕ) (y : ℕ) := T.filter fun p => a p y = 1
def diff (T : Finset ℕ) (y z : ℕ) := bits T y ∆ bits T z
def vec (T : Finset ℕ) (γ : ℕ → ℝ) (y x : ℕ) : ℝ :=
  if domain x y then γ (x+y) * signT T x y else 0
def gram (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) (y z : ℕ) : ℝ :=
  ip (window X) (vec T γ y) (vec T γ z)
end Six
end

-- Gates
noncomputable section
namespace Six
open Filter
open scoped Classical symmDiff
def big (X : ℕ) := Real.exp (Real.log X / (1000 * Real.log (Real.log X)))
def smallR (X : ℕ) (T : Finset ℕ) := ⌈(T.card : ℝ) * (16 * eta X)^2⌉₊
def normG (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) (y z : ℕ) :=
  (gram X T γ y z / (2*X))^2
def ball (T : Finset ℕ) (r : ℕ) := T.powerset.filter fun A => A.card ≤ r
def hit (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) (y z : ℕ) : Prop :=
  ((diff T y z).card:ℝ) ≤ (1/2 - 2*eta X) * T.card ∧
  (X:ℝ)/(Real.log X)^60 ≤ |gram X T γ y z|
def many (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) (Y : Finset ℕ) :=
  (Y ×ˢ Y).filter fun yz => hit X T γ yz.1 yz.2
def middle (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) :=
  (many X T γ (PF.window X)).filter fun yz => minSize X ≤ (diff T yz.1 yz.2).card
def closePairs (X : ℕ) (T : Finset ℕ) :=
  (PF.window X ×ˢ PF.window X).filter fun yz => (diff T yz.1 yz.2).card < minSize X
def exceptional (X : ℕ) (T A : Finset ℕ) (γ : ℕ → ℝ) (d : ℕ) :=
  (PF.window X).filter fun y => y+d ∈ PF.window X ∧ diff T y (y+d) ⊆ A ∧
    minSize X ≤ (diff T y (y+d)).card ∧ (X:ℝ)/(Real.log X)^60 ≤ |gram X T γ y (y+d)|
def Rich (X : ℕ) (T : Finset ℕ) (γ α : ℕ → ℝ) (Y : Finset ℕ) : Prop :=
  Y ⊆ PF.window X ∧ (X:ℝ)/(Real.log X)^14 ≤ Y.card ∧
  ∀ y ∈ Y, 1/(Real.log X)^14 ≤ |PF.ip (PF.window X) α (vec T γ y) / (2*X)|
def FarBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, primes X T → size X T →
    ∀ γ : ℕ → ℝ, (∀ n, |γ n| ≤ 1) → (∀ n, 2*X ≤ n → γ n = 0) → ∀ A : Finset ℕ, A ⊆ T →
      (A.card:ℝ) ≤ (1-eta X)*Real.log X / (2*Real.log 2) →
      ∀ d : ℕ, ((exceptional X T A γ d).card : ℝ) ≤ (Real.log X)^130
def HeavyBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, primes X T → size X T →
    ∀ γ α : ℕ → ℝ, (∀ n, |γ n| ≤ 1) → (∀ n, |α n| ≤ 1) →
    ∀ Y : Finset ℕ, Rich X T γ α Y → 3 * (X:ℝ)^2 / big X ≤ (many X T γ Y).card
def band16 (X : ℕ) := (Finset.range (2*X)).filter fun (p : ℕ) => p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2
def plain (X n : ℕ) := ∀ p ∈ band16 X, ¬ p ∣ n
def evenSet (δ : ℝ) (X : ℕ) := (PF.E X).filter fun n =>
  plain X n ∧ good X n ∧ δ*n/(Real.log n)^2 ≤ ((R n).card:ℝ)
def boundRows : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ α β : ℕ → ℝ,
  (∀ x, |α x| ≤ 1) → (∀ y, |β y| ≤ 1) →
  (∑ n ∈ evenSet δ X, |∑ x ∈ R n, α x * β (n-x) * sign X n x|) ≤
    ε * (X:ℝ)^2/(Real.log X)^2
end Six
end
