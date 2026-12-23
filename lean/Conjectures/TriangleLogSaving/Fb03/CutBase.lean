import Conjectures.TriangleLogSaving.Pf17.Setup

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Real (log)
open Finset Filter

def P (n : ℕ) := (range n).filter fun p => Nat.Prime p ∧ n < 9*p^2 ∧ 25*p^2 ≤ 4*n
def M (n : ℕ) := (range n).filter fun m => Nat.Prime m ∧ 16*n < 25*m^2 ∧ m^2 ≤ n
def W (n : ℕ) := (Icc 1 (max 1 ⌊log (log n)⌋₊)).lcm id
def F (n : ℕ) (x : ℕ × ℕ) := if Nat.Prime (n-x.1*x.2) then (1:ℝ) else 0
def rect (n : ℕ) := P n ×ˢ M n
def H (n : ℕ) := ∑ x ∈ rect n, F n x
def avg (n : ℕ) (f : ℕ × ℕ → ℝ) (x : ℕ × ℕ) :=
  let B := (rect n).filter fun y => y.1 % W n = x.1 % W n ∧ y.2 % W n = x.2 % W n
  (∑ y ∈ B, f y) / B.card
def cells (n : ℕ) := (P n).powerset ×ˢ (M n).powerset
def normCut (n : ℕ) (f : ℕ × ℕ → ℝ) : ℝ :=
  if h : (cells n).Nonempty then (cells n).sup' h (fun z => |∑ x ∈ z.1 ×ˢ z.2, f x|) else 0
def K (n : ℕ) := normCut n (fun x => F n x - avg n (F n) x)
def E (X : ℕ) := (Ico X (2*X)).filter Even
def Y (X : ℕ) := Nat.sqrt (2*X) + 1
def pool (X : ℕ) := (Ioc (Y X/8) (Y X)).filter Nat.Prime
def limitQ (X : ℕ) := ⌊(log (2*X))^240⌋₊
def Local (n : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∀ x ∈ rect n, ∀ y ∈ rect n, y.1 % W n = x.1 % W n → y.2 % W n = x.2 % W n → f y = f x
def Many : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
  c*(X:ℝ)^2 ≤ (log X)^3 * ∑ n ∈ E X, H n
def Tiny (R : ℕ → ℕ → ℕ × ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
  (log X)^2 * (∑ n ∈ E X, normCut n (R X n)) ≤ ε*(X:ℝ)^2

def loc (p n a b : ℕ) : ℝ :=
  if n % p = (a*b) % p then -1 else 1 / ((p:ℝ) - 1)
def atom (q n a b : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, loc p n a b else 0
def model (Q n : ℕ) (x : ℕ × ℕ) := ∑ q ∈ Icc 1 Q, atom q n x.1 x.2
def tail (U X n : ℕ) (x : ℕ × ℕ) := ∑ q ∈ Ioc U (limitQ X), atom q n x.1 x.2
def core (X n : ℕ) (x : ℕ × ℕ) :=
  (Real.log (n-x.1*x.2:ℕ)) * F n x - model (limitQ X) n x
def TailSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ᶠ X : ℕ in atTop,
  (log X)^2 * (∑ n ∈ E X, normCut n (tail U X n)) ≤ ε*(X:ℝ)^2

def reduced (d : ℕ) := (range d).filter fun x => Nat.Coprime x d
def gram (q r n a b : ℕ) : ℝ :=
  𝔼 m ∈ reduced (Nat.lcm q r), atom q n a m * atom r n b m
def mass (q r : ℕ) : ℝ :=
  let d := Nat.lcm q r
  𝔼 n ∈ range d, 𝔼 a ∈ reduced d, 𝔼 b ∈ reduced d, |gram q r n a b|
def TailMass := ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ Q : ℕ,
  (∑ q ∈ Ioc U Q, ∑ r ∈ Ioc U Q, mass q r) ≤ ε

abbrev Z (X : ℕ) := ZMod (4*X+1)
def signal (X : ℕ) (z : Z X) : ℝ :=
  if z.val ∈ Ioc ((2*X)/4-1) (2*X) then
    (if Nat.Prime z.val then Real.log z.val else 0) - model (limitQ X) z.val (0,0) else 0
def row {X : ℕ} (f : Z X → ℝ) (z : Z X) (i j : ℕ) : ℝ :=
  f (z - (i : Z X)*j)
def cycle {X : ℕ} (f : Z X → ℝ) (z : Z X) : ℝ :=
  𝔼 i ∈ range (Y X), 𝔼 u ∈ range (Y X), 𝔼 j ∈ range (Y X), 𝔼 v ∈ range (Y X),
    row f z i j * row f z u j * row f z i v * row f z u v
def dirs (X : ℕ) := Ico (-(Y X:ℤ)) (Y X:ℤ)
def law (X : ℕ) (s : Z X) : ℝ :=
  ((4*X+1:ℕ):ℝ) * (𝔼 a ∈ dirs X, 𝔼 i ∈ range (Y X), 𝔼 j ∈ range (Y X),
    if (a:Z X) * ((i:Z X)-j) = s then (1:ℝ) else 0)
def box {X : ℕ} (f : Z X → ℝ) (s t : Z X) : ℝ :=
  𝔼 z, f z * f (z+s) * f (z+t) * f (z+s+t)
def boxMean {X : ℕ} (f : Z X → ℝ) : ℝ :=
  𝔼 s, 𝔼 t, law X s * law X t * box f s t
def fourth {X : ℕ} (f : Z X → ℝ) := 𝔼 z, (f z)^4
def tf {X : ℕ} (f : Z X → ℝ) (k : Z X) : ℂ :=
  𝔼 z, (f z:ℂ) * ZMod.stdAddChar (k*z)
def Flat : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ k : Z X,
  ‖tf (signal X) k‖ ≤ C / (log X)^100
def Moment : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, fourth (signal X) ≤ C*(log X)^4
def LawBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  (𝔼 s, (law X s)^2) ≤ C * (log X)^3

end Rect
end
