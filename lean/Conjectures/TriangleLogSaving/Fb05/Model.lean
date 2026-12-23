import Conjectures.TriangleLogSaving.Pf17.Setup

noncomputable section
namespace Band
open Finset Filter
open scoped Classical
open Real (log exp)

def lam (x : ℕ) : ℝ := (-1:ℝ)^x.primeFactorsList.length
def acc (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, f i
def L (n : ℕ) := acc lam n
def W (n : ℕ) := acc (fun i => lam i * log i) n
def kernel (d : ℕ) : ℝ := 1 + lam d * ArithmeticFunction.vonMangoldt d
def M (n : ℕ) := acc kernel n
def D (n : ℕ) := ⌊exp (√(√(log n)))⌋₊
def part1 (n : ℕ) : ℝ := ∑ d ∈ Icc 1 (D n), kernel d * L (n/d)
def part2 (n : ℕ) : ℝ := ∑ m ∈ Icc 1 (n / D n), lam m * (M (n/m) - M (D n))
def Strong (f : ℕ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
  |f n| ≤ (n:ℝ)/(log n)^k
def Reg (f : ℕ → ℝ) (k : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n : ℕ in atTop, |f n| ≤ C * (n:ℝ) / (√(log n))^k
def Soft (f : ℕ → ℝ) (k : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n : ℕ in atTop, |f n| ≤ C * (n:ℝ) * √(log n) / (√(log n))^k

def box (n : ℕ) := Ioc ((n-1)/4) ((n-1)/2)
def pool (n : ℕ) := (box n).filter Odd
def AP (n d : ℕ) := (pool n).filter fun x => d ∣ x
def A (n : ℕ) := Nat.nthRoot 3 n + 1
def B (n : ℕ) := Nat.nthRoot 5 (n^2) + 1
def C (n : ℕ) := Nat.nthRoot 25 (n^12) + 1
def left (n : ℕ) := (Ico (A n) (B n)).filter Nat.Prime
def right (n : ℕ) := (Ico (B n) (C n)).filter Nat.Prime
def offset (n : ℕ) : ℝ :=
  (∑ p ∈ left n, 1/((p:ℝ)-1)) - ∑ p ∈ right n, 1/((p:ℝ)-1)
def tag (n x : ℕ) : ℝ :=
  ((left n).filter (· ∣ x)).card - (((right n).filter (· ∣ x)).card:ℝ)
def bias (n x : ℕ) : ℝ := tag n x - offset n
def t : ℝ := 49/100
def primes (n : ℕ) := (Icc 3 n).filter Nat.Prime
def mulset (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def coeff (s : Finset ℕ) : ℝ := ∏ p ∈ s, 1/((p:ℝ)-2)
def euler (n : ℕ) : ℝ := ∏ p ∈ primes n, (1+1/((p:ℝ)*((p:ℝ)-2)))
def g (n x : ℕ) : ℝ := ∏ p ∈ (primes n).filter (· ∣ x), (1+1/((p:ℝ)-2))
def wt (n x : ℕ) : ℝ := g n x * (1 + t * lam x * bias n x)
def li (n : ℕ) := ∫ u in ((n:ℝ)/2)..(3*(n:ℝ)/4), 1/log u
def scal (n : ℕ) : ℝ := 8 * li n / ((n:ℝ) * euler n)
def prob (n x : ℕ) : ℝ := scal n * wt n x
def aim (n d : ℕ) : ℝ := (n:ℝ) * euler n / (8 * d.totient)
def cap (n : ℕ) : ℝ := (n:ℝ) / (4 * log n)
def scale (n : ℕ) : ℝ := (n:ℝ) / (log n)^2
def rough (n x : ℕ) := A n ≤ x.minFac
def hit (n x : ℕ) := x.minFac < B n
def R (n : ℕ) := (pool n).filter (rough n)
def H (n : ℕ) := (R n).filter (hit n)
def roughs (n c : ℕ) := (box n).filter fun x => c ≤ x.minFac
def GoodBase : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, Odd d → d^50 ≤ n^49 →
    |(∑ x ∈ AP n d, g n x) - aim n d| ≤ n/((d:ℝ)*(log n)^k) ∧
    |∑ x ∈ AP n d, g n x * lam x| ≤ n/((d:ℝ)*(log n)^k)
def GoodWt : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
   (∀ d : ℕ, Odd d → d^2 ≤ n →
     |(∑ x ∈ AP n d, wt n x) - aim n d| ≤ n/((d:ℝ)*(log n)^k)) ∧
   ∀ d : ℕ, Odd d → d^3 ≤ n →
     |∑ x ∈ AP n d, wt n x * lam x| ≤ n/((d:ℝ)*(log n)^k)
def GapWt : Prop := ∀ᶠ n : ℕ in atTop,
   cap n ≤ ∑ x ∈ R n, wt n x ∧
   (101/100:ℝ)*(∑ x ∈ R n, wt n x) ≤ 4*(∑ x ∈ H n, wt n x)
def RoughApprox : Prop := ∀ᶠ n : ℕ in atTop,
  |((roughs n (A n)).card:ℝ) - (1693/1000) * cap n| ≤ cap n/1000 ∧
  |((roughs n (B n)).card:ℝ) - (14055/10000) * cap n| ≤ cap n/1000 ∧
  |((roughs n (C n)).card:ℝ) - (108/100) * cap n| ≤ cap n/1000
def Normal : Prop := ∀ᶠ n : ℕ in atTop,
   1/(2*log n) ≤ scal n ∧ scal n ≤ 4/log n ∧ 1 ≤ euler n ∧ euler n ≤ 2
def Vanish (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |f n| ≤ ε
def Bounded : Prop := ∀ᶠ n : ℕ in atTop, ∀ x ∈ pool n, 0 ≤ prob n x ∧ prob n x ≤ 1

theorem lam_abs (i : ℕ) : |lam i| = 1 := by simp [lam, abs_pow]
theorem lam_sq (i : ℕ) : (lam i)^2 = 1 := by rw [← sq_abs, lam_abs, one_pow]
theorem lam_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    lam (i*j) = lam i * lam j := by
  simp only [lam, ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_mul hi.ne' hj.ne', pow_add]
end Band
end
