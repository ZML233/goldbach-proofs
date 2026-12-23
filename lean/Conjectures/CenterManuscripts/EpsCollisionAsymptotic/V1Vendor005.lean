import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor003
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor004
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor000

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.ArithmeticGraph =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

structure Data where
  X : ℝ
  L : ℝ
  W : ℝ
  J : ℕ
  bands : Fin J → Finset ℕ
  Q : Finset ℕ
  h : ℕ
  l : ℕ
  b : ℤ

namespace Data

variable (G : Data)

def P := univ.biUnion G.bands
def D : Finset ℕ :=
  (univ : Finset ((i : Fin G.J) → G.bands i)).image fun t => ∏ i, (t i : ℕ)
def η := exp (-(G.J : ℝ))
def K := exp (4 * (G.J : ℝ))
def V := ∏ i, ∑ p ∈ G.bands i, (p : ℝ)⁻¹
def S := ∏ p ∈ G.Q, (1 + 4 / (p : ℝ))
def bins := Icc 0 ⌊100 * G.L / G.η⌋₊
def T (j : ℕ) := G.X * exp (j * G.η)
def M := ⌈exp (103 * G.L)⌉₊
def blockSite (t i : ℕ) := t + i + 1

def binPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  (G.D ×ˢ (G.Q.powerset.image paddingProduct)).filter fun x =>
    let y := log ((x.1 * x.2 : ℕ) : ℝ)
    (x.2.primeFactors.card : ℝ) ≤ 100 * log G.L ∧
      j * G.η ≤ y ∧ y < (j + 1 : ℕ) * G.η

def degree (R : Finset ℕ) (n : ℤ) := (R.filter fun p : ℕ => (p : ℤ) ∣ n).card
def siteWeight (n : ℤ) := (5 : ℝ) ^ degree G.Q n
def u (q : ℕ) := (4 : ℝ) ^ q.primeFactors.card
def incidence (p : ℕ) (n : ℤ) : ℝ := if (p : ℤ) ∣ n then 1 else 0
def centered (d : ℕ) (n : ℤ) := ∏ p ∈ d.primeFactors, (incidence p n - (p : ℝ)⁻¹)
def envelope (d : ℕ) (n : ℤ) := ∏ p ∈ d.primeFactors, (incidence p n + (p : ℝ)⁻¹)

abbrev Step := Bool × (ℕ × ℕ)

def displacement (s : Step) : ℤ :=
  (if s.1 then 1 else -1) * (G.h : ℤ) * s.2.2 * s.2.1

def reverseWalk (w : List Step) : List Step :=
  w.reverse.map fun s => (!s.1, s.2)

def forwardProhibited (w : List Step) : Prop :=
  3 ≤ w.length ∧ w.length ≤ ⌊G.L ^ (1/10 : ℝ)⌋₊ ∧
  (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(by omega)).2.1 ≠ (w[i+1]'hi).2.1) ∧
  (∀ p ∈ G.P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
    p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ∧
  ∃ (first last : Step), w.head? = some first ∧ w.getLast? = some last ∧
    ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
      ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧
        (p : ℤ) ∣ ((w.drop a).map G.displacement).sum

def rareSite (j : ℕ) (n : ℤ) : Prop :=
  ∃ w : List Step, G.forwardProhibited w ∧
    (∀ v : List Step, v <:+: w → v.length < w.length →
      ¬G.forwardProhibited v ∧ ¬G.forwardProhibited (reverseWalk v)) ∧
    ∀ i : Fin w.length, w[i].2 ∈ G.binPairs j ∧
      ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map G.displacement).sum

def density (j d : ℕ) (n : ℤ) :=
  binDensity G.Q (fun _ => 0) (j * G.η) ((j+1 : ℕ) * G.η) d n

def traceKeep (j d : ℕ) (n : ℤ) : Prop :=
  (degree G.Q n : ℝ) ≤ 400 * log G.L ∧ G.density j d n ≤ G.K / G.L ∧ ¬G.rareSite j n

def keep (j d : ℕ) (n : ℤ) : Prop :=
  G.traceKeep j d n ∧ (degree G.P n : ℝ) ≤ 6 * G.W * G.J

def arrival (n d q : ℕ) := n + G.h * q * d

def keepPair (j n d q : ℕ) : Prop := G.keep j d n ∧ G.keep j d (G.arrival n d q)

def congruent (n d q : ℕ) : Prop := (n : ℤ) ≡ G.b * q * d [ZMOD (G.l : ℤ)]

def forwardEdge (j t : ℕ) (e : G.binPairs j) : Matrix (Fin G.M) (Fin G.M) ℂ :=
  fun i i' =>
    let n := blockSite t i.val
    let n' := blockSite t i'.val
    let d := e.val.1
    let q := e.val.2
    if n' = G.arrival n d q ∧ q ∣ n ∧ G.congruent n d q ∧
        G.traceKeep j d n ∧ G.traceKeep j d n' then
      ((G.L * u q * centered d n / sqrt (G.siteWeight n * G.siteWeight n') : ℝ) : ℂ)
    else 0

def label (j : ℕ) (e : G.binPairs j) : G.D :=
  ⟨e.val.1, (mem_product.mp (mem_filter.mp e.property).1).1⟩

def wordMoment (j : ℕ) : ℝ :=
  let k := ⌊G.L⌋₊
  let N := ⌊G.T j⌋₊
  let B t := orientedNB (G.label j) (G.forwardEdge j t)
  ∑ i, ∑ i', ∑ w : Fin k → (G.binPairs j) ⊕ (G.binPairs j),
    ∑ v : Fin k → (G.binPairs j) ⊕ (G.binPairs j),
      ‖∑ t ∈ range N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
        (wordOperator (B t) w i i' * star (wordOperator (B t) v i i'))‖

def deletedEnvelope (j : ℕ) : ℝ :=
  (G.T j)⁻¹ * ∑ n ∈ Icc 1 ⌊G.T j⌋₊, ∑ e ∈ G.binPairs j,
    if e.2 ∣ n ∧ ¬G.keepPair j n e.1 e.2 then u e.2 * envelope e.1 n else 0

def Admissible (A : ℝ) : Prop :=
  1 ≤ G.L ∧ exp (G.L ^ A) ≤ G.X ∧ 1 ≤ G.h ∧ (G.h : ℝ) ≤ G.L ^ (1/100 : ℝ) ∧
  1 ≤ G.l ∧ (G.l : ℝ) ≤ exp G.L ∧
  G.Q = (Nat.primesLE ⌊exp G.L⌋₊).filter (fun p : ℕ =>
    G.L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
  (∀ p ∈ G.Q ∪ G.P, p.Coprime (G.l * G.h)) ∧
  (∀ i i', i ≠ i' → Disjoint (G.bands i) (G.bands i')) ∧
  1 ≤ G.J ∧ (G.J : ℝ) ≤ log G.L / (1200 * G.W) ∧
  (∀ i, let mass := ∑ p ∈ G.bands i, (p : ℝ)⁻¹
        G.W ≤ mass ∧ mass ≤ 2 * G.W) ∧
  ∃ Y : Fin G.J → ℝ, (∑ i, Y i) < 2 * G.L ∧ ∀ i, ∀ p ∈ G.bands i,
    p.Prime ∧ p % 5 = 1 ∧ G.L ^ (199/200 : ℝ) ≤ log p ∧ log p ≤ Y i ∧ log p ≤ G.L

end Data
end
end AllScalesEPSElliott.Stage2Graph

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.LiteratureInputs =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.LiteratureInputs with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Filter Real
open scoped Topology

noncomputable section

def primeMass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

def primesTo (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

def thetaModFive (ones : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ (primesTo x).filter (fun p => decide (p % 5 = 1) = ones), log p

structure ModFiveThetaInput : Prop where
  estimate : ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ ones : Bool,
    |thetaModFive ones x - (if ones then 1/4 else 3/4) * x| ≤
      B * x * exp (-c * √(log x))

structure MertensInput : Prop where
  estimate : ∃ M : ℝ, ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    |primeMass (primesTo x) - log (log x) - M| ≤ B / log x

def archPhase (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((t * log n : ℝ) * Complex.I)

def twistedChar {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * archPhase t n

def mrtQ (X H : ℝ) : ℝ := min ((log X) ^ (1 / 125 : ℝ)) ((log H) ^ 5)

def mrtDistance (f : ℕ → ℂ) (X Q : ℝ) : ℝ :=
  sInf {v | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ χ : DirichletCharacter ℂ q,
    ∃ t : ℝ, |t| ≤ X ∧ v = squaredDistance f (twistedChar χ t) X}

def shortSum (f : ℕ → ℂ) (α H x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊, f n * additiveChar α n

structure MRTShortExponentialInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b) →
    ∀ α : ℝ, (∫ x in (0 : ℝ)..X, ‖shortSum f α H x‖) ≤ B * H * X *
      (exp (-mrtDistance f X (mrtQ X H) / 20) +
        log (log H) / log H + 1 / (log X) ^ (1 / 700 : ℝ))

def vkBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (3/4 : ℝ)) ≤ (p : ℝ))

def pntBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (1/2 : ℝ)) < (p : ℝ))

structure ColemanVKPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ q : ℕ,
    0 < q → (q : ℝ) ≤ (log (2 * X^2)) ^ (1/125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^2 →
    χ ≠ 1 ∨ 2 * log (log X) ≤ |t| →
    ‖∑ p ∈ vkBand X, twistedChar χ t p / (p : ℂ)‖ ≤ B

structure ClassicalPNTPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
    (log X) ^ (-(1/2) : ℝ) ≤ |t| → |t| < 2 * log (log X) →
    ‖∑ p ∈ pntBand X, archPhase t p / (p : ℂ)‖ ≤ B

structure FundamentalSieveLemmaInput : Prop where
  estimate : ∃ C > (0 : ℝ), ∀ (z D X : ℝ) (K : Finset ℤ) (bad : ℕ → Finset ℕ),
    2 ≤ z → z < D → 0 < X →
    (∀ p ∈ primesTo z, (bad p).card ≤ min 2 (p-1) ∧ ∀ a ∈ bad p, a < p) →
    (∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) → (d : ℝ) < D →
      let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
      |((K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card : ℝ) -
        X * ν / d| ≤ ν) →
    let V := ∏ p ∈ primesTo z, (1 - ((bad p).card : ℝ)/p)
    |((K.filter (fun n => ∀ p ∈ primesTo z, (n % (p : ℤ)).toNat ∉ bad p)).card : ℝ) -
      X * V| ≤ C * (X * V * exp (-(log D / log z)) + D * log D)

structure SmoothNumberTailInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (N z : ℕ) (T : ℝ),
    2 ≤ z → (z : ℝ) ≤ T → T ≤ N →
    (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      B * N * exp (-c * log T / log z)

structure OpenAI007WordwiseTraceAndCutInput : Prop where
  estimate : ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Ccut > (0 : ℝ),
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    ∀ᶠ L : ℝ in atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      (∀ j ∈ G.bins, G.wordMoment j ≤
        (G.K * (C₂ * sqrt W) ^ G.J) ^ (2 * ⌊L⌋₊)) ∧
      (∑ j ∈ G.bins, G.deletedEnvelope j) ≤ Ccut * G.S * G.V *
        (2 ^ G.J * (G.K⁻¹ + L ^ (-100 : ℝ) + exp (-2 * W * G.J)) +
          exp (-(L ^ (9/10 : ℝ)))) ∧
      ∀ j ∈ G.bins, ∀ i : Fin G.M,
        let N := ⌊G.T j⌋₊
        (∑ t ∈ Finset.range N,
          let n : ℤ := Stage2Graph.Data.blockSite t i.val
          if (Stage2Graph.Data.degree G.Q n : ℝ) ≤ 400 * log L then G.siteWeight n else 0) ≤
            2 * (N : ℝ) * G.S

end

end AllScalesEPSElliott
