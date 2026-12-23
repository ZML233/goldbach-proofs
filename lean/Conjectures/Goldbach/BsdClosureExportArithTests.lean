import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosureSeedEcEnv

/-!
# Arithmetic tests export repair (HW.Tests and Window cell tests)

Definitions are transcribed from the source snapshot
OAI/NumberTheory/RankCircuits/ (openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2):
Analytic/HW.lean, Analytic/HW/Local.lean, Window/Cell/Tests.lean,
Window/Cell/Palette.lean, Window/Rail/Basic.lean, Window/Echo/Angle.lean,
Window/Kernel.lean, Window/Heat (Clip, Cov, Gauss, Mixed, Pair),
Window/Thin (Collapse, Spacing).

Unified namespace: Conjectures.Bsd.SeedTests, with the source sub-namespaces
Window and HW preserved below it.
-/

noncomputable section

open Filter MeasureTheory Real ProbabilityTheory
open scoped Topology
open Conjectures.Bsd.SeedPlace
open Conjectures.Bsd.SeedECEnv

namespace Conjectures.Bsd.SeedTests

namespace Window

/-! ## Kernel and prime-power data (Window/Kernel) -/

def width : ℝ := 1 / 10

def tent (x : ℝ) : ℝ := max (width - |x|) 0

/-- Pairs first- or second-power. -/
abbrev PPIdx := Nat.Primes × Bool

def ppow (q : PPIdx) : ℕ := if q.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := log (p.val : ℝ)

def shift (q : PPIdx) : ℝ := ppow q * logp q.1

def weight (q : PPIdx) : ℝ := logp q.1 * exp (-shift q / 2)

lemma width_pos : 0 < width := by norm_num [width]

lemma width_lt_half : width < (1:ℝ)/2 := by norm_num [width]

lemma half_le_logp (p : Nat.Primes) : (1:ℝ)/2 ≤ logp p := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  exact h.trans (log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

lemma logp_pos (p : Nat.Primes) : 0 < logp p := by linarith [half_le_logp p]

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q :=
  le_mul_of_one_le_left (logp_pos q.1).le (by unfold ppow; split <;> norm_num)

lemma width_lt_shift (q : PPIdx) : width < shift q :=
  width_lt_half.trans_le ((half_le_logp q.1).trans (logp_le_shift q))

lemma weight_pos (q : PPIdx) : 0 < weight q :=
  mul_pos (logp_pos _) (exp_pos _)

lemma finite_logp_le (x : ℝ) : Set.Finite {p : Nat.Primes | logp p ≤ x} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
  intro p (hp : logp p ≤ x)
  have h : (p.val : ℝ) ≤ n := by
    calc
      _ = exp (logp p) := (exp_log (by exact_mod_cast p.property.pos)).symm
      _ ≤ exp x := exp_le_exp.mpr hp
      _ ≤ n := hn.le
  change p.val ≤ n
  exact_mod_cast h

lemma finite_shift_le (x : ℝ) : Set.Finite {q : PPIdx | shift q ≤ x} :=
  ((finite_logp_le x).prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset
    (fun q h => ⟨(logp_le_shift q).trans h, trivial⟩)

lemma patch_finite (S : Set Nat.Primes) (d : ℝ) :
    Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d - shift q| ≤ 1} :=
  (finite_shift_le (d+1)).subset (by
    rintro q ⟨-, h⟩
    change shift q ≤ d + 1
    linarith [(abs_le.mp h).1])

def patch (S : Set Nat.Primes) (d : ℝ) : Finset PPIdx := (patch_finite S d).toFinset

def kernel (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) : ℝ :=
  ∑ q ∈ patch S d, weight q * tent (d - shift q) * f q

def tentMoment : ℝ :=
  (∫ x in Set.Ioc 0 width, exp (x/2)) * (∫ x in Set.Ioc 0 width, exp (-x/2))

/-- Scalar prime error kernel on positive half-line. -/
def Z (S : Set Nat.Primes) (d : ℝ) : ℝ :=
  kernel S (fun _ => 1) d - tentMoment * (exp (d/2) + exp (-d/2))

/-- Angle at prime power. -/
def ppAngle (θ : Nat.Primes → ℝ) (q : PPIdx) : ℝ := ppow q * θ q.1

def K (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : ℝ → ℝ :=
  fun d => kernel S (fun q => 2 * cos (ppAngle θ q)) d

def polyBound (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C * (1+x)^n

def lap (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), exp (-σ*x) * f x

/-- Input on scalar primes. -/
structure KernelFacts (S : Set Nat.Primes) : Prop where
  patch_mass : ∃ C : ℝ, 0 < C ∧ ∀ d, ∑ q ∈ patch S d, weight q ≤ C * exp (d/2)
  poly_Z : polyBound (Z S)
  lap_Z : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in 𝓝[>] 0, |lap (Z S) σ| ≤ C

/-- Target scores for prime kernel. -/
structure RadialScores (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ) : Prop where
  poly_K : polyBound (K S θ)
  lap_K : ∀ c : ℝ, c < r → ∀ᶠ σ in 𝓝[>] 0, σ * lap (K S θ) σ ≤ -(width^2) * c

/-! ## Saturation, Gaussian pair measure, mixed kernel (Window/Heat) -/

/-- Saturation to the interval, extended oddly. -/
def clip (a x : ℝ) : ℝ := (|a+x| - |a-x|) / 2

abbrev gauss : Measure ℝ := gaussianReal 0 2

def pairAt (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, cos θ * z.1 + sin θ * z.2)

def pair (θ : ℝ) : Measure (ℝ × ℝ) := (gauss.prod gauss).map (pairAt θ)

def clipCov (θ a b : ℝ) : ℝ :=
  ∫ z, clip a z.1 * clip b z.2 ∂pair θ

def mass (S : Set Nat.Primes) (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q

def mixed (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) : ℝ :=
  kernel S (fun q => clipCov (ppAngle θ q) a b) d

/-- Common polynomial bound. -/
def MixedBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d B : ℝ) : Prop :=
  |K S θ d| ≤ B ∧ ∀ a b, |mixed S θ d a b| ≤ B

def MixedPoly (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d (C * (1+d)^n)

/-! ## Spacing and off-diagonal sums (Window/Thin) -/

section Thin

variable {ι : Type*}

def Spaced (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

structure Separated (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

def off (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

end Thin

/-! ## Rails (Window/Rail/Basic) -/

abbrev RailPoint := ℝ × ℝ × ℝ

def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * v.1 + sin θ * v.2, -sin θ * v.1 + cos θ * v.2)

def railShift (d θ : ℝ) (z : RailPoint) : RailPoint :=
  (z.1 + d, rot θ z.2)

structure Rail (d θ : ℝ) where
  μ : Measure RailPoint
  marginal : MeasurePreserving (fun z => (z.1, z.2.1)) μ (volume.prod gauss)
  invariant : MeasurePreserving (railShift d θ) μ μ

namespace Rail

variable {d θ : ℝ} (R : Rail d θ)

def strip (s : Set ℝ) : Measure RailPoint := R.μ.restrict (Prod.fst ⁻¹' s)

end Rail

/-! ## Traces, colors, tracks, and geometric scales (Window/Cell/Tests) -/

/-- Twist bit at each prime. -/
abbrev Color := Nat.Primes → Bool

def clear : Color := fun _ => false

def colored (θ : Nat.Primes → ℝ) (χ : Color) (p : Nat.Primes) : ℝ :=
  if χ p then θ p + π else θ p

def hue (χ : Color) (q : PPIdx) : ℝ :=
  (if χ q.1 then (-1:ℝ) else 1) ^ ppow q

/-- Rails at primes in S. -/
structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p ∈ S, Rail (logp p) (θ p)

namespace Tracks

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

open Classical in
def strip (R : Tracks S θ) (p : Nat.Primes) (s : Set ℝ) : Measure RailPoint :=
  if h : p ∈ S then (R.rail p h).strip s else 0

end Tracks

def band := Set.Ioc 0 width

/-- Cell crossing interval for cells with end-grid coordinates x,y (lower ends),
translated by t. -/
def stripe (x y : ℝ) (q : PPIdx) (t : ℝ) :=
  Set.Ioc (t + max x (y-shift q)) (t + min x (y-shift q) + width)

def bank (X : ℝ) : ℝ := 10^5 * X^4
def jitter (X : ℝ) : ℝ := (2 * ⌈exp (100*X)⌉₊ : ℝ)⁻¹
def jitWeight (X : ℝ) := jitter X ^ 2 / 3

abbrev Style := ℝ × ℝ

abbrev Two := Style × Style

/-! ## Palette (Window/Cell/Palette + Window/Cell/Tests) -/

/-- A palette of clip radii: an intended number of subtiles in each
cell (giving a phase period), and bounded positive radii with a sampling law. -/
structure Palette where
  n : ℕ
  np : 0 < n
  c : ℝ → ℝ
  meas : Measurable c
  cap : ℝ
  mem : ∀ x, c x ∈ Set.Ioc 0 cap
  base : Measure ℝ
  prob : IsProbabilityMeasure base

namespace Palette

def period (P : Palette) : ℝ := width / (P.n : ℝ)

lemma period_pos (P : Palette) : 0 < P.period :=
  div_pos width_pos (by exact_mod_cast P.np)

def wrap (P : Palette) : ℝ → ℝ := toIocMod P.period_pos 0

def unif (P : Palette) : Measure ℝ :=
  (ENNReal.ofReal P.period)⁻¹ • volume.restrict (Set.Ioc 0 P.period)

/-- The style at relative coordinate t. -/
def atStyle (P : Palette) (t : ℝ) (a : Style) : Style := (P.wrap (t + a.1), a.2)

def z (P : Palette) (x : ℝ) : ℝ := exp (P.wrap x / 2)

def C (P : Palette) (a : Style) : ℝ := P.z a.1 * P.c a.2

def norm (P : Palette) : ℝ := ∫ x, exp (-P.wrap x) ∂P.unif

def f (P : Palette) (x : ℝ) : ℝ := exp (-P.wrap x) / P.norm

/-- Bank with style variation. -/
def b (P : Palette) (X : ℝ) (a : Style) : ℝ := bank X * P.z a.1

/-- Scalar profile. -/
def fb (P : Palette) (X : ℝ) (a : Style) : ℝ := P.f a.1 * P.b X a

def ff (P : Palette) (a : Two) : ℝ := P.f a.1.1 * P.f a.2.1

/-- Crossing payoff on two styles and velocities. h = mark product times hue. -/
def payoff (P : Palette) (X : ℝ) (h : ℝ) (a : Two) (u v : ℝ) : ℝ :=
  P.ff a * (P.b X a.1 * P.b X a.2 +
    h * (clip (P.C a.1) u * clip (P.C a.2) v) +
    jitWeight X * (clip (P.C a.1 / jitter X) u * clip (P.C a.2 / jitter X) v))

/-- Moment for the scalar correction. -/
def moment (P : Palette) (X : ℝ) (a : Style) (g : ℝ → ℝ) : ℝ :=
  ∫ z in band, P.fb X (P.atStyle z a) * g z

def charge (P : Palette) (X : ℝ) (d : ℝ) (a : Two) : ℝ :=
  exp (d/2) *
    (P.moment X a.1 (fun z => exp (-z/2)) * P.moment X a.2 (fun z => exp (z/2))) +
  exp (-d/2) *
    (P.moment X a.1 (fun z => exp (z/2)) * P.moment X a.2 (fun z => exp (-z/2)))

/-- Reward at one prime-power. -/
def reward {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (q : PPIdx) (x y i t : ℝ) (a : Two) : ℝ :=
  ∫ z, P.payoff X (i * hue χ q)
    (P.atStyle (z.1 - (t+x)) a.1, P.atStyle (z.1 + shift q - (t+y)) a.2)
    z.2.1 (rot (ppAngle θ q) z.2).1
    ∂R.strip q.1 (stripe x y q t)

/-- Cell score for x<y at translation t with mark product i. -/
def cellScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) : ℝ :=
  (∑ q ∈ patch S (y-x), weight q * P.reward X R χ q x y i t a) -
    P.charge X (y-x) a

/-- Score with echoes but omitting echo-echo. -/
def echoScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  P.cellScore X R χ x y i t a + exp (-g / 2) * (
    P.cellScore X R χ (x-g) y (ζ*i) t a +
    P.cellScore X R χ (y-g) x (ζ*i) t a.swap)

def sortedScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  if x < y then P.echoScore X R χ ζ g x y i t a
  else P.echoScore X R χ ζ g y x i t a.swap

end Palette

/-- spin=false in Rank; otherwise each cell has mark plus or minus. -/
def mark (spin a b : Bool) : ℝ :=
  if spin = true ∧ a ≠ b then -1 else 1

/-- Layout inequality for a gap. -/
def LayoutBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (spin : Bool)
    (P : Palette) (X U D c ζ g : ℝ) : Prop :=
  ∃ R : Tracks S θ,
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
      ∀ (t : ℝ) (a : Fin n → Style),
        off s m (fun i j =>
          P.sortedScore X R χ ζ g (x i) (x j) (mark spin (σ i) (σ j)) t (a i, a j) +
          (width^2 * c - X⁻¹/4)) ≤
          D * ∑ i ∈ s, m i ^ 2

/-- Inequality for all sufficiently large and accurate echoes of sign ζ. -/
def CellBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (spin : Bool)
    (P : Palette) (X U D c ζ : ℝ) : Prop :=
  ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - -ζ| < δ →
      LayoutBound S θ χ spin P X U D c ζ (2 * k * logp p)

/-- Two-sign tests in a short span. -/
def CellShort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∀ ζ, ζ = 1 ∨ ζ = -1 → CellBound S θ χ true P X X (X^10) 0 ζ

/-- Wide-span tests including rank debit. -/
def CellLong (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → (∀ a, 2*X^4 ≤ P.c a) → P.n = 1 →
      CellBound S θ χ true P X (X^(k+3)) (X^10) 0 1 ∧
      CellBound S θ χ false P X (X^(k+3)) (X^k) c' 1

structure CellTests (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop where
  raw : CellShort S θ clear
  twist : CellShort S θ χ
  long : CellLong S θ χ r

/-! ## Trace angles (Window/Echo/Angle) -/

structure TraceAngle (p : Nat.Primes) (θ : ℝ) : Prop where
  large : 4 < p.val
  mem : θ ∈ Set.Icc 0 π
  integral : ∃ a : ℤ, 2 * √(p.val : ℝ) * cos θ = a

end Window

/-! ## HW numbers and tests (Analytic/HW) -/

namespace HW

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Polynomial ℤ :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

/-- The good-factor formula with a specified angle. -/
def Nice (E : WeierstrassCurve ℚ) (p : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ s, den E p s =
    1 - ((2 * Real.sqrt p.val * Real.cos θ : ℝ) : ℂ) * basePow p s + p.val * (basePow p s)^2

/-- Runs cell tests for each environment, on some cofinite set avoiding
an arbitrary finite initial segment or exceptions. -/
def Tests : Prop :=
  ∀ e : Env, ∀ r : ℕ, (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ Window.CellTests S e.θ e.flip r

end HW

end Conjectures.Bsd.SeedTests

namespace Conjectures.Goldbach

/-- Carrier: source Analytic/HW/Lap.lean:29-30 test_norm, with test inlined. -/
theorem BsdClosureExportArithTests (f : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    ‖Complex.exp (-s * x) * f x‖ = Real.exp (-s.re * x) * |f x| := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real]
  congr 1
  have h : (-s * x).re = -s.re * x := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h]

end Conjectures.Goldbach
