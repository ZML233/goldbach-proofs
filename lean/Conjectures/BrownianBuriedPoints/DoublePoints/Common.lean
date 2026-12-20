import Mathlib
import Conjectures.BrownianBuriedPoints.Support
import Conjectures.BrownianBuriedPoints.RootDichotomy
import Conjectures.BrownianBuriedPoints.Clock
import Conjectures.BrownianBuriedPoints.FrozenTargets

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

def escapes : Set Ω := {f | ¬ IsTotallyDisconnected (KSet (T f 1))}

def guarded (A : Set ℂ) (p : ℂ) : Prop :=
  ∀ (e : ℂ ≃ₜ ℂ) (B : Set ℂ), MapsTo e A B →
    ∀ x ∈ KSet B, let C := connectedComponentIn (KSet B) x
    e p ∈ C → ¬ C.Subsingleton → IsConnected (C \ {e p})

def screen (A : Set ℂ) (p : ℂ) (r R : ℝ) : Prop :=
  ∃ J : Set ℂ, J ⊆ KSet A ∧ IsConnected J ∧ p ∉ closure J ∧
    ∀ D : Set ℂ, IsPreconnected D → (D ∩ ball p r).Nonempty →
      (∃ z ∈ D, R < dist z p) → (D ∩ closure J).Nonempty

def shields (A : Set ℂ) (p : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < ε ∧ screen A p r R

def doubleVisit (f : Ω) (p : ℂ) (a b : ℝ) : Prop :=
  a ∈ I_unit ∧ b ∈ I_unit ∧ a < b ∧
    ∀ t ∈ I_unit, X f t = p ↔ t = a ∨ t = b

def nearPair (f : Ω) (p : ℂ) (t δ u v : ℝ) : Prop :=
  ∃ a b : ℝ, doubleVisit f p a b ∧ t-δ < a ∧ a ≤ u ∧ v ≤ b ∧ b < t+δ

def gem (f : Ω) (t δ : ℝ) : Prop :=
  ∃ S : Set ℂ, IsCompact S ∧ S ⊆ DComp f 1 (X f t) ∧ dimH S = 2 ∧
    ∃ u v : ℝ, u < v ∧ ∀ p ∈ S, guarded (T f 1) p ∧ nearPair f p t δ u v

def localGems (f : Ω) (t : ℝ) : Prop :=
  SupportAux.once f t → ∀ δ : ℝ, 0 < δ → gem f t δ

def goal (f : Ω) : Prop :=
  ∀ C : Set ℂ, SupportAux.live f C →
    ∀ t ∈ I_unit, X f t ∈ closure C → ∀ δ : ℝ, 0 < δ →
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ C ∧ dimH S = 2 ∧ ∃ u v : ℝ, u < v ∧
    ∀ p ∈ S, IsConnected (C \ {p}) ∧ nearPair f p t δ u v

abbrev Block := (Ω × Ω) × (Ω × Ω)
abbrev Stamp := ℝ × ℝ

def four (μ : Measure Ω) := (μ.prod μ).prod (μ.prod μ)
def unitLaw : Measure ℝ := volume.restrict I_unit
def pairLaw : Measure Stamp := unitLaw.prod unitLaw

def allowed (K : Set (Ω × ℝ)) (f : Ω) (s : ℝ) := (stopMap2 1 f, s) ∈ K

structure Stock (μ : Measure Ω) where
  K : Set (Ω × ℝ)
  compact : IsCompact K
  pos : 0 < (μ.prod unitLaw) {p | allowed K p.1 p.2}
  d : ℝ
  L : ℝ
  hd : 0 < d
  hL : 0 < L
  valid : ∀ f s, allowed K f s → X f 0 = 0 ∧ s ∈ Ioo (0:ℝ) 1 ∧
    SupportAux.once f s ∧ X f s ∈ DComp f 1 (X f (1/2)) ∧ guarded (T f 1) (X f s) ∧
    d ≤ ‖X f s‖ ∧ ‖X f s‖ ≤ L ∧ d ≤ dist (X f s) (X f 1) ∧ dist (X f s) (X f 1) ≤ L

def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def power (n : ℕ) : ℝ := 2 - eps n
def weight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((eps n)^2)⁻¹

def block (f : Ω) : Block :=
  ((f, shiftMap2 3 f), (shiftMap2 1 f, shiftMap2 2 f))

def anchor (z : Block) := X z.1.1 1 + X z.2.1 1 + X z.2.2 1
def tip (z : Block) := anchor z + X z.1.2 1
def loc (z : Block) (p : Stamp) := X z.1.1 p.1
def dst (z : Block) (p : Stamp) := X z.1.2 p.2

def goodMark (K : Set (Ω × ℝ)) (η : ℝ) (z : Block) (p : Stamp) : Prop :=
  allowed K z.1.1 p.1 ∧ allowed K z.1.2 p.2 ∧
  (∀ u ∈ I_unit, η ≤ dist (loc z p - X z.1.1 1) (X z.2.1 u)) ∧
  (∀ u ∈ I_unit, η ≤ ‖dst z p + (X z.2.2 1 - X z.2.2 u)‖)

def closeAt (r : ℝ) (z : Block) (p : Stamp) :=
  dist (loc z p) (anchor z + dst z p) ≤ r

def choices (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) (z : Block) : Set Stamp :=
  {p | goodMark K η z p ∧ closeAt (eps n) z p}

def sample (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) (z : Block) : Measure Stamp :=
  weight n • pairLaw.restrict (choices K η n z)

def energy (α : ℝ) (g : Stamp → ℂ) (m : Measure Stamp) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ q, (edist (g p) (g q)) ^ (-α) ∂m ∂m

def mass (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) (z : Block) :=
  sample K η n z univ

def expense (K : Set (Ω × ℝ)) (η α : ℝ) (n : ℕ) (z : Block) :=
  energy α (loc z) (sample K η n z)

structure Prices where
  a : ℝ≥0∞
  b : ℝ≥0∞
  cost : ℕ → ℝ≥0∞
  ha : 0 < a
  hb : b ≠ ∞
  ab : a ≤ b
  finite : ∀ j, cost j ≠ ∞

def earns (K : Set (Ω × ℝ)) (η : ℝ) (c : Prices) (n : ℕ) (z : Block) : Prop :=
  c.a ≤ mass K η n z ∧ mass K η n z ≤ c.b ∧
    ∀ j, expense K η (power j) n z ≤ c.cost j

def wins (K : Set (Ω × ℝ)) (η : ℝ) (c : Prices) (z : Block) : Prop :=
  ∃ᶠ n : ℕ in atTop, earns K η c n z

def away (B : Set ℂ) (ε : ℝ) (z : Block) : Set Stamp :=
  {p | ∀ y ∈ B, ε ≤ dist (loc z p) y}

def survives (K : Set (Ω × ℝ)) (η : ℝ) (c : Prices) (z : Block) (B : Set ℂ) : Prop :=
  ∃ j : ℕ, ∃ᶠ n : ℕ in atTop,
    earns K η c n z ∧ c.a/2 ≤ sample K η n z (away B (eps j) z)

def extras (z : Block) (D : ℝ) (e : Ω × Ω) : Set ℂ :=
  (fun y : ℂ => -y) '' T e.1 D ∪ (fun y : ℂ => tip z + y) '' T e.2 D

def beginAt (h : ℝ) := (1-h)/2
def endAt (h : ℝ) := beginAt h + 4*h
def localPath (h : ℝ) (f : Ω) :=
  scaleMap2 h.toNNReal (shiftMap2 (beginAt h).toNNReal f)
def localBlock (h : ℝ) (f : Ω) := block (localPath h f)
def remote (h : ℝ) (f : Ω) : Set ℂ :=
  (fun t : ℝ => (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * (X f t - X f (beginAt h))) ''
    (Icc 0 (beginAt h) ∪ Icc (endAt h) 1)

def pairCharge (α r : ℝ) (p q : Stamp) (z : Block) : ℝ≥0∞ :=
  Set.indicator {z : Block | closeAt r z p ∧ closeAt r z q}
    (fun z => (edist (loc z p) (loc z q)) ^ (-α)) z

def timeCost (α : ℝ) (p q : Stamp) : ℝ≥0∞ :=
  (edist p.1 q.1)^(-((2+α)/4)) * (edist p.2 q.2)^(-((2+α)/4))

end Conjectures.BrownianBuriedPoints.DoubleAux
