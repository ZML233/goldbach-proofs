import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-!
BSD desk export of RADCOM C07 and C08 vocabulary, built on the verified Goldbach C03 V2 module.
Carrier: Coh.Mean.majorize from C07/B/Cost/Mean/Theorem.lean, inlined Mathlib-only.
Definitions transcribe ST/QGroup, ST/Z, ST/Full, ST/Rotation, ST/Trace and
C08 Core ActionDefs and PadSupply, over the C03 V2 vocabulary.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Conjectures.Bsd

/-- Carrier: a sequence of nonnegative measurable functions with uniformly bounded integrals admits an integrable majorant. -/
theorem ClosureExportRadcomC07C08 :
    ∀ {μ : MeasureTheory.Measure ℝ} {F : ℕ → ℝ → ℝ} {M : ℝ}, (∀ n t, 0 ≤ F n t) → Monotone F → (∀ n, Measurable (F n)) → (∀ n, MeasureTheory.Integrable (F n) μ) → (∀ n, (∫ t, F n t ∂μ) ≤ M) → ∃ H, (∀ t, 0 ≤ H t) ∧ MeasureTheory.Integrable H μ ∧ (∫ t, H t ∂μ) ≤ M ∧ ∀ᵐ t ∂μ, ∀ n, F n t ≤ H t := by
  intro μ F M nn mono meas int le
  let g t := ⨆ n, ENNReal.ofReal (F n t)
  have gm : Measurable g := Measurable.iSup fun n => (meas n).ennreal_ofReal
  have gl : (∫⁻ t, g t ∂μ) ≤ ENNReal.ofReal M := by
    unfold g
    rw [lintegral_iSup (fun n => (meas n).ennreal_ofReal)
      (fun _ _ h t => ENNReal.ofReal_le_ofReal (mono h t))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (int n) (Eventually.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal (le n)
  have gt := (gl.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top gm gt
  refine ⟨fun t => (g t).toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top gm.aemeasurable gt, ?_, ?_⟩
  · have hM : 0 ≤ M := (integral_nonneg (nn 0)).trans (le 0)
    rw [integral_toReal gm.aemeasurable ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top gl).trans_eq (ENNReal.toReal_ofReal hM)
  · filter_upwards [ae] with t ht n
    exact (ENNReal.toReal_ofReal (nn n t)).symm.trans_le
      (ENNReal.toReal_mono ht.ne (le_iSup (fun n => ENNReal.ofReal (F n t)) n))

end Conjectures.Bsd


namespace Conjectures.Bsd.SeedC07

open MeasureTheory Filter Topology Set
open scoped Quaternion

instance : MeasurableSpace ℍ := borel ℍ
instance : BorelSpace ℍ := ⟨rfl⟩

/-! ### Phase groups (ST/QGroup) -/

structure QGroup where
  carrier : Set ℍ
  norm_eq_one' : ∀ {q}, q ∈ carrier → ‖q‖ = 1
  isClosed' : IsClosed carrier
  one_mem' : 1 ∈ carrier
  mul_mem' : ∀ {p q}, p ∈ carrier → q ∈ carrier → p * q ∈ carrier
  inv_mem' : ∀ {q}, q ∈ carrier → q⁻¹ ∈ carrier

namespace QGroup

instance : SetLike QGroup ℍ where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

lemma ext {G H : QGroup} (h : ∀ q, q ∈ G ↔ q ∈ H) : G = H := SetLike.ext h

instance : PartialOrder QGroup := .ofSetLike QGroup

instance : SubgroupClass QGroup ℍ where
  one_mem := one_mem'
  mul_mem := @mul_mem'
  inv_mem := @inv_mem'

variable {G H : QGroup}

@[simp] lemma norm_coe (q : G) : ‖(q : ℍ)‖ = 1 := G.norm_eq_one' q.2

@[simp] lemma normSq_coe (q : G) : Quaternion.normSq (q : ℍ) = 1 := by
  simp [Quaternion.normSq_eq_norm_mul_self]

lemma coe_ne_zero (q : G) : (q : ℍ) ≠ 0 := by
  simp [← norm_ne_zero_iff]

instance : Group G where
  __ := Subtype.val_injective.divInvMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  inv_mul_cancel q := Subtype.ext (inv_mul_cancel₀ (coe_ne_zero q))

@[simp] lemma coe_div (x y : G) : ↑(x / y : G) = (x : ℍ) / (y : ℍ) := rfl

@[simp] lemma coe_inv (x : G) : ↑(x⁻¹ : G) = (x : ℍ)⁻¹ := rfl

variable (G)

lemma isClosed : IsClosed (G : Set ℍ) := G.isClosed'

lemma isCompact : IsCompact (G : Set ℍ) :=
  (isCompact_sphere (0 : ℍ) 1).of_isClosed_subset G.isClosed <| by
    intro x hx; simpa using G.norm_eq_one' hx

instance : CompactSpace G := isCompact_iff_compactSpace.mp G.isCompact

instance : IsTopologicalGroup G where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv :=
    (continuous_subtype_val.inv₀ coe_ne_zero).subtype_mk _

/-- Haar probability measure on a phase group. -/
def haar : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : (haar G).IsHaarMeasure := by unfold haar; infer_instance

instance : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩

variable {G}

open scoped RealInnerProductSpace

/-- A phase group with full quaternionic span in the strong finite-sums sense. -/
structure Full (G : QGroup) : Prop where
  neg_one_mem : (-1 : ℍ) ∈ G
  integral_coe : (∫ g : G, (g : ℍ) ∂(haar G)) = 0
  cov (x : ℍ) : (∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂(haar G)) = (4⁻¹ : ℝ) • x
  sum (x : ℍ) : ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → G, ∑ i, (g i : ℍ) = x

end QGroup

/-! ### Phase space (ST/Z) -/

/-- Phase space of log-frequency and unit quaternion phase. -/
structure Z (G : QGroup) where
  t : ℝ
  g : G

namespace Z

variable {G : QGroup}

def equivProdAux : Z G ≃ ℝ × G where
  toFun z := (z.t, z.g)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

instance : Group (Z G) :=
  let e : Z G ≃ Multiplicative ℝ × G := equivProdAux
  e.group

@[simp] lemma t_one : (1 : Z G).t = 0 := rfl

@[simp] lemma g_one : (1 : Z G).g = 1 := rfl

@[simp] lemma t_mul (z w : Z G) : (z * w).t = z.t + w.t := rfl

@[simp] lemma g_mul (z w : Z G) : (z * w).g = z.g * w.g := rfl

instance : MetricSpace (Z G) :=
  .induced equivProdAux equivProdAux.injective inferInstance

instance : MeasurableSpace (Z G) := borel _

instance : BorelSpace (Z G) := ⟨rfl⟩

def equivProd : Z G ≃ᵢ ℝ × G where
  toEquiv := equivProdAux
  isometry_toFun := fun _ _ ↦ rfl

/-- Pure time translation. -/
def tau (t : ℝ) : Z G := mk t 1

/-- Frequency. -/
def R (z : Z G) : ℝ := Real.exp z.t

/-- Filter of low-frequency phase points. -/
def early : Filter (Z G) := comap t atBot

end Z

/-- Haar measure, normalized so the time marginal is Lebesgue. -/
def kappa (G : QGroup) : Measure (Z G) :=
  Measure.map (Z.equivProd (G := G)).symm (volume.prod (QGroup.haar G))

/-! ### Prime weights (LogPrime) -/

def logPrime (p : Nat.Primes) : ℝ := Real.log p.val

def pWeight (p : Nat.Primes) : ℝ := logPrime p / p.val

lemma logPrime_pos (p : Nat.Primes) : 0 < logPrime p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma pWeight_pos (p : Nat.Primes) : 0 < pWeight p :=
  div_pos (logPrime_pos p) (by exact_mod_cast p.property.pos)

/-! ### Evaluation bases and rotations (ST/Rotation, ST/Trace) -/

/-- Vague convergence, via continuous compactly supported real test functions. -/
def VagueTendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))

/-- Evaluation spaces at a cofinite set of primes. -/
structure EvalBase where
  good : Set Nat.Primes
  cofinite : goodᶜ.Finite
  Ω : good → Type*
  [measurableSpace : ∀ p, MeasurableSpace (Ω p)]
  μ : ∀ p, Measure (Ω p)
  prob : ∀ p, IsProbabilityMeasure (μ p)

instance evalBaseMeasurable (B : EvalBase) (p : B.good) : MeasurableSpace (B.Ω p) :=
  B.measurableSpace p

instance evalBaseProb (B : EvalBase) (p : B.good) : IsProbabilityMeasure (B.μ p) :=
  B.prob p

namespace EvalBase

variable (B : EvalBase)

/-- Pairs of prime and evaluation. -/
abbrev Site := Σ p, B.Ω p

/-- The aggregated measure over prime and evaluation. -/
def β : Measure B.Site :=
  Measure.sum fun p ↦ ENNReal.ofReal (pWeight p.val) • Measure.map (Sigma.mk p) (B.μ p)

end EvalBase

/-- A measurable crossing rotation at each prime of the evaluation base. -/
structure Rotation (B : EvalBase) (G : QGroup) where
  h : ∀ p, B.Ω p → G
  measurable : ∀ p, Measurable (h p)

namespace Rotation

variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

/-- Crossing displacement. -/
def α (x : B.Site) : Z G := ⟨logPrime x.1, R.h x.1 x.2⟩

def θ (n : ℝ) (x : B.Site) : Z G := ⟨logPrime x.1 - n, R.h x.1 x.2⟩

/-- The window measure. -/
def window (n : ℝ) : Measure (Z G) := Measure.map (R.θ n) B.β

def Haar : Prop := VagueTendsto R.window atTop (kappa G)

end Rotation

/-- The rotation system realizes the indicated traces. -/
def Rotation.Trace {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (a : Nat.Primes → ℤ) : Prop :=
  ∀ p : B.good, ∀ ω, 2 * Real.sqrt p.val.val * (R.h p ω : ℍ).re = a p

end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC03 Sheet

/-- Clear cut on a neutral bundle: rational of degree zero. -/
structure Clear (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Reg A X where
  neutral : W.Neutral A
  eq : W.deg A X = 0

/-- Negative cut degree relaxed by paying the rank distance. -/
def chargeDist (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : ℝ :=
  sInf ((fun Y => dist X Y - W.deg A Y) '' {Y | W.Reg A Y})

/-- Approachable by rational cuts at vanishing cost. -/
def Cheap (W : Coh) (A : W.C.Ob) {ι : Type*} (l : Filter ι) (X : ι → W.G.Cut) : Prop :=
  Tendsto (fun i => W.chargeDist A (X i)) l (𝓝 0)

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC08

open MeasureTheory Filter Topology Set
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC07

/-! ### Core actions (C08/Core/ActionDefs) -/

/-- Data of a core action via the orbits. -/
structure CoreAction (W : Coh) (G : QGroup) where
  Orbit : W.C.Ob → (Z G → W.G.Cut) → Prop

namespace CoreAction

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

/-- Core cut. -/
structure Core (A : W.C.Ob) (X : W.G.Cut) : Prop where
  hasOrbit : ∃ x, Φ.Orbit A x ∧ x 1 = X

/-- Translation of a core cut by the phase group. -/
def tr (A : W.C.Ob) (X : W.G.Cut) : Z G → W.G.Cut :=
  have : Nonempty W.G.Cut := ⟨⊥⟩
  Classical.epsilon fun x => Φ.Orbit A x ∧ x 1 = X

/-- Code: rational core cut. -/
structure Code (A : W.C.Ob) (X : W.G.Cut) : Prop where
  core : Φ.Core A X
  reg : W.Reg A X

/-- Basic core action axioms. -/
class Basic : Prop where
  neutral {A x} : Φ.Orbit A x → W.Neutral A
  visible {A x} : Φ.Orbit A x → ∀ z, W.Visible A (x z)
  continuous {A x} : Φ.Orbit A x → Continuous x
  cheap {A x} : Φ.Orbit A x → W.Cheap A Z.early x
  length {A x} : Φ.Orbit A x → ∀ z, len (x z) = len (x 1)
  early {A x Y} : Φ.Orbit A x → W.Visible A Y →
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y)))
  closed (A) : IsClosed {X | Φ.Core A X}
  shift {A x} : Φ.Orbit A x → ∀ z, Φ.Orbit A (fun y => x (z * y))
  clear {A X} : W.Clear A X → Φ.Orbit A (fun _ => X)
  inf {A x y} : Φ.Orbit A x → Φ.Orbit A y → Φ.Orbit A (fun z => x z ⊓ y z)
  sup {A x y} : Φ.Orbit A x → Φ.Orbit A y → Φ.Orbit A (fun z => x z ⊔ y z)
  mul {A B x y} : Φ.Orbit A x → Φ.Orbit B y → Φ.Orbit (A * B) (fun z => x z * y z)
  map {A B x f} : Φ.Orbit A x → W.Integral A B f → W.Neutral B →
    Φ.Orbit B (fun z => f.map (x z))
  comap {A B y f} : Φ.Orbit B y → W.Integral A B f → W.Neutral A →
    Φ.Orbit A (fun z => f.comap (y z))

end CoreAction

/-- Pad supply for the canonical action. -/
def PadSupply {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop :=
  ∃ A : W.C.Ob, W.Neutral A ∧ W.r A = 1 ∧
    ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ X, Φ.Code A X ∧ 1 - ε < len X ∧
        (W.slope (W.pre A X)).call (-b) + (W.slope (W.pre A X)).put (-b) ≤ ε

end Conjectures.Bsd.SeedC08