import Mathlib

noncomputable section

open NumberField Module Filter Real

namespace Conjectures.Bsd.SeedPlace

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev Cp (p : Nat.Primes) := PadicComplex p.val
abbrev Arch (K : Type*) [Field K] := K →+* ℂ
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p, FinEmb K p

inductive Place (K : Type*) [Field K] where
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs {K : Type*} [Field K] : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

variable {K : Type*} [Field K] [NumberField K]

def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / (Module.finrank ℚ K : ℝ)

def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = Real.exp (val (.fin v))

instance {K : Type*} [Field K] : CoeFun (Divisor K) (fun _ => Place K → ℝ) :=
  ⟨Divisor.val⟩

def Divisor.deg {K : Type*} [Field K] [NumberField K] (a : Divisor K) : ℝ :=
  psum a.val

def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia {p : Nat.Primes} (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius {p : Nat.Primes} (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

def frobeniusAt {p : Nat.Primes} (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / Module.finrank ℚ K

def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ K))^2 + rdLog K

class PlaceAPI : Prop where
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ Real.exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ : Gal(K/ℚ), IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹
  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ : Gal(K/ℚ)} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ Real.log p.val - Real.log ‖(Module.finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ Real.log (Module.finrank ℚ K) + ∑ p ∈ s, Real.log p.val
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

lemma prod_embeddings (K : Type*) [Field K] [NumberField K]
    (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

end Conjectures.Bsd.SeedPlace

namespace Conjectures.Bsd

theorem ClosureSeedPlace (K : Type*) [Field K] [NumberField K]
    (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, Real.log ‖v x‖ = Real.log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← Conjectures.Bsd.SeedPlace.prod_embeddings K F, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)

end Conjectures.Bsd
