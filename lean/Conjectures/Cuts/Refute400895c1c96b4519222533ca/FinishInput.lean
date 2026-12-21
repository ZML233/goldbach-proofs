import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint

/- OpenAI, The additive indecomposability of the primes, §§7–9.
   The scale-dependent witnesses below use the public OAI.Ostmann amplitude
   and cell types. No assertion that a sumset equals the primes is needed. -/

namespace E432
open Filter OAI.Ostmann
open scoped SchwartzMap

def FinishFrozen (A B : Set ℕ) (N hi : ℕ) (D Qd : Finset ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (fav : ℕ → Bool) (k : ℕ) (L Y G cb cd : ℝ)
    (top : ℕ) (cs : List ℕ) : Prop :=
  let P := Nat.primesLE (tailCollisionCutoff Y)
  let _ : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(Nat.prime_of_mem_primesLE p.property).ne_zero⟩
  let m := spectatorBulkCount k L
  let b := m / 2
  let cells := initialSmallCellList top cs
  let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
    (Real.exp ((6 / 1000 : ℝ) * L)) \ D
  let w := initialHalfCutoffWeight (fun p : P => (p : ℕ)) b b cells.length cb cd
  let center := selectedInitialLogCenter G Y cb cd top cs
  let width : ℝ := 2 * (cells.length + 3)
  ∀ T : ℕ → ℝ,
    let V := movingProductNaturalCutoff T (Y + center + width) Y ((m : ℝ) / 4) 0
    let F : Fin ((b + (b + cells.length)) + 1) → (p : P) → ZMod (p : ℕ) → ℂ :=
      primeHalfTests P (fun p => tailDensityMask A N p) (fun p => fav p)
    ∃ sl sr : Fin b → P, Function.Injective (Fin.append sl sr) ∧
      (∀ i, (sl i : ℕ) ∈ Qd) ∧ (∀ i, (sr i : ℕ) ∈ Qd) ∧
      Real.exp (-(6 * Real.log 2 + 13) * m) ≤
        ‖initialFrozenAmplitude P b b cells.length
          (smoothGiantPrior P logCellProfile G) (fun _ => primeSubsetPrior P Qb)
          (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D (cells.get i)))
          (Fin.append F F) ψ (Real.exp Y) V
          (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ))) sl sr‖

def FinishWitness (P0 : PublishedProgressionInput) (C : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (a : ℝ) (k : ℕ) (Bs BD Bz : ℝ) (cutoff : ℕ) (ε L : ℝ) : Prop :=
  let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
  ∃ (A B : Set ℕ) (N : ℕ), A.Infinite ∧ B.Infinite ∧
    (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
  ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
  ∃ (fav : ℕ → Bool) (Y : ℝ) (hi : ℕ),
    2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
    Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
    Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
  ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
    0 < smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
    smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100) * L ∧
  ∃ (Qd : Finset ℕ) (cb cd : ℤ) (top : ℕ) (cs : List ℕ),
    Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
      (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
    (∀ p ∈ Qd, cutoff ≤ p ∧
      ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3) ∧ tailCharacterBias A N p ≤ ε / 2) ∧
    cb ∈ Finset.Icc (0 : ℤ)
      ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ ∧
    cd ∈ Finset.Icc (0 : ℤ)
      ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ ∧
    SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top ∧
    List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L)) ∧ cs.length = k ∧
    FinishFrozen A B N hi D Qd ψ fav k L Y G cb cd top cs

def FinishInput (P0 : PublishedProgressionInput) (C : ℝ) (ψ : 𝓢(ℝ, ℂ)) : Prop :=
  ∃ a : ℝ, 0 < a ∧
  ∀ k : ℕ, 2 ≤ k → ∀ Bs BD Bz : ℝ, 0 ≤ Bs → 0 ≤ BD → 0 ≤ Bz →
    2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
      (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1 →
    14 * (64 * tailCellLinearRate a C + 3) ≤ (k : ℝ) ^ 3 →
    ∀ cutoff : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ᶠ L : ℝ in atTop, FinishWitness P0 C ψ a k Bs BD Bz cutoff ε L

end E432
