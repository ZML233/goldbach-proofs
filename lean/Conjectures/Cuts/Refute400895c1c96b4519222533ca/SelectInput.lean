import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint

/- Initial cell witnesses for the method of OpenAI,
   The additive indecomposability of the primes, §§6–9.
   All tail and prior operations below are from OAI.Ostmann. -/

namespace E432
open Filter OAI.Ostmann

def NonGiantWitness (A B : Set ℕ) (N : ℕ) (a C : ℝ) (k : ℕ) (Bs BD Bz : ℝ)
    (cutoff : ℕ) (ε L Y : ℝ) (hi : ℕ) (G : ℤ) (D : Finset ℕ) : Prop :=
  let P := Nat.primesLE (tailCollisionCutoff Y)
  let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
    (Real.exp ((6 / 1000 : ℝ) * L)) \ D
  let m := spectatorBulkCount k L
  ∃ Qd : Finset ℕ, ∃ cb cd : ℤ, ∃ top : ℕ, ∃ centers : List ℕ,
    Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
      (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
    L / 320000 ≤ ∑ p ∈ Qd, (p : ℝ)⁻¹ ∧
    (∀ p ∈ Qd, cutoff ≤ p ∧
      ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3) ∧
      tailCharacterBias A N p ≤ ε / 2) ∧
    cb ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ ∧
    cd ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ ∧
    SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top ∧
    List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
      centers (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L)) ∧
    centers.length = k ∧
    (∑ p : P, primeSubsetPrior P Qb p) = 1 ∧
    (∑ p : P, primeSubsetPrior P Qd p) = 1 ∧
    (∀ p : P, (p : ℝ) * primeSubsetPrior P Qb p ≤ (L / 320000)⁻¹ ∧
      (p : ℝ) * primeSubsetPrior P Qd p ≤ (L / 320000)⁻¹) ∧
    let cells := initialSmallCellList top centers
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y hi D (cells.get i))
    Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
      ∑ x ∈ balancedTupleSet (m / 2 + (m / 2 + cells.length)) (fun _ (p : P) =>
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3),
        productPrior (Fin.append (fun _ : Fin (m / 2) => primeSubsetPrior P Qb)
          (Fin.append (fun _ : Fin (m / 2) => primeSubsetPrior P Qd) μc)) x *
            initialLogSumWeight (fun p : P => (p : ℕ)) cb
              (fun i => x (i.castAdd (m / 2 + cells.length))) *
            initialLogSumWeight (fun p : P => (p : ℕ)) cd
              (fun i => x ((i.castAdd cells.length).natAdd (m / 2)))

def SelectWitness (P0 : PublishedProgressionInput) (C a atail δ : ℝ) (k : ℕ)
    (Bs BD Bz : ℝ) (cutoff : ℕ) (ε L : ℝ) : Prop :=
  let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
  ∃ (A B : Set ℕ) (N : ℕ), A.Infinite ∧ B.Infinite ∧
    (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
  ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
  ∃ F : Finset ℕ, ∃ Y : ℝ, ∃ hi : ℕ, (hi : ℝ) = Real.exp Y ∧
    2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
    Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
    Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
  ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
    Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
    smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100) * L ∧
  ∃ E : Finset ℕ, ∃ (A₀ : Set ℕ) (N₀ : ℕ),
    (∀ p ∈ Nat.primesLE (tailCollisionCutoff Y), tailDensityMask A₀ N₀ p = tailDensityMask A N p) ∧
    E.Nonempty ∧ atail * Real.sqrt (Real.exp Y) / Y^3 ≤ (E.card : ℝ) ∧
    (∀ e ∈ E, (e : ℝ) / Real.exp Y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ e ∈ E, ∀ p : Nat.primesLE (tailCollisionCutoff Y), (e : ZMod (p : ℕ)) ∈ tailDensityMask A₀ N₀ p) ∧
    δ ≤ ∑ q : smoothGiantPrimeRange G,
      smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G q * tailGiantEndpointMean A₀ N₀ F E q ∧
    NonGiantWitness A B N a C k Bs BD Bz cutoff ε L Y hi G D

def SelectInput (P0 : PublishedProgressionInput) (C : ℝ) : Prop :=
  ∃ a atail δ : ℝ, 0 < a ∧ 0 < atail ∧ 0 < δ ∧
  ∀ k : ℕ, 2 ≤ k → ∀ Bs BD Bz : ℝ, 0 ≤ Bs → 0 ≤ BD → 0 ≤ Bz →
  2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
    (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1 →
  14 * (64 * tailCellLinearRate a C + 3) ≤ (k : ℝ) ^ 3 →
  ∀ cutoff : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ᶠ L : ℝ in atTop, SelectWitness P0 C a atail δ k Bs BD Bz cutoff ε L

theorem selectTailEndpoint {A B : Set ℕ} {a : ℝ} (ha : 0 < a) (ht : Tails A B a) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      let E := summandTail A (summandTailCutoff Y) hi
      E.Nonempty ∧ a * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (E.card : ℝ) ∧
      (∀ e ∈ E, (e : ℝ) / Real.exp Y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e ∈ E, ∀ p : Nat.primesLE (tailCollisionCutoff Y),
        (e : ZMod (p : ℕ)) ∈ tailDensityMask A 0 p) := by
  classical
  obtain ⟨X, hX⟩ := eventually_atTop.mp (ht.and (eventual_tailCollisionCutoff 0))
  have hlim : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 100))
  filter_upwards [tendsto_atTop.mp hlim X] with L hL
  intro Y hY _ hi hhi
  obtain ⟨hsize, _, _, hcut⟩ := hX Y (hL.trans hY)
  have hpos : 0 < Y := (Real.exp_pos _).trans_le hY
  have hcard := (hsize hi hhi).1
  rw [positiveSummandTail, Finset.card_image_of_injective _ Nat.cast_injective] at hcard
  have hc : 0 < ((summandTail A (summandTailCutoff Y) hi).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcard
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hc), ?_, ?_, ?_⟩
  · rw [← Real.exp_half]
    exact hcard
  · intro e he
    have hle : e ≤ hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le, (div_le_one (Real.exp_pos Y)).mpr ?_⟩
    rw [← hhi]
    exact_mod_cast hle
  · intro e he p
    have hp := Nat.mem_primesLE.mp p.property
    have hem : (e : ℤ) ∈ positiveSummandTail A (summandTailCutoff Y) hi :=
      Finset.mem_image.mpr ⟨e, he, rfl⟩
    have hmod := positiveSummandTail_mem_mask A 0 _ hi p hp.2.pos
      ((Nat.add_le_add_left hp.1 0).trans hcut) hem
    rw [Int.cast_natCast] at hmod
    exact hmod

end E432
