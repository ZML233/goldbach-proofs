import Conjectures.Cuts.Refute400895c1c96b4519222533ca.SelectInput
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.FinishInput
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConditionalMain

/- OpenAI, The additive indecomposability of the primes, §§6–9.
   Apply the public OAI.Ostmann initial amplitude and distinct spectator bounds
   to a finite sample. Only the masks on the finite prime alphabet are needed. -/

namespace E432
open Filter OAI.Ostmann
open scoped SchwartzMap FourierTransform

private theorem selectScale (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ L : ℝ in atTop, L ≤ (spectatorBulkCount k L : ℝ) ∧
      ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y →
        1 ≤ Y ∧ 2 ≤ Real.exp (Y / 2) / Y ^ 5 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 100))
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_atTop.mp ht X] with L hL hXL
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk' 4) (by linarith : 0 ≤ L)
  have hm := spectatorBulkCount_half k L (by linarith)
  refine ⟨by linarith, ?_⟩
  intro Y hY
  exact ⟨(hX Y (hXL.trans hY)).1, (hX Y (hXL.trans hY)).2.1⟩

private theorem selectIntegerSample
    {A₀ A : Set ℕ} {N₀ N : ℕ} {P F E : Finset ℕ} [∀ p : P, NeZero (p : ℕ)]
    {G Y atail c δ : ℝ} {ψ : 𝓢(ℝ, ℂ)}
    (hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ (ψ t).re)
    (hmask : ∀ p ∈ P, tailDensityMask A₀ N₀ p = tailDensityMask A N p)
    (hsize : atail * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (E.card : ℝ))
    (hunit : ∀ e ∈ E, (e : ℝ) / Real.exp Y ∈ Set.Icc (0 : ℝ) 1)
    (hmem : ∀ e ∈ E, ∀ p : P, (e : ZMod (p : ℕ)) ∈ tailDensityMask A₀ N₀ p)
    (hmean : ((E.image fun e : ℕ => (e : ℤ)).card : ℝ) * δ ≤
      ∑ e ∈ E.image (fun e : ℕ => (e : ℤ)),
        (∑ p : P, (smoothGiantPrior P logCellProfile G p : ℂ) *
          primePhysicalTest (tailDensityMask A₀ N₀ p) true (decide ((p : ℕ) ∈ F))
            (e : ZMod (p : ℕ))).re) :
    let Z := E.image (fun e : ℕ => (e : ℤ))
    atail * Real.sqrt (Real.exp Y) / Y ^ 3 ≤ (Z.card : ℝ) ∧
      (∀ e ∈ Z, c ≤ (ψ ((e : ℝ) / Real.exp Y)).re) ∧
      (∀ e ∈ Z, ∀ p : P, (e : ZMod (p : ℕ)) ∈ tailDensityMask A N p) ∧
      (Z.card : ℝ) * δ ≤ ∑ e ∈ Z,
        (∑ p : P, (smoothGiantPrior P logCellProfile G p : ℂ) *
          primePhysicalTest (tailDensityMask A N p) true (decide ((p : ℕ) ∈ F))
            (e : ZMod (p : ℕ))).re := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective (f := fun e : ℕ => (e : ℤ)) E Int.ofNat_injective]
    exact hsize
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    rw [Int.cast_natCast]
    exact hψlower _ (hunit e he)
  · intro z hz p
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    rw [Int.cast_natCast, ← hmask p p.property]
    exact hmem e he p
  · apply hmean.trans_eq
    refine Finset.sum_congr rfl fun z _ => congrArg Complex.re ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmask p p.property]

private theorem selectMass
    {A B : Set ℕ} {N hi top m : ℕ} {Y G cb cd : ℝ} {P D Qb Qd : Finset ℕ} {cs : List ℕ}
    (h : let cells := initialSmallCellList top cs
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
                   (fun i => x ((i.castAdd cells.length).natAdd (m / 2)))) :
    let cells := initialSmallCellList top cs
    let ν := selectedInitialHalfPrior P A B N hi Y G D Qb Qd (m / 2) (m / 2) top cs
    let w := initialHalfCutoffWeight (fun p : P => (p : ℕ)) (m / 2) (m / 2) cells.length cb cd
    let good := fun p : P => (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3
    Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
      ∑ x ∈ balancedTupleSet (m / 2 + (m / 2 + cells.length)) (fun _ p => good p),
        productPrior (Fin.tail ν) x * w x := by
  simpa only [selectedInitialHalfPrior, Fin.tail_cons, initialHalfCutoffWeight, mul_assoc] using h

private theorem selectFrozen
    {A B : Set ℕ} {N hi top b : ℕ} {Y G β : ℝ} {P D Qb Qd : Finset ℕ} {cs : List ℕ}
    [∀ p : P, NeZero (p : ℕ)]
    (hdmass : (∑ p : P, primeSubsetPrior P Qd p) = 1)
    (ψ : 𝓢(ℝ, ℂ)) (V : ℕ)
    (F : Fin ((b + (b + (initialSmallCellList top cs).length)) + 1) →
        (p : P) → ZMod (p : ℕ) → ℂ)
    (w : (Fin (b + (b + (initialSmallCellList top cs).length)) → P) → ℝ)
    (hβ : 0 < β)
    (ham : let ν := selectedInitialHalfPrior P A B N hi Y G D Qb Qd b b top cs
      β ≤ ‖regularInitialAmplitude P (Fin.append ν ν) (Fin.append F F) ψ (Real.exp Y) V
        (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ)))‖) :
    let cells := initialSmallCellList top cs
    ∃ sl sr : Fin b → P, Function.Injective (Fin.append sl sr) ∧
      (∀ i, (sl i : ℕ) ∈ Qd) ∧ (∀ i, (sr i : ℕ) ∈ Qd) ∧
      β ≤ ‖initialFrozenAmplitude P b b cells.length
        (smoothGiantPrior P logCellProfile G) (fun _ => primeSubsetPrior P Qb)
        (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D (cells.get i)))
        (Fin.append F F) ψ (Real.exp Y) V
        (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ))) sl sr‖ := by
  let cells := initialSmallCellList top cs
  obtain ⟨sl, sr, hf, hl, hr, hfr⟩ :=
    exists_distinct_initial_spectators P b b cells.length
      (smoothGiantPrior P logCellProfile G) (fun _ => primeSubsetPrior P Qb)
      (fun _ => primeSubsetPrior P Qd)
      (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D (cells.get i)))
      (fun _ => primeSubsetPrior_nonneg P Qd) (fun _ => hdmass)
      (Fin.append F F) ψ (Real.exp Y) V
      (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ))) β hβ ham
  exact ⟨sl, sr, hf, fun i => primeSubsetPrior_support P Qd _ (hl i),
    fun i => primeSubsetPrior_support P Qd _ (hr i), hfr⟩

private theorem freezeAtScale {P0 : PublishedProgressionInput} {C CH : ℝ}
    (hMH : MertensHarmonicEstimate CH)
    {a atail δ : ℝ} (hatail : 0 < atail) (hδ : 0 < δ)
    {ψ : 𝓢(ℝ, ℂ)} {H c : ℝ} (hH : 0 ≤ H) (hc : 0 < c)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ (ψ t).re)
    {k : ℕ} (hk : 2 ≤ k) {Bs BD Bz : ℝ} (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz)
    (hgap : 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
      (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs - 1)
    (hklarge : 14 * (64 * tailCellLinearRate a C + 3) ≤ (k : ℝ) ^ 3)
    (cutoff : ℕ) (ε : ℝ) :
    ∀ᶠ L : ℝ in atTop, SelectWitness P0 C a atail δ k Bs BD Bz cutoff ε L →
      FinishWitness P0 C ψ a k Bs BD Bz cutoff ε L := by
  filter_upwards [selectScale k hk, eventually_ge_atTop CH, eventual_initial_regular_prime_range,
    eventual_initial_giant_prime_range k hk,
    eventual_selected_initial_prime_lower k hk Bs BD Bz hBs hBD hBz,
    eventual_selected_initial_amplitude k hk Bs BD Bz a C atail c δ H hBs hH hatail hc hδ
      hgap hklarge ψ hψ hsupp] with L hscale hCH hreg hgiant hloParam hamp
  let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
  rintro ⟨A, B, N, hA, hB, hdis, lo, hlo, hlu, F, Y, hi, _, hYr, hYr', hYl, hYu, G,
    hGl, hGu, hpos, hnorm, E, A₀, N₀, hmask, hne, hsize, hunit, hmem, hmean, hNG⟩
  obtain ⟨Qd, cb, cd, top, cs, hQd, _, hgood, hcb, hcd, htop, hcs, hlen,
    hbmass, hdmass, hpt, hbal⟩ := hNG
  let m := spectatorBulkCount k L
  let b := m / 2
  let P := Nat.primesLE (tailCollisionCutoff Y)
  let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
    (Real.exp ((6 / 1000 : ℝ) * L)) \ D
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ h => Nat.prime_of_mem_primesLE h
  let _ : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP _ p.property).ne_zero⟩
  have hposG := (Real.exp_pos _).trans_le hpos
  have hGi := hgiant lo Y G hYl hYu hYr hGu
  have hPr := hloParam cb cd hcb hcd hYr hYr' hlo hGl hGu hQd htop hcs P hP b b
  obtain ⟨hY, hcut⟩ := hscale.2 Y hYl
  have hharm := hMH.tail_cutoff_mass_linear Y L m hY hcut hYu hCH hscale.1
  have horig := ambient_tail_giant_endpoint_lower A₀ N₀ F E P hP G δ hGi hne hmean
  obtain ⟨hcard, hψE, hmaskE, htest⟩ := selectIntegerSample (P := P) (G := G)
    hψlower hmask hsize hunit hmem horig
  have hbalanced := selectMass (P := P) (m := m) (G := G) (cb := cb) (cd := cd)
    (A := A) (B := B) (N := N) (hi := hi) (Y := Y) (D := D) (top := top) (cs := cs)
    (Qb := Qb) (Qd := Qd) hbal
  let fav : ℕ → Bool := fun p => decide (p ∈ F)
  refine ⟨A, B, N, hA, hB, hdis, lo, hlo, hlu, fav, Y, hi, hYr, hYr', hYl, hYu, G,
    hGl, hGu, hposG, hnorm, Qd, cb, cd, top, cs, hQd, hgood, hcb, hcd, htop, hcs, hlen, ?_⟩
  intro T
  have hm := hamp (Qb := Qb) (Qd := Qd) ((Real.exp_pos _).trans_le hYl) hYu
    htop hcs hlen P hP (hreg Y hYl hYu) hGi hposG hnorm hbmass hdmass hpt
    hbalanced hPr hharm (E.image fun e : ℕ => (e : ℤ)) (fun p => fav p) hcard hψE hmaskE htest T
  let cells := initialSmallCellList top cs
  let V := movingProductNaturalCutoff T (Y + selectedInitialLogCenter G Y cb cd top cs +
    2 * ((cells.length : ℝ) + 3)) Y ((m : ℝ) / 4) 0
  exact selectFrozen (P := P) (A := A) (B := B) (N := N) (hi := hi) (top := top)
    (G := G) (Y := Y) (D := D) (Qb := Qb) (cs := cs) (b := b) hdmass ψ V
    (primeHalfTests P (fun p => tailDensityMask A N p) (fun p => fav p))
    (initialHalfCutoffWeight (fun p : P => (p : ℕ)) b b cells.length cb cd) (Real.exp_pos _) hm

theorem selectToFinish {P0 : PublishedProgressionInput} {C CH : ℝ}
    (hMH : MertensHarmonicEstimate CH) {ψ : 𝓢(ℝ, ℂ)} {H c : ℝ} (hH : 0 ≤ H) (hc : 0 < c)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ (ψ t).re)
    (h : SelectInput P0 C) : FinishInput P0 C ψ := by
  obtain ⟨a, atail, δ, ha, htail, hδ, hr⟩ := h
  refine ⟨a, ha, ?_⟩
  intro k hk Bs BD Bz hBs hBD hBz hgap hkbig cutoff ε hε
  have hsel := hr k hk Bs BD Bz hBs hBD hBz hgap hkbig cutoff ε hε
  have hfin := freezeAtScale (P0 := P0) (C := C) (a := a) hMH htail hδ hH hc hψ hsupp
    hψlower hk hBs hBD hBz hgap hkbig cutoff ε
  exact (hsel.and_eventually hfin).mono fun _ hL => hL.2 hL.1

theorem selectExistsFinish {P0 : PublishedProgressionInput} {C CH : ℝ}
    (hMH : MertensHarmonicEstimate CH) (h : SelectInput P0 C) :
    ∃ ψ : 𝓢(ℝ, ℂ), FinishInput P0 C ψ := by
  obtain ⟨c, ψ, hc, _, hψ, hψlower, hsupp⟩ := exists_positive_fourier_cutoff
  exact ⟨ψ, selectToFinish hMH (sq_nonneg _) hc hψ hsupp hψlower h⟩

end E432
