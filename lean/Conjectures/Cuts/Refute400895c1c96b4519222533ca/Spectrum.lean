import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.SpectrumCover
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Weights
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Energy
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.CollisionEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SqrtSieveGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseTailSieveContradiction

/- Following the sparse transform argument of OpenAI, The additive
   indecomposability of the primes, Sections 5.3 to 5.5.
   We use the public Ostmann sparse pair estimate, Mertens band
   estimates, and sieve parameters, with the energy and lower-tail
   bounds for the present distinct-sum problem. -/

namespace E432

open Filter OAI.Ostmann Real

private theorem sp_size_lt {q : ℕ} (hq : 0 < q) {S : Finset (ZMod q)}
    (h : residueDensity S ≤ 2 / 3) : S.card < q := by
  have hv : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : (S.card : ℝ) ≤ 2 / 3 * q := (div_le_iff₀ hv).mp h
  exact_mod_cast (show (S.card : ℝ) < q by linarith only [hd, hv])

private theorem sp_band_large {L : ℝ} (hL : 10000 ≤ L) {p : ℕ} (hp : p ∈ logLogPrimeBand L) :
    100 ≤ (p : ℝ) := by
  obtain ⟨hpr, hl, _⟩ := logLogPrimeBand_mem hp
  have hpr' : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  linarith only [hL, hl, add_one_le_exp ((1/20:ℝ) * L), log_le_sub_one_of_pos hpr']

private theorem sp_unit {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100:ℝ) ≤ p i) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    0 < U ∧ U ≤ 1 := by
  let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
  have he : ε^2 ≤ 1 / 1000000 :=
    (pow_le_pow_left₀ hε hε1 2).trans (by norm_num)
  have hE (i : Fin n) : ((E i).card : ℝ) ≤ ε^2 * p i := by
    have hv : 0 < (p i : ℝ) := by linarith only [hp i]
    have hsum := (inv_mul_le_iff₀ hv).mp (hL1 i)
    rw [mul_comm] at hsum
    exact (largeTransformSpectrum_bounds _ _ hsum
      (normalizedResidueTransform_energy _ (hS i) (hSp i))).1
  obtain ⟨h₁, h₂⟩ := sparse_unit_mass_range p E hp (ε^2) (sq_nonneg _) he hE
  exact ⟨lt_of_lt_of_le (exp_pos _) h₁, h₂⟩

private theorem sp_cast_low {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (K X : ℕ) (L : ℝ) {x y : ℤ}
    (hz : (x-y).toNat ∈ Finset.Ioc 0 X)
    (hout : (x-y).toNat ∉ (Finset.Ioc 0 X).filter (fun m =>
      sparseSubsetWeight p S K (fun i => (m : ZMod (p i))) < exp (-L/20))) :
    exp (-L/20) ≤ sparseSubsetWeight p S K (fun i => (x : ZMod (p i)) - y) := by
  have ht : 0 < (x-y).toNat := (Finset.mem_Ioc.mp hz).1
  have hnn : 0 ≤ x-y := by omega
  have he : (fun i => ((x-y).toNat : ZMod (p i))) =
      (fun i => (x : ZMod (p i)) - y) := by
    funext i
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_sub]
  rw [← he]
  exact le_of_not_gt fun hl => hout (Finset.mem_filter.mpr ⟨hz, hl⟩)

private theorem sp_sparse_enumeration (A : Set ℕ) (L : ℝ)
    (hu : (∑ p ∈ logLogPrimeBand L, (p : ℝ)⁻¹) ≤ L)
    (hs : ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime],
      Pairwise (fun i j => (p i).Coprime (p j)) →
      (∀ i, p i ∈ logLogPrimeBand L) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 (p i))) →
      (∀ i, residueDensity (tailDensityMask A 0 (p i)) ≤ 2 / 3) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 1000000 →
      (∀ i, (p i : ℝ)⁻¹ * ∑ b,
        ‖normalizedResidueTransform (tailDensityMask A 0 (p i)) b‖ ≤ ε ^ 2) →
      (∑ i, (p i : ℝ)⁻¹) ≤ L →
      (∑ i, (p i : ℝ)⁻¹) < (17 / 25 : ℝ) * L) :
    (∑ p ∈ sparseTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
      (tailFourierMass A 0) ((1 / 1000000 : ℝ)^2), (p : ℝ)⁻¹) < (17 / 25 : ℝ) * L := by
  let P := sparseTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
    (tailFourierMass A 0) ((1 / 1000000 : ℝ)^2)
  let e := P.equivFin.symm
  let p : Fin P.card → ℕ := fun i => (e i).val
  have hp (i : Fin P.card) : p i ∈ P := (e i).property
  have hb (i : Fin P.card) : p i ∈ logLogPrimeBand L := (Finset.mem_filter.mp (hp i)).1
  have hpr (i : Fin P.card) : (p i).Prime := (logLogPrimeBand_mem (hb i)).1
  let _ : ∀ i, Fact (p i).Prime := fun i => ⟨hpr i⟩
  have hc : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hpr i) (hpr j)).mpr
      fun hh => hij (e.injective (Subtype.ext hh))
  have hbal (i : Fin P.card) :
      (1/3:ℝ) ≤ residueDensity (tailDensityMask A 0 (p i)) ∧
        residueDensity (tailDensityMask A 0 (p i)) ≤ 2/3 := by
    obtain ⟨_,h₁,h₂,_⟩ := Finset.mem_filter.mp (hp i)
    exact (tailDensityMask_balanced_iff A 0 (p i) (hpr i).pos).mpr ⟨h₁,h₂⟩
  have hL1 (i : Fin P.card) :
      (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A 0 (p i)) b‖ ≤
        (1/1000000 : ℝ)^2 := by
    rw [← tailFourierMass_eq]
    exact (Finset.mem_filter.mp (hp i)).2.2.2.le
  have he : (∑ i, (p i : ℝ)⁻¹) = ∑ q ∈ P, (q : ℝ)⁻¹ := by
    exact (e.sum_comp (fun q : P => ((q.val : ℝ)⁻¹))).trans
      (Finset.sum_finset_coe (fun q : ℕ => (q:ℝ)⁻¹) P)
  have hsum : (∑ i, (p i : ℝ)⁻¹) ≤ L := by
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans hu
  change (∑ q ∈ P, (q : ℝ)⁻¹) < _
  rw [← he]
  exact hs P.card p hc hb (fun i => (hbal i).1) (fun i => (hbal i).2)
    (1/1000000) (by norm_num) le_rfl hL1 hsum

private theorem sp_energy_reject (ls : PublishedAdditiveLargeSieve)
    {A B : Set ℕ} (h : Candidate A B)
    (X Q K : ℕ) (L c : ℝ) (hL : 10000 ≤ L) (hc : 0 < c)
    (hX : (X:ℝ) = exp (exp L)) (hQ : 1 ≤ Q)
    (hQsize : (X:ℝ)/4 ≤ (Q:ℝ)^2)
    (hDsize : (X:ℝ)+1+(Q:ℝ)^2 ≤ 3*X)
    (hK : 1000*L ≤ K)
    (hm : 18432 * exp (21 * L / 20 - (8/5)*(17/25 * L) + 2 * L^(3/4 : ℝ)) < c)
    (hPA : (∑ q ∈ Nat.primesLE Q,
      |log (((Finset.range q \ tailSupport A 0 q).card : ℝ) /
        (tailSupport A 0 q).card)| / q) ≤ L ^ (3/4:ℝ) / 32)
    (hPB : (∑ q ∈ Nat.primesLE Q,
      |log (((Finset.range q \ tailSupport B 0 q).card : ℝ) /
        (tailSupport B 0 q).card)| / q) ≤ L ^ (3/4:ℝ) / 32)
    {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc' : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (hp : ∀ i, p i ∈ logLogPrimeBand L)
    (hprod : ∀ T : Finset (Fin n), T.card ≤ 2 * K → (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T : Finset (Fin n), T.card ≤ 2 * K →
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 (p i)))
    (hhi : ∀ i, residueDensity (tailDensityMask A 0 (p i)) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b,
      ‖normalizedResidueTransform (tailDensityMask A 0 (p i)) b‖ ≤ ε ^ 2)
    (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (hE : (positiveSummandTail A Q X).Nonempty)
    (hF : (energyTail A B Q X p).Nonempty)
    (hw : c * X ≤ exp (21 * L / 20) *
      ∑ x ∈ positiveSummandTail A Q X, ∑ y ∈ energyTail A B Q X p,
        sparseSubsetWeight p (fun i => tailDensityMask A 0 (p i)) K
          (fun i => (x : ZMod (p i)) - y)) :
    (∑ i, (p i : ℝ)⁻¹) < 17 / 25 * L := by
  let S := fun i => tailDensityMask A 0 (p i)
  let U := ∏ i, sparseKernelUnitFactor (p i)
    (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
  let R := L^(3/4 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hp100 (i : Fin n) := sp_band_large hL (hp i)
  have hpr (i : Fin n) : 0 < p i := (logLogPrimeBand_mem (hp i)).1.pos
  have hS (i : Fin n) : (S i).Nonempty := tailDensityMask_nonempty h.left _ _ (hpr i)
  have hSp (i : Fin n) : (S i).card < p i := sp_size_lt (hpr i) (hhi i)
  obtain ⟨hu,hu1⟩ := sp_unit p S hS hSp hp100 ε hε hε1 hL1
  have hwu : c * U * X ≤ c * X :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hu1) (by positivity)
  obtain ⟨hEA,hEB⟩ := energyBudgets ls h Q X Q K hQ le_rfl p hc' hpQ
    hprod hsmall R hR hPA hPB hE hF
  have ha : ∀ x ∈ positiveSummandTail A Q X, ∀ i : Fin n, (x : ZMod (p i)) ∈ S i :=
    fun _ hx i => positiveSummandTail_mem_mask A 0 Q X (p i) (hpr i)
      (by simpa only [zero_add] using hpQ i) hx
  have hb : ∀ y ∈ energyTail A B Q X p, ∀ i : Fin n,
      (y : ZMod (p i)) ∈ Finset.univ \ S i := fun _ hy i => energyTail_mem hy i
  have hbound := sparse_pair_coverage_size_bound p S hS hSp hp100 hlo hhi
    ε hε hε1 hL1 L (by linarith only [hL]) hH K hK
    (positiveSummandTail A Q X) (energyTail A B Q X p) hE hF
    (fun x i => (x : ZMod (p i))) (fun y i => (y : ZMod (p i))) ha hb
    ((Q:ℝ)/16*exp (-R)) ((X:ℝ) + 1 + (Q:ℝ)^2) c X (exp (21*L/20))
    (by positivity) (by positivity) hc.le (by positivity) (exp_pos _).le
    hEA hEB (hwu.trans hw)
  by_contra! hbad
  exact spectrum_contradiction c L U X Q _ hc hu (by rw [hX]; positivity)
    hQsize hDsize hbad hm hbound

theorem sparse_tail_mass_bound (ls : PublishedAdditiveLargeSieve)
    {A B : Set ℕ} (h : Candidate A B) (hs : Sizes A B) {a : ℝ}
    (ha : 0 < a) (ht : Tails A B a) {CM : ℝ} (hM : MertensEstimate CM) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = exp (exp L) →
      ∀ (n : ℕ) (p : Fin n → ℕ) [∀ i, Fact (p i).Prime],
        Pairwise (fun i j => (p i).Coprime (p j)) →
        (∀ i, p i ∈ logLogPrimeBand L) →
        (∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 (p i))) →
        (∀ i, residueDensity (tailDensityMask A 0 (p i)) ≤ 2 / 3) →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 1000000 →
        (∀ i, (p i : ℝ)⁻¹ * ∑ b,
          ‖normalizedResidueTransform (tailDensityMask A 0 (p i)) b‖ ≤ ε ^ 2) →
        (∑ i, (p i : ℝ)⁻¹) ≤ L →
        (∑ i, (p i : ℝ)⁻¹) < (17 / 25 : ℝ) * L := by
  obtain ⟨c,hc,hcov⟩ := spectrum_coverage h hs
  filter_upwards [eventually_ge_atTop (10000:ℝ), hcov, spectrum_margin hc,
    collision_log_budget h ha ht hM, collision_log_budget h.symm ha ht.symm hM,
    eventual_sqrt_sieve_geometry 0, eventual_sparse_subset_parameters 2002 (by norm_num)]
    with L hL hcover hmargin hlogA hlogB hgeo hsub
  intro X hX n p _ hc' hp hlo hhi ε hε hε1 hL1 hH
  let Q := ⌊exp (exp L / 2)⌋₊
  let K := ⌈1000 * L⌉₊
  let S := fun i => tailDensityMask A 0 (p i)
  let F := energyTail A B Q X p
  have hpQ (i : Fin n) : p i ≤ Q :=
    (Nat.mem_primesLE.mp (logLogPrimeBand_subset_sqrt_cutoff L
      (by linarith only [hL]) (hp i))).1
  have hK : 1000 * L ≤ K := Nat.le_ceil _
  have hK' : ((2 * K : ℕ) : ℝ) ≤ 2002 * L := by
    have hu : (K:ℝ) < 1000 * L + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith only [hL, hu]
  have hs' (T : Finset (Fin n)) (ht' : T.card ≤ 2 * K) :=
    hsub n p hp T ((Nat.cast_le (α := ℝ) |>.mpr ht').trans hK')
  have hpr (i : Fin n) : 0 < p i := (logLogPrimeBand_mem (hp i)).1.pos
  have hS (i : Fin n) : (S i).Nonempty := tailDensityMask_nonempty h.left _ _ (hpr i)
  have hSp (i : Fin n) : (S i).card < p i := sp_size_lt (hpr i) (hhi i)
  have hbad := weight_exceptional p hc' S hS hSp ε hε hε1 hL1 L hL hX hp hH K hK
  let w := fun x y : ℤ => sparseSubsetWeight p S K (fun i => (x : ZMod (p i)) - y)
  have hnn (x : ℤ) (_ : x ∈ positiveSummandTail A Q X) (y : ℤ) (_ : y ∈ F) :
      0 ≤ w x y := sparseSubsetWeight_nonneg p S K _
  obtain ⟨hE,hF,hw⟩ := hcover X hX p hc' hp Q rfl F (energyTail_loss h Q X p)
    w _ hbad hnn (fun _ _ _ _ hi hh => sp_cast_low p S K X L hi hh)
  obtain ⟨hQ, hQsize, hDsize, _⟩ := hgeo
  rw [← hX] at hQsize hDsize
  exact sp_energy_reject ls h X Q K L c hL hc hX hQ hQsize hDsize hK hmargin
    (hlogA X hX) (hlogB X hX) p hc' hpQ hp (fun T hT => (hs' T hT).1)
    (fun T hT => (hs' T hT).2) hlo hhi ε hε hε1 hL1 hH hE hF hw

theorem favorable_tail_prime_mass
    (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ} (h : Candidate A B)
    (hs : Sizes A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (3 / 20 : ℝ) * L <
        ∑ p ∈ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
          (tailFourierMass A 0) ((1 / 1000000 : ℝ) ^ 2), (p : ℝ)⁻¹ := by
  let e := 4 * CM + 4 * log 2 + 2 * log 4 / a
  filter_upwards [eventually_ge_atTop (40:ℝ), eventual_logLogPrimeBand_harmonic_le hMH,
    sparse_tail_mass_bound ls h hs ha ht hM, collision_band_budget h ha ht hM.lower,
    eventual_sparse_mass_error CH 20 e] with L hL hU hS hB hmargin
  intro X hX
  have hsparse := sp_sparse_enumeration A L hU (hS X hX)
  by_contra! hf
  let T := summandTailCutoff (exp L)
  let E := summandTail A T X
  let F := summandTail B T X
  let μ := fun p => residueMass E (fun _ => 1 / (E.card : ℝ)) p
  let ν := fun p => fiberMass F (fun _ => 1 / (F.card : ℝ)) (negativeResidue p)
  have hlow := logLog_sparse_mass_lower hMH L hL (tailSupport A 0)
    (fun p => Finset.range p \ tailSupport A 0 p) μ ν (tailFourierMass A 0)
    ((1/1000000:ℝ)^2) (20 * L + e)
    (fun p hpp => tailSupport_nonempty h.left 0 p (logLogPrimeBand_mem hpp).1.pos)
    (fun _ hpp => collision_complement h.cop h.right (logLogPrimeBand_mem hpp).1)
    (fun p _ => tailSupport_card_add_complement A 0 p) (hB X hX) hf
  have hl := (hmargin (20 * L + e) le_rfl).trans hlow
  exact (not_lt_of_ge ((show 17 / 25 * L ≤ 69 / 100 * L by linarith only [hL]).trans hl)) hsparse

end E432
