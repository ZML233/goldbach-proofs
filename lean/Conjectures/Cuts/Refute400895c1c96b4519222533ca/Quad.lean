import Conjectures.Cuts.Refute400895c1c96b4519222533ca.QuadMid
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Roots
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Collision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ClosedQuadraticBand

/- From the public OAI.Ostmann estimates and the method of OpenAI,
   The additive indecomposability of the primes, §3.
   Work with unchanged first-side masks. On the second side remove
   the shared residues at primes up to the top of the tested band. -/

namespace E432
open Filter OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap Asymptotics

structure QuadTally (A D : Set ℕ) (a C T L : ℝ) (hi : ℕ) : Prop where
  hA : A.Infinite
  hD : D.Infinite
  hhi : (hi : ℝ) = Real.exp L
  hsep : QuadSeparated (positiveSummandTail A (summandTailCutoff L) hi)
    (negativeSummandTail D (summandTailCutoff L) hi)
  hdis : ∀ p : ℕ, p.Prime → Real.log p ≤ 2 * T →
    Disjoint (tailResidues A 0 p) (negTailResidues D 0 p)
  hleft : a * Real.exp (L / 2) / L ^ 3 ≤
    ((summandTail A (summandTailCutoff L) hi).card : ℝ)
  hright : a * Real.exp (L / 2) / L ^ 3 ≤
    ((summandTail D (summandTailCutoff L) hi).card : ℝ)
  hcut : ∀ U : ℝ, U ≤ T → ∀ p ∈ logPrimeBand U, 0 + p ≤ summandTailCutoff L
  hbudget : ∀ U : ℝ, U ≤ T → ∀ P : Finset ℕ, P ⊆ logPrimeBand U →
    (∑ p ∈ P, Real.log p * tailCollisionDefect A 0 p
      (summandTail A (summandTailCutoff L) hi) (summandTail D (summandTailCutoff L) hi)
      (fun _ => 1 / ((summandTail A (summandTailCutoff L) hi).card : ℝ))
      (fun _ => 1 / ((summandTail D (summandTailCutoff L) hi).card : ℝ))) ≤
    tailDefectBudget a C L

lemma quad_tally {A B : Set ℕ} (h : Candidate A B) {a C : ℝ}
    (ha : 0 < a) (ht : Tails A B a) (hM : MertensEstimate C) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, T ≤ L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L → ∃ D : Set ℕ, QuadTally A D (a / 2) C T L hi := by
  obtain ⟨L₀, hb⟩ := eventually_atTop.mp
    (collision_tail_budget (show 0 < a / 2 by positivity) hM.lower)
  obtain ⟨L₁, hc⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  filter_upwards [quad_purged_tails h ha ht, eventually_ge_atTop L₀, eventually_ge_atTop L₁,
    eventually_ge_atTop 4096] with T htail h₀ h₁ hT L hTL hTL' hLT hi hhi
  obtain ⟨D, hsub, hd, hcop, hdis, hs, hu⟩ := htail L hTL hTL' hi hhi
  have hcut := (hc L (h₁.trans hTL)).2.2
  have hbudget := hb L (h₀.trans hTL) A D h.left hd hcop hi hhi hs hu
  refine ⟨D, h.left, hd, hhi, quad_separated h hsub _ _, hdis, hs, hu, ?_, ?_⟩
  · intro U hU p hp
    have hm := Nat.le_of_mem_primesLE
      (logPrimeBand_subset_tailCollisionCutoff T L U hT hTL' hLT hU hp)
    exact (Nat.add_le_add_left hm 0).trans hcut
  · intro U hU P hP
    exact hbudget P (hP.trans (logPrimeBand_subset_tailCollisionCutoff T L U hT hTL' hLT hU))

lemma quad_prime_ne_two {T : ℝ} (hT : Real.log 2 ≤ T) {p : ℕ} (hp : p ∈ logPrimeBand T) :
    p ≠ 2 := by
  rintro rfl
  have he := (logPrimeBand_mem hp).2.1
  norm_num at he
  exact hT.not_gt he

lemma quad_primary {A D : Set ℕ} {a C T L : ℝ} {hi : ℕ}
    (s : QuadTally A D a C T L hi) (ha : 0 < a) (hM : MertensEstimate C)
    (hT : 1 ≤ T) (hC : Real.log 2 + 2 * C ≤ T) (h₂ : Real.log 2 ≤ T)
    (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1)
    (hE : 64 * tailDefectBudget a C L / (δ / 4) ^ 2 ≤ (δ / 4) * T)
    (t : ℕ → ℤ)
    (hbias : δ * T ≤ ∑ p ∈ logPrimeBand T, (Real.log p / p) *
      |residueTestMean (tailSupport A 0 p) (quadraticResidueTest p (t p))|) :
    ∃ (z : ℕ) (P : Finset ℕ) (ε : ℕ → ℝ),
      2 ≤ z ∧ P.Nonempty ∧ P ⊆ logPrimeBand T ∧
      (∀ p ∈ P, z ≤ p ∧ p < 2 * z) ∧
      (z : ℝ) ≤ ((4 + 4 / Real.log 2) / (δ / 4)) * Real.log z * P.card ∧
      (∀ p ∈ P, ε p = 1 ∨ ε p = -1) ∧
      (∀ p ∈ P, (positiveSummandTail A (summandTailCutoff L) hi).card * (δ / 16) ≤
        ∑ n ∈ positiveSummandTail A (summandTailCutoff L) hi, orientedQuadraticValue ε t n p) ∧
      (∀ p ∈ P, (negativeSummandTail D (summandTailCutoff L) hi).card * (δ / 16) ≤
        ∑ n ∈ negativeSummandTail D (summandTailCutoff L) hi,
          orientedQuadraticValue (fun q => -ε q) t n p) := by
  let W := biasedPrimeBand A 0 T (δ / 4) t
  let lo := summandTailCutoff L
  have hw : W ⊆ logPrimeBand T := fun _ hp => (Finset.mem_filter.mp hp).1
  have hP : ∀ p ∈ W, p.Prime := fun _ hx => (logPrimeBand_mem (hw hx)).1
  have hδ' : 0 < δ / 4 := by positivity
  have hp : 0 < a * Real.exp (L / 2) / L ^ 3 := by positivity
  have hs : (summandTail A lo hi).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hp.trans_le s.hleft)
  have hu : (summandTail D lo hi).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hp.trans_le s.hright)
  obtain ⟨ε, hmass, hε⟩ := stable_tail_quadratic_bias s.hA s.hD 0 lo hi W (δ / 4)
    (tailDefectBudget a C L) hδ' (by linarith only [hδU]) hP
    (fun _ hx => quad_prime_ne_two h₂ (hw hx))
    (fun p hx => s.hdis p (hP p hx) (logPrimeBand_mem (hw hx)).2.2)
    (fun p hx => s.hcut T le_rfl p (hw hx)) hs hu t
    (fun _ hx => (Finset.mem_filter.mp hx).2) (s.hbudget T le_rfl W hw)
  let R := stableTailPrimes A D 0 lo hi W (δ / 4)
  have hr : R ⊆ W := fun _ hx => (Finset.mem_filter.mp hx).1
  have hR : R ⊆ logPrimeBand T := hr.trans hw
  have hRmass : δ / 4 * T ≤ ∑ p ∈ R, Real.log p / p := by
    have hw' : δ * T / 2 ≤ ∑ p ∈ W, Real.log p / p :=
      biasedPrimeBand_weight A 0 T δ C t hT hC hM hδ.le hbias
    apply le_trans _ hmass
    linarith only [hE, hw']
  obtain ⟨z, P, hz, hsub, hne, hblock, hc⟩ :=
    exists_populated_prime_block R ⌊Real.exp (2 * T)⌋₊ T (δ / 4) hT hδ'
      (fun p hx => hP p (hr hx))
      (fun _ hx => Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp (hR hx)).1)
      (Nat.floor_le (Real.exp_pos _).le) hRmass
  refine ⟨z, P, ε, hz, hne, hsub.trans hR, hblock, hc,
    fun p hx => (hε p (hsub hx)).1, ?_, ?_⟩
  · intro p hx
    rw [show δ / 16 = δ / 4 / 4 by ring]
    exact (hε p (hsub hx)).2.2.2.1
  · intro p hx
    rw [show δ / 16 = δ / 4 / 4 by ring]
    exact (hε p (hsub hx)).2.2.2.2

lemma quad_auxiliary (a : ℝ) {C : ℝ} (hM : MertensEstimate C) :
    ∀ᶠ T : ℝ in atTop, ∀ (A D : Set ℕ) (L : ℝ) (hi : ℕ),
      QuadTally A D a C T L hi → 1 ≤ L → L ≤ 2 * T ^ 2 →
      ∀ V : ℝ, T / 2 ≤ V → V ≤ 2 * T →
      ∃ Q : Finset ℕ,
        (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p) ∧ (∀ p ∈ Q, Real.log p < T) ∧
        V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) ∧
        3000 ≤ Q.card ∧ (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) ∧
        2 ≤ Q.toList.prod ∧ (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) ∧
        (∀ p ∈ Q, (tailDensityMask A 0 p).card / (p : ℝ) ≤ 2 / 3) ∧
        (∀ n ∈ positiveSummandTail A (summandTailCutoff L) hi,
          ∀ p ∈ Q, (n : ZMod p) ∈ tailDensityMask A 0 p) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD₀ : 0 < 8 + 8 / Real.log 2 := by positivity
  have hsmall := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000000)
  have hlarge := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999999 / 10000000)
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp
    ((eventual_amplification_prime_count_available _ hD₀).and
      (hlarge.eventually (eventually_ge_atTop 3000000)))
  have hbudget := eventual_tailDefectBudget_negligible a C 1 (1 / 4) (1 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 * V₀), eventually_ge_atTop 1,
    hsmall.eventually (eventually_ge_atTop 1), hsmall.eventually (eventually_ge_atTop (Real.log 2)),
    hsmall.eventually (eventually_ge_atTop (4 * (Real.log 2 + 2 * C))),
    hsmall.eventually (eventually_ge_atTop (Real.log ((1000000 : ℕ) : ℝ))),
    eventual_small_prime_separation, hbudget] with T hT₀ hT hu hu₂ huC huN hsep hE
  intro A D L hi s hL hLT V hV hV'
  let U := T ^ (1 / 10000000 : ℝ)
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV
  obtain ⟨hcount, hbig⟩ := hV₀ V (by linarith only [hV, hT₀])
  have hUT : U ≤ T := by
    change 1 ≤ U at hu
    change 2 * U < T at hsep
    linarith only [hu, hsep]
  have he : 64 * tailDefectBudget a C L ≤ U / 4 := by
    have he' := hE L hL hLT
    rw [one_pow, div_one] at he'
    exact he'.trans_eq (show (1 / 4 : ℝ) * U = U / 4 by ring)
  obtain ⟨z, R, hz, hne, hsub, hblock, hpop, hden⟩ :=
    exists_density_prime_block s.hA s.hD 0 (summandTailCutoff L) hi U C
      (tailDefectBudget a C L) hu huC hM
      (fun p hp => s.hdis p (logPrimeBand_mem hp).1
        ((logPrimeBand_mem hp).2.2.trans (by gcongr)))
      (s.hbudget U hUT _ (Finset.Subset.refl _)) he
  obtain ⟨hlo, hhi⟩ := primeBlock_log_bounds R z U hz hne hsub hblock
  have hz' : 0 < z := lt_of_lt_of_le (by decide) hz
  obtain ⟨hl, hh⟩ := small_primeBlock_log_bounds T V z hT' hV hV' hu₂ hz' hlo hhi
  obtain ⟨hK, hK₁, hK₂⟩ := amplificationPrimeCount_bounds V z hVp hl hh hbig
  obtain ⟨Q, hqr, heq, hprime, hp₀, hprod⟩ :=
    exists_amplification_prime_subset R z V hz hVp.le
      (fun _ hp => (logPrimeBand_mem (hsub hp)).1)
      (fun p hp => (hblock p hp).2) (hcount z R hz' hl hh hpop) (le_trans (by decide) hK)
  have hq := hqr.trans hsub
  refine ⟨Q, ?_, ?_, by rwa [heq], by rwa [heq], by rwa [heq], hp₀, hprod, ?_, ?_⟩
  · intro p hp
    refine ⟨hprime p hp, ?_⟩
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.log_le_log_iff (by norm_num) (by exact_mod_cast (hprime p hp).pos)).mp
    exact huN.trans (logPrimeBand_mem (hq hp)).2.1.le
  · intro p hp
    exact lt_of_le_of_lt (logPrimeBand_mem (hq hp)).2.2 hsep
  · intro p hp
    rw [tailDensityMask_card, div_le_iff₀ (by exact_mod_cast (hprime p hp).pos : (0 : ℝ) < p)]
    linarith only [(hden p (hqr hp)).2]
  · intro n hn p hp
    exact positiveSummandTail_mem_mask A 0 _ hi p (hprime p hp).pos (s.hcut U hUT p (hq hp)) hn

lemma QuadTally.positive_bounds {A D : Set ℕ} {a C T L : ℝ} {hi : ℕ}
    (s : QuadTally A D a C T L hi) :
    ∀ x ∈ positiveSummandTail A (summandTailCutoff L) hi,
      0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.exp L := by
  intro x hx
  obtain ⟨hl, hu⟩ := positiveSummandTail_bounds A _ _ hx
  rw [← s.hhi]
  exact ⟨Int.cast_nonneg (le_trans (by positivity) hl.le), by exact_mod_cast hu⟩

lemma QuadTally.negative_bounds {A D : Set ℕ} {a C T L : ℝ} {hi : ℕ}
    (s : QuadTally A D a C T L hi) :
    ∀ x ∈ negativeSummandTail D (summandTailCutoff L) hi,
      -Real.exp L ≤ (x : ℝ) ∧ (x : ℝ) ≤ 0 := by
  intro x hx
  obtain ⟨hl, hu⟩ := negativeSummandTail_bounds D _ _ hx
  rw [← s.hhi]
  exact ⟨by exact_mod_cast hl, Int.cast_nonpos.mpr (hu.le.trans (neg_nonpos.mpr (by positivity)))⟩

lemma quad_translated (hroot : QuadNoPop) (hBonami : PublishedBonamiBound)
    (sieve : PublishedQuadraticLargeSieve) {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a)
    (δ : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℕ → ℤ,
      (∑ p ∈ logPrimeBand T, (Real.log p / p) *
        |residueTestMean (tailSupport A 0 p) (quadraticResidueTest p (t p))|) < δ * T := by
  obtain ⟨cψ, ψ, hcψ, hreal, hψ₀, hψ₁, hsupp⟩ := exists_positive_fourier_cutoff
  let c := (4 + 4 / Real.log 2) / (δ / 4)
  let Cpop := max 500 (max (𝓕 ψ 0).re c)
  have hCpop : 500 ≤ Cpop := le_max_left _ _
  have hCψ : (𝓕 ψ 0).re ≤ Cpop := le_trans (le_max_left _ c) (le_max_right _ _)
  have hc : c ≤ Cpop := le_trans (le_max_right (𝓕 ψ 0).re c) (le_max_right _ _)
  have ha' : 0 < a / 2 := by positivity
  obtain ⟨L₀, hall⟩ := quad_dyadic_impossible hroot hBonami sieve cψ (a / 2) (δ / 16)
    Cpop 3 hcψ ha' (by positivity) hCpop le_rfl ψ hreal hψ₀ hψ₁ hsupp hCψ
  obtain ⟨V₀, hv⟩ := eventually_atTop.mp hall
  have hE := eventual_tailDefectBudget_negligible (a / 2) C (δ / 4) (δ / 4) 1
    (by positivity) (by positivity) (by norm_num)
  filter_upwards [quad_tally h ha ht hM, quad_auxiliary (a / 2) hM, hE,
    eventual_endpoint_scale, eventually_ge_atTop (Real.log 2 + 2 * C),
    eventually_ge_atTop (Real.log 2), eventually_ge_atTop (2 * V₀),
    eventually_ge_atTop L₀, eventually_ge_atTop 1] with T htly haux he hend hC h₂ hV₀ ht₀ hT t
  by_contra! hbias
  obtain ⟨_, heq, hTL, hTL', hLT, hscale⟩ := hend
  let L := endpointLogScale T
  let hi := endpointSize T
  have hL : 1 ≤ L := hT.trans hTL
  obtain ⟨D, s⟩ := htly L hTL hTL' hLT hi heq.symm
  have herr := he L hL hLT
  rw [Real.rpow_one] at herr
  obtain ⟨z, P, ε, hz, hne, hp, hblock, hpop, hε, hεS, hεU⟩ :=
    quad_primary s ha' hM hT hC h₂ (zero_lt_one.trans_le hL) δ hδ hδU herr t hbias
  let V := Real.log (z : ℝ)
  obtain ⟨hzl, hzu⟩ := primeBlock_log_bounds P z T hz hne hp hblock
  obtain ⟨hV, hVp, hlo, hhi⟩ := hscale V hzl.le hzu
  obtain ⟨Q, hQ, hq, hQl, hQm, hQu, hQp, hQprod, hden, hmask⟩ := haux A D L hi s hL hLT V hV hzu
  have hV' : V₀ ≤ V := by linarith only [hV, hV₀]
  have hpop' : (z : ℝ) ≤ Cpop * V * P.card :=
    hpop.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hVp.le) (by positivity))
  refine hv V hV' L (ht₀.trans hTL) hlo hhi z Q P hz rfl hQ ?_ hblock hpop' hQl hQm hQu
    hQp hQprod ?_ (tailDensityMask A 0)
    (positiveSummandTail A (summandTailCutoff L) hi)
    (negativeSummandTail D (summandTailCutoff L) hi)
    s.positive_bounds s.negative_bounds ?_ ?_ hden hmask ε (fun p => -ε p) t hε ?_ hεS hεU s.hsep
  · intro p hmem
    have hprime := (logPrimeBand_mem (hp hmem)).1
    exact ⟨hprime, hprime.odd_of_ne_two (quad_prime_ne_two h₂ (hp hmem))⟩
  · intro p hpm q hqm
    have hl := (hq p hpm).trans (logPrimeBand_mem (hp hqm)).2.1
    exact lt_of_not_ge fun hge => hl.not_ge
      (Real.log_le_log (by exact_mod_cast (logPrimeBand_mem (hp hqm)).1.pos) (Nat.cast_le.mpr hge))
  · rw [quad_pos_card]
    exact s.hleft
  · rw [quad_neg_card]
    exact s.hright
  · intro p hmem
    rcases hε p hmem with e | e
    · exact Or.inr (congrArg Neg.neg e)
    · exact Or.inl ((congrArg Neg.neg e).trans (neg_neg 1))

theorem quadratic_smallness (hBonami : PublishedBonamiBound) (P₀ : PublishedProgressionInput)
    (H : PublishedRealZeroInput P₀) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a) :
    (fun T => closedQuadraticBandMass A 0 T) =o[atTop] (fun T : ℝ => T) := by
  have hroot : QuadNoPop :=
    few_kernel_populations_impossible_coprime P₀ H hSiegel C hM.lower
  apply closedQuadraticBandMass_isLittleO_of_halfopen
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [quad_translated hroot hBonami sieve hM h ha ht (min c 1)
    (lt_min hc zero_lt_one) (min_le_right _ _), eventually_ge_atTop 0] with T hb hT
  rw [Real.norm_of_nonneg (quadraticBandMass_nonneg A 0 T), Real.norm_of_nonneg hT]
  have hlt : quadraticBandMass A 0 T < min c 1 * T :=
    hb (fun p => (maximizingQuadraticTranslate (tailSupport A 0 p) p : ℤ))
  exact hlt.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT)

end E432
