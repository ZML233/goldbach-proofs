import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Collision
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.QuadPurge
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FavorableMassAlternative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensHarmonicBands

/- From Section 5 of OpenAI, The additive indecomposability of the primes, to
   the first slot of the initial comparison. For any finite giant range we
   remove the exceptional residues on the second side only. The two empirical
   distributions in the collision bound still use the original samples. -/

namespace E432
open Filter OAI.Ostmann

private noncomputable def bright (A : Set ℕ) (L : ℝ) : Finset ℕ :=
  favorableTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
    (tailFourierMass A 0) ((1 / 1000000 : ℝ) ^ 2)

private theorem bright_mem {A : Set ℕ} {L : ℝ} {p : ℕ} (hp : p ∈ bright A L) :
    p ∈ logLogPrimeBand L ∧ ((tailSupport A 0 p).card : ℝ) ≤ 2 * p / 3 ∧
      (1 / 1000000 : ℝ) ^ 2 ≤ tailFourierMass A 0 p := by
  obtain ⟨hp', _, h₁, h₂⟩ := Finset.mem_filter.mp hp
  exact ⟨hp', h₁, h₂⟩

private theorem below {lo u Y : ℝ}
    (hle : ⌈Real.exp (lo + u + 3)⌉₊ ≤ tailCollisionCutoff Y) :
    smoothGiantPrimeRange (lo + u + 2) ⊆ Nat.primesLE (tailCollisionCutoff Y) := by
  intro p hp
  refine Nat.mem_primesLE.mpr ⟨?_, smoothGiantPrimeRange_prime _ _ hp⟩
  have h := (Finset.mem_Icc.mp (smoothGiantPrimeRange_subset _ hp)).2
  rw [show lo + u + 2 + 1 = lo + u + 3 by ring] at h
  exact h.trans hle

private theorem giant_from_mass (P0 : PublishedProgressionInput)
    {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo → lo ≤ Real.exp ((9 / 10 : ℝ) * L) →
      ⌈Real.exp (lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 3)⌉₊ ≤ tailCollisionCutoff Y →
      ∀ F : Finset ℕ, F ⊆ bright A L →
      (∀ p ∈ F, lo ≤ Real.log p ∧ Real.log p ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L)) →
      (1 / 20 : ℝ) * (10 * Real.exp ((1 / 100 : ℝ) * L)) ≤ ∑ p ∈ F, Real.log (p : ℝ) / p →
      ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
        Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
        smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100 : ℝ) * L ∧
        ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) <
          ∑ p : smoothGiantPrimeRange G,
            smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
              tailGiantEndpointMean A 0 F (summandTail A (summandTailCutoff Y) hi) p := by
  have hlim : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 100))
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((ht.and (eventual_tailCollisionCutoff 0)).and (collision_tail_budget ha hM.lower))
  have hγ : (0 : ℝ) < (1 / 1000000 : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) < 1 / 20 := by norm_num
  filter_upwards [tendsto_atTop.mp hlim X,
    eventual_giant_block_scales a C _ _ hγ hc, P0.giant_normalizer_sharp] with L hL hs hn
  intro Y hY hu hi hhi lo hlo hlu hcut F hF hlog hmass
  obtain ⟨⟨hT, _, _, hQ⟩, hbud⟩ := hX Y (hL.trans hY)
  obtain ⟨he, hd⟩ := hT hi hhi
  rw [pos_count] at he
  rw [neg_count] at hd
  have hb := hbud A B h.left h.right h.cop hi hhi he hd
  have hB0 : 0 ≤ tailDefectBudget a C Y := by
    simpa only [Finset.sum_empty] using hb ∅ (Finset.empty_subset _)
  have hfive : Real.exp ((5 / 100 : ℝ) * L) ≤ lo := by
    rw [show (5 / 100 : ℝ) = 1 / 20 by norm_num]
    exact hlo
  obtain ⟨h₅, hw, hupper, hsmall, hG⟩ :=
    hs lo Y hfive hlu ((Real.exp_pos _).trans_le hY) hu
  let u := 10 * Real.exp ((1 / 100 : ℝ) * L)
  have hsub := below (lo := lo) (u := u) hcut
  obtain ⟨D, _, hD, _, hdis, _⟩ := quad_small_removal h (tailCollisionCutoff Y)
  have hF' (p : ℕ) (hp : p ∈ F) : p.Prime ∧ lo ≤ Real.log p ∧ Real.log p ≤ lo + u :=
    ⟨(logLogPrimeBand_mem (bright_mem (hF hp)).1).1, hlog p hp⟩
  obtain ⟨G, h₁, h₂, _, hm⟩ := tail_giant_of_favorable_block h.left hD 0 F
    (summandTail A (summandTailCutoff Y) hi) (summandTail B (summandTailCutoff Y) hi)
    (fun _ => 1 / ((summandTail B (summandTailCutoff Y) hi).card : ℝ))
    lo u _ _ _ C hM h₅ (by unfold u; positivity) hγ hc hB0 hw hupper
    (fun p hp => hdis p (Nat.prime_of_mem_primesLE (hsub hp))
      (Nat.mem_primesLE.mp (hsub hp)).1)
    hF' (fun _ hp => (bright_mem (hF hp)).2.1)
    (fun p hp => by
      let : NeZero p := ⟨(hF' p hp).1.ne_zero⟩
      exact (bright_mem (hF hp)).2.2.trans_eq (tailFourierMass_eq A 0 p))
    (fun _ hp _ hx => ⟨(quad_mem_tail.mp hx).2, lt_of_le_of_lt
      ((Nat.add_le_add_left (Nat.mem_primesLE.mp (hsub hp)).1 0).trans hQ)
      (Finset.mem_Ioc.mp (quad_mem_tail.mp hx).1).1⟩)
    (by simpa only [one_div] using hb _ hsub) hmass hsmall
  obtain ⟨hh, h₂', h₃, h₄⟩ := hG G h₁ h₂
  exact ⟨G, h₁, hh, (hn G h₂' h₃ h₄).1, (hn G h₂' h₃ h₄).2, hm⟩

theorem typical_giant (P0 : PublishedProgressionInput) {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a)
    (hmass : ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (3 / 20 : ℝ) * L <
        ∑ p ∈ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
          (tailFourierMass A 0) ((1 / 1000000 : ℝ) ^ 2), (p : ℝ)⁻¹)
    (k : ℕ) :
    ∃ᶠ L : ℝ in atTop,
      ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
      ∃ F : Finset ℕ, ∃ Y : ℝ, ∃ hi : ℕ, (hi : ℝ) = Real.exp Y ∧
        2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
        Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
        Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
      ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
        Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
        smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100 : ℝ) * L ∧
        ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) <
          ∑ p : smoothGiantPrimeRange G,
            smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
              tailGiantEndpointMean A 0 F (summandTail A (summandTailCutoff Y) hi) p := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [hlim.eventually (eventually_ge_atTop 1000), hlim.eventually hmass,
    hlim.eventually (eventual_favorable_block_endpoint k),
    hlim.eventually (giant_from_mass P0 hM h ha ht), eventually_ge_atTop 2]
    with X hL hmass' hy hg hX
  let L := Real.log (Real.log (X : ℝ))
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hexp : (X : ℝ) = Real.exp (Real.exp L) := by
    unfold L
    rw [Real.exp_log (Real.log_pos hx), Real.exp_log (by positivity)]
  obtain ⟨lo, hlo, hlu, hm⟩ := favorable_logarithmic_block L hL (bright A L)
    (fun _ hp => (bright_mem hp).1) (hmass' X hexp)
  have hfive : Real.exp ((5 / 100 : ℝ) * L) ≤ lo := by
    rw [show (5 / 100 : ℝ) = 1 / 20 by norm_num]
    exact hlo
  obtain ⟨Y, hi, hhi, h₁, h₂, h₃, h₄, h₅⟩ := hy lo hfive hlu
  let F := (bright A L).filter (fun p : ℕ => lo ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L))
  refine ⟨lo, hlo, hlu, F, Y, hi, hhi, h₁, h₂, h₃, h₄, ?_⟩
  exact hg Y h₃ h₄ hi hhi lo hlo hlu h₅ F (Finset.filter_subset _ _)
    (fun _ hp => (Finset.mem_filter.mp hp).2) hm.le

end E432
