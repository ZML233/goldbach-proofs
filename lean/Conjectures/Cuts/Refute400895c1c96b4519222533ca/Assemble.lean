import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Giant
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Rename
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Pool
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.CollisionEnergy

/- The initial witnesses of the Ostmann comparison are needed one scale at a
   time. The finite surrogate realizes the selected masks and leaves both
   finite samples unchanged. The empirical giant mean is computed before
   the change of sets. -/

namespace E432
open Filter OAI.Ostmann

theorem select_input (P0 : PublishedProgressionInput) {C : ℝ} (hM : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) {a : ℝ} (ha : 0 < a) (ht : Tails A B a)
    (hsmall : (fun L => tailCharacterBandMass A 0 (4/10000) (6/10000) L)
      =o[atTop] (fun L : ℝ => L))
    (hmass : ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      (3 / 20 : ℝ) * L <
        ∑ p ∈ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A 0)
          (tailFourierMass A 0) ((1 / 1000000 : ℝ) ^ 2), (p : ℝ)⁻¹) :
    SelectInput P0 C := by
  have hb : ShiftBroad A := broad_prior_balance h ha ht hM
  have hcell := shift_cells P0 hM h ha ht
  refine ⟨a, a, (1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32, ha, ha, by positivity, ?_⟩
  intro k hk Bs BD Bz hBs hBD hBz _ _ cutoff ε hε
  have hpool := shift_pool hM hb cutoff hε hsmall
  have hng := shift_nonGiantWitness hM hb hcell k hk Bs BD Bz hBs hBD hBz cutoff ε hpool
  have hh := (typical_giant P0 hM h ha ht hmass k).and_eventually
    (hng.and ((selectTailEndpoint ha ht).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 2))))
  apply hh.mono
  rintro L ⟨⟨lo, hlo, hlu, F, Y, hi, hhi, h₁, h₂, h₃, h₄, G, hg, hgu, hm, hn, hm'⟩,
    hngL, hep, hL⟩
  let P := Nat.primesLE (tailCollisionCutoff Y)
  obtain ⟨A', B', N', ha', hb', hdis, hmask, hsup, hpa, hpb⟩ :=
    finite_surrogate h hi P (fun _ hp => Nat.prime_of_mem_primesLE hp)
  let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
  have hD : (D.card : ℝ) ≤ Real.exp L := by
    have hd : D.card ≤ 2 := scheduledPageDeletions_card _ _ _
    exact le_trans (by exact_mod_cast hd : (D.card : ℝ) ≤ 2) hL
  obtain ⟨he, hec, hey, hem⟩ := hep Y h₃ h₄ hi hhi
  exact ⟨A', B', N', ha', hb', hdis, lo, hlo, hlu, F, Y, hi, hhi, h₁, h₂, h₃, h₄,
    G, hg, hgu, hm, hn, summandTail A (summandTailCutoff Y) hi, A, 0, hmask,
    he, hec, hey, hem, hm'.le,
    hngL Y h₃ h₄ hi hhi lo G h₁ h₂ hg hgu D hD A' B' N' hmask hsup hpa hpb⟩

end E432
