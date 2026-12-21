import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveLiftReduction
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.HighBand

/- Following OpenAI, The additive indecomposability of the primes (2026), §4.
   We use the public OAI.Ostmann results for endpoint tests and separated character shells. -/

namespace E432
open OAI.Ostmann Filter

open Asymptotics

theorem high_large_character_bias_mass (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {Aset Bset : Set ℕ} {ae : ℝ}
    (h : Candidate Aset Bset) (hae : 0 < ae) (ht : Tails Aset Bset ae)
    (α β c δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      (∀ p ∈ P, δ < higherCharacterBias Aset 0 p) →
      (∑ p ∈ P, (p : ℝ)⁻¹) < c * L := by
  classical
  let q := min 1 (δ/4)
  have hq : 0 < q := by unfold q; positivity
  have hqδ : 2 * q ≤ δ/2 := by linarith only [show q ≤ δ/4 from min_le_right _ _]
  filter_upwards [high_positive_character_mass_exclusion P0 hM h hae ht α β (c/4) q
    hα hαβ (by positivity) hq (min_le_left _ _)] with L he
  intro P hP hband hbig
  have hselect : ∀ p : ℕ, ∃ χ : DirichletCharacter ℂ p, ∃ t : ZMod p, p ∈ P →
      χ^2 ≠ 1 ∧ δ ≤ ‖translatedResidueCharacterMean Aset 0 p χ t‖ := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨χ, hx, t, ht'⟩ := higherCharacterBias_witness Aset 0 p hδ.le (hbig p hp)
      exact ⟨χ, t, fun _ => ⟨hx, ht'.le⟩⟩
    · exact ⟨1, 0, fun hp' => (hp hp').elim⟩
  choose χ center hchi using hselect
  obtain ⟨ζ, E, hζ, hsub, hmass, hrot⟩ := common_positive_tail_character_rotation
    Aset 0 P χ center δ (fun p hp => (hchi p hp).2)
  by_contra! hlarge
  exact he E (fun p hp => hP p (hsub hp)) (fun p hp => hband p (hsub hp))
    (by linarith only [hlarge, hmass]) χ (fun p hp => (hchi p (hsub hp)).1) center ζ hζ
    (fun p hp => hqδ.trans (hrot p hp))
private theorem highSumSplit (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, f p ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ p ∈ P, (p : ℝ)⁻¹ * f p) ≤
      δ * (∑ p ∈ P, (p : ℝ)⁻¹) + ∑ p ∈ P.filter (fun p => δ < f p), (p : ℝ)⁻¹ := by
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : δ < f p
  · rw [ite_eq_left h]
    exact (mul_le_of_le_one_right (by positivity) (hf p)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right h, add_zero, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
theorem high_higher_character_mass_bound (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {Aset Bset : Set ℕ} {ae : ℝ}
    (h : Candidate Aset Bset) (hae : 0 < ae) (ht : Tails Aset Bset ae)
    (α β ε : ℝ) (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L ≤ Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      (∑ p ∈ P, (p : ℝ)⁻¹ * higherCharacterBias Aset 0 p) ≤ ε * L := by
  have ha₂ : 0 < α/2 := by positivity
  have hab₂ : α/2 < β := by linarith only [hα, hαβ]
  let C := (Real.exp 1 + 1) * (β - α/2 + 1)
  have hC : 0 < C := mul_pos (by positivity) (by linarith only [hab₂])
  let δ := ε/2/C
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [high_large_character_bias_mass P0 hM h hae ht (α/2) β (ε/2) δ
    ha₂ hab₂ (by positivity) hδ, eventual_character_prime_total hM (α/2) β ha₂ hab₂,
    eventually_gt_atTop (0 : ℝ)] with L hbig hsum hL
  intro P hP hp
  have hr : ∀ p ∈ P, α/2 * L < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ β * L := by
    intro p hm
    exact ⟨(mul_lt_mul_of_pos_right (half_lt_self hα) hL).trans_le (hp p hm).1, (hp p hm).2⟩
  let D := P.filter (fun p => δ < higherCharacterBias Aset 0 p)
  have hsub : D ⊆ P := Finset.filter_subset _ _
  have hD := hbig D (fun p hm => hP p (hsub hm)) (fun p hm => hr p (hsub hm))
    (fun p hm => (Finset.mem_filter.mp hm).2)
  have htotal : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ C * L := by
    rw [Finset.sum_subtype P (fun p => (show p ∈ P ↔ p ∈ P from Iff.rfl))]
    exact hsum P hP hr
  refine (highSumSplit P _ (higherCharacterBias_le_one Aset 0) δ hδ.le).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left htotal hδ.le) hD.le) ?_
  unfold δ
  exact le_of_eq (by field_simp; ring)
theorem higher_character_decorrelation (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {A B : Set ℕ} {a : ℝ}
    (h : Candidate A B) (ha : 0 < a) (ht : Tails A B a)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    (fun L => higherCharacterBandMass A 0 α β L) =o[atTop] (fun L : ℝ => L) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [high_higher_character_mass_bound P0 hM h ha ht α β ε hα hαβ hε,
    eventually_ge_atTop (0 : ℝ)] with L hmass hL
  have hb (p : ℕ) (hp : p ∈ closedLogLogPrimeBand α β L) :=
    (mem_closedLogLogPrimeBand_iff α β L p).mp hp
  have hnonneg : 0 ≤ higherCharacterBandMass A 0 α β L :=
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (by positivity) (higherCharacterBias_nonneg A 0 p)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hL]
  exact hmass _ (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2)

theorem all_character_decorrelation (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {A B : Set ℕ} {a : ℝ}
    (h : Candidate A B) (_hs : Sizes A B) (ha : 0 < a) (ht : Tails A B a)
    (hquad : (fun T => closedQuadraticBandMass A 0 T) =o[atTop] (fun T : ℝ => T))
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    (fun L => tailCharacterBandMass A 0 α β L) =o[atTop] (fun L : ℝ => L) := by
  simp_rw [tailCharacterBandMass_eq]
  exact (harmonicQuadraticBandMass_isLittleO A 0 α β hα (hα.trans hαβ) hquad).add
    (higher_character_decorrelation P0 hM h ha ht α β hα hαβ)

end E432
