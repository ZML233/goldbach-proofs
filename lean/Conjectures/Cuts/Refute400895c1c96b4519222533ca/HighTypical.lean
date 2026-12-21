import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Collision

/- Following OpenAI, The additive indecomposability of the primes (2026), §4.
   We use the public OAI.Ostmann results for endpoint tests and separated character shells. -/

namespace E432
open OAI.Ostmann Filter

private theorem highCutoffRatio {t q k : ℝ} (ht : 4 ≤ t)
    (hq : q ≤ Real.exp (t / 2) / t ^ 12)
    (hk : Real.exp (t / 2) / t ^ 10 ≤ k) : 16 * q ≤ k := by
  have ht0 : 0 < t := by linarith only [ht]
  calc
    _ ≤ 16 * (Real.exp (t / 2) / t ^ 12) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ t ^ 2 * (Real.exp (t / 2) / t ^ 12) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [ht]) (by positivity)
    _ = Real.exp (t / 2) / t ^ 10 := by field_simp
    _ ≤ k := hk

private theorem highSubsetNorm (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hm : 0 < ∑ p ∈ Q, (p : ℝ)⁻¹) (F : ℕ → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (δ : ℝ) (hmean : δ * (∑ p ∈ Q, (p : ℝ)⁻¹) ≤
      ∑ p ∈ Q, (p : ℝ)⁻¹ * (ζ * F p).re) :
    δ ≤ ‖∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p‖ := by
  have h := (primeSubsetPrior_mean_positive P Q hQP hm
    (fun p => ζ * F p) δ hmean).trans (Complex.re_le_norm _)
  have he : (∑ p : P, (primeSubsetPrior P Q p : ℂ) * (ζ * F p)) =
      ζ * ∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => mul_left_comm _ _ _)
  rw [he, norm_mul, hζ, one_mul] at h
  exact h

private theorem highTailRange {A : Set ℕ} {X Q t : ℕ} (hqt : Q ≤ t) :
    ∀ a ∈ summandTail A t X, a ∈ A ∧ Q < a ∧ a ≤ X := by
  classical
  intro a ha
  obtain ⟨hI, ha⟩ := Finset.mem_filter.mp ha
  exact ⟨ha, hqt.trans_lt (Finset.mem_Ioc.mp hI).1, (Finset.mem_Ioc.mp hI).2⟩

private theorem highNaturalTails {A B : Set ℕ} {a : ℝ} (ht : Tails A B a) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp t →
      a * Real.exp (t / 2) / t ^ 3 ≤ ((summandTail A (summandTailCutoff t) X).card : ℝ) ∧
      a * Real.exp (t / 2) / t ^ 3 ≤ ((summandTail B (summandTailCutoff t) X).card : ℝ) := by
  filter_upwards [ht] with t ht X hX
  obtain ⟨h₁, h₂⟩ := ht X hX
  exact ⟨h₁.trans (Nat.cast_le.mpr Finset.card_image_le),
    h₂.trans (Nat.cast_le.mpr Finset.card_image_le)⟩

private theorem highMassReference {A : Set ℕ} {P Q : Finset ℕ} (hQP : Q ⊆ P)
    {f : ℕ → ℕ → ℝ} {δ : ℝ} (hd : ∀ p ∈ P, δ ≤ residueTestMean (tailSupport A 0 p) (f p)) :
    δ * (∑ p ∈ Q, (p : ℝ)⁻¹) ≤
      ∑ p ∈ Q, (p : ℝ)⁻¹ * residueTestMean (tailSupport A 0 p) (f p) := by
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hd p (hQP hp)) (by positivity))
private theorem highTypicalTests (ι : Type) [Fintype ι] {CM : ℝ} (hM : MertensLowerBound CM)
    {A B : Set ℕ} {a : ℝ} (h : Candidate A B) (ha : 0 < a) (ht : Tails A B a)
    (α β D δ c : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ L₀ t₀ : ℝ, ∀ L T : ℝ, L₀ ≤ L → t₀ ≤ T →
      Real.log T ≤ β * L + D → ∀ X : ℕ, (X : ℝ) = Real.exp T →
      ∀ (P : Finset ℕ) (R : ι → Finset ℕ) (F : ℕ → ℕ → ℝ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Real.exp (α * L) ≤ Real.log (p : ℝ)) →
      (∀ p ∈ P, ∀ r ∈ tailSupport A 0 p, |F p r| ≤ 1) →
      (∀ p ∈ P, δ ≤ residueTestMean (tailSupport A 0 p) (F p)) →
      ∃ G ⊆ summandTail A (summandTailCutoff T) X,
        (a / 2) * Real.exp (T / 2) / T ^ 3 ≤ (G.card : ℝ) ∧
        ∀ x ∈ G, ∀ j, R j ⊆ P → c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹ →
          (∀ p ∈ R j, Real.log (p : ℝ) ≤ T / 4) →
          δ / 2 * (∑ p ∈ R j, (p : ℝ)⁻¹) ≤ ∑ p ∈ R j, (p : ℝ)⁻¹ * F p (x % p) := by
  classical
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (eventual_endpoint_test_error_small α β D (CM+10) δ (c/2) hα hδ (by positivity))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    (((((eventually_ge_atTop (4 : ℝ)).and eventual_endpointTestCutoff).and
      eventual_endpointTestCutoff_quarter).and (eventual_tailCollisionCutoff 0)).and
      (highNaturalTails ht) |>.and (eventual_endpoint_test_threshold_negligible a ha
        (Fintype.card ι + 1)))
  refine ⟨L₀, t₀, ?_⟩
  intro L T hL hT hlog X hX P R F hP hl hF hd
  obtain ⟨⟨⟨⟨⟨h4, h1, hr⟩, hquarter⟩, _, _, hqt⟩, htail⟩, hnegl⟩ := ht₀ T hT
  let Q := endpointTestCutoff T
  let K := endpointTestThreshold T
  let U := summandTail A (summandTailCutoff T) X
  let V := summandTail B (summandTailCutoff T) X
  let J := Finset.univ.filter (fun j : ι =>
    R j ⊆ P ∧ c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹ ∧ ∀ p ∈ R j, Real.log (p : ℝ) ≤ T / 4)
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one h1
  have hXpos : 1 ≤ X := by
    have hx : (0 : ℝ) < X := hX.symm ▸ Real.exp_pos T
    exact Nat.cast_pos.mp hx
  obtain ⟨hQ, hQ', _⟩ := endpointTestCutoff_bounds T h1 hr
  obtain ⟨hK, hK', _⟩ := endpointTestThreshold_bounds T hT0
  have hQK : 16 * Q ≤ K := by
    exact_mod_cast highCutoffRatio h4 hQ' hK'
  have hQt : Q ≤ summandTailCutoff T :=
    (endpointTestCutoff_le_tailCollisionCutoff T h1).trans (by simpa only [zero_add] using hqt)
  obtain ⟨hU, hV⟩ := htail X hX
  have hne : ((Fintype.card ι : ℝ) + 1) * K ≤ a/2 * Real.exp (T/2) / T^3 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hnegl
  have hhalf : a/2 * Real.exp (T/2) / T^3 = (a * Real.exp (T/2) / T^3)/2 := by ring
  rw [hhalf] at hne
  have hv : K ≤ V.card := by
    refine Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_left (Nat.cast_nonneg K)
      (show (1:ℝ) ≤ (Fintype.card ι : ℝ) + 1 by simp)).trans (hne.trans ?_))
    unfold V
    linarith only [hV, show 0 ≤ a * Real.exp (T/2) / T^3 by positivity]
  have hpm : ∀ j ∈ J, R j ⊆ P ∧ c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹ ∧
      ∀ p ∈ R j, Real.log (p : ℝ) ≤ T/4 := fun _ hj => (Finset.mem_filter.mp hj).2
  have hRP : ∀ j ∈ J, R j ⊆ Nat.primesLE Q := by
    intro j hj p hp
    have hp' := hP p ((hpm j hj).1 hp)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    have hpeq := (Real.log_le_iff_le_exp hp0).mp ((hpm j hj).2.2 p hp)
    exact Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (hpeq.trans hquarter), hp'⟩
  have hsmall : 8 * ((2 * Real.log X - 4 * Real.log Q + 4 * (CM + 10) +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / Real.exp (α * L)) < δ ^ 2 * c := by
    have hx : Real.log (X : ℝ) ≤ T := by rw [hX, Real.log_exp]
    have hb := endpoint_test_collision_budget_le T (CM+10) X h1 hr hx
    have he := div_le_div_of_nonneg_right hb (Real.exp_pos (α*L)).le
    unfold Q K
    linarith only [he, hL₀ L hL T hlog]
  obtain ⟨G, hg, hgc, htest⟩ := E432.simultaneous_tail_tests h X Q K hXpos hQ hK hQK
    U V hv (highTailRange hQt) (highTailRange hQt) J R (Real.exp (α * L)) δ c CM
    (Real.exp_pos _) hδ hc hM F hRP (fun j hj p hp => hl p ((hpm j hj).1 hp))
    (fun j hj p hp => hF p ((hpm j hj).1 hp)) (fun j hj => (hpm j hj).2.1)
    (fun j hj => highMassReference (hpm j hj).1 hd) hsmall
  refine ⟨G, hg, ?_, ?_⟩
  · have hcard : (U.card : ℝ) ≤ G.card + (J.card : ℝ) * K := by exact_mod_cast hgc
    have hJ : (J.card : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_univ J).trans (Nat.le_succ _)
    have hJ' := (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg K)).trans hne
    change a * Real.exp (T/2) / T^3 ≤ (U.card : ℝ) at hU
    rw [hhalf]
    linarith only [hU, hcard, hJ']
  · intro x hx j hj hmass hlog'
    exact htest x hx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hmass, hlog'⟩)
theorem high_typical_shells {CM : ℝ} (hM : MertensLowerBound CM)
    {A B : Set ℕ} {a : ℝ} (h : Candidate A B) (ha : 0 < a) (ht : Tails A B a)
    (k : ℕ) (α β D δ c : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ L₀ t₀ : ℝ, ∀ L T : ℝ, L₀ ≤ L → t₀ ≤ T →
      Real.log T ≤ β * L + D → ∀ X : ℕ, (X : ℝ) = Real.exp T →
      ∀ (P Ubulk T₀ : Finset ℕ) (Ulate : ℝ) (u : Fin k × Bool → ℝ)
        (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (center : ∀ p : ℕ, ZMod p) (ζ : ℂ),
      ‖ζ‖ = 1 → (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Real.exp (α * L) ≤ Real.log (p : ℝ)) →
      Ubulk ⊆ P → T₀ ⊆ P →
      c ≤ ∑ p ∈ Ubulk, (p : ℝ)⁻¹ → c ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
      (∀ j, c ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
      (∀ p ∈ Ubulk, Real.log (p : ℝ) ≤ T / 4) →
      (∀ p ∈ T₀, Real.log (p : ℝ) ≤ T / 4) →
      (∀ j p, p ∈ loglogShell P (u j) → Real.log (p : ℝ) ≤ T / 4) →
      (∀ p ∈ P, δ ≤ residueTestMean (tailSupport A 0 p)
        (realTranslatedCharacterTest χ center ζ p)) →
      ∃ G ⊆ summandTail A (summandTailCutoff T) X,
        (a / 2) * Real.exp (T / 2) / T ^ 3 ≤ (G.card : ℝ) ∧
        ∀ x ∈ G,
          (δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P Ubulk p : ℂ) *
            χ p ((x : ZMod p) - center p)‖) ∧
          (δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P T₀ p : ℂ) *
            χ p ((x : ZMod p) - center p)‖) ∧
          (∀ j, (δ / 2) * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
            ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * χ p ((x : ZMod p) - center p)).re) ∧
          (∀ j : ℕ, j ≤ 5 * k →
            c ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ →
            (∀ p ∈ loglogShell P (Ulate + j), Real.log (p : ℝ) ≤ T / 4) →
            (δ / 2) * (∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) ≤
              ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ *
                (ζ * χ p ((x : ZMod p) - center p)).re) := by
  classical
  let I := Bool ⊕ ((Fin k × Bool) ⊕ Fin (5*k+1))
  obtain ⟨L₀, t₀, hev⟩ := highTypicalTests I hM h ha ht α β D δ c hα hδ hc
  refine ⟨L₀, t₀, ?_⟩
  intro L T hL hT hlog X hX P Ubulk T₀ Ulate u χ center ζ hζ hP hlow
    hUP hTP hU hTop hAnchor hUL hTL hAL hmean
  let R : I → Finset ℕ :=
    Sum.elim (fun b : Bool => if b then Ubulk else T₀)
      (Sum.elim (fun j => loglogShell P (u j))
        (fun r : Fin (5*k+1) => loglogShell P (Ulate + r.val)))
  obtain ⟨G, hg, hgc, hgtest⟩ :=
    hev L T hL hT hlog X hX P R (realTranslatedCharacterTest χ center ζ) hP hlow
      (fun p _ r _ => realTranslatedCharacterTest_bound χ center ζ hζ p r) hmean
  refine ⟨G, hg, hgc, ?_⟩
  intro x hx
  have applyTest (j : I) (hj : R j ⊆ P) (hjm : c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹)
      (hjl : ∀ p ∈ R j, Real.log (p : ℝ) ≤ T / 4) :
      (δ / 2) * (∑ p ∈ R j, (p : ℝ)⁻¹) ≤
        ∑ p ∈ R j, (p : ℝ)⁻¹ * (ζ * χ p ((x : ZMod p) - center p)).re := by
    have hf := hgtest x hx j hj hjm hjl
    simp only [realTranslatedCharacterTest_mod] at hf
    exact hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact highSubsetNorm P Ubulk hUP (hc.trans_le hU)
      (fun p => χ p ((x : ZMod p) - center p)) ζ hζ _ (applyTest (.inl true) hUP hU hUL)
  · exact highSubsetNorm P T₀ hTP (hc.trans_le hTop)
      (fun p => χ p ((x : ZMod p) - center p)) ζ hζ _ (applyTest (.inl false) hTP hTop hTL)
  · intro j
    have hj : loglogShell P (u j) ⊆ P := Finset.filter_subset _ _
    exact applyTest (.inr (.inl j)) hj (hAnchor j) (hAL j)
  · intro j hj hmass hlog'
    have hsub : loglogShell P (Ulate+j) ⊆ P := Finset.filter_subset _ _
    exact applyTest (.inr (.inr ⟨j, Nat.lt_succ_of_le hj⟩)) hsub hmass hlog'

end E432
