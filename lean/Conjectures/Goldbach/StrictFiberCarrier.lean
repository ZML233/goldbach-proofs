import Mathlib

/-! Exact finite reduction for the frozen least-factor-strip statement.
The analytic weight estimate and the arithmetic majorant are explicit hypotheses.
No asymptotic prime-counting assertion is assumed implicitly. -/

open scoped BigOperators

namespace MobiusWeightedFiberReduction

def centralPrimes (N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter
    (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)

def layers (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)

def fiber (N s : ℕ) : Finset ℕ :=
  (centralPrimes N).filter (fun p => (N-p).minFac = s)

def activeFiber (N s : ℕ) : Finset ℕ :=
  (fiber N s).filter (fun p => ArithmeticFunction.moebius (N-p) ≠ 0)

noncomputable def signedLayer (N s : ℕ) : ℝ :=
  -(∑ p ∈ fiber N s, (ArithmeticFunction.moebius (N-p) : ℝ))

noncomputable def weightLayer (W : ℕ → ℝ) (N s : ℕ) : ℝ :=
  ∑ p ∈ activeFiber N s, W ((N-p)/s)

def roughMass (N : ℕ) : ℕ :=
  ((centralPrimes N).filter (fun p => N < (N-p).minFac^5)).card

theorem sum_positive_parts_le_iff {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (T : ι → ℝ) (B : ℝ) :
    (∑ s ∈ F, max 0 (T s)) ≤ B ↔
      ∀ E : Finset ι, E ⊆ F → (∑ s ∈ E, T s) ≤ B := by
  classical
  constructor
  · intro h E hEF
    calc
      (∑ s ∈ E, T s) ≤ ∑ s ∈ E, max 0 (T s) :=
        Finset.sum_le_sum (fun s _ => le_max_right _ _)
      _ ≤ ∑ s ∈ F, max 0 (T s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hEF (by intros; positivity)
      _ ≤ B := h
  · intro h
    have heq : (∑ s ∈ F.filter (fun s => 0 < T s), T s) =
        ∑ s ∈ F, max 0 (T s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases ht : 0 < T s
      · simp [ht, max_eq_right (le_of_lt ht)]
      · simp [ht, max_eq_left (le_of_not_gt ht)]
    rw [← heq]
    exact h _ (Finset.filter_subset _ _)

theorem fiber_factor {N s p : ℕ} (hp : p ∈ fiber N s) :
    N-p = s*((N-p)/s) := by
  have hfac := (Finset.mem_filter.mp hp).2
  have hd : s ∣ N-p := by
    rw [← hfac]
    exact Nat.minFac_dvd _
  exact (Nat.mul_div_cancel' hd).symm

theorem active_sign {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ activeFiber N s) :
    -(ArithmeticFunction.moebius (N-p) : ℝ) =
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hsPrime : s.Prime := (Finset.mem_filter.mp hs).2.1
  obtain ⟨hpf, hmu⟩ := Finset.mem_filter.mp hp
  have hprod := fiber_factor hpf
  have hsf : Squarefree (s*((N-p)/s)) := by
    rw [← hprod]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  have hnd : ¬ s ∣ (N-p)/s := by
    intro hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf) s hsPrime
      (Nat.mul_dvd_mul_left s hd)
  have hsign : ArithmeticFunction.moebius (s*((N-p)/s)) =
      -ArithmeticFunction.moebius ((N-p)/s) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hsPrime.coprime_iff_not_dvd.mpr hnd),
      ArithmeticFunction.moebius_apply_prime hsPrime]
    ring
  rw [← hprod] at hsign
  rw [hsign]
  simp

theorem signedLayer_eq_active {N s : ℕ} (hs : s ∈ layers N) :
    signedLayer N s = ∑ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) := by
  have hfilter : (∑ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius (N-p) : ℝ)) =
      ∑ p ∈ fiber N s, (ArithmeticFunction.moebius (N-p) : ℝ) := by
    dsimp [activeFiber]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : ArithmeticFunction.moebius (N-p) = 0 <;> simp [h]
  unfold signedLayer
  rw [← hfilter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun p hp => active_sign hs hp)

theorem signedLayer_le_weight (W : ℕ → ℝ) {N s : ℕ}
    (hs : s ∈ layers N)
    (hmajor : ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s)) :
    signedLayer N s ≤ weightLayer W N s := by
  rw [signedLayer_eq_active hs]
  exact Finset.sum_le_sum hmajor

theorem frozen_loss_le_of_weight_average (W : ℕ → ℝ) (N : ℕ)
    (hmajor : ∀ s ∈ layers N, ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s))
    (haverage : ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, weightLayer W N s) ≤ (roughMass N : ℝ)/6) :
    (∑ s ∈ layers N, max 0 (signedLayer N s)) ≤ (roughMass N : ℝ)/6 := by
  apply (sum_positive_parts_le_iff _ _ _).mpr
  intro E hEF
  calc
    (∑ s ∈ E, signedLayer N s) ≤ ∑ s ∈ E, weightLayer W N s := by
      apply Finset.sum_le_sum
      intro s hs
      exact signedLayer_le_weight W (hEF hs) (hmajor s (hEF hs))
    _ ≤ (roughMass N : ℝ)/6 := haverage E hEF

theorem frozen_statement_of_eventual_weight_average (W : ℕ → ℝ)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀)
    (hmajor : ∀ N ≥ N₀, Even N → ∀ s ∈ layers N, ∀ p ∈ activeFiber N s,
      (ArithmeticFunction.moebius ((N-p)/s) : ℝ) ≤ W ((N-p)/s))
    (haverage : ∀ N ≥ N₀, Even N → ∀ E : Finset ℕ, E ⊆ layers N →
      (∑ s ∈ E, weightLayer W N s) ≤ (roughMass N : ℝ)/6) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N ≥ N₁, Even N →
      let P := (Finset.range N).filter Nat.Prime
      let I := P.filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
      let M := (I.filter (fun p => N < (N-p).minFac^5)).card
      let F := (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N)
      (∑ s ∈ F, max 0 (-(∑ p ∈ I.filter (fun p => (N-p).minFac = s),
        (ArithmeticFunction.moebius (N-p) : ℝ)))) ≤ (M : ℝ)/6 := by
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN heven
  exact frozen_loss_le_of_weight_average W N (hmajor N hN heven)
    (haverage N hN heven)


end MobiusWeightedFiberReduction

namespace MobiusFrozenCoprimality
open MobiusWeightedFiberReduction

theorem central_prime_not_dvd {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) : ¬ p ∣ N := by
  obtain ⟨hpc,hfac⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr,hcentral⟩ := Finset.mem_filter.mp hpc
  obtain ⟨hpN,hprime⟩ := Finset.mem_filter.mp hpr
  have hpNlt : p < N := Finset.mem_range.mp hpN
  have hp0 := hprime.pos
  have hsp := (Finset.mem_filter.mp hs).2.1
  have hsN := (Finset.mem_filter.mp hs).2.2.2
  intro hd
  obtain ⟨k,hk⟩ := hd
  have hk2 : k = 2 := by
    have hkhi : k < 3 := by nlinarith [hcentral.1]
    have hklo : 1 < k := by nlinarith
    omega
  have hN2 : N = 2*p := by nlinarith [hk]
  have hsub : N-p = p := by omega
  have hse : s = p := by simpa [hsub, hprime.minFac_eq] using hfac.symm
  have hlarge : 2*p < p^5 := by
    have hfour : 2 < p^4 := by
      have h := Nat.pow_le_pow_left hprime.two_le 4
      norm_num at h
      omega
    calc
      2*p < p^4*p := Nat.mul_lt_mul_of_pos_right hfour hp0
      _ = p^5 := by ring
  rw [hse,hN2] at hsN
  omega

theorem complement_coprime {N s p : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) : N.Coprime (N-p) := by
  have hpc := (Finset.mem_filter.mp hp).1
  have hpr := (Finset.mem_filter.mp hpc).1
  obtain ⟨hpN,hprime⟩ := Finset.mem_filter.mp hpr
  apply (Nat.coprime_self_sub_right (Nat.le_of_lt (Finset.mem_range.mp hpN))).2
  exact (hprime.coprime_iff_not_dvd.mpr (central_prime_not_dvd hs hp)).symm

theorem all_divisors_coprime {N s p k : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hk : k ∣ N-p) : N.Coprime k :=
  (complement_coprime hs hp).of_dvd_right hk

theorem divisor_modulus_coprime {N s p d : ℕ} (hs : s ∈ layers N)
    (hp : p ∈ fiber N s) (hd : d ∣ (N-p)/s) : N.Coprime (s*d) := by
  apply all_divisors_coprime hs hp
  rw [fiber_factor hp]
  exact Nat.mul_dvd_mul_left s hd

end MobiusFrozenCoprimality

namespace MobiusStrictSupport
open MobiusWeightedFiberReduction
def strictFiber (N s : ℕ) : Finset ℕ :=
  (fiber N s).filter (fun p => ¬ s ∣ (N-p)/s)
end MobiusStrictSupport

namespace MobiusActualBVCarrier

open MobiusWeightedFiberReduction MobiusStrictSupport MobiusFrozenCoprimality

/-- A finite carrier of every actual divisor modulus occurring in selected strict fibers. -/
def actualModuli (N : ℕ) (E : Finset ℕ) : Finset ℕ :=
  E.biUnion fun s => (strictFiber N s).biUnion fun p =>
    (((N-p)/s).divisors.image (fun d => s*d))

/-- A product of actual complements; its size is irrelevant to the BV carrier condition. -/
def complementProduct (N : ℕ) (E : Finset ℕ) : ℕ :=
  ∏ s ∈ E, ∏ p ∈ strictFiber N s, (N-p)

/-- Restriction to whatever analytic modulus cutoff is available. -/
def boundedModuli (N : ℕ) (E : Finset ℕ) (Q : ℕ) : Finset ℕ :=
  (actualModuli N E).filter (fun k => k ≤ Q)

theorem mem_actualModuli {N k : ℕ} {E : Finset ℕ} :
    k ∈ actualModuli N E ↔ ∃ s ∈ E, ∃ p ∈ strictFiber N s,
      ∃ d ∈ ((N-p)/s).divisors, s*d = k := by
  simp only [actualModuli, Finset.mem_biUnion, Finset.mem_image]

theorem actual_modulus_dvd_complement {N s p d : ℕ}
    (hp : p ∈ strictFiber N s) (hd : d ∣ (N-p)/s) : s*d ∣ N-p := by
  have hpf : p ∈ fiber N s := (Finset.mem_filter.mp hp).1
  rw [fiber_factor hpf]
  exact Nat.mul_dvd_mul_left s hd

/-- The least-factor label survives passing to any divisor modulus s*d.
This argument also covers d=1 and needs no squarefreeness assumption. -/
theorem actual_modulus_minFac {N s p d : ℕ}
    (hs : s ∈ layers N) (hp : p ∈ strictFiber N s)
    (hd : d ∈ ((N-p)/s).divisors) : (s*d).minFac = s := by
  have hsp : s.Prime := (Finset.mem_filter.mp hs).2.1
  have hpf : p ∈ fiber N s := (Finset.mem_filter.mp hp).1
  have hfac : (N-p).minFac = s := (Finset.mem_filter.mp hpf).2
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hkge : 2 ≤ s*d := by
    have hmul := Nat.mul_le_mul_left s (Nat.succ_le_iff.mpr hdpos)
    nlinarith [hsp.two_le]
  have hkdvd : s*d ∣ N-p := actual_modulus_dvd_complement hp (Nat.dvd_of_mem_divisors hd)
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hsp.two_le (dvd_mul_right s d)
  · calc
      s = (N-p).minFac := hfac.symm
      _ ≤ (s*d).minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega : s*d ≠ 1)).two_le
        ((Nat.minFac_dvd (s*d)).trans hkdvd)

theorem actual_modulus_coprime {N s p d : ℕ}
    (hs : s ∈ layers N) (hp : p ∈ strictFiber N s)
    (hd : d ∣ (N-p)/s) : N.Coprime (s*d) :=
  divisor_modulus_coprime hs (Finset.mem_filter.mp hp).1 hd

theorem complementProduct_coprime (N : ℕ) (E : Finset ℕ) (hE : E ⊆ layers N) :
    N.Coprime (complementProduct N E) := by
  unfold complementProduct
  apply Nat.coprime_prod_right_iff.mpr
  intro s hs
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact complement_coprime (hE hs) (Finset.mem_filter.mp hp).1

theorem complement_dvd_complementProduct {N s p : ℕ} {E : Finset ℕ}
    (hs : s ∈ E) (hp : p ∈ strictFiber N s) : N-p ∣ complementProduct N E := by
  apply (Finset.dvd_prod_of_mem (fun q => N-q) hp).trans
  exact Finset.dvd_prod_of_mem (fun t => ∏ q ∈ strictFiber N t, (N-q)) hs

theorem actualModuli_dvd_product {N k : ℕ} {E : Finset ℕ}
    (hk : k ∈ actualModuli N E) : k ∣ complementProduct N E := by
  obtain ⟨s, hs, p, hp, d, hd, rfl⟩ := mem_actualModuli.mp hk
  exact (actual_modulus_dvd_complement hp (Nat.dvd_of_mem_divisors hd)).trans
    (complement_dvd_complementProduct hs hp)

theorem actualModuli_coprime {N k : ℕ} {E : Finset ℕ}
    (hE : E ⊆ layers N) (hk : k ∈ actualModuli N E) : N.Coprime k :=
  (complementProduct_coprime N E hE).of_dvd_right (actualModuli_dvd_product hk)

theorem actualModuli_minFac_mem {N k : ℕ} {E : Finset ℕ}
    (hE : E ⊆ layers N) (hk : k ∈ actualModuli N E) : k.minFac ∈ E := by
  obtain ⟨s, hs, p, hp, d, hd, rfl⟩ := mem_actualModuli.mp hk
  simpa only [actual_modulus_minFac (hE hs) hp hd] using hs

theorem actualModuli_pos {N k : ℕ} {E : Finset ℕ}
    (hE : E ⊆ layers N) (hk : k ∈ actualModuli N E) : 0 < k := by
  obtain ⟨s, hs, p, hp, d, hd, rfl⟩ := mem_actualModuli.mp hk
  exact Nat.mul_pos (Finset.mem_filter.mp (hE hs)).2.1.pos (Nat.pos_of_mem_divisors hd)

theorem boundedModuli_subset_bv_range (N Q : ℕ) (E : Finset ℕ)
    (hE : E ⊆ layers N) : boundedModuli N E Q ⊆
      (Finset.Icc 1 Q).filter (fun k => k ∣ complementProduct N E) := by
  intro k hk
  obtain ⟨hka, hkQ⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.succ_le_iff.mpr (actualModuli_pos hE hka), hkQ⟩, actualModuli_dvd_product hka⟩

theorem boundedModuli_minFac_mem {N Q k : ℕ} {E : Finset ℕ}
    (hE : E ⊆ layers N) (hk : k ∈ boundedModuli N E Q) : k.minFac ∈ E :=
  actualModuli_minFac_mem hE (Finset.mem_filter.mp hk).1

/-- The exact two carrier hypotheses expected by selected_central_BV. -/
theorem boundedModuli_bv_carrier (N Q : ℕ) (E : Finset ℕ) (hE : E ⊆ layers N) :
    N.Coprime (complementProduct N E) ∧
    boundedModuli N E Q ⊆ (Finset.Icc 1 Q).filter (fun k => k ∣ complementProduct N E) :=
  ⟨complementProduct_coprime N E hE, boundedModuli_subset_bv_range N Q E hE⟩

theorem actual_layer_selector {N s p d : ℕ} (E : Finset ℕ)
    (hs : s ∈ layers N) (hp : p ∈ strictFiber N s)
    (hd : d ∈ ((N-p)/s).divisors) : (s*d).minFac ∈ E ↔ s ∈ E := by
  rw [actual_modulus_minFac hs hp hd]

theorem actual_layer_selectedCoeff {N s p d : ℕ} (E : Finset ℕ) (c : ℕ → ℝ)
    (hs : s ∈ layers N) (hp : p ∈ strictFiber N s)
    (hd : d ∈ ((N-p)/s).divisors) :
    (if (s*d).minFac ∈ E then c (s*d) else 0) =
      (if s ∈ E then c (s*d) else 0) := by
  rw [actual_modulus_minFac hs hp hd]


end MobiusActualBVCarrier

theorem Conjectures.Goldbach.StrictFiberCarrier :
    (by
  classical
  exact ∀ (N Q : ℕ) (E : Finset ℕ),
    (∀ s ∈ E, 2 ≤ s ∧ s ≤ N ∧ s.Prime ∧ N < s^6 ∧ s^5 ≤ N) →
    let strictFiber : ℕ → Finset ℕ := fun s =>
      ((((Finset.range N).filter Nat.Prime).filter
        (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)).filter
        (fun p => (N-p).minFac = s)).filter (fun p => ¬ s ∣ (N-p)/s)
    let complementProduct : ℕ := ∏ s ∈ E, ∏ p ∈ strictFiber s, (N-p)
    let actualModuli : Finset ℕ := E.biUnion fun s => (strictFiber s).biUnion fun p =>
      (((N-p)/s).divisors.image fun d => s*d)
    let boundedModuli : Finset ℕ := actualModuli.filter fun k => k ≤ Q
    N.Coprime complementProduct ∧
    boundedModuli ⊆ (Finset.Icc 1 Q).filter (fun k => k ∣ complementProduct) ∧
    (∀ k ∈ actualModuli, k ∣ complementProduct) ∧
    (∀ k ∈ actualModuli, N.Coprime k) ∧
    (∀ k ∈ actualModuli, k.minFac ∈ E) ∧
    (∀ s ∈ E, ∀ p ∈ strictFiber s, ∀ d ∈ ((N-p)/s).divisors, (s*d).minFac = s)) := by
  intro N Q E hE
  dsimp only
  have hE' : E ⊆ MobiusWeightedFiberReduction.layers N := by
    intro s hs
    simp only [MobiusWeightedFiberReduction.layers, Finset.mem_filter, Finset.mem_Icc]
    have h := hE s hs
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  change N.Coprime (MobiusActualBVCarrier.complementProduct N E) ∧
    MobiusActualBVCarrier.boundedModuli N E Q ⊆
      (Finset.Icc 1 Q).filter (fun k => k ∣ MobiusActualBVCarrier.complementProduct N E) ∧
    (∀ k ∈ MobiusActualBVCarrier.actualModuli N E, k ∣ MobiusActualBVCarrier.complementProduct N E) ∧
    (∀ k ∈ MobiusActualBVCarrier.actualModuli N E, N.Coprime k) ∧
    (∀ k ∈ MobiusActualBVCarrier.actualModuli N E, k.minFac ∈ E) ∧
    (∀ s ∈ E, ∀ p ∈ MobiusStrictSupport.strictFiber N s,
      ∀ d ∈ ((N-p)/s).divisors, (s*d).minFac = s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MobiusActualBVCarrier.complementProduct_coprime N E hE'
  · exact MobiusActualBVCarrier.boundedModuli_subset_bv_range N Q E hE'
  · exact fun k hk => MobiusActualBVCarrier.actualModuli_dvd_product hk
  · exact fun k hk => MobiusActualBVCarrier.actualModuli_coprime hE' hk
  · exact fun k hk => MobiusActualBVCarrier.actualModuli_minFac_mem hE' hk
  · intro s hs p hp d hd
    exact MobiusActualBVCarrier.actual_modulus_minFac (hE' hs) hp hd
