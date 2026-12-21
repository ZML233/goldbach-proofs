import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality

/- Adapted from OpenAI, The additive indecomposability of the primes, Sections 2 and 4.
   The public Ostmann collision inequalities are applied to the full residue distributions.
   Distinct pairwise coprime sums permit up to one exceptional atom per overlapping class. -/

namespace E432
open Filter OAI.Ostmann

private theorem col_same {A B : Set ℕ} (hc : DistinctCoprime A B)
    {p r b d : ℕ} (hp : p.Prime) (hr : r ∈ tailSupport A 0 p)
    (hb : b ∈ B) (hd : d ∈ B) (hbr : negativeResidue p b = r)
    (hdr : negativeResidue p d = r) : b = d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  obtain ⟨a, ha, har⟩ := (Finset.mem_filter.mp hr).2
  change (a : ZMod p) = r at har
  have hdiv (v : ℕ) (hv : negativeResidue p v = r) : p ∣ a + v := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, har, ← hv]
    unfold negativeResidue
    rw [ZMod.natCast_zmod_val, neg_add_cancel]
  by_contra hne
  have hh := hc (a+b) ⟨a, ha.1, b, hb, rfl⟩ (a+d) ⟨a, ha.1, d, hd, rfl⟩
    (fun he => hne (Nat.add_left_cancel he))
  have hw := Nat.dvd_gcd (hdiv b hbr) (hdiv d hdr)
  rw [hh.gcd_eq_one] at hw
  exact hp.not_dvd_one hw

theorem collision_complement {A B : Set ℕ} (hc : DistinctCoprime A B)
    (hB : B.Infinite) {p : ℕ} (hp : p.Prime) :
    (Finset.range p \ tailSupport A 0 p).Nonempty := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmap : Set.MapsTo (negativeResidue p) B (Set.Iio p) :=
    fun b _ => ZMod.val_lt (-(b : ZMod p))
  obtain ⟨b, hb, d, hd, hne, he⟩ :=
    hB.exists_ne_map_eq_of_mapsTo hmap (Set.finite_Iio p)
  refine ⟨negativeResidue p b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hmap hb), ?_⟩⟩
  intro hr
  exact hne (col_same hc hp hr hb hd rfl he.symm)

theorem collision_defect_nonneg {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hc : DistinctCoprime A B) {p : ℕ} (hp : p.Prime)
    (E D : Finset ℕ) (μ ν : ℕ → ℝ) :
    0 ≤ tailCollisionDefect A 0 p E D μ ν :=
  collisionDefect_nonneg _ _ _ _ (tailSupport_nonempty hA 0 p hp.pos)
    (collision_complement hc hB hp) (tailSupport_card_add_complement A 0 p).le

private theorem col_loss {A B : Set ℕ} (hc : DistinctCoprime A B) {p : ℕ} (hp : p.Prime)
    (D : Finset ℕ) (hD : ∀ b ∈ D, b ∈ B) (ν : ℕ → ℝ) (hmass : ∑ b ∈ D, ν b = 1)
    (m : ℝ) (hm : 0 ≤ m) (hatom : ∀ b ∈ D, ν b ≤ m) :
    1 - ∑ r ∈ Finset.range p \ tailSupport A 0 p, fiberMass D ν (negativeResidue p) r ≤ p*m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have tone (r : ℕ) (hr : r ∈ tailSupport A 0 p) :
      fiberMass D ν (negativeResidue p) r ≤ m := by
    let F := D.filter fun b => negativeResidue p b = r
    have hf : F.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro b hb d hd
      obtain ⟨hb', hbr⟩ := Finset.mem_filter.mp hb
      obtain ⟨hd', hdr⟩ := Finset.mem_filter.mp hd
      exact col_same hc hp hr (hD b hb') (hD d hd') hbr hdr
    have hfr : (F.card : ℝ) ≤ 1 := by exact_mod_cast hf
    calc
      _ = ∑ b ∈ F, ν b := rfl
      _ ≤ F.card • m := Finset.sum_le_card_nsmul _ _ _ fun b hb =>
        hatom b (Finset.mem_filter.mp hb).1
      _ ≤ m := by rw [nsmul_eq_mul]; exact mul_le_of_le_one_left hm hfr
  have hsum := sum_fiberMass D (Finset.range p) ν (negativeResidue p)
    fun b _ => Finset.mem_range.mpr (ZMod.val_lt (-(b : ZMod p)))
  rw [hmass, ← Finset.sum_sdiff (tailSupport_subset A 0 p)] at hsum
  have hs : ((tailSupport A 0 p).card : ℝ) ≤ p := by
    exact Nat.cast_le.mpr ((Finset.card_le_card (tailSupport_subset A 0 p)).trans
      (Finset.card_range p).le)
  rw [← hsum, add_sub_cancel_left]
  simpa only [nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul (tailSupport A 0 p) _ m tone).trans
      (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs hm : _ ≤ (p : ℝ) * m)

private theorem col_expand (t : Finset ℕ) (ν : ℕ → ℝ) (ht : t.Nonempty) :
    (∑ r ∈ t, (ν r - 1 / (t.card : ℝ)) ^ 2) + 1 / t.card =
      (∑ r ∈ t, ν r ^ 2) + 2 * (1 - ∑ r ∈ t, ν r) * (1 / t.card) := by
  have hct : (t.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

private theorem col_defect_bound {p Q : ℕ} (hp : 0 < p) (hpQ : p ≤ Q)
    (s t : Finset ℕ) (μ ν : ℕ → ℝ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hsr : s ⊆ Finset.range p) (htr : t ⊆ Finset.range p)
    (hc : s.card + t.card ≤ p) (hμ : ∑ r ∈ s, μ r = 1)
    (m : ℝ) (hm : 0 ≤ m) (hν : 1 - ∑ r ∈ t, ν r ≤ p*m) :
    (1 - 2 * (Q : ℝ) * m) * collisionDefect p s t μ ν ≤
      (∑ r ∈ Finset.range p, μ r ^ 2) + (∑ r ∈ Finset.range p, ν r ^ 2) -
        4 / p + 8 * m := by
  let D := collisionDefect p s t μ ν
  have hD : 0 ≤ D := collisionDefect_nonneg _ _ _ _ hs ht hc
  have htD : 1 / (t.card : ℝ) ≤ D + 4 / (p : ℝ) := by
    unfold D collisionDefect
    have h₁ : 0 ≤ ∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₂ : 0 ≤ ∑ r ∈ t, (ν r - 1 / (t.card : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h₁, h₂, show 0 ≤ 1 / (s.card : ℝ) by positivity]
  have ha : (∑ r ∈ s, μ r ^ 2) ≤ ∑ r ∈ Finset.range p, μ r ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsr fun _ _ _ => sq_nonneg _
  have hb : (∑ r ∈ t, ν r ^ 2) ≤ ∑ r ∈ Finset.range p, ν r ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg htr fun _ _ _ => sq_nonneg _
  have he : D = (∑ r ∈ s, μ r ^ 2) + (∑ r ∈ t, ν r ^ 2) - 4 / p +
      2 * (1 - ∑ r ∈ t, ν r) * (1 / t.card) := by
    unfold D collisionDefect
    rw [collision_sub_uniform s μ hs hμ]
    linarith only [col_expand t ν ht]
  have hx : (1 - ∑ r ∈ t, ν r) * (1 / (t.card : ℝ)) ≤ Q * m * D + 4*m := by
    calc
      _ ≤ ((p : ℝ) * m) * (D + 4 / p) :=
        mul_le_mul hν htD (by positivity) (by positivity)
      _ = (p : ℝ) * m * D + 4*m := by
        have hpr : (p : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := add_le_add_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpQ) hm) hD) _
  change (1 - 2 * (Q : ℝ) * m) * D ≤ _
  linarith only [ha, hb, he, hx]

private theorem col_sum {X Q : ℕ} {C m : ℝ} (hm : 0 ≤ m) (hQ : 1 ≤ Q)
    (hM : MertensLowerBound C) (U V D : ℕ → ℝ)
    (hU : (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) * U p) ≤
      Real.log X + m * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ))
    (hV : (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) * V p) ≤
      Real.log X + m * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ))
    (h : ∀ p ∈ Nat.primesLE Q, (1 - 2 * (Q : ℝ) * m) * D p ≤
      U p + V p - 4 / p + 8 * m) :
    (1 - 2 * (Q : ℝ) * m) * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) * D p) ≤
      2 * Real.log X - 4 * Real.log Q + 4 * C + 10 * m * Real.log 4 * Q := by
  have hθ := mul_le_mul_of_nonneg_left (prime_log_weight_le Q) hm
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Q,
        (Real.log (p : ℝ) * U p + Real.log (p : ℝ) * V p -
          4 * (Real.log (p : ℝ) / p) + 8 * m * Real.log (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le)
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (h p hp) hl).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hU, hV, hM Q hQ, hθ]

theorem collision_raw_budget {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hc : DistinctCoprime A B) (E D : Finset ℕ) (μ ν : ℕ → ℝ)
    {X Q : ℕ} (hX : 1 ≤ X) (hQ : 1 ≤ Q)
    (hE : ∀ a ∈ E, a ∈ A ∧ Q < a ∧ a ≤ X)
    (hD : ∀ b ∈ D, b ∈ B ∧ b ≤ X)
    (hμ : ∀ a ∈ E, 0 ≤ μ a) (hν : ∀ b ∈ D, 0 ≤ ν b)
    (hu : ∑ a ∈ E, μ a = 1) (hv : ∑ b ∈ D, ν b = 1)
    (m : ℝ) (hm : 0 ≤ m) (hmu : ∀ a ∈ E, μ a ≤ m) (hmv : ∀ b ∈ D, ν b ≤ m)
    {C : ℝ} (hM : MertensLowerBound C) :
    (1 - 2 * (Q : ℝ) * m) * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) *
      tailCollisionDefect A 0 p E D μ ν) ≤
      2 * Real.log X - 4 * Real.log Q + 4 * C + 10 * m * Real.log 4 * Q := by
  have hP : ∀ p ∈ Nat.primesLE Q, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hDres : ∀ p ∈ Nat.primesLE Q, ∀ b ∈ D, negativeResidue p b ∈ Finset.range p := by
    intro p hp b _
    have : NeZero p := ⟨(hP p hp).ne_zero⟩
    exact Finset.mem_range.mpr (ZMod.val_lt (-(b : ZMod p)))
  refine col_sum hm hQ hM
    (fun p => ∑ r ∈ Finset.range p, residueMass E μ p r ^ 2)
    (fun p => ∑ r ∈ Finset.range p, fiberMass D ν (negativeResidue p) r ^ 2)
    (fun p => tailCollisionDefect A 0 p E D μ ν)
    (residue_collision_bound _ _ _ _ _ hX hP (fun a ha => (hE a ha).2.2) hμ hu hmu)
    (fiber_collision_bound _ _ _ _ _ _ _ hX hP (fun b hb => (hD b hb).2) hν hv hmv hDres
      (fun p hp _ _ _ _ => negativeResidue_eq_iff (hP p hp).pos)) ?_
  intro p hp
  obtain ⟨hle, hpp⟩ := Nat.mem_primesLE.mp hp
  have hpos : ∀ a ∈ E, a % p ∈ tailSupport A 0 p := by
    intro a ha
    apply mod_mem_tailSupport hpp.pos (hE a ha).1
    rw [Nat.zero_add]
    exact hle.trans_lt (hE a ha).2.1
  exact col_defect_bound hpp.pos hle _ _ (residueMass E μ p)
    (fiberMass D ν (negativeResidue p))
    (tailSupport_nonempty hA 0 p hpp.pos) (collision_complement hc hB hpp)
    (tailSupport_subset A 0 p) Finset.sdiff_subset (tailSupport_card_add_complement A 0 p).le
    ((sum_fiberMass E _ μ (fun a => a % p) hpos).trans hu) m hm
    (col_loss hc hpp D (fun b hb => (hD b hb).1) ν hv m hm hmv)

theorem collision_weight_nonneg {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hc : DistinctCoprime A B) {p : ℕ} (hp : p.Prime)
    (E D : Finset ℕ) (μ ν : ℕ → ℝ) :
    0 ≤ Real.log (p : ℝ) * tailCollisionDefect A 0 p E D μ ν :=
  mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
    (collision_defect_nonneg hA hB hc hp E D μ ν)

theorem collision_uniform {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hc : DistinctCoprime A B) (E D : Finset ℕ)
    {X Q : ℕ} (hX : 1 ≤ X) (hQ : 1 ≤ Q)
    (hE : ∀ a ∈ E, a ∈ A ∧ Q < a ∧ a ≤ X)
    (hD : ∀ b ∈ D, b ∈ B ∧ b ≤ X)
    {K : ℝ} (hK : 0 < K) (hEK : K ≤ (E.card : ℝ)) (hDK : K ≤ (D.card : ℝ))
    {C : ℝ} (hM : MertensLowerBound C) :
    (1 - 2 * (Q : ℝ) / K) * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) *
      tailCollisionDefect A 0 p E D (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ))) ≤
      2 * Real.log X - 4 * Real.log Q + 4 * C + 10 * Real.log 4 * (Q / K) := by
  have hE₀ := Finset.card_pos.mp (Nat.cast_pos.mp (hK.trans_le hEK))
  have hD₀ := Finset.card_pos.mp (Nat.cast_pos.mp (hK.trans_le hDK))
  have hh := collision_raw_budget hA hB hc E D (fun _ => 1 / (E.card : ℝ))
    (fun _ => 1 / (D.card : ℝ)) hX hQ hE hD
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (sum_uniform_mass E hE₀) (sum_uniform_mass D hD₀) (1/K) (by positivity)
    (fun _ _ => one_div_le_one_div_of_le hK hEK)
    (fun _ _ => one_div_le_one_div_of_le hK hDK) hM
  rw [show 2 * (Q : ℝ) * (1/K) = 2 * (Q : ℝ) / K by ring,
    show 10 * (1/K) * Real.log 4 * Q = 10 * Real.log 4 * (Q / K) by ring] at hh
  exact hh

private theorem col_subset_numeric {S Z q : ℝ} (hs : 0 ≤ S) (hq : 0 ≤ q)
    (hq' : 16 * q ≤ 1)
    (h : (1 - 2 * q) * S ≤ Z + 10 * Real.log 4 * q) :
    S ≤ 2 * (Z + 40 + 2 * Real.log 4 * q) := by
  have h₁ : Real.log 4 * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) hq
  linarith only [h, hs, h₁, hq', mul_le_mul_of_nonneg_right hq' hs]

theorem collision_subset_budget {A B : Set ℕ} (h : Candidate A B)
    (X Q K : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K) (hQK : 16 * Q ≤ K)
    (E D : Finset ℕ) (hE : K ≤ E.card) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ Q < b ∧ b ≤ X)
    (C : ℝ) (hM : MertensLowerBound C) :
    (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) * tailCollisionDefect A 0 p E D
      (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ))) ≤
      2 * (2 * Real.log X - 4 * Real.log Q + 4 * (C + 10) + 2 * (1 / (K : ℝ)) * Real.log 4 * Q) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hq : 16 * ((Q : ℝ) / K) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hk, one_mul]
    exact_mod_cast hQK
  have hb := collision_uniform h.left h.right h.cop E D hX hQ hEtail
    (fun b hb => ⟨(hDtail b hb).1, (hDtail b hb).2.2⟩) hk
    (Nat.cast_le.mpr hE) (Nat.cast_le.mpr hD) hM
  rw [mul_div_assoc] at hb
  exact (col_subset_numeric
    (Finset.sum_nonneg fun _ hp => collision_weight_nonneg h.left h.right h.cop
      (Nat.mem_primesLE.mp hp).2 E D _ _) (by positivity) hq hb).trans_eq (by ring)

theorem collision_harmonic_tests {A B : Set ℕ} (h : Candidate A B)
    (E D P R : Finset ℕ) (hPR : P ⊆ R) (hp : ∀ p ∈ R, p.Prime)
    (hEtail : ∀ p ∈ P, ∀ a ∈ E, a ∈ A ∧ p < a)
    (F : ℕ → ℕ → ℝ) (hF : ∀ p ∈ P, ∀ r ∈ tailSupport A 0 p, |F p r| ≤ 1)
    (b Z : ℝ) (hb : 0 < b) (hlog : ∀ p ∈ P, b ≤ Real.log (p : ℝ))
    (hbud : (∑ p ∈ R, Real.log (p : ℝ) * tailCollisionDefect A 0 p E D
      (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ))) ≤ Z) :
    (∑ p ∈ P, (p : ℝ)⁻¹ * (residueTestMean E (fun a => F p (a % p)) -
      residueTestMean (tailSupport A 0 p) (F p)) ^ 2) ≤ Z / b := by
  have hbnd := harmonic_collision_test_errors P R hPR (tailSupport A 0)
    (fun p => Finset.range p \ tailSupport A 0 p)
    (residueMass E (fun _ => 1 / (E.card : ℝ)))
    (fun p => fiberMass D (fun _ => 1 / (D.card : ℝ)) (negativeResidue p))
    F b Z hb hp (fun p hm => tailSupport_nonempty h.left 0 p (hp p hm).pos)
    (fun p hm => collision_complement h.cop h.right (hp p hm))
    (fun p _ => (tailSupport_card_add_complement A 0 p).le) hF hlog hbud
  refine le_trans (le_of_eq ?_) hbnd
  refine Finset.sum_congr rfl ?_
  intro p hm
  have hr : ∀ a ∈ E, a % p ∈ tailSupport A 0 p := by
    intro a ha
    obtain ⟨hA, ha'⟩ := hEtail p hm a ha
    exact mod_mem_tailSupport (hp p (hPR hm)).pos hA (by rwa [Nat.zero_add])
  rw [← uniform_fiber_test_error E _ (fun a => a % p) (F p) hr]
  rfl

theorem few_bad_tail_endpoints {A B : Set ℕ} (h : Candidate A B)
    (X Q K : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K) (hQK : 16 * Q ≤ K)
    (E D P : Finset ℕ) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ Q < b ∧ b ≤ X)
    (hP : P ⊆ Nat.primesLE Q) (b δ C : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hM : MertensLowerBound C) (hlog : ∀ p ∈ P, b ≤ Real.log (p : ℝ))
    (F : ℕ → ℕ → ℝ) (hF : ∀ p ∈ P, ∀ r ∈ tailSupport A 0 p, |F p r| ≤ 1)
    (hmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹)
    (href : δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤
      ∑ p ∈ P, (p : ℝ)⁻¹ * residueTestMean (tailSupport A 0 p) (F p))
    (hsmall : 8 * ((2 * Real.log X - 4 * Real.log Q + 4 * (C + 10) +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / b) < δ ^ 2 * ∑ p ∈ P, (p : ℝ)⁻¹) :
    (badEndpoints E P (fun p => (p : ℝ)⁻¹) (fun a p => F p (a % p)) δ).card < K := by
  let Z := 2 * Real.log X - 4 * Real.log Q + 4 * (C + 10) +
    2 * (1 / (K : ℝ)) * Real.log 4 * Q
  refine badEndpoints_card_lt E P (fun p => (p : ℝ)⁻¹)
    (fun p => residueTestMean (tailSupport A 0 p) (F p)) (fun a p => F p (a % p))
    δ (2 * Z / b) K hK hδ (fun _ _ => by positivity) hmass href ?_ ?_
  · rw [mul_div_assoc, ← mul_assoc]
    exact (by norm_num; exact hsmall)
  · intro R hRE hKR
    exact collision_harmonic_tests h R D P (Nat.primesLE Q) hP
      (fun _ hp => (Nat.mem_primesLE.mp hp).2)
      (fun p hp a ha => ⟨(hEtail a (hRE ha)).1,
        (Nat.mem_primesLE.mp (hP hp)).1.trans_lt (hEtail a (hRE ha)).2.1⟩)
      F hF b (2 * Z) hb hlog
      (collision_subset_budget h X Q K hX hQ hK hQK R D hKR hD
        (fun a ha => hEtail a (hRE ha)) hDtail C hM)

theorem simultaneous_tail_tests {ι : Type*} [DecidableEq ι]
    {A B : Set ℕ} (h : Candidate A B)
    (X Q K : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K) (hQK : 16 * Q ≤ K)
    (E D : Finset ℕ) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ Q < b ∧ b ≤ X)
    (J : Finset ι) (P : ι → Finset ℕ) (b δ c C : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hM : MertensLowerBound C)
    (F : ℕ → ℕ → ℝ)
    (hP : ∀ j ∈ J, P j ⊆ Nat.primesLE Q)
    (hlog : ∀ j ∈ J, ∀ p ∈ P j, b ≤ Real.log (p : ℝ))
    (hF : ∀ j ∈ J, ∀ p ∈ P j, ∀ r ∈ tailSupport A 0 p, |F p r| ≤ 1)
    (hmass : ∀ j ∈ J, c ≤ ∑ p ∈ P j, (p : ℝ)⁻¹)
    (href : ∀ j ∈ J, δ * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
      ∑ p ∈ P j, (p : ℝ)⁻¹ * residueTestMean (tailSupport A 0 p) (F p))
    (hsmall : 8 * ((2 * Real.log X - 4 * Real.log Q + 4 * (C + 10) +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / b) < δ ^ 2 * c) :
    ∃ G ⊆ E, E.card ≤ G.card + J.card * K ∧
      ∀ a ∈ G, ∀ j ∈ J,
        (δ / 2) * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
          ∑ p ∈ P j, (p : ℝ)⁻¹ * F p (a % p) := by
  let bad := fun j => badEndpoints E (P j) (fun p => (p : ℝ)⁻¹)
    (fun a p => F p (a % p)) δ
  have hbnd : ∀ j ∈ J, (bad j).card ≤ K := by
    intro j hj
    exact (E432.few_bad_tail_endpoints h X Q K hX hQ hK hQK E D (P j) hD
      hEtail hDtail (hP j hj) b δ C hb hδ hM (hlog j hj) F (hF j hj)
      (hc.trans_le (hmass j hj)) (href j hj)
      (hsmall.trans_le (mul_le_mul_of_nonneg_left (hmass j hj) (sq_nonneg δ)))).le
  obtain ⟨G, hGE, hcG, hgood⟩ := simultaneous_good_endpoints E J bad K hbnd
  refine ⟨G, hGE, hcG, ?_⟩
  intro a ha j hj
  exact le_of_not_gt fun hg => hgood a ha j hj (Finset.mem_filter.mpr ⟨hGE ha, hg⟩)

private theorem col_tail_scalar {a C L q S F : ℝ} (ha : 0 < a)
    (hL : 100 ≤ L) (haL : 1 ≤ a * L)
    (hC : 4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a ≤ L)
    (hq : 0 ≤ q) (hqs : q ≤ 1 / (a * L^2)) (hf : L / 2 - 5 * Real.log L - Real.log 2 ≤ F)
    (h : (1 - 2 * q) * S ≤ 2 * L - 4 * F + 4 * C + 10 * Real.log 4 * q) :
    S ≤ tailDefectBudget a C L := by
  have h4 : 1 ≤ Real.log 4 ∧ Real.log 4 ≤ 3 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    constructor <;> linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]
  have hL0 : 0 < L := by linarith only [hL]
  have hq' : q * (a * L^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hqs
  have hsmall : 100 * q * (a * L) ≤ 1 := by
    linarith only [hq', mul_le_mul_of_nonneg_left hL (show 0 ≤ q * a * L by positivity)]
  have hq2 : 0 < 1 - 2 * q := by
    linarith only [hsmall, mul_le_mul_of_nonneg_left haL hq]
  have hupper : 10 * Real.log 4 + 2 * tailDefectBudget a C L ≤ 43 * L := by
    unfold tailDefectBudget
    linarith only [Real.log_le_sub_one_of_pos hL0, hL, hC, h4.2]
  have hsub : q * (10 * Real.log 4 + 2 * tailDefectBudget a C L) ≤ 2 * Real.log 4 / a := by
    refine (mul_le_mul_of_nonneg_left hupper hq).trans ((le_div_iff₀ ha).mpr ?_)
    linarith only [hsmall, h4.1]
  apply (mul_le_mul_iff_right₀ hq2).mp
  unfold tailDefectBudget at hsub ⊢
  linarith only [h, hf, hsub]

private theorem col_cutoff_q {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L)
    (hr : 2 ≤ Real.exp (L / 2) / L ^ 5) :
    (tailCollisionCutoff L : ℝ) / (a * Real.exp (L / 2) / L ^ 3) ≤ 1 / (a * L^2) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine (div_le_div_of_nonneg_right (tailCollisionCutoff_bounds L hL hr).2.1
    (show 0 ≤ a * Real.exp (L / 2) / L ^ 3 by positivity)).trans_eq ?_
  field_simp

theorem collision_tail_atoms {a C : ℝ} (ha : 0 < a) (hM : MertensLowerBound C) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : Set ℕ, A.Infinite → B.Infinite → DistinctCoprime A B →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ (E D : Finset ℕ) (μ ν : ℕ → ℝ),
        (∀ x ∈ E, x ∈ A ∧ tailCollisionCutoff L < x ∧ x ≤ hi) →
        (∀ y ∈ D, y ∈ B ∧ y ≤ hi) →
        (∀ x ∈ E, 0 ≤ μ x) → (∀ y ∈ D, 0 ≤ ν y) →
        (∑ x ∈ E, μ x) = 1 → (∑ y ∈ D, ν y) = 1 →
        (∀ x ∈ E, μ x ≤ 1 / (a * Real.exp (L / 2) / L ^ 3)) →
        (∀ y ∈ D, ν y ≤ 1 / (a * Real.exp (L / 2) / L ^ 3)) →
        ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
        (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A 0 p E D μ ν) ≤
          tailDefectBudget a C L := by
  filter_upwards [eventual_tailCollisionCutoff 0, eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/a),
    eventually_ge_atTop (4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a)]
    with L hcut hL hLa hC
  intro A B hA hB hc hi hhi E D μ ν hE hD hμ hν hu hv hμb hνb P hP
  have hL0 : 0 < L := zero_lt_one.trans_le hcut.1
  have hx : 1 ≤ hi := Nat.one_le_cast.mp (by rw [hhi]; exact Real.one_le_exp_iff.mpr hL0.le)
  obtain ⟨hQ, _, hf⟩ := tailCollisionCutoff_bounds L hcut.1 hcut.2.1
  have haL : 1 ≤ a * L := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hLa
  have hb := collision_raw_budget hA hB hc E D μ ν hx hQ hE hD hμ hν hu hv
    (1 / (a * Real.exp (L / 2) / L ^ 3)) (by positivity) hμb hνb hM
  rw [hhi, Real.log_exp] at hb
  let K := a * Real.exp (L / 2) / L ^ 3
  let Q := tailCollisionCutoff L
  rw [show 2 * (Q : ℝ) * (1/K) = 2 * ((Q : ℝ) / K) by ring,
    show 10 * (1/K) * Real.log 4 * Q = 10 * Real.log 4 * (Q / K) by ring] at hb
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP ?_)
    (col_tail_scalar ha hL haL hC (by positivity) (col_cutoff_q ha hcut.1 hcut.2.1) hf hb)
  intro p hp _
  exact collision_weight_nonneg hA hB hc (Nat.mem_primesLE.mp hp).2 E D μ ν

theorem collision_tail_budget {a C : ℝ} (ha : 0 < a) (hM : MertensLowerBound C) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : Set ℕ, A.Infinite → B.Infinite → DistinctCoprime A B →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      a * Real.exp (L / 2) / L ^ 3 ≤ ((summandTail A (summandTailCutoff L) hi).card : ℝ) →
      a * Real.exp (L / 2) / L ^ 3 ≤ ((summandTail B (summandTailCutoff L) hi).card : ℝ) →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A 0 p
        (summandTail A (summandTailCutoff L) hi) (summandTail B (summandTailCutoff L) hi)
        (fun _ => 1 / ((summandTail A (summandTailCutoff L) hi).card : ℝ))
        (fun _ => 1 / ((summandTail B (summandTailCutoff L) hi).card : ℝ))) ≤
      tailDefectBudget a C L := by
  filter_upwards [eventual_tailCollisionCutoff 0, collision_tail_atoms ha hM] with L hcut hbase
  intro A B hA hB hc hi hhi hE hD P hP
  let E := summandTail A (summandTailCutoff L) hi
  let D := summandTail B (summandTailCutoff L) hi
  have hL0 : 0 < L := zero_lt_one.trans_le hcut.1
  have hk : 0 < a * Real.exp (L / 2) / L ^ 3 := by positivity
  have hE₀ : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hk.trans_le hE))
  have hD₀ : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hk.trans_le hD))
  refine hbase A B hA hB hc hi hhi E D
    (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ)) ?_ ?_
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (sum_uniform_mass E hE₀) (sum_uniform_mass D hD₀)
    (fun _ _ => one_div_le_one_div_of_le hk hE)
    (fun _ _ => one_div_le_one_div_of_le hk hD) P hP
  · intro x hx
    classical
    obtain ⟨ht, hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨htl, htr⟩ := Finset.mem_Ioc.mp ht
    have hle := hcut.2.2
    rw [Nat.zero_add] at hle
    exact ⟨hxA, hle.trans_lt htl, htr⟩
  · intro y hy
    classical
    obtain ⟨ht, hyB⟩ := Finset.mem_filter.mp hy
    exact ⟨hyB, (Finset.mem_Ioc.mp ht).2⟩

end E432
