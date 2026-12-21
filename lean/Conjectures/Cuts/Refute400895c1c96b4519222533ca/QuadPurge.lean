import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core

/- Adapting §3 of OpenAI, The additive indecomposability of the primes.
   A prime can divide only one sum, so each residue class on the second
   side that meets a prescribed mask costs at most one deletion. -/

namespace E432
open Filter OAI.Ostmann

def QuadSeparated (S U : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x ∈ S, ∀ y ∈ U, ∀ x' ∈ S, ∀ y' ∈ U,
    (p : ℤ) ∣ x-y → (p : ℤ) ∣ x'-y' → x-y = x'-y'

lemma QuadSeparated.mono {S U S' U' : Finset ℤ} (h : QuadSeparated S U)
    (hS : S' ⊆ S) (hU : U' ⊆ U) : QuadSeparated S' U' := by
  intro p hp x hx y hy u hu v hv
  exact h p hp x (hS hx) y (hU hy) u (hS hu) v (hU hv)

lemma quad_mem_tail {A : Set ℕ} {lo hi b : ℕ} :
    b ∈ summandTail A lo hi ↔ b ∈ Finset.Ioc lo hi ∧ b ∈ A := by
  classical
  exact Finset.mem_filter

lemma quad_separated {A B D : Set ℕ} (h : Candidate A B) (hD : D ⊆ B) (lo hi : ℕ) :
    QuadSeparated (positiveSummandTail A lo hi) (negativeSummandTail D lo hi) := by
  intro p hp x hx y hy u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
  simp only [sub_neg_eq_add, ← Nat.cast_add]
  intro h₁ h₂
  have he := h.unique hp (quad_mem_tail.mp ha).2 (hD (quad_mem_tail.mp hb).2)
    (quad_mem_tail.mp hc).2 (hD (quad_mem_tail.mp hd).2)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact congrArg Nat.cast he

lemma quad_small_removal {A B : Set ℕ} (h : Candidate A B) (Y : ℕ) :
    ∃ D : Set ℕ, D ⊆ B ∧ D.Infinite ∧ DistinctCoprime A D ∧
      (∀ p : ℕ, p.Prime → p ≤ Y → Disjoint (tailResidues A 0 p) (negTailResidues D 0 p)) ∧
      ∀ lo hi : ℕ, (summandTail B lo hi).card ≤ (summandTail D lo hi).card + Y ^ 2 := by
  classical
  let hit (i : ℕ × ℕ) (b : ℕ) :=
    b ∈ B ∧ (b : ZMod i.1) = (i.2 : ZMod i.1) ∧ ∃ a ∈ A, i.1 ∣ a + b
  let pick (i : ℕ × ℕ) := Classical.epsilon (hit i)
  let K := ((Finset.Icc 1 Y) ×ˢ (Finset.range Y)).image pick
  have hK : K.card ≤ Y ^ 2 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, pow_two]
    simp
  let D : Set ℕ := B \ (K : Set ℕ)
  have hsub : D ⊆ B := Set.sdiff_subset
  refine ⟨D, hsub, h.right.sdiff K.finite_toSet, ?_, ?_, ?_⟩
  · have hsum : sums A D ⊆ sums A B := by
      rintro n ⟨a, ha, b, hb, e⟩
      exact ⟨a, ha, b, hsub hb, e⟩
    intro x hx y hy
    exact h.cop x (hsum hx) y (hsum hy)
  · intro p hp hY
    have : NeZero p := ⟨hp.ne_zero⟩
    apply Set.disjoint_left.mpr
    rintro r ⟨a, ⟨ha, _⟩, rfl⟩ ⟨b, ⟨hb, _⟩, he⟩
    change -(b : ZMod p) = (a : ZMod p) at he
    have hd : p ∣ a + b := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, ← he, neg_add_cancel]
    let i : ℕ × ℕ := (p, (b : ZMod p).val)
    have hi : i ∈ Finset.Icc 1 Y ×ˢ Finset.range Y :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hY⟩,
        Finset.mem_range.mpr ((ZMod.val_lt (b : ZMod p)).trans_le hY)⟩
    have hbi : hit i b :=
      ⟨hb.1, (ZMod.natCast_zmod_val _).symm, a, ha, hd⟩
    have hpi : hit i (pick i) := Classical.epsilon_spec ⟨b, hbi⟩
    have hpb : (pick i : ZMod p) = (b : ZMod p) := hpi.2.1.trans hbi.2.1.symm
    have hdp : p ∣ a + pick i := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, hpb, ← he, neg_add_cancel]
    have eq := Nat.add_left_cancel (h.unique hp ha hpi.1 ha hb.1 hdp hd)
    exact hb.2 (Finset.mem_image.mpr ⟨i, hi, eq⟩)
  · intro lo hi
    have he : summandTail B lo hi ⊆ summandTail D lo hi ∪ K := by
      intro b hb
      obtain ⟨h₁,h₂⟩ := quad_mem_tail.mp hb
      apply Finset.mem_union.mpr
      by_cases hk : b ∈ K
      · exact Or.inr hk
      · exact Or.inl (quad_mem_tail.mpr ⟨h₁, h₂, hk⟩)
    exact (Finset.card_le_card he).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hK _))

lemma quad_pos_card (A : Set ℕ) (lo hi : ℕ) :
    (positiveSummandTail A lo hi).card = (summandTail A lo hi).card := by
  exact Finset.card_image_of_injective _ Nat.cast_injective

lemma quad_neg_card (B : Set ℕ) (lo hi : ℕ) :
    (negativeSummandTail B lo hi).card = (summandTail B lo hi).card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  exact Nat.cast_injective (neg_injective hxy)

lemma quad_purge_cost {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, T ^ (3 / 2 : ℝ) ≤ L →
      (⌊Real.exp (2 * T)⌋₊ : ℝ) ^ 2 ≤ (a / 2) * Real.exp (L / 2) / L ^ 3 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Real.tendsto_exp_div_pow_atTop 3).eventually (eventually_ge_atTop (128 / a)))
  filter_upwards [eventually_ge_atTop 256, eventually_ge_atTop N] with T hT ht L hL
  have hT0 : 0 < T := by linarith
  have hTL : 16 * T ≤ L := by
    apply le_trans _ hL
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hT0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (by exact Real.le_sqrt_of_sq_le (by linarith)) hT0.le
  have hL0 : 0 < L := by linarith
  have hE : L ^ 3 ≤ (a / 2) * Real.exp (L / 4) := by
    have hn : 128 / a ≤ Real.exp (L / 4) / (L / 4) ^ 3 := hN (L / 4) (by linarith)
    have hi := (div_le_div_iff₀ ha (by positivity : 0 < (L / 4) ^ 3)).mp hn
    linarith only [hi]
  apply (le_div_iff₀ (by positivity : 0 < L ^ 3)).2
  calc
    _ ≤ Real.exp (L / 4) * ((a / 2) * Real.exp (L / 4)) := by
      refine mul_le_mul ?_ hE (by positivity) (by positivity)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 2).trans ?_
      rw [pow_two, ← Real.exp_add, Real.exp_le_exp]
      linarith
    _ = _ := by
      rw [show L / 2 = L / 4 + L / 4 by ring, Real.exp_add]
      ring

lemma quad_purged_tails {A B : Set ℕ} (h : Candidate A B) {a : ℝ}
    (ha : 0 < a) (ht : Tails A B a) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, T ≤ L → T ^ (3 / 2 : ℝ) ≤ L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∃ D : Set ℕ, D ⊆ B ∧ D.Infinite ∧ DistinctCoprime A D ∧
      (∀ p : ℕ, p.Prime → Real.log p ≤ 2 * T →
        Disjoint (tailResidues A 0 p) (negTailResidues D 0 p)) ∧
      (a / 2) * Real.exp (L / 2) / L ^ 3 ≤
        ((summandTail A (summandTailCutoff L) hi).card : ℝ) ∧
      (a / 2) * Real.exp (L / 2) / L ^ 3 ≤
        ((summandTail D (summandTailCutoff L) hi).card : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop N, quad_purge_cost ha] with T ht' hE L hTL hL hi hhi
  obtain ⟨D, hsub, hd, hc, hdis, he⟩ := quad_small_removal h ⌊Real.exp (2 * T)⌋₊
  obtain ⟨hA, hB⟩ := hN L (ht'.trans hTL) hi hhi
  rw [quad_pos_card] at hA
  rw [quad_neg_card] at hB
  rw [show a * Real.exp (L / 2) / L ^ 3 = 2 * (a / 2 * Real.exp (L / 2) / L ^ 3) by ring] at hA hB
  refine ⟨D, hsub, hd, hc, ?_, ?_, ?_⟩
  · intro p hp hlog
    exact hdis p hp (Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hlog))
  · linarith only [hA, hE L hL, sq_nonneg (⌊Real.exp (2 * T)⌋₊ : ℝ)]
  · have hcast : ((summandTail B (summandTailCutoff L) hi).card : ℝ) ≤
        ((summandTail D (summandTailCutoff L) hi).card : ℝ) + (⌊Real.exp (2 * T)⌋₊ : ℝ) ^ 2 :=
      by exact_mod_cast he (summandTailCutoff L) hi
    linarith only [hB, hcast, hE L hL]

end E432
