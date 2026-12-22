import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A024Levels

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Levels.Final
/-! # Applying the finite walk to aligned blocks

This file packages §§A.17–18 at the natural block lengths. The only
analytic hypotheses of Partition.last_length are the raising estimate
and a sliding estimate for each pair of single bands. Tests are words
in the closed convex hull of a fixed family of atoms on each block.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla.Levels.Harmonic
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Band

/-- The §A.5 estimate with lower block length H B^j and support centered
at Z B^j. The index j here starts at zero, so the walk level is j+1. -/
def Raising (W : Waves) (P : Finset ℕ) (J H B : ℕ) (Z δ z : ℝ) : Prop :=
  ∀ (j : ℕ), j+1 < J → ∀ {r k : ℝ} {a : Word},
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^j) r a → W.Aligned (H * B^j) k a →
    ∃ c : Word, InWindow (Z * (B:ℝ)^(j+1)) (r + 2 * δ^10) c ∧
      W.Aligned (H * B^(j+1)) (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- A single-band §A.16 bound after passing to aligned tests and harmonic
weights. The integer J counts all first-band primes, with repetitions. -/
def Terminal (W : Waves) (P Q : Finset ℕ) (J H B : ℕ) (Z z R C : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B:ℝ)^(J-1)) r a → W.Aligned (H * B^(J-1)) k a →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

variable {ι κ : Type*} {A Q : Finset ℕ} {s : Finset ι} {t : Finset κ}
variable {P : ι → Finset ℕ} {Qs : κ → Finset ℕ}
variable {W : Waves} {J H : ℕ} {Z δ z R C : ℝ}

theorem Partition.localEstimates (hQ : Partition Q t Qs)
    {D : Finset ℕ} {B : ℕ} (hB : 0 < B) (hJ : 2 ≤ J)
    (hraise : Raising W D J H B Z δ z)
    (hend : ∀ l ∈ t, Terminal W D (Qs l) J H B Z z R C) :
    LocalEstimates (W.levelCost H B) D Q J Z B δ z R C where
  raise := by
    intro j r k a hj hj' hr hr' hk hk' ha hka
    cases j with
    | zero => omega
    | succ j =>
      have hb : 0 < (B:ℝ) := by exact_mod_cast hB
      rw [center_succ hb] at ha
      rw [center_succ hb]
      exact hraise j hj' hr hr' hk hk' ha hka
  terminal := by
    intro r k a hr hr' hk hk' ha hka _
    have hb : 0 < (B:ℝ) := by exact_mod_cast hB
    have hsub : J-1+1 = J := Nat.sub_add_cancel (by omega)
    have hc : center Z B J = Z * (B:ℝ)^(J-1) := by
      conv_lhs => rw [← hsub]
      rw [center_succ hb]
    have hc' : W.Aligned (H * B^(J-1)) k a := by
      rw [← hsub] at hka
      exact hka
    rw [hc] at ha
    exact hQ.merge_terminal D J ha.finite fun l hl => hend l hl hr hr' hk hk' ha hc'

omit σ₀ in
theorem Partition.band_subset (h : Partition A s P) {i : ι} (hi : i ∈ s) : P i ⊆ A := by
  rw [← h.cover]
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i,hi,hp⟩

omit σ₀ in
theorem Partition.band_nonempty (h : Partition A s P) {i : ι} (hi : i ∈ s) :
    (P i).Nonempty := by
  have hm := h.positive i hi
  by_contra he
  simp [Finset.not_nonempty_iff_eq_empty.mp he, mass] at hm

/-- The marked test at the last length cannot have a large real pairing.
The two partitions may be unequal in cardinality, mass, and index type. -/
theorem Partition.initial_aligned (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} (hH : 0 < H) (hZ : 0 < Z)
    (hact : Acts A) (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hend : ∀ i ∈ s, ∀ l ∈ t, Terminal W (P i) (Qs l) J H (B i) Z z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : Word} (hd : InWindow Z 2 d) (hk : W.Aligned H 1 d) :
    (ip (fun n => (signalAt n * mark A n * mark Q n)) d).re < δ / 2 := by
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  have hsmall : δ ≤ 1 / 200 := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_small
  have he : (2:ℝ) ^ (δ^10) ≤ 2 := by
    have hpow : δ^10 ≤ 1 := pow_le_one₀ hpos.le (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpow
  have hp (i : ι) (hi : i ∈ s) (p : ℕ) (hp : p ∈ P i) : Nat.Prime p :=
    hA p (hfirst.band_subset hi hp)
  refine hfirst.initial (Q := Q) (cost := fun i => W.levelCost H (B i))
    (B := fun i => (B i:ℝ)) ?_ ?_
    (fun i hi => hsecond.localEstimates (hB i hi) hJ (hraise i hi) (hend i hi))
    hJ hδ hz hR hC hd ?_
  · intro i hi
    refine W.levelCost_rules hH (hB i hi) (hp i hi) (hfirst.band_nonempty hi) ?_
    intro p hmem
    have hupper := (hband i hi p hmem).2.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hupper
    exact_mod_cast hupper
  · intro i hi
    exact ⟨fun p h => hact p (hfirst.band_subset hi h),hp i hi,hQ,Disjoint.mono_left (hfirst.band_subset hi) hdis,hmass,
      hZ,by exact_mod_cast hB i hi,hband i hi⟩
  · intro i hi
    simpa only [Waves.levelCost, pow_zero, mul_one] using hk



/-- Convert the sliding estimate on individual waves into the terminal
bound for every admissible aligned test, including the full cost loss. -/
theorem terminal_of_sliding {D E : Finset ℕ} {B : ℕ} {ε : ℝ}
    (hH : 0 < H) (hB : 0 < B)
    (hY : 32*(↑(H*B^(J-1)):ℝ) ≤ Z * (B:ℝ)^(J-1))
    (he : 0 ≤ ε) (hε : 384 * Real.exp (Real.sqrt z) * ε ≤ C * Real.exp (-Real.sqrt R))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) ε) :
    Terminal W D E J H B Z z R C := by
  intro r k a _ hr _ hk ha hka
  exact (hs.aligned (by positivity) hY he hka hr ha).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) he).trans hε)

/-- A uniform power saving in the first band absorbs the exponential
cost and gives the required high-level decay. -/
theorem terminal_of_power {D E : Finset ℕ} {B : ℕ} {η : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hZ : 32*(H:ℝ) ≤ Z) (hC : 0 ≤ C)
    (hR : z ≤ R) (hp : 2*Real.sqrt R ≤ η * Real.log (B:ℝ))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B:ℝ)^(J-1)) (3*(H*B^(J-1))) (C * (B:ℝ)^(-η))) :
    Terminal W D E J H B Z z R (384*C) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  refine @terminal_of_sliding _ _ W J H Z z R (384*C) D E B (C * (B:ℝ)^(-η))
    hH hB ?_ (by positivity) ?_ hs
  · push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ (by positivity)
  · have he : Real.sqrt z + Real.log (B:ℝ) * -η ≤ -Real.sqrt R := by
      linarith [Real.sqrt_le_sqrt hR]
    rw [Real.rpow_def_of_pos hb]
    calc
      _ = 384 * C * Real.exp (Real.sqrt z + Real.log (B:ℝ) * -η) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- Finite contradiction at the last length. The hypotheses on the
marked sequence are sliding bounds for single waves on dyadic ranges.
There are no convex-hull, summation by parts or terminal-bound assumptions. -/
theorem Partition.last_length (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} {η : ℝ} (hH : 0 < H) (hZ : 32*(H:ℝ) ≤ Z)
    (hact : Acts A) (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i:ℝ) ≤ p ∧ (p:ℝ) ≤ (B i:ℝ) * (2:ℝ)^(δ^10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hslide : ∀ i ∈ s, ∀ l ∈ t, Sliding.Estimate W
      (fun n => (F (P i) (mark (Qs l)) J n : ℂ))
      (Z * (B i:ℝ)^(J-1)) (3*(H*B i^(J-1))) (C * (B i:ℝ)^(-η)))
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R)
    (hC : 0 ≤ C) (hc : 384*C ≤ 1 / δ)
    (hp : ∀ i ∈ s, 2*Real.sqrt R ≤ η * Real.log (B i:ℝ)) :
    best W (fun n => (signalAt n * mark A n * mark Q n)) Z H 2 < δ := by
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hlarge : Large J (1/δ) := ⟨hJ,hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  refine lt_of_le_of_lt (best_le ?_) (show δ/2 < δ by linarith)
  intro d hd hk
  exact (hfirst.initial_aligned hsecond hH hy hact hA hQ hdis hmass hB hband hraise
    (fun i hi l hl => terminal_of_power hH (hB i hi) hZ hC hR (hp i hi) (hslide i hi l hl))
    hJ hδ hz hR hc hd hk).le

end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Ladder.Raise
/-! # Analytic interfaces for one change of length

The first estimate below is exactly the single-step form of §A.5.
The two-band comparison uses Harmonic.Removes from the other side.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla.Ladder

open Levels Levels.Harmonic Levels.Band

/-- Single-step raising, including its three errors. -/
def Raised (W : Waves) (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ z : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow X r a → W.Aligned h k a → ∀ {rowTag : ℕ} [_σ : Signal rowTag],
    ∃ c : Word, InWindow Y (r + 2 * ξ) c ∧ W.Aligned N (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- Uniform harmonic norm bound on sets of multiplicative diameter 256. -/
def NormBound (f : Word) : Prop :=
  ∀ S : Finset ℕ, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n:ℝ) ≤ 100

/-- Reusing the single-step statement at the fixed final levels. -/
theorem raising_of_raised {rowTag : ℕ} [σ₀ : Signal rowTag] {W : Waves} {P : Finset ℕ} {J H B : ℕ} {Z δ z : ℝ}
    (h : ∀ j : ℕ, j+1 < J →
      Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1)) (H * B^j) (H * B^(j+1)) (δ^10) z) :
    Raising W P J H B Z δ z := by
  intro j hj r k a hr hr₁ hk hk₁ ha hw
  exact h j hj hr hr₁ hk hk₁ ha hw (_σ := σ₀)

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Norm
/-! # Uniform harmonic estimates in the ladder -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {S : Finset ℕ} {d m j : ℕ}

/-- Split an interval at its dyadic boundaries. Every shell contributes
at most one and the leftmost integer contributes at most one. -/
theorem dyadic_harmonic (hm : 0 < m)
    (hs : ∀ n ∈ S, m ≤ n ∧ n ≤ 2^j * m) :
    ∑ n ∈ S, 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
  induction j generalizing S with
  | zero =>
    have hsub : S ⊆ {m} := by
      intro n hn
      have h := hs n hn
      simp only [pow_zero,one_mul] at h
      exact Finset.mem_singleton.mpr (le_antisymm h.2 h.1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_singleton, Nat.cast_zero, zero_add]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast hm : (1:ℝ) ≤ m) |>.trans_eq (by norm_num)
  | succ j ih =>
    let a := 2^j * m
    let T := S.filter (fun n => a < n)
    have hsub : T ⊆ Finset.Ioc a (2*a) := by
      intro n hn
      obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_Ioc.mpr ⟨h₁,?_⟩
      simpa only [a,pow_succ',mul_assoc] using (hs n h₀).2
    have hcard : T.card ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at this
      omega
    have hpos : 0 < (a:ℝ) := by unfold a; positivity
    have hhi : ∑ n ∈ T, 1 / (n:ℝ) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ T, 1 / (a:ℝ) := Finset.sum_le_sum fun n hn =>
          one_div_le_one_div_of_le hpos (by exact_mod_cast (Finset.mem_filter.mp hn).2.le)
        _ = (T.card:ℝ) / a := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hcard)
    have hlo : ∑ n ∈ S.filter (fun n => ¬ a < n), 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
      apply ih
      intro n hn
      obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n h₀).1,le_of_not_gt h₁⟩
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => a < n),Nat.cast_succ]
    change (∑ n ∈ T, 1 / (n:ℝ)) + _ ≤ _
    linarith

theorem window_harmonic (hs : Window S (2^j)) :
    ∑ n ∈ S, 1 / (n:ℝ) ≤ (j:ℝ)+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.sum_empty]
    positivity
  · exact dyadic_harmonic (hs.positive _ (S.min'_mem h))
      (fun n hn => ⟨S.min'_le n hn,hs.ratio n hn _ (S.min'_mem h)⟩)

/-- Multiples of d inherit the same multiplicative diameter after division. -/
theorem window_multiples (hs : Window S (2^j)) (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n:ℝ) ≤ ((j:ℝ)+1) / d := by
  let T := S.filter (fun n => d ∣ n)
  let V := T.image (fun n => n / d)
  have he (n : ℕ) (hn : n ∈ T) : d * (n/d) = n :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n/d) (↑T) := by
    intro n hn m hm hnm
    change n/d = m/d at hnm
    rw [← he n hn,← he m hm,hnm]
  have hv : Window V (2^j) := by
    constructor
    · intro n hn
      obtain ⟨n,hnt,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hn₀,hn₁⟩ := Finset.mem_filter.mp hnt
      exact Nat.div_pos (Nat.le_of_dvd (hs.positive n hn₀) hn₁) hd
    · intro n hn m hm
      obtain ⟨n,hnt,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨m,hmt,rfl⟩ := Finset.mem_image.mp hm
      apply le_of_mul_le_mul_left _ hd
      rw [he n hnt,mul_left_comm,he m hmt]
      exact hs.ratio _ (Finset.mem_filter.mp hnt).1 _ (Finset.mem_filter.mp hmt).1
  calc
    _ = ∑ n ∈ T, 1 / (n:ℝ) := by simp [T,Finset.sum_filter,ite_div]
    _ = (∑ n ∈ V, 1 / (n:ℝ)) / d := by
      rw [Finset.sum_div, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← div_mul_eq_div_div]
      have hn' : (n:ℝ) = (↑(n/d):ℝ) * d := by exact_mod_cast (he n hn).symm.trans (mul_comm ..)
      rw [hn']
    _ ≤ _ := div_le_div_of_nonneg_right (window_harmonic hv) (Nat.cast_nonneg _)

theorem size_sq_le_five {a : Word} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ^ 2 ≤ 5 := by
  obtain ⟨S,h,hs⟩ := ha
  rw [size_eq_sum hs]
  refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1/(n:ℝ)) ?_) ?_
  · intro n _
    rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
  · have ht := window_harmonic (j := 4) h
    norm_num at ht
    simpa only [one_div] using ht

theorem NormBound.le_ten {f a : Word} (hf : NormBound f) (ha : Supported a 256) :
    ‖ip f a‖ ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have he : ip f a = ∑ n ∈ S, f n * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hsq : (∑ n ∈ S, ‖f n * conj (a n) / (n:ℂ)‖)^2 ≤
      (∑ n ∈ S, ‖f n‖^2 / (n:ℝ)) * size a ^ 2 := by
    rw [size_eq_sum hs]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun n _ => term_nonneg _ n) ?_
    intro n _
    rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_div,norm_mul,
      Complex.norm_natCast,Complex.norm_conj,div_pow,mul_pow,div_mul_div_comm,sq (n:ℝ)]
  have hb := hsq.trans (mul_le_mul_of_nonneg_right (hf S h) (sq_nonneg _))
  nlinarith only [hb,size_nonneg a]

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Moments
/-! # Harmonic moments of two disjoint fixed marks -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Weighted mass on the multiples of d inside a finite set. -/
def multiples (S : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ S, if d ∣ n then w n else 0

variable {P Q S : Finset ℕ} {w : ℕ → ℝ} {A : ℝ}

private theorem pair_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hA : 0 ≤ A)
    (h₁ : multiples S w p ≤ A/p) (h₂ : p ≠ q → multiples S w (p*q) ≤ A/(↑(p*q):ℝ)) :
    ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) * w n ≤
      A * (1 / (p:ℝ)) * (1 / (q:ℝ)) + (if p = q then A * (1 / (p:ℝ)) else 0) := by
  by_cases he : p = q
  · subst q
    calc
      _ = multiples S w p := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ _ := h₁.trans <| by
        simp only [ite_true,mul_one_div]
        exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes hp hq).2 he
    calc
      _ = multiples S w (p*q) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff,hp',hq']
      _ ≤ _ := (h₂ he).trans_eq (by rw [ite_eq_right he,add_zero,Nat.cast_mul,
        mul_one_div,mul_one_div,div_mul_eq_div_div])

/-- A second-moment estimate valid both for counting measure and for a
weight carrying the square of a previous mark. -/
theorem mark_sq_weighted (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (hA : 0 ≤ A)
    (h₁ : ∀ p ∈ P, multiples S w p ≤ A/(p:ℝ))
    (h₂ : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → multiples S w (p*q) ≤ A/(↑(p*q):ℝ)) :
    ∑ n ∈ S, mark P n ^ 2 * w n ≤ A + A / mass P := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have he (n : ℕ) : mark P n ^ 2 * w n =
      (mass P)⁻¹ ^ 2 * (∑ p ∈ P, ∑ q ∈ P, f p n * f q n * w n) := by
    unfold mark f
    rw [mul_pow,sq (∑ p ∈ P, _),Finset.sum_mul_sum,mul_assoc]
    simp only [Finset.sum_mul]
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hh : A + A / mass P =
      (mass P)⁻¹ ^ 2 * (A * mass P * mass P + A * mass P) := by
    field_simp
  rw [hh]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ S, f p n * f q n * w n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (A * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then A * (1 / (p:ℝ)) else 0)) :=
      Finset.sum_le_sum fun p h₃ => Finset.sum_le_sum fun q h₄ =>
        pair_le (hp p h₃) (hp q h₄) hA (h₁ p h₃) (h₂ p h₃ q h₄)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum,Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem square_bound {d : ℕ} (hd : 0 < d) (hs : Window S 256)
    (hp : ∀ p ∈ P, Nat.Prime p) (hm : 2 ≤ mass P)
    (hc : ∀ p ∈ P, Nat.Coprime d p) :
    multiples S (fun n => mark P n ^ 2 / (n:ℝ)) d ≤ 14 / (d:ℝ) := by
  let w (n : ℕ) := if d ∣ n then 1 / (n:ℝ) else 0
  have h (b : ℕ) (hb : 0 < b) (hdb : Nat.Coprime d b) :
      multiples S w b ≤ (9/(d:ℝ))/b := by
    calc
      _ = ∑ n ∈ S, (if d*b ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : d*b ∣ n ↔ d ∣ n ∧ b ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
            fun h => hdb.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hd' : d ∣ n <;> by_cases hb' : b ∣ n <;> simp [w,hiff,hd',hb']
      _ ≤ _ := by
        have hb' := window_multiples (j := 8) hs (Nat.mul_pos hd hb)
        norm_num only [Nat.cast_ofNat, Nat.cast_mul] at hb'
        rw [← div_mul_eq_div_div]
        exact hb'
  have hm' : 0 < mass P := by linarith
  calc
    _ = ∑ n ∈ S, mark P n ^ 2 * w n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hd' : d ∣ n <;> simp [w,hd',div_eq_mul_inv]
    _ ≤ 9/(d:ℝ) + (9/(d:ℝ))/mass P :=
      mark_sq_weighted hp hm' (by positivity)
        (fun p h₁ => h p (hp p h₁).pos (hc p h₁))
        (fun p h₁ q h₂ _ => h (p*q) (Nat.mul_pos (hp p h₁).pos (hp q h₂).pos)
          ((hc p h₁).mul_right (hc q h₂)))
    _ ≤ _ := by
      field_simp
      linarith

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- The two fixed marks are inserted before varying the length. -/
def fixed (P Q : Finset ℕ) (n : ℕ) : ℂ :=
  signalAt n * mark P n * mark Q n

def plain (n : ℕ) : ℂ := signalAt n

theorem fixed_sign {p : ℕ} (hact : ∀ n, signalAt (p*n) = rot p * signalAt n) (hprime : Nat.Prime p) (hp : ∀ q ∈ P, Nat.Prime q)
    (hq : ∀ q ∈ Q, Nat.Prime q) (h₁ : p ∉ P) (h₂ : p ∉ Q) (n : ℕ) :
    fixed P Q (p*n)  = rot p * fixed P Q n := by
  have h₀ : ∀ q ∈ ({p}:Finset ℕ), Nat.Prime q := by simpa
  have hm := Finset.mem_singleton_self p
  rw [fixed,fixed,hact,mark_mul h₀ hp (by simpa using h₁) hm,
    mark_mul h₀ hq (by simpa using h₂) hm]
  ring

theorem fixed_norm (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (hmp : 2 ≤ mass P) (hmq : 2 ≤ mass Q) :
    NormBound (fixed P Q) := by
  intro S hs
  have hc (q : ℕ) (hq' : q ∈ Q) (p : ℕ) (hp' : p ∈ P) : Nat.Coprime q p := by
    apply (Nat.coprime_primes (hq q hq') (hp p hp')).2
    rintro rfl
    exact Finset.disjoint_left.mp hd hp' hq'
  have hm : 0 < mass Q := by linarith
  calc
    _ ≤ ∑ n ∈ S, mark Q n ^ 2 * (mark P n ^ 2 / (n:ℝ)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [fixed,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
      have hn : ‖signalAt n‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (signalAt_bound _)
      calc
        _ ≤ 1 * mark P n ^ 2 * mark Q n ^ 2 / (n:ℝ) := by gcongr
        _ = _ := by ring
    _ ≤ 14 + 14 / mass Q := mark_sq_weighted hq hm (by norm_num)
      (fun q h => square_bound (hq q h).pos hs hp hmp (hc q h))
      (fun q h₁ b h₂ _ => square_bound (Nat.mul_pos (hq q h₁).pos (hq b h₂).pos) hs hp hmp
        (fun p h => (hc q h₁ p h).mul_left (hc b h₂ p h)))
    _ ≤ _ := by
      field_simp
      linarith

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Parameters
/-! # Explicit errors and budgets during one length change -/

noncomputable section
noncomputable section

namespace ArrayChowla.Ladder

def z (δ : ℝ) : ℝ := (1/δ)^100
def width (δ : ℝ) : ℝ := δ^4
def goal (δ : ℝ) : ℝ := Real.exp (-z δ / 2)
def loss (δ : ℝ) : ℝ := Real.exp (-z δ / 3)
def steps (δ : ℝ) : ℕ := ⌈6000/(δ^2)⌉₊
def cost (i : ℕ) : ℝ := 7^i
def radius (s δ : ℝ) (i : ℕ) : ℝ := s + i * (3*width δ)
def target (s δ : ℝ) : ℝ := s + 100000*δ^2

structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  upper : δ ≤ 1/1000

theorem cost_succ (i : ℕ) : cost (i+1) = 7 * cost i := pow_succ' _ _
theorem cost_one (i : ℕ) : 1 ≤ cost i := one_le_pow₀ (by norm_num)
theorem width_nonneg (δ : ℝ) : 0 ≤ width δ := by unfold width; positivity
theorem goal_pos (δ : ℝ) : 0 < goal δ := Real.exp_pos _
theorem loss_pos (δ : ℝ) : 0 < loss δ := Real.exp_pos _
theorem radius_succ (s δ : ℝ) (i : ℕ) : radius s δ (i+1) = radius s δ i + 3*width δ := by
  unfold radius
  push_cast
  ring
theorem radius_lower (s δ : ℝ) (i : ℕ) : s ≤ radius s δ i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (width_nonneg δ)))

namespace Small

variable {δ : ℝ} (h : Small δ)
include h

theorem le_one : δ ≤ 1 := by linarith [h.upper]
theorem inv_large : 1000 ≤ 1/δ := (le_div_iff₀ h.pos).mpr (by linarith [h.upper])
theorem inv_one : 1 ≤ 1/δ := by linarith [h.inv_large]
theorem sq_le : δ^2 ≤ δ := by nlinarith [h.pos,h.le_one]
theorem square_small : δ^2 ≤ 1/1000000 := by nlinarith [h.pos,h.upper]
theorem width_sq : width δ ≤ δ^2 :=
  pow_le_pow_of_le_one h.pos.le h.le_one (by norm_num : 2 ≤ 4)
theorem width_one : width δ ≤ 1 := h.width_sq.trans (h.sq_le.trans h.le_one)

omit h in
theorem z_nonneg (δ : ℝ) : 0 ≤ z δ := by unfold z; positivity

omit h in
theorem sqrt_z (δ : ℝ) : Real.sqrt (z δ) = (1/δ)^50 := by
  have he : z δ = ((1/δ)^50)^2 := by unfold z; ring
  rw [he,Real.sqrt_sq (by positivity)]

theorem sqrt_large : 1000 ≤ Real.sqrt (z δ) := by
  rw [sqrt_z δ]
  exact h.inv_large.trans (le_self_pow₀ h.inv_one (by decide))

omit h in
theorem goal_le_loss (δ : ℝ) : goal δ ≤ loss δ :=
  Real.exp_le_exp.mpr (by linarith [z_nonneg δ])

theorem inv_sq_large {m : ℕ} (hm : 2 ≤ m) : 1000000 ≤ (1/δ)^m := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) h.inv_large 2
  exact (show (1000000:ℝ) ≤ 1000^2 by norm_num).trans
    (h₁.trans (pow_le_pow_right₀ h.inv_one hm))

theorem loss_width : loss δ ≤ width δ / 100000 := by
  have hp := h.pos
  have h₁ : 100000 / δ^4 ≤ z δ / 3 := by
    calc
      _ = 100000 * (1/δ)^4 := by field_simp
      _ ≤ (1/δ)^96 * (1/δ)^4 / 3 := by
        have hb : 300000 ≤ (1/δ)^96 := by linarith [h.inv_sq_large (by decide : 2 ≤ 96)]
        linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1/δ)^4)]
      _ = _ := by unfold z; rw [← pow_add]
  have h₂ := h₁.trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp (z δ / 3)))
  rw [loss,neg_div,Real.exp_neg,width,inv_eq_one_div,div_le_div_iff₀
    (Real.exp_pos _) (by norm_num)]
  rw [one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < δ^4)).mp h₂

theorem goal_le_width : goal δ ≤ width δ :=
  (goal_le_loss δ).trans (h.loss_width.trans (by linarith [width_nonneg δ]))

theorem loss_small : loss δ ≤ δ/6 := by
  linarith [h.loss_width,h.width_sq,h.sq_le,h.pos]

theorem goal_drop : 2*goal δ ≤ δ^2 / 9000 := by
  linarith [goal_le_loss δ,h.loss_width,h.width_sq,sq_nonneg δ]

theorem budget : 18 * Real.exp (Real.sqrt (z δ)) * goal δ ≤ loss δ := by
  have h₁ : 18 ≤ Real.exp 18 := by linarith [Real.add_one_le_exp 18]
  have h₂ : 18 + Real.sqrt (z δ) + -z δ / 2 ≤ -z δ/3 := by
    nlinarith [h.sqrt_large,Real.sq_sqrt (z_nonneg δ)]
  calc
    _ ≤ Real.exp 18 * Real.exp (Real.sqrt (z δ)) * goal δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
        (goal_pos δ).le
    _ = Real.exp (18 + Real.sqrt (z δ) + -z δ / 2) := by
      rw [goal,Real.exp_add,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr h₂

theorem budget_cost {K : ℝ} (hk : K ≤ Real.exp (Real.sqrt (z δ))) :
    18*K*goal δ ≤ loss δ :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num))
    (goal_pos δ).le).trans h.budget

theorem steps_le : (steps δ:ℝ) ≤ 6001 / δ^2 := by
  have hp := h.pos
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6000/δ^2)).le.trans ?_
  field_simp
  linarith [h.sq_le,h.le_one]

theorem steps_large : 6000 ≤ (steps δ:ℝ) * δ^2 :=
  (div_le_iff₀ (pow_pos h.pos 2)).mp (Nat.le_ceil _)

theorem total_loss {i : ℕ} (hi : i ≤ steps δ) : (i:ℝ)*loss δ ≤ δ/4 := by
  have hp := h.pos
  calc
    _ ≤ (6001/δ^2) * (width δ / 100000) :=
      mul_le_mul ((Nat.cast_le.mpr hi).trans h.steps_le) h.loss_width
        (loss_pos _).le (by positivity)
    _ = 6001/100000 * δ^2 := by unfold width; field_simp
    _ ≤ _ := by linarith [h.sq_le]

theorem radius_le {i : ℕ} (hi : i ≤ steps δ) (s : ℝ) : radius s δ i ≤ target s δ := by
  have hp := h.pos
  unfold radius target
  refine add_le_add_right ?_ s
  calc
    _ ≤ (6001 / δ^2) * (3*width δ) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans h.steps_le)
        (mul_nonneg (by norm_num) (width_nonneg δ))
    _ = 18003*δ^2 := by unfold width; field_simp; ring
    _ ≤ _ := by linarith [sq_nonneg δ]

theorem target_le {s : ℝ} (hs : s ≤ 2) : target s δ ≤ 5/2 := by
  unfold target
  linarith [h.square_small]

theorem cost_le {i : ℕ} (hi : i ≤ steps δ) : cost i ≤ Real.exp (Real.sqrt (z δ)) := by
  have hp := h.pos
  have h₁ : 42007 ≤ (1/δ)^48 := by linarith [h.inv_sq_large (by decide : 2 ≤ 48)]
  have hb : (i:ℝ) * 7 ≤ Real.sqrt (z δ) := by
    rw [sqrt_z δ]
    calc
      _ ≤ (6001/δ^2) * 7 := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hi).trans h.steps_le) (by norm_num)
      _ = 42007 * (1/δ)^2 := by field_simp; ring
      _ ≤ (1/δ)^48 * (1/δ)^2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ Real.exp 7 ^ i := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 7]) i
    _ = Real.exp (i*7) := (Real.exp_nat_mul 7 i).symm
    _ ≤ _ := Real.exp_le_exp.mpr hb

end Small
end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Spacing
/-! # Thresholds at consecutive lengths

An integer version of the lower spacing condition suffices. For each
fixed exponent c between zero and one, all sufficiently large lengths
simultaneously have the required drop for every admissible next length.
-/

noncomputable section
noncomputable section

open Filter
open scoped Topology

namespace ArrayChowla.Ladder

def triple (H : ℕ) : ℝ := Real.log (Real.log (Real.log (H:ℝ)))

/-- The threshold δ(H), with κ = c/100. -/
def threshold (c : ℝ) (H : ℕ) : ℝ := triple H ^ (-(c/100))

theorem triple_tendsto : Tendsto triple atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem threshold_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (threshold c) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : 0 < c/100)).comp triple_tendsto

theorem threshold_z (c : ℝ) {H : ℕ} (ht : 0 < triple H) :
    z (threshold c H) = triple H ^ c := by
  rw [z,threshold,Real.rpow_neg ht.le,one_div,inv_inv,
    ← Real.rpow_mul_natCast ht.le]
  congr 1
  norm_num

/-- A lower bound on the fourth logarithm of the next length. -/
theorem fourth_lower {H ℓ : ℕ} (hH : 0 < H) (hl : H ≤ (2*ℓ)^15)
    (h₁ : 120 ≤ Real.log (H:ℝ))
    (h₂ : 60 ≤ Real.log (Real.log (H:ℝ))) (h₃ : 2 ≤ triple H) :
    0 < triple (2^ℓ*H) ∧ triple H / 2 ≤ Real.log (triple (2^ℓ*H)) := by
  have hℓ : 0 < ℓ := by
    by_contra! he
    have hz : ℓ = 0 := by omega
    simp [hz] at hl
    omega
  have hlog : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have hnew : (ℓ:ℝ)/2 ≤ Real.log (↑(2^ℓ*H):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ℓ)]
  have hq : Real.log (H:ℝ) ≤ 15 * Real.log (2*(ℓ:ℝ)) := by
    have hs : (H:ℝ) ≤ (2*(ℓ:ℝ))^15 := by exact_mod_cast hl
    have := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at this
    simpa using this
  have h₄ : Real.log (H:ℝ) / 30 ≤ Real.log (Real.log (↑(2^ℓ*H):ℝ)) := by
    have hs := Real.log_le_log (by positivity) hnew
    have he : Real.log ((ℓ:ℝ)/2) = Real.log (2*(ℓ:ℝ)) - Real.log 4 := by
      rw [show (ℓ:ℝ)/2 = 2*ℓ / (4:ℝ) by ring,Real.log_div (by positivity) (by norm_num)]
    rw [he] at hs
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have h₅ : Real.log (Real.log (H:ℝ)) / 2 ≤ triple (2^ℓ*H) := by
    have hs := Real.log_le_log (by linarith) h₄
    rw [Real.log_div (by linarith) (by norm_num)] at hs
    unfold triple
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 30)]
  refine ⟨by linarith,?_⟩
  have hs := Real.log_le_log (by linarith) h₅
  rw [Real.log_div (by linarith) (by norm_num)] at hs
  change triple H - Real.log 2 ≤ _ at hs
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem threshold_spacing {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, H ≤ (2*ℓ)^15 →
      threshold c (2^ℓ*H) ≤ goal (threshold c H) := by
  have hsmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hc')).comp triple_tendsto).eventually
    (gt_mem_nhds (by positivity : 0 < c/100))
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hlog.eventually_ge_atTop 120,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 60,
    triple_tendsto.eventually_ge_atTop 2,hsmall] with H hH h₁ h₂ h₃ h₄
  intro ℓ hℓ
  obtain ⟨ht,hb⟩ := fourth_lower hH hℓ h₁ h₂ h₃
  have hp : 0 < triple H := by linarith
  change triple H ^ (-(1-c)) < c/100 at h₄
  have hz : triple H ^ c ≤ c/100 * triple H := by
    calc
      _ = triple H ^ (-(1-c)) * triple H := by
        rw [← Real.rpow_add_one hp.ne']
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄.le hp.le
  rw [goal,threshold_z c hp,threshold,Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

/-- The single threshold for every iteration, independent of the
number of subsequent steps. -/
structure Ready (c : ℝ) (H : ℕ) : Prop where
  small : Small (threshold c H)
  next : ∀ ℓ : ℕ, H ≤ (2*ℓ)^15 → threshold c (2^ℓ*H) ≤ goal (threshold c H)

theorem always_ready {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready c H := by
  filter_upwards [threshold_spacing hc hc',triple_tendsto.eventually_gt_atTop 0,
    (threshold_tendsto hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))]
      with H hn ht hs
  exact ⟨⟨Real.rpow_pos_of_pos ht _,hs.le⟩,hn⟩

theorem Ready.half {c : ℝ} {H ℓ : ℕ} (D : Ready c H) (hl : H ≤ (2*ℓ)^15) :
    threshold c (2^ℓ*H) ≤ threshold c H / 2 := by
  have h := D.next ℓ hl
  linarith [Small.goal_le_loss (threshold c H),D.small.loss_small,D.small.pos]

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Insertion
/-! # Inserting the two marks at the first length

Only the cardinalities and reciprocal masses enter the error bound.
No uniform asymptotic error in counting arithmetic progressions is needed.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {P Q : Finset ℕ} {N d : ℕ}

theorem count_multiples (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d = (↑(N/d):ℝ) := by
  let V := Finset.Icc 1 (N/d)
  have him : (Finset.Icc 1 N).filter (fun n => d ∣ n) = V.image (fun i => d*i) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hdn⟩
      refine ⟨n/d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdn) hd,
        Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hdn⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      rw [mul_comm]
      exact ⟨⟨Nat.mul_pos hl hd,(Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_left _ _⟩
  have hinj : Function.Injective (fun i : ℕ => d*i) :=
    fun _ _ h => Nat.mul_left_cancel hd h
  unfold multiples
  rw [← Finset.sum_filter,him,Finset.sum_image hinj.injOn]
  simp [V]

theorem count_le (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d ≤ (N:ℝ)/d := by
  rw [count_multiples N hd, le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

theorem count_ge (N : ℕ) (hd : 0 < d) :
    (N:ℝ)/d - 1 ≤ multiples (Finset.Icc 1 N) (fun _ => 1) d := by
  rw [count_multiples N hd, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  have h : N < N/d*d + d := Nat.lt_div_mul_add hd
  rw [add_mul,one_mul]
  exact_mod_cast h.le

theorem mark_sum_lower (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    (N:ℝ) - P.card / mass P ≤ ∑ n ∈ Finset.Icc 1 N, mark P n := by
  calc
    _ = (mass P)⁻¹ * ((N:ℝ)*mass P-P.card) := by field_simp
    _ = (mass P)⁻¹ * (∑ p ∈ P, ((N:ℝ)/p-1)) := by
      congr 1
      unfold mass
      rw [Finset.mul_sum,Finset.sum_sub_distrib]
      simp [div_eq_mul_inv]
    _ ≤ (mass P)⁻¹ * (∑ p ∈ P, multiples (Finset.Icc 1 N) (fun _ => 1) p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p h => count_ge N (hp p h).pos))
        (by positivity)
    _ = _ := by
      unfold multiples mark
      rw [Finset.sum_comm,Finset.mul_sum]

theorem mark_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (mark P n - 1)^2 ≤ ((N:ℝ)+2*P.card)/mass P := by
  have h := mark_sq_weighted (w := fun _ => 1) hp hm (Nat.cast_nonneg N)
    (fun p hp' => count_le N (hp p hp').pos)
    (fun p hp' q hq _ => count_le N (Nat.mul_pos (hp p hp').pos (hp q hq).pos))
  simp only [mul_one] at h
  have he (n : ℕ) : (mark P n - 1)^2 = mark P n ^ 2 - 2 * mark P n + 1 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hN : ∑ _ ∈ Finset.Icc 1 N, (1:ℝ) = N := by simp
  rw [hN,add_div,mul_div_assoc]
  linarith only [h,mark_sum_lower hp hm N]

variable {S : Finset ℕ} {X c : ℝ} {a : Word} {H : ℕ} {W : Waves}

/-- Harmonic mean-square deviation on the initial support. -/
theorem harmonic_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P)
    (hx : 0 < X) (hc : (P.card:ℝ) ≤ X)
    (hs : ∀ n ∈ S, X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2) :
    ∑ n ∈ S, (mark P n - 1)^2/(n:ℝ) ≤ 8/mass P := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X*2⌋₊ := by
    intro n hn
    have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp',Nat.le_floor (hs n hn).2⟩
  calc
    _ ≤ ∑ n ∈ S, (2/X) * (mark P n - 1)^2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
      rw [← mul_one_div,mul_comm (2/X)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hp' hx).mpr (by linarith [(hs n hn).1])) (sq_nonneg _)
    _ ≤ (2/X) * (((↑⌊X*2⌋₊:ℝ)+2*P.card)/mass P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
          (mark_variance hp hm _)) (by positivity)
    _ ≤ _ := by
      have hfloor := Nat.floor_le (by positivity : 0 ≤ X*2)
      field_simp
      rw [mul_comm X 2] at hfloor
      linarith

theorem weighted_error {u v : ℕ → ℝ} {M : ℝ} (hc : 0 < c)
    (hu : ∑ n ∈ S, u n ^ 2 / (n:ℝ) ≤ 6)
    (hv : ∑ n ∈ S, v n ^ 2 / (n:ℝ) ≤ 8/M)
    (hm : 0 < M) (hb : 1000 ≤ M*c^2) :
    ∑ n ∈ S, |u n| * |v n| / (n:ℝ) ≤ c/4 := by
  have hs : (∑ n ∈ S, |u n| * |v n| / (n:ℝ)) ^ 2 ≤
      (∑ n ∈ S, u n ^ 2 / (n:ℝ)) * ∑ n ∈ S, v n ^ 2 / (n:ℝ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun _ _ => by positivity) ?_
    intro n _
    rw [div_pow,mul_pow,sq_abs,sq_abs,div_mul_div_comm,sq (n:ℝ)]
  have h₁ := hs.trans (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
  have h₂ : 6 * (8/M) ≤ (c/4)^2 := by
    field_simp
    linarith
  nlinarith only [hc,h₁,h₂]

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

private theorem point_error (P Q : Finset ℕ) {n : ℕ} (hn : 0 < n) (ha : ‖a n‖ ≤ 1) :
    ‖plain n * conj (a n) / (n:ℂ) - fixed P Q n * conj (a n) / (n:ℂ)‖ ≤
      |mark P n - 1|/(n:ℝ) + |mark P n| * |mark Q n - 1|/(n:ℝ) := by
  have hL : ‖plain n‖ ≤ 1 := signalAt_bound _
  have he : plain n - fixed P Q n =
      -plain n * (((mark P n - 1 + mark P n * (mark Q n - 1)):ℝ):ℂ) := by
    unfold plain fixed
    push_cast
    ring
  rw [← sub_div,← sub_mul,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast,
    he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg _)) ha).trans ?_
  refine (mul_le_of_le_one_left (abs_nonneg _) hL).trans ?_
  simpa only [abs_mul] using abs_add_le (mark P n - 1) (mark P n * (mark Q n - 1))

/-- Quantitative cost of inserting both fixed marks. -/
theorem insertion_error (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hs : InWindow X 1 a) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖ip plain a - ip (fixed P Q) a‖ ≤ c/2 := by
  classical
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  have hr (n : ℕ) (h : n ∈ T) : X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2 := by
    simpa using hs n ((ht n).mp h)
  have hw : Window T 4 := by
    constructor
    · intro n h
      have : 0 < (n:ℝ) := by linarith [(hr n h).1]
      exact_mod_cast this
    · intro n h m h'
      have : (n:ℝ) ≤ 4*m := by linarith [(hr n h).2,(hr m h').1]
      exact_mod_cast this
  have fip (f : Word) : ip f a = ∑ n ∈ T, f n * conj (a n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by by_contra h; exact hn ((ht n).mpr h)
    simp [hz]
  have hpm : 0 < mass P := by linarith
  have hqm : 0 < mass Q := by linarith
  have hfirst : ∑ n ∈ T, |mark P n - 1|/(n:ℝ) ≤ c/4 := by
    have hu : ∑ n ∈ T, (1:ℝ)^2 / (n:ℝ) ≤ 6 := by
      have hh := hw.harmonic
      norm_num at hh
      simpa only [one_pow] using
        ((show ∑ n ∈ T, 1/(n:ℝ) ≤ 4 by simpa using hh).trans (show (4:ℝ) ≤ 6 by norm_num))
    simpa using weighted_error (u := fun _ => 1) (v := fun n => mark P n - 1) hc hu
      (harmonic_variance hp hpm hx hp' hr) hpm h₁
  have hsecond : ∑ n ∈ T, |mark P n| * |mark Q n - 1|/(n:ℝ) ≤ c/4 := by
    have hu := hw.mark_sq_le hp hm
    norm_num at hu
    exact weighted_error (u := mark P) (v := fun n => mark Q n - 1) hc hu
      (harmonic_variance hq hqm hx hq' hr) hqm h₂
  rw [fip,fip,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n h =>
    point_error P Q (hw.positive n h) (ha n)).trans
      (by rw [Finset.sum_add_distrib]; linarith))

/-- Transfer of a positive initial supremum. No maximizer is required. -/
theorem insert_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hH : 0 < H) (hstart : c ≤ best W plain X H 1) :
    c/2 ≤ best W (fixed P Q) X H 1 := by
  have ht : best W plain X H 1 ≤ best W (fixed P Q) X H 1 + c/2 := by
    apply best_le
    intro a ha hk
    have hb := insertion_error hp hq hm hn hx hp' hq' hc h₁ h₂ ha (hk.bound hH)
    have hr := (Complex.re_le_norm _).trans hb
    rw [Complex.sub_re] at hr
    linarith [ip_le_best (f := fixed P Q) hH ha hk]
  linarith

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Route
/-! # Selecting the integer block lengths

In the backward construction we take the integer target
(log₂ T rounded down)^15. The actual aligned lengths, constructed
forwards, lie in the upper half of each target interval.
-/

noncomputable section
noncomputable section

open Filter

namespace ArrayChowla.Ladder

/-- Integer spacing inequalities for an actual change H → 2^ℓ H. -/
structure Gap (H ℓ : ℕ) : Prop where
  lower : H ≤ (2*ℓ)^15
  upper : ℓ^15 ≤ 2*H

theorem Gap.bounds {H ℓ : ℕ} (g : Gap H ℓ) :
    (H:ℝ)^(1/15:ℝ)/2 ≤ ℓ ∧ (ℓ:ℝ) ≤ 3*(H:ℝ)^(1/15:ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^15)^(1/15:ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  constructor
  · have hh : (H:ℝ) ≤ (2*(ℓ:ℝ))^15 := by exact_mod_cast g.lower
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity)] at hle
    linarith
  · have hh : (ℓ:ℝ)^15 ≤ 2*(H:ℝ) := by exact_mod_cast g.upper
    have hle := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity),Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)] at hle
    have ht : (2:ℝ)^(1/15:ℝ) ≤ 3 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/15:ℝ) ≤ 1)) ?_
      norm_num
    exact hle.trans (mul_le_mul_of_nonneg_right ht (by positivity))

inductive Route (H₀ : ℕ) : ℕ → Prop
  | start : Route H₀ H₀
  | extend {H ℓ : ℕ} (before : Route H₀ H) (gap : Gap H ℓ) : Route H₀ (2^ℓ*H)

theorem Route.mono {H₀ H : ℕ} (r : Route H₀ H) : H₀ ≤ H := by
  induction r with
  | start => exact le_rfl
  | extend r g ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem large_log_power :
    ∀ᶠ q : ℕ in atTop, 4*q^30 ≤ 2^q := by
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 30
    (by norm_num : (1:ℝ) < 2)).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ho] with q h
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) 30),
    abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)] at h
  have hh : (4:ℝ)*q^30 ≤ 2^q := by linarith
  exact_mod_cast hh

private theorem last_step {q H T : ℕ} (hq : q = Nat.log 2 T)
    (hT : 0 < T) (hH : 0 < H)
    (hsmall : 4*q^30 ≤ 2^q) (hh : H ≤ q^15) (hh' : q^15 < 2*H) :
    ∃ ℓ : ℕ, Gap H ℓ ∧ 2^ℓ*H ≤ T ∧ T < 2*(2^ℓ*H) := by
  have hp : 2^q ≤ T := by rw [hq]; exact Nat.pow_log_le_self 2 hT.ne'
  have hm : 4*H^2 ≤ T := by
    have hq' : H^2 ≤ q^30 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hh 2
    exact (Nat.mul_le_mul_left 4 hq').trans (hsmall.trans hp)
  have hle : H ≤ T := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) H]
  let ℓ := Nat.log 2 (T/H)
  have hpos := Nat.div_pos hle hH
  have hu : 2^ℓ * H ≤ T :=
    (Nat.le_div_iff_mul_le hH).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hl : T < 2 * (2^ℓ * H) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T/H)
    convert (Nat.div_lt_iff_lt_mul hH).mp ht using 1
    dsimp [ℓ]
    ring
  have hℓ : ℓ ≤ q := by
    rw [hq]
    exact Nat.log_mono_right (Nat.div_le_self T H)
  have hqℓ : q < 2*ℓ := by
    have hpow : T < 2^(2*ℓ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le T)
      calc
        _ = T^2 := by ring
        _ < (2*(2^ℓ*H))^2 := Nat.pow_lt_pow_left hl (by decide)
        _ = 2^(2*ℓ) * (4*H^2) := by rw [mul_comm 2 ℓ,pow_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    rw [hq]
    exact Nat.log_lt_of_lt_pow hT.ne' hpow
  exact ⟨ℓ,⟨hh.trans (Nat.pow_le_pow_left hqℓ.le 15),
    (Nat.pow_le_pow_left hℓ 15).trans hh'.le⟩,hu,hl⟩

/-- Every sufficiently large target admits an actual finite sequence
starting below the original input length. The lower cutoff A is arbitrary
and stays independent of the number of steps. -/
theorem route_to_target {A h : ℕ} (ha : 1 ≤ A) (hh : 2^A ≤ h)
    (hg : ∀ q ≥ A, 4*q^30 ≤ 2^q) (T : ℕ) (ht : A ≤ T) :
    ∃ H₀ H : ℕ, A ≤ H₀ ∧ H₀ ≤ h ∧ Route H₀ H ∧ H ≤ T ∧ T < 2*H := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hle : T ≤ h
    · exact ⟨T,T,ht,hle,.start,le_rfl,by omega⟩
    let q := Nat.log 2 T
    have hq : A ≤ q := Nat.le_log_of_pow_le (by decide) (hh.trans (by omega))
    have hq' : 0 < q := by omega
    have hsmall := hg q hq
    have hT : 0 < T := by omega
    have ht' : A ≤ q^15 := hq.trans (Nat.le_self_pow (by decide) _)
    have hprev : q^15 < T := by
      have hp : 2^q ≤ T := Nat.pow_log_le_self 2 hT.ne'
      have hval : q^15 ≤ q^30 := Nat.pow_le_pow_right hq' (by decide)
      omega
    obtain ⟨H₀,H,h₁,h₂,r,h₃,h₄⟩ := ih _ hprev ht'
    have hH := ha.trans (h₁.trans r.mono)
    obtain ⟨ℓ,g,hu,hl⟩ := last_step rfl hT hH hsmall h₃ h₄
    exact ⟨H₀,2^ℓ*H,h₁,h₂,.extend r g,hu,hl⟩

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Step
/-! # One change of length by descending the harmonic energy -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {a b c f : Word} {P Q : Finset ℕ} {X X' Y ξ δ k s r ε : ℝ}
variable {h h' N : ℕ}

/-- The operator used to lower from an upper block can also be applied
to a lower test, with one more decrease of the center. -/
theorem pre_lower {rowTag : ℕ} [σ₀ : Signal rowTag] (H : Edge P X Y h N ξ) (ha : InWindow X r a) :
    ∃ y : ℝ, 0 < y ∧ InWindow y (r+ξ) (U P a) := by
  have hx := H.center_pos
  have hy : 0 < Y := by
    obtain ⟨p,hp⟩ := H.nonempty
    have hp' := (H.prime p hp).pos
    have hmul := lt_of_lt_of_le (by positivity : 0 < (p:ℝ)*X) (H.range p hp).2
    exact pos_of_mul_pos_left hmul (by positivity)
  refine ⟨X*(X/Y),by positivity,ha.lower H.prime ?_ (by positivity) H.width⟩
  intro p hp
  obtain ⟨hl,hu⟩ := H.range p hp
  constructor
  · calc
      X = Y * (X/Y) := by field_simp
      _ ≤ (p:ℝ)*X * (X/Y) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · calc
      _ = (p:ℝ) * X * (X/Y) := by ring
      _ ≤ Y * (2:ℝ)^ξ * (X/Y) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp

theorem ip_sub (f : Word) (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) :
    ip f (a-b) = ip f a - ip f b := by
  unfold ip
  rw [← (ip_summable f ha).tsum_sub (ip_summable f hb)]
  refine tsum_congr fun n => ?_
  simp [mul_sub,sub_div]

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- The analytic assumptions at one pair of lower lengths. The common
upper length N and center Y are explicit. -/
structure Inputs (W : Waves) (f : Word) (P Q : Finset ℕ)
    (X X' Y : ℝ) (h h' N : ℕ) (δ ε : ℝ) : Prop where
  first : Edge P X Y h N (width δ)
  second : Edge Q X' Y h' N (width δ)
  separate : Disjoint P Q
  sign₁ : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n
  sign₂ : ∀ p ∈ Q, ∀ n, f (p*n) = rot p * f n
  small : Small δ
  h_pos : 0 < h
  h'_pos : 0 < h'
  ε_le : ε ≤ goal δ
  norm : ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ/24
  remove : Removes W f P X h ε
  cross₁ : Removes W f Q X h ε
  cross₂ : Removes W f P X' h' ε
  raise : Raised W P X Y h N (width δ) (z δ)

/-- The uniform harmonic bound supplies the localized hypothesis
with room for the small additive error. -/
theorem NormBound.local {f : Word} (hf : NormBound f) (hd : 0 < δ)
    (W : Waves) (P : Finset ℕ) (X : ℝ) (h : ℕ) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ/24 := by
  intro a k _ _ _ _ ha
  exact ((Complex.re_le_norm _).trans (hf.le_ten ha)).trans (le_add_of_nonneg_right (by positivity))

theorem energy_drop (hd : Small δ) (ha : HasFiniteSupport a)
    (hc : HasFiniteSupport (U P c))
    (hv : δ/30 ≤ size (U P a))
    (he : |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ goal δ) :
    size (a - U P c) ^ 2 ≤ size a ^ 2 - δ^2 / 1000 := by
  have h₁ := (abs_le.mp (cross_diff_le a hc (size (U P a)^2))).1
  have h₂ : 0 ≤ ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ := norm_nonneg _
  have h₃ := le_max_right 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₄ := le_max_left 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₅ := abs_nonneg (size c ^ 2 - size (U P a) ^ 2)
  have h₆ := pow_le_pow_left₀ (div_nonneg hd.pos.le (by norm_num)) hv 2
  have hsub := size_sub ha hc 1
  rw [one_smul] at hsub
  linarith only [hsub,h₁,h₂,h₃,h₄,h₅,h₆,he,hd.goal_drop]

namespace Inputs

variable (D : Inputs W f P Q X X' Y h h' N δ ε)
include D

theorem lower_norm (hr : r ≤ 5/2) (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (ha : InWindow X r a) (hc : W.Aligned h k a) (hg : δ/2 ≤ (ip f a).re) :
    δ/30 ≤ size (U P a) := by
  have hx := D.first.center_pos
  have hb := D.remove hk (ha.mono hx (show r ≤ 4 by linarith)) hc
  rw [ip_mark_diff P ha.finite,ip_mark D.first.prime ha.finite D.sign₁] at hb
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.sub_re] at h₁
  have h₂ : k*ε ≤ δ/12 := by
    calc
      _ ≤ k * goal δ := mul_le_mul_of_nonneg_left D.ε_le (by linarith)
      _ ≤ δ/12 := by
        linarith only [(D.small.budget_cost hk').trans D.small.loss_small,D.small.pos]
  obtain ⟨y,hy,hy'⟩ := pre_lower D.first ha
  have hr' : r + width δ ≤ 4 := by linarith [D.small.width_one]
  have hs : Supported (U P a) 256 := by
    simpa using (hy'.mono hy hr').supported hy (m := 16) (by norm_num)
  have h₃ := D.norm hk hk' (ha.mono hx (by linarith)) hc hs
  linarith [D.small.pos]

theorem new_pair (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (hr : r + 3*width δ ≤ target s δ) (hs : s ≤ 2)
    (hc : InWindow Y (r + 2*width δ) c) (hc' : W.Aligned N (2*k) c)
    (hfail : best W f X' h' (target s δ) < goal δ) :
    (ip f (U P c)).re ≤ loss δ := by
  obtain ⟨hb,hb'⟩ := D.second.lower hc hc'
  have hle : r + 2*width δ + width δ ≤ target s δ := by linarith
  have h₁ := matching D.first D.second D.separate D.sign₁ D.sign₂ D.cross₁ D.cross₂
    (hle.trans ((D.small.target_le hs).trans (by norm_num))) (by linarith : 1 ≤ 2*k) hc hc'
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re] at h₂
  have h₃ := (ip_le_cost_mul_best (f := f) D.h'_pos
    (hb.mono D.second.center_pos hle) hb').trans
    (mul_le_mul_of_nonneg_left hfail.le (by linarith))
  have h₄ := mul_le_mul_of_nonneg_left D.ε_le (by linarith : 0 ≤ 6*(2*k))
  linarith only [h₂,h₃,h₄,D.small.budget_cost hk']

/-- Under failure at the next length, every iterate remains an admissible
test at the current length while its squared norm decreases. -/
theorem iterate (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : δ ≤ best W f X h s)
    (hfail : best W f X' h' (target s δ) < goal δ)
    (i : ℕ) (hi : i ≤ steps δ) :
    ∃ a : Word, InWindow X (radius s δ i) a ∧ W.Aligned h (cost i) a ∧
      3*δ/4 - i*loss δ ≤ (ip f a).re ∧ size a ^ 2 ≤ 5 - i*(δ^2/1000) := by
  induction i with
  | zero =>
    obtain ⟨a,ha,hk,hg⟩ := exists_gt_of_lt_best
      (lt_of_lt_of_le (show 3*δ/4 < δ by linarith [D.small.pos]) hstart)
    have hv := size_sq_le_five
      ((ha.mono D.first.center_pos hs').supported16 D.first.center_pos) (hk.bound D.h_pos)
    exact ⟨a,by simpa [radius] using ha,by simpa [cost] using hk,
      by simpa using hg.le,by simpa using hv⟩
  | succ i ih =>
    have hi' : i ≤ steps δ := by omega
    obtain ⟨a,ha,hk,hg,hv⟩ := ih hi'
    have h₀ := cost_one i
    have h₁ := D.small.cost_le hi'
    have h₂ := hs.trans (radius_lower s δ i)
    have h₃ := (D.small.radius_le hi' s).trans (D.small.target_le hs')
    have h₄ := D.lower_norm h₃ h₀ h₁ ha hk (by linarith [D.small.total_loss hi'])
    obtain ⟨c,hc,hkc,he⟩ := D.raise h₂ (h₃.trans (by norm_num)) h₀ h₁ ha hk (_σ := σ₀)
    obtain ⟨hb,hkb⟩ := D.first.lower hc hkc
    have hr := D.small.radius_le hi s
    rw [radius_succ] at hr
    have hp := D.new_pair h₀ h₁ hr hs' hc hkc hfail
    have hn := energy_drop D.small ha.finite hb.finite h₄ he
    refine ⟨a - U P c, ?_, ?_, ?_, ?_⟩
    · rw [radius_succ]
      exact (ha.mono D.first.center_pos (by linarith [width_nonneg δ])).sub
        (hb.mono D.first.center_pos (by linarith))
    · rw [cost_succ]
      exact (hk.sub hkb).mono (by linarith)
    · rw [ip_sub f ha.finite hb.finite, Complex.sub_re,Nat.cast_succ]
      linarith
    · rw [Nat.cast_succ]
      linarith

/-- The gain at the new length. This uses only three mark-removal
bounds, one raising estimate, and the sign and norm assumptions. -/
theorem change (hs : 1 ≤ s) (hs' : s ≤ 2) (hstart : δ ≤ best W f X h s) :
    goal δ ≤ best W f X' h' (target s δ) := by
  by_contra! hfail
  obtain ⟨a,_,_,_,hv⟩ := D.iterate hs hs' hstart hfail (steps δ) le_rfl
  linarith [sq_nonneg (size a),D.small.steps_large]

end Inputs
end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Index
/-! # The powers of two for a simultaneous pair of bands -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def Index (H k : ℕ) : Prop :=
  (H:ℝ)^(29/400:ℝ) ≤ k ∧ (k:ℝ) ≤ (H:ℝ)^(19/240:ℝ)

def fence (H : ℕ) : ℝ := (H:ℝ)^(19/240:ℝ)+1

/-- Prime bands with half-open endpoints. -/
structure Narrow (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  range : ∀ p ∈ P, (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ

variable {H k ℓ T : ℕ} {X Y ξ : ℝ} {P Q : Finset ℕ}

theorem Narrow.edge (hp : Narrow P k ξ) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P X ((2:ℝ)^k*X) H (2^k*H) ξ := by
  refine Edge.of_band (B := 2^k) hp.prime hp.nonempty hx hh (by positivity)
    (by push_cast; rfl) rfl hξ hξ' ?_
  intro p hm
  push_cast
  exact ⟨(hp.range p hm).1,(hp.range p hm).2.le⟩

theorem Narrow.shifted_edge (hp : Narrow P (k-ℓ) ξ) (hl : ℓ ≤ k) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P ((2:ℝ)^ℓ*X) ((2:ℝ)^k*X) (2^ℓ*H) (2^k*H) ξ := by
  have h := hp.edge (X := (2:ℝ)^ℓ*X) (H := 2^ℓ*H) (by positivity) (by positivity) hξ hξ'
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl,← mul_assoc,← pow_add,
    Nat.sub_add_cancel hl] at h
  exact h

theorem Narrow.upper (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    (p:ℝ) < 2^(k+1) := by
  rw [pow_succ]
  refine (hp.range _ hm).2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ

theorem Narrow.disjoint (hp : Narrow P k ξ) (hq : Narrow Q (k-ℓ) ξ)
    (hl : ℓ ≤ k) (hl' : 0 < ℓ) (hξ : ξ ≤ 1) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k-ℓ+1 ≤ k)
  exact (hq.upper hξ h₂).not_ge (hh.trans (hp.range p h₁).1)

theorem Narrow.log_lt (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    Real.log p < (k:ℝ)+1 := by
  have hp' := (hp.prime p hm).pos
  have h := Real.log_lt_log (by positivity) (hp.upper hξ hm)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  exact h.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem Index.fence_bound (hi : Index H k) (ht : H ≤ T) :
    (k:ℝ)+1 ≤ fence T := by
  exact add_le_add_left (hi.2.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast ht : (H:ℝ) ≤ T) (by norm_num))) 1

theorem Index.log_upper (hi : Index H k) (hh : 0 < H) :
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) := by
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
    (hi.2.trans <| Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by norm_num))

/-- Sufficiently large H separates the two bands and puts the first
dyadic endpoint in the interval of §A.5. -/
theorem index_eventually :
    ∀ᶠ H : ℕ in atTop, ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
      ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 29/400 - 1/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hs.eventually_gt_atTop 3] with H hh h
  intro k ℓ hi g
  change 3 < (H:ℝ)^(29/400 - 1/15:ℝ) at h
  have hlarge : 3*(H:ℝ)^(1/15:ℝ) < (k:ℝ) := by
    apply lt_of_lt_of_le _ hi.1
    have hb := mul_lt_mul_of_pos_right h (by positivity : 0 < (H:ℝ)^(1/15:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at hb
    exact hb
  constructor
  · exact_mod_cast (g.bounds.2.trans_lt hlarge)
  · have hlog : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh : (1:ℝ) ≤ H)
      (by norm_num : (1/20:ℝ) ≤ 1/15)
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

/-- The small dyadic bands lie below every fixed positive power of
log X when the target length is at most 2R^12, R = log log X. -/
theorem fence_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ T : ℕ, (T:ℝ) ≤ 2*R^12 → fence T < a*R := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
    (gt_mem_nhds (by positivity : 0 < a/3))
  filter_upwards [ht,eventually_ge_atTop 1] with R hR hpos
  intro T hT
  have hp : 0 < R := by linarith
  have h₁ : (T:ℝ)^(19/240:ℝ) ≤ 2*R^(19/20:ℝ) := by
    refine le_trans (Real.rpow_le_rpow (by positivity) hT (by norm_num : (0:ℝ) ≤ 19/240)) ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hp.le]
    have he : ((12:ℕ):ℝ) * (19/240:ℝ) = 19/20 := by norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (19/240:ℝ) ≤ 1)
  have h₂ : R^(19/20:ℝ) < a/3 * R := by
    have hb := mul_lt_mul_of_pos_right hR hp
    rw [← Real.rpow_add_one hp.ne',show -(1/20:ℝ)+1 = 19/20 by norm_num] at hb
    exact hb
  have h₃ := Real.one_le_rpow hpos (by norm_num : (0:ℝ) ≤ 19/20)
  unfold fence
  linarith

end ArrayChowla.Ladder
end
end
