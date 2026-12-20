import Mathlib.Data.Finset.Max
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack009
import Conjectures.BenGreen.BinaryStepCount.Pack022

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/VotingConsistency.lean
section
open scoped BigOperators
namespace Green17
namespace VotingConsistency
open VotingBessel
variable {A I L : Type*} [Fintype A] [Fintype I] [DecidableEq I]

 
theorem loss_le_of_few_bad (m loss : I → ℝ) (p M H K : ℝ)
    (hp : 0 < p) (hm : ∀ i, 0 ≤ m i) (hl : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hM : 0 ≤ M) (hH : ∑ i, m i * loss i ≤ H)
    (hbad : ((Finset.univ.filter fun i => m i < p).card : ℝ) ≤ K) :
    (∑ i, loss i) ≤ H / p + K * M := by
  classical
  let J := Finset.univ.filter (fun i => m i < p)
  have hj : ∑ i ∈ J, loss i ≤ K * M := calc
    _ ≤ ∑ _i ∈ J, M := Finset.sum_le_sum fun i _ => (hl i).2
    _ = (J.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad hM
  have hg : p * (∑ i ∈ Finset.univ \ J, loss i) ≤ H := calc
    _ = ∑ i ∈ Finset.univ \ J, p * loss i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.univ \ J, m i * loss i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : ¬ m i < p := by simpa [J] using (Finset.mem_sdiff.mp hi).2
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hi') (hl i).1
    _ ≤ ∑ i, m i * loss i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hm i) (hl i).1)
    _ ≤ _ := hH
  have hg' := (le_div_iff₀ hp).2 (by simpa only [mul_comm p] using hg)
  have hj' := Finset.sum_sdiff (f := loss) (J.subset_univ)
  linarith

omit [DecidableEq I] in

 
theorem weighted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hd : 0 < avg w (indicator E))
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (H : ℝ)
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, condMean w b E i * distSq (ref i) (vote i)) ≤ 4 * H := by
  let d := avg w (indicator E)
  let cost (v : I → L) (i : I) := avg w (fun a => indicator E a * bit b i a *
      distSq (v i) (label i a))
  have hlocal (i : I) : d * (condMean w b E i * distSq (ref i) (vote i)) ≤
      4 * cost ref i := by
    have hE (a : A) : 0 ≤ indicator E a * bit b i a :=
      mul_nonneg (by by_cases h : E a <;> simp [indicator, h])
        (by cases h : b i a <;> simp [bit, h])
    have hcmp := avg_mono w
      (fun a => indicator E a * bit b i a * distSq (ref i) (vote i))
      (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a))))
      hw (fun a => mul_le_mul_of_nonneg_left (htri _ _ _) (hE a))
    have hR : avg w (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a)))) =
        2 * (cost ref i + cost vote i) := by
      rw [← avg_add, ← avg_const_mul]
      apply avg_congr
      intro a
      ring
    rw [avg_mul_const, hR] at hcmp
    have heq : d * (condMean w b E i * distSq (ref i) (vote i)) =
        avg w (fun a => indicator E a * bit b i a) * distSq (ref i) (vote i) := by
      unfold condMean
      change d * ((_ / d) * _) = _
      field_simp [show d ≠ 0 from hd.ne']
    rw [heq]
    linarith [hopt i]
  apply le_of_mul_le_mul_left _ hd
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, 4 * cost ref i := Finset.sum_le_sum fun i _ => hlocal i
    _ = 4 * (∑ i, cost ref i) := (Finset.mul_sum ..).symm
    _ ≤ 4 * (d * H) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = d * (4 * H) := by ring

 
theorem vote_loss_of_conditional_consistency (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ i, 0 ≤ distSq (ref i) (vote i) ∧ distSq (ref i) (vote i) ≤ M)
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, distSq (ref i) (vote i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    apply avg_nonneg _ _ hw
    intro a
    apply mul_nonneg
    · by_cases h : E a <;> simp [indicator,h]
    · cases h : b i a <;> simp [bit,h]
  exact loss_le_of_few_bad (fun i => condMean w b E i)
    (fun i => distSq (ref i) (vote i)) (p₀ / 2) M (4 * H) _
    (by positivity) hcond hbounded hM
    (weighted_vote_loss w b E label ref vote distSq hw hd htri hopt H hH)
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)

end VotingConsistency
end Green17
end

-- Green17/FiniteVote.lean
section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel
variable {A I L : Type*} [Fintype A] [Nonempty A]

noncomputable def localCost (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (i : I) (a : A) : ℝ :=
  avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x))

theorem exists_vote_source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) :
    ∃ a, ∀ x, localCost w b E F d i a ≤ localCost w b E F d i x := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (localCost w b E F d i)
    Finset.univ_nonempty
  exact ⟨a,fun x => ha x (Finset.mem_univ _)⟩

noncomputable def source (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : A :=
  Classical.choose (exists_vote_source w b E F d i)

noncomputable def vote (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) : L :=
  F i (source w b E F d i)

theorem vote_optimal (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ) (i : I) (a : A) :
    avg w (fun x => indicator E x * bit b i x * d (vote w b E F d i) (F i x)) ≤
      avg w (fun x => indicator E x * bit b i x * d (F i a) (F i x)) :=
  Classical.choose_spec (exists_vote_source w b E F d i) a

theorem vote_preserves (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (Q : I → L → Prop) (h : ∀ i a, Q i (F i a)) (i : I) :
    Q i (vote w b E F d i) := h i _

end FiniteVote
end Green17
end

-- Green17/RestrictedVoteLoss.lean
section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel VotingConsistency
variable {A I L : Type*} [Fintype A] [Nonempty A] [Fintype I]

omit [Fintype I] in
theorem restricted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (a : A) (S : Finset I) (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (htri : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ avg w (indicator E) * H) :
    (∑ i ∈ S, d (F i a) (vote w b E F d i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  let J := ↥S
  let b' (i : J) := b i
  let F' (i : J) := F i
  let ref (i : J) := F i a
  let v (i : J) := vote w b E F d i
  let p' (i : J) := p i
  have hHT : (∑ i : J, avg w (fun x => indicator E x * bit b' i x * d (ref i) (F' i x)))
      ≤ avg w (indicator E) * H := by
    apply le_trans _ hH
    rw [← avg_sum]
    apply le_of_eq
    apply avg_congr
    intro x
    rw [Finset.mul_sum]
    simp only [mul_assoc,b',ref,F']
    exact Finset.sum_coe_sort S (fun i => indicator E x * (bit b i x * d (F i a) (F i x)))
  have hh := vote_loss_of_conditional_consistency w b' E F' ref v d p' p₀ M H
    hw hw₁ hd (fun i => hp i) hp₀ (fun i => hlow i) (fun i => hmean i)
    (fun i j hij => hind i j (fun h => hij (Subtype.ext h))) hM
    (fun i => hbounded _ _) htri (fun i => vote_optimal w b E F d i a) hHT
  change (∑ i : J, d (F i a) (vote w b E F d i)) ≤ _ at hh
  rwa [Finset.sum_coe_sort S (fun i => d (F i a) (vote w b E F d i))] at hh

omit [Nonempty A] in

 
theorem total_loss_from_conditional_observation (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (loss p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hloss : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hH : avg w (fun x => indicator E x * ∑ i, bit b i x * loss i)
      ≤ avg w (indicator E) * H) :
    (∑ i, loss i) ≤ H / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    exact avg_nonneg w _ hw (fun x => mul_nonneg
      (by by_cases he : E x <;> simp [indicator,he])
      (by cases hb : b i x <;> simp [bit,hb]))
  have H' : (∑ i, condMean w b E i * loss i) ≤ H := by
    apply le_of_mul_le_mul_left _ hd
    rw [Finset.mul_sum]
    have hE : (∑ i, avg w (indicator E) * (condMean w b E i * loss i)) =
        avg w (fun x => indicator E x * ∑ i, bit b i x * loss i) := by
      simp only [Finset.mul_sum]
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold condMean
      have e : avg w (fun x => indicator E x * (bit b i x * loss i)) =
          avg w (fun x => indicator E x * bit b i x) * loss i := by
        rw [← avg_mul_const]
        apply avg_congr
        intro x
        ring
      rw [e]
      field_simp [hd.ne']
    exact hE.trans_le hH
  exact loss_le_of_few_bad (fun i => condMean w b E i) loss _ M H _
    (by positivity) hcond hloss hM H'
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)

end FiniteVote
end Green17
end

-- Green17/VoteMismatchGeometry.lean
section
open scoped BigOperators
namespace Green17
namespace VoteMismatchGeometry
open Classical
variable {X I L : Type*} [Fintype I]

noncomputable def observedLoss (b : I → X → Bool) (d : L → L → ℝ)
    (f g : I → L) (a c : X) : ℝ :=
  ∑ i, if b i a = true ∧ b i c = true then d (f i) (g i) else 0

noncomputable def mismatch (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (a c : X) : ℝ :=
  observedLoss b d (fun i => F i a) (fun i => F i c) a c

theorem mismatch_nonneg (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, 0 ≤ d x y) (a c : X) : 0 ≤ mismatch b F d a c := by
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [hd]

theorem mismatch_symm (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (hd : ∀ x y, d x y = d y x) (a c : X) :
    mismatch b F d a c = mismatch b F d c a := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [and_comm (a := b i a = true),hd (F i a) (F i c)]

theorem observedLoss_two_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true
      then d (F i a) (F i e) else 0) ≤
      2 * (mismatch b F d a c + mismatch b F d c e) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> simp [ha,hc,he,h0]
  simpa only [hs (F i e) (F i c)] using ht (F i a) (F i c) (F i e)

theorem observedLoss_three_path (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (h0 : ∀ x y, 0 ≤ d x y)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) (a c e s : X) :
    (∑ i, if b i a = true ∧ b i c = true ∧ b i e = true ∧ b i s = true
      then d (F i a) (F i s) else 0) ≤
      4 * (mismatch b F d a c + mismatch b F d c e + mismatch b F d e s) := by
  simp only [mismatch, observedLoss, ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;>
    by_cases he : b i e = true <;> by_cases hss : b i s = true <;>
    simp [ha,hc,he,hss,h0,add_nonneg]
  have h1 := ht (F i a) (F i c) (F i s)
  have h2 := ht (F i s) (F i e) (F i c)
  rw [hs (F i s) (F i e)] at h2
  linarith [h0 (F i a) (F i c)]

end VoteMismatchGeometry
end Green17
end

-- Green17/VertexVoteError.lean
section
open scoped BigOperators
namespace Green17
namespace VertexVoteError
open Classical VotingBessel FiniteVote VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Nonempty X] [Fintype I]

noncomputable def maskedVoteError (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :=
  observedLoss b d (fun i => F i a) (vote w b E F d) a a

omit [Fintype X] [Nonempty X] in
theorem reveal_match (b : I → X → Bool) (F : I → X → L) (d : L → L → ℝ) (a c : X) :
    (∑ i ∈ Finset.univ.filter (fun i => b i a = true), bit b i c * d (F i a) (F i c)) =
      mismatch b F d a c := by
  unfold mismatch observedLoss
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i a <;> cases hc : b i c <;> simp [bit,hc]

theorem maskedVoteError_eq (w : X → ℝ) (b : I → X → Bool)
    (E : X → Prop) (F : I → X → L) (d : L → L → ℝ) (a : X) :
    maskedVoteError w b E F d a =
      ∑ i ∈ Finset.univ.filter (fun i => b i a = true), d (F i a) (vote w b E F d i) := by
  unfold maskedVoteError observedLoss
  simp only [and_self,Finset.sum_filter]

theorem vote_error_le_scaled
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p : I → ℝ) (p₀ M : ℝ) (a : X) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E)) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hm : ∀ i, avg w (bit b i) = p i)
    (hi : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let deg := avg w (indicator E)
    let C := avg w (fun x => indicator E x * mismatch b F d a x)
    maskedVoteError w b E F d a ≤ (8*C + 4*M) / (p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let C := avg w (fun x => indicator E x * mismatch b F d a x)
  let S := Finset.univ.filter (fun i => b i a = true)
  have hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ deg * (C / deg) := by
    simp only [S,reveal_match]
    change C ≤ deg * (C / deg)
    field_simp [show deg ≠ 0 from hd.ne']
    rfl
  rw [maskedVoteError_eq]
  apply (restricted_vote_loss w b E F d a S p p₀ M (C/deg)
    hw hw₁ hd hp hp₀ hlow hm hi hM hb ht hH).trans
  change (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M ≤
    (8*C + 4*M) / (p₀*deg)
  have hpd : 0 < p₀ * deg := mul_pos hp₀ hd
  have hident : (4 * (C/deg)) / (p₀ / 2) + (4 * (1 / deg - 1) / p₀) * M =
      (8*C + 4*M)/(p₀*deg) - 4*M/p₀ := by
    field_simp [hp₀.ne', show deg ≠ 0 from hd.ne']
    ring
  rw [hident]
  exact sub_le_self _ (by positivity)

theorem average_vote_error_le
    (w : X → ℝ) (b : I → X → Bool) (E : X → Prop) (F : I → X → L) (d : L → L → ℝ)
    (p₀ M : ℝ) (hw : ∀ x, 0 ≤ w x) (_hd : 0 < avg w (indicator E))
    (_hp₀ : 0 < p₀)
    (hpoint : ∀ a, maskedVoteError w b E F d a ≤
      (8 * avg w (fun x => indicator E x * mismatch b F d a x) + 4*M) /
        (p₀ * avg w (indicator E))) :
    let deg := avg w (indicator E)
    let U := avg w (fun a => indicator E a * avg w (fun x => indicator E x * mismatch b F d a x))
    avg w (fun a => indicator E a * maskedVoteError w b E F d a) ≤
      (8*U+4*M*deg)/(p₀*deg) := by
  dsimp only
  let deg := avg w (indicator E)
  let den := p₀*deg
  let f (a : X) := avg w (fun x => indicator E x * mismatch b F d a x)
  refine (avg_mono w _ _ hw (fun a => mul_le_mul_of_nonneg_left (hpoint a) ?_)).trans_eq ?_
  · by_cases ha : E a <;> simp [indicator,ha]
  · change avg w (fun a => indicator E a * ((8*f a+4*M)/den)) =
      (8 * avg w (fun a => indicator E a * f a) + 4*M*deg) / den
    calc
      _ = avg w (fun a => (8*(indicator E a*f a)+4*M*indicator E a)*den⁻¹) := by
        apply avg_congr
        intro a
        rw [div_eq_mul_inv]
        ring
      _ = _ := by
        rw [avg_mul_const,avg_add,avg_const_mul,avg_const_mul]
        rfl

end VertexVoteError
end Green17
end

-- Green17/EdgeVoteError.lean
section
open scoped BigOperators
namespace Green17
namespace EdgeVoteError
open Classical VotingBessel VoteMismatchGeometry
variable {X I L : Type*} [Fintype X] [Fintype I]

noncomputable def twoWeights (w v : X → ℝ) (q : X × X) : ℝ :=
  w q.1 * v q.2

noncomputable def selfError (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g : I → L) (a : X) : ℝ :=
  observedLoss b d (fun i => F i a) g a a

omit [Fintype X] in
theorem observed_vote_difference_le (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L) (a c : X)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    observedLoss b d g h a c ≤
      4 * (selfError b F d g a + mismatch b F d a c + selfError b F d h c) := by
  simp only [selfError,mismatch,observedLoss,and_self,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : b i a = true <;> by_cases hc : b i c = true <;> simp [ha,hc,h0]
  have h1 := ht (g i) (F i a) (h i)
  have h2 := ht (h i) (F i c) (F i a)
  rw [hs (g i) (F i a)] at h1
  rw [hs (h i) (F i c)] at h2
  linarith [h0 (F i a) (g i)]

theorem product_indicator_avg (w v : X → ℝ) (P Q : X → Prop) (f g : X → ℝ) :
    avg (twoWeights w v)
      (fun x => indicator (fun q : X × X => P q.1 ∧ Q q.2) x * (f x.1*g x.2)) =
      avg w (fun x => indicator P x * f x) * avg v (fun x => indicator Q x * g x) := by
  simp only [avg,Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  by_cases ha : P a <;> by_cases hc : Q c <;> simp [indicator,twoWeights,ha,hc]
  ring

theorem product_condition_mass (w v : X → ℝ) (P Q : X → Prop) :
    avg (twoWeights w v) (indicator (fun q : X × X => P q.1 ∧ Q q.2)) =
      avg w (indicator P) * avg v (indicator Q) := by
  simpa using product_indicator_avg w v P Q (fun _ => 1) (fun _ => 1)

theorem average_observed_vote_difference_le
    (w v : X → ℝ) (P Q : X → Prop) (b : I → X → Bool) (F : I → X → L)
    (d : L → L → ℝ) (g h : I → L)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (h0 : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let W := twoWeights w v
    let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
    let U := avg w (fun a => indicator P a * selfError b F d g a)
    let U' := avg v (fun a => indicator Q a * selfError b F d h a)
    let V := avg W (fun q => indicator E q * mismatch b F d q.1 q.2)
    avg W (fun q => indicator E q * observedLoss b d g h q.1 q.2) ≤
      4*(U * avg v (indicator Q) + V + avg w (indicator P) * U') := by
  dsimp only
  let W := twoWeights w v
  let E : X × X → Prop := fun q => P q.1 ∧ Q q.2
  let u := selfError b F d g
  let z := selfError b F d h
  have H := avg_mono W
    (fun q => indicator E q * observedLoss b d g h q.1 q.2)
    (fun q => indicator E q * (4*(u q.1 + mismatch b F d q.1 q.2 + z q.2)))
    (fun q => mul_nonneg (hw _) (hv _))
    (fun q => mul_le_mul_of_nonneg_left (observed_vote_difference_le b F d g h _ _ h0 hs ht)
      (by by_cases hq : E q <;> simp [indicator,hq]))
  refine H.trans_eq ?_
  have hleft : avg W (fun q => indicator E q * u q.1) =
      avg w (fun a => indicator P a * u a) * avg v (indicator Q) := by
    simpa [W,E] using product_indicator_avg w v P Q u (fun _ => 1)
  have hright : avg W (fun q => indicator E q * z q.2) =
      avg w (indicator P) * avg v (fun a => indicator Q a * z a) := by
    simpa [W,E] using product_indicator_avg w v P Q (fun _ => 1) z
  calc
    _ = 4 * avg W (fun q => (indicator E q * u q.1 +
        indicator E q * mismatch b F d q.1 q.2) + indicator E q * z q.2) := by
      rw [← avg_const_mul]
      apply avg_congr
      intro q
      ring
    _ = _ := by
      rw [avg_add,avg_add,hleft,hright]

omit [Fintype X] in
theorem intersection_reveal_match (b : I → X → Bool) (d : L → L → ℝ)
    (g h : I → L) (q : X × X) :
    (∑ i, bit (fun j (q : X × X) => b j q.1 && b j q.2) i q * d (g i) (h i)) =
      observedLoss b d g h q.1 q.2 := by
  apply Finset.sum_congr rfl
  intro i _
  cases ha : b i q.1 <;> cases hc : b i q.2 <;> simp [bit,ha,hc]

end EdgeVoteError
end Green17
end

-- Green17/NoisyVoteMoments.lean
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteMoments
open VotingBessel ProductVoteMoments

noncomputable def noisyMaskMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool) : ℝ :=
  wordMass (fun i => bitNoiseKernel p ell (a i)) x

noncomputable def noisyBitMean {I : Type*}
    (p ell : ℝ) (a : I → Bool) (i : I) : ℝ := bitNoiseKernel p ell (a i) true

def noisyIntersection {I : Type*} (i : I) (x : (I → Bool) × (I → Bool)) : Bool :=
  x.1 i && x.2 i

noncomputable def noisyIntersectionMass {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool)) : ℝ :=
  noisyMaskMass p ell a x.1 * noisyMaskMass p ell a' x.2

theorem noisyBitMean_mem {I : Type*} (p ell : ℝ) (a : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < (1-ell)*p ∧ (1-ell)*p ≤ noisyBitMean p ell a i ∧
    noisyBitMean p ell a i ≤ 1-(1-ell)*(1-p) ∧ 1-(1-ell)*(1-p) < 1 := by
  have h := mul_pos (sub_pos.mpr he1) (sub_pos.mpr hp1)
  refine ⟨mul_pos (sub_pos.mpr he1) hp,?_,?_,by linarith⟩
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> linarith
  · unfold noisyBitMean bitNoiseKernel
    simp only [bernoulliBitMass,ite_true]
    split <;> nlinarith

theorem noisyMaskMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a x : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyMaskMass p ell a x :=
  wordMass_nonneg _ (fun i b => (biasedBit_kernel_pos p ell hp hp1 he he1 (a i) b).le) x

theorem noisyMaskMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) :
    ∑ x, noisyMaskMass p ell a x = 1 :=
  wordMass_total _ (fun i => biasedBit_kernel_total p ell (a i))

theorem noisyMask_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i : I) :
    avg (noisyMaskMass p ell a) (bit (fun i (x : I → Bool) => x i) i) = noisyBitMean p ell a i := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (bit (bits (fun _ b => b)) i) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i

theorem noisyMask_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyMaskMass p ell a) (fun x =>
      bit (fun i (x : I → Bool) => x i) i x * bit (fun i (x : I → Bool) => x i) j x) =
      noisyBitMean p ell a i * noisyBitMean p ell a j := by
  change avg (wordMass (fun j => bitNoiseKernel p ell (a j))) (fun x =>
    bit (bits (fun _ b => b)) i x * bit (bits (fun _ b => b)) j x) = _
  simpa only [noisyBitMean,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_zero,add_zero] using bit_pair_mean (fun j => bitNoiseKernel p ell (a j)) (fun _ b => b)
      (fun j => biasedBit_kernel_total p ell (a j)) i j hij

theorem noisyIntersectionMass_nonneg {I : Type*} [Fintype I]
    (p ell : ℝ) (a a' : I → Bool) (x : (I → Bool) × (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 ≤ noisyIntersectionMass p ell a a' x :=
  mul_nonneg (noisyMaskMass_nonneg p ell a _ hp hp1 he he1)
    (noisyMaskMass_nonneg p ell a' _ hp hp1 he he1)

theorem noisyIntersectionMass_total {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) :
    ∑ x, noisyIntersectionMass p ell a a' x = 1 := by
  simp [noisyIntersectionMass,Fintype.sum_prod_type,← Finset.mul_sum,noisyMaskMass_total]

private def pairEquiv (I : Type*) :
    ((I → Bool) × (I → Bool)) ≃ (I → Bool × Bool) where
  toFun x i := (x.1 i,x.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _

private noncomputable def localPair {I : Type*} (p ell : ℝ) (a a' : I → Bool)
    (i : I) (x : Bool × Bool) : ℝ :=
  bitNoiseKernel p ell (a i) x.1 * bitNoiseKernel p ell (a' i) x.2

private theorem localPair_total {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    ∑ x, localPair p ell a a' i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [localPair,← Finset.mul_sum,biasedBit_kernel_total,mul_one]

private theorem localPair_bit_mean {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I) :
    (∑ x : Bool × Bool, localPair p ell a a' i x * (if x.1 && x.2 then 1 else 0)) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [Fintype.sum_prod_type]
  simp [localPair,noisyBitMean]

private theorem intersection_avg_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (F : (I → Bool × Bool) → ℝ) :
    avg (noisyIntersectionMass p ell a a') (fun x => F (pairEquiv I x)) =
      avg (wordMass (localPair p ell a a')) F := by
  unfold avg
  apply Fintype.sum_equiv (pairEquiv I)
  intro x
  change noisyIntersectionMass p ell a a' x * F (pairEquiv I x) =
    (∏ i, bitNoiseKernel p ell (a i) (x.1 i) * bitNoiseKernel p ell (a' i) (x.2 i)) * F (pairEquiv I x)
  rw [Finset.prod_mul_distrib]
  rfl

theorem noisyIntersection_bit_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i : I) :
    avg (noisyIntersectionMass p ell a a') (bit noisyIntersection i) =
      noisyBitMean p ell a i * noisyBitMean p ell a' i := by
  rw [show bit noisyIntersection i = fun x => bit (bits (fun _ (b : Bool × Bool) => b.1 && b.2)) i
      (pairEquiv I x) from rfl,
    intersection_avg_reindex,bit_mean _ _ (localPair_total p ell a a') i,localPair_bit_mean]

theorem noisyIntersection_bit_pair_mean {I : Type*} [Fintype I] [DecidableEq I]
    (p ell : ℝ) (a a' : I → Bool) (i j : I) (hij : i ≠ j) :
    avg (noisyIntersectionMass p ell a a') (fun x => bit noisyIntersection i x * bit noisyIntersection j x) =
      (noisyBitMean p ell a i * noisyBitMean p ell a' i) *
      (noisyBitMean p ell a j * noisyBitMean p ell a' j) := by
  let b ( _ : I) (b : Bool × Bool) := b.1 && b.2
  change avg (noisyIntersectionMass p ell a a') (fun x =>
    (fun z => bit (bits b) i z * bit (bits b) j z) (pairEquiv I x)) = _
  rw [intersection_avg_reindex p ell a a' (fun z => bit (bits b) i z * bit (bits b) j z),
    bit_pair_mean _ _ (localPair_total p ell a a') i j hij]
  simp only [b,localPair_bit_mean]

theorem noisyIntersectionMean_mem {I : Type*} (p ell : ℝ) (a a' : I → Bool) (i : I)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ell) (he1 : ell < 1) :
    0 < ((1-ell)*p)^2 ∧ ((1-ell)*p)^2 ≤ noisyBitMean p ell a i * noisyBitMean p ell a' i ∧
    noisyBitMean p ell a i * noisyBitMean p ell a' i < 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := noisyBitMean_mem p ell a i hp hp1 he he1
  obtain ⟨_,h1',h2',h3'⟩ := noisyBitMean_mem p ell a' i hp hp1 he he1
  refine ⟨sq_pos_of_pos h0,?_,?_⟩
  · rw [pow_two]
    exact mul_le_mul h1 h1' h0.le (h0.le.trans h1)
  · exact (mul_le_of_le_one_right (h0.le.trans h1) ((h2'.trans_lt h3').le)).trans_lt (h2.trans_lt h3)

end NoisyVoteMoments
end Green17
end

-- Green17/VoteBridgeDiscrepancy.lean
section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

 
def seen (J : Finset (Fin n)) (u : S) (a : Fin n → S) : J → Bool :=
  fun i => decide (a i.val = u)

theorem seen_fiber_mass (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (b : J → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if seen J u a = b then wordCond F x a y else 0) =
      bernoulliWordMass (localCond F true u true) b := by
  let B (i : Fin n) : Bool := if h : i ∈ J then b ⟨i,h⟩ else false
  have he (a : Fin n → S) : seen J u a = b ↔ ∀ i ∈ J, decide (a i = u) = B i := by
    constructor
    · intro h i hi
      simpa [seen, B, hi] using congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [seen, B, i.property] using h i.val i.property
  simp_rw [he]
  rw [wordCond_selected_pattern F x y J u B hend ht]
  unfold bernoulliWordMass bernoulliBitMass
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i _
  simp [B, i.property]

 
theorem seen_avg (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (f : (J → Bool) → ℝ)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, wordCond F x a y * f (seen J u a)) =
      ∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b := by
  rw [← Finset.sum_fiberwise Finset.univ (seen J u)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← seen_fiber_mass F x y J u b hend ht, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : seen J u a = b <;> simp [h]

 
theorem endpoint_discrepancy_mul_event_le (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (J : Finset (Fin n)) (u : S) (w : J → ℝ) (M T : ℝ) (good : (Fin n → S) → Prop)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0)
    (hp : 0 < localCond F true u true) (hp1 : localCond F true u true ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M)
    (hμ : ∀ a, 0 ≤ wordCond F x a y)
    (hgood : ∀ a, good a → (∑ i, w i * realBit (seen J u a i)) ≤ T) :
    (∑ i, w i) * (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let f (b : J → Bool) : ℝ := if (∑ i, w i * realBit (b i)) ≤ T then 1 else 0
  have h₁ : (∑ a : Fin n → S, if good a then wordCond F x a y else 0) ≤
      ∑ a : Fin n → S, wordCond F x a y * f (seen J u a) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : good a
    · rw [ite_eq_left ha]
      unfold f
      rw [ite_eq_left (hgood a ha), mul_one]
    · rw [ite_eq_right ha]
      apply mul_nonneg (hμ a)
      by_cases hh : (∑ i, w i * realBit (seen J u a i)) ≤ T
      · unfold f; rw [ite_eq_left hh]; norm_num
      · unfold f; rw [ite_eq_right hh]
  rw [seen_avg F x y J u f hend ht] at h₁
  have hb : (∑ b : J → Bool, bernoulliWordMass (localCond F true u true) b * f b) =
      ∑ b : J → Bool, if (∑ i, w i * realBit (b i)) ≤ T then
        bernoulliWordMass (localCond F true u true) b else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    by_cases hh : (∑ i, w i * realBit (b i)) ≤ T <;> simp only [hh, ite_true, ite_false, mul_one, mul_zero]
  rw [hb] at h₁
  have hs : 0 ≤ ∑ i : J, w i := Finset.sum_nonneg fun i _ => (hw i).1
  exact (mul_le_mul_of_nonneg_left h₁ hs).trans
    (bernoulli_reverse_subsample _ M T hp hp1 hM hT w hw)

 
theorem avg_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (pE : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hE : ∀ e, 0 ≤ pE e) (hE₁ : (∑ e, pE e) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, pE e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let p := localCond F true u true
  let C := 2*T/p + 4*M/p
  have htotal (a b : Bool) : 0 < ∑ u, F a u b :=
    Finset.sum_pos (fun z _ => hF a z b) Finset.univ_nonempty
  have hp : 0 < p := div_pos (hF true u true) (htotal true true)
  have hp₁ : p ≤ 1 := by
    unfold p localCond
    apply (div_le_one (htotal true true)).2
    exact Finset.single_le_sum (fun a _ => (hF true a true).le) (Finset.mem_univ u)
  have hμ (e : A) (a : Fin n → S) : 0 ≤ wordCond F (x e) a (y e) := by
    rw [wordCond_eq_prod]
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (hF _ _ _).le (htotal _ _).le
  calc
    _ ≤ ∑ e, pE e * C := by
      apply Finset.sum_le_sum
      intro e _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hE e)
      exact endpoint_discrepancy_mul_event_le F (x e) (y e) (J e) u (w e) M T (good e)
        (hend e) (fun i => (htotal _ _).ne') hp hp₁ hM hT (hw e) (hμ e) (hgood e)
    _ = (∑ e, pE e) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ C := mul_le_of_le_one_left (by dsimp [C]; positivity) hE₁

theorem localTwo_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localTwo p ℓ x a y :=
  fun x a y => mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a y)

theorem localThree_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : ∀ x a y, 0 < localThree p ℓ x a y :=
  fun x a y => mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 x a.1)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.1 a.2))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 a.2 y)

 
theorem avg_raw_endpoint_discrepancy_le {A : Type*} [Fintype A] [Nonempty S]
    (F : Bool → S → Bool → ℝ) (hF : ∀ x a y, 0 < F x a y)
    (x y : A → Fin n → Bool) (J : A → Finset (Fin n)) (u : S)
    (w : (e : A) → J e → ℝ) (base : A → ℝ) (M T : ℝ)
    (good : A → (Fin n → S) → Prop)
    (hend : ∀ e i, i ∈ J e → x e i = true ∧ y e i = true)
    (hb : ∀ e, 0 ≤ base e)
    (hE₁ : (∑ e, base e * ∑ a, wordRaw F (x e) a (y e)) ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hw : ∀ e i, 0 ≤ w e i ∧ w e i ≤ M)
    (hgood : ∀ e a, good e a → (∑ i, w e i * realBit (seen (J e) u a i)) ≤ T) :
    (∑ e, base e * (∑ i, w e i) *
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0) ≤
      2*T/localCond F true u true + 4*M/localCond F true u true := by
  let d (e : A) := ∑ a, wordRaw F (x e) a (y e)
  have hd (e : A) : 0 < d e := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    unfold wordRaw
    exact Finset.prod_pos (fun i _ => hF _ _ _)
  have hde (e : A) : 0 ≤ base e * d e := mul_nonneg (hb e) (hd e).le
  have H := avg_endpoint_discrepancy_le F hF x y J u w (fun e => base e * d e)
    M T good hend hde hE₁ hM hT hw hgood
  have heq (e : A) :
      d e * (∑ a : Fin n → S, if good e a then wordCond F (x e) a (y e) else 0) =
      ∑ a : Fin n → S, if good e a then wordRaw F (x e) a (y e) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : good e a
    · rw [ite_eq_left h, ite_eq_left h, wordCond]
      change d e * (wordRaw F (x e) a (y e) / d e) = _
      field_simp [(hd e).ne']
    · simp only [h, ite_false, mul_zero]
  refine le_trans ?_ H
  apply Finset.sum_le_sum
  intro e _
  rw [← heq e]
  apply le_of_eq
  ring

 
theorem bernoulli_endpoint_total (p ℓ : ℝ) (n : ℕ) :
    (∑ e : (Fin n → Bool) × (Fin n → Bool),
      bernoulliWordMass p e.1 * tensorWordNoise (bitNoiseKernel p ℓ) e.1 e.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, biasedWord_kernel_total, mul_one]
  exact bernoulliWordMass_total p

end VoteBridge
end Green17
end

-- Green17/NoisyVoteStability.lean
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]

noncomputable def noisyVote (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : I → Bool) : I → L :=
  vote (noisyMaskMass p ℓ a) (fun i x => x i) (E a) F d

theorem concrete_vote_error (p ℓ M : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hd : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let w := noisyMaskMass p ℓ a
    let k := (1-ℓ)*p
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) c ≤
      (8 * avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d c x) + 4*M) /
        (k * avg w (indicator (E a))) := by
  dsimp only
  have hn i := noisyBitMean_mem p ℓ a i hp hp1 he he1
  exact vote_error_le_scaled _ _ _ _ _ (noisyBitMean p ℓ a) _ M c
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) (noisyMaskMass_total p ℓ a) hd
    (fun i => ⟨(hn i).1.trans_le (hn i).2.1, (hn i).2.2.1.trans_lt (hn i).2.2.2⟩)
    (mul_pos (sub_pos.mpr he1) hp) (fun i => (hn i).2.1)
    (noisyMask_bit_mean p ℓ a) (noisyMask_bit_pair_mean p ℓ a) hM hb ht

theorem noisy_vote_difference_le (p ℓ M H : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hda : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hdc : 0 < avg (noisyMaskMass p ℓ c) (indicator (E c)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hObs : let W := noisyIntersectionMass p ℓ a c
      let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
      avg W (fun q => indicator G q * observedLoss (fun i x => x i) d
        (noisyVote p ℓ F d E a) (noisyVote p ℓ F d E c) q.1 q.2) ≤ avg W (indicator G) * H) :
    let k := ((1-ℓ)*p)^2
    let deg := avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c))
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k/2) + (4 * (1/deg-1) / k)*M := by
  dsimp only
  let W := noisyIntersectionMass p ℓ a c
  let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
  let b (i : I) (q : (I → Bool) × (I → Bool)) := q.1 i && q.2 i
  let loss (i : I) := d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)
  let k := ((1-ℓ)*p)^2
  have hk : 0 < k := sq_pos_of_pos (mul_pos (sub_pos.mpr he1) hp)
  have hm : avg W (indicator G) =
      avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c)) :=
    product_condition_mass _ _ _ _
  have hd : 0 < avg W (indicator G) := hm ▸ mul_pos hda hdc
  have hobs' : avg W (fun q => indicator G q * ∑ i, bit b i q * loss i) ≤
      avg W (indicator G) * H := by
    apply le_trans _ hObs
    apply le_of_eq
    apply avg_congr
    intro q
    rw [show (∑ i, bit b i q * loss i) = _ from
      intersection_reveal_match (fun i x => x i) d _ _ q]
  have hni i := noisyIntersectionMean_mem p ℓ a c i hp hp1 he he1
  have hi : @indicator _ G (fun x => Classical.propDecidable (G x)) = indicator G := by
    funext q
    by_cases h : G q <;> simp [indicator,h]
  have hd' : 0 < avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) := by rwa [hi]
  have hobs'' : avg W (fun q => @indicator _ G (fun x => Classical.propDecidable (G x)) q *
      ∑ i, bit b i q * loss i) ≤ avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) * H := by
    rwa [hi]
  have H' := total_loss_from_conditional_observation W b G loss
    (fun i => noisyBitMean p ℓ a i * noisyBitMean p ℓ c i) k M H
    (fun q => noisyIntersectionMass_nonneg p ℓ a c q hp hp1 he he1)
    (noisyIntersectionMass_total p ℓ a c) hd'
    (fun i => ⟨hk.trans_le (hni i).2.1, (hni i).2.2⟩)
    hk (fun i => (hni i).2.1) (noisyIntersection_bit_mean p ℓ a c)
    (noisyIntersection_bit_pair_mean p ℓ a c) hM (fun i => hb _ _) hobs''
  rwa [hi,hm] at H'

end NoisyVoteStability
end Green17
end

-- Green17/VotePathGlobalBounds.lean
section
open scoped BigOperators
namespace Green17
namespace VoteBridge
open Classical VoteMismatchGeometry

abbrev Word (n : ℕ) := Fin n → Bool

def endpointMask {n : ℕ} (x y : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true ∧ y i = true

theorem mem_endpointMask {n : ℕ} (x y : Word n) (i : Fin n) :
    i ∈ endpointMask x y ↔ x i = true ∧ y i = true := by simp [endpointMask]

variable {n : ℕ} {L : Type*}

noncomputable def endpointWeight (F : Fin n → Word n → L)
    (d : L → L → ℝ) (x y : Word n) (i : endpointMask x y) : ℝ :=
  d (F i.val x) (F i.val y)

theorem full_endpointWeight_eq (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n) :
    (∑ i : endpointMask x y, endpointWeight F d x y i) =
      mismatch (fun i (a : Word n) => a i) F d x y := by
  unfold endpointWeight mismatch observedLoss
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y)),
    endpointMask, Finset.sum_filter]

theorem observed_endpointWeight_eq {S : Type*} [DecidableEq S]
    (F : Fin n → Word n → L) (d : L → L → ℝ) (x y : Word n)
    (a : Fin n → S) (u : S) :
    (∑ i : endpointMask x y, endpointWeight F d x y i * realBit (seen (endpointMask x y) u a i)) =
      ∑ i : Fin n, if x i = true ∧ a i = u ∧ y i = true then d (F i x) (F i y) else 0 := by
  unfold endpointWeight seen realBit
  rw [Finset.sum_coe_sort (endpointMask x y) (fun i => d (F i x) (F i y) *
    (if decide (a i = u) = true then 1 else 0)), endpointMask, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = true <;> by_cases hy : y i = true <;> by_cases ha : a i = u <;>
    simp [hx, hy, ha]

noncomputable def twoVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (a : Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E a x ∧ E a y then K a x * K a y * D x y else 0

noncomputable def threeVoteLoss (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (q : Word n × Word n) : ℝ :=
  ∑ x : Word n, ∑ y : Word n, if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then
    K q.1 x * K q.2 y * D x y else 0

theorem twoVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y) (a : Word n) :
    0 ≤ twoVoteLoss K E D a := by
  unfold twoVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl

theorem threeVoteLoss_nonneg (K : Word n → Word n → ℝ) (E : Word n → Word n → Prop)
    (D : Word n → Word n → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hD : ∀ x y, 0 ≤ D x y)
    (q : Word n × Word n) : 0 ≤ threeVoteLoss K E D q := by
  unfold threeVoteLoss
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split
  · exact mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hD _ _)
  · rfl

theorem twoVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localTwo p ℓ) true true true
    (∑ a : Word n, bernoulliWordMass p a * twoVoteLoss K E D a) ≤
      2*(4*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (a : Word n) := E a e.1 ∧ E a e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localTwo p ℓ) (localTwo_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    true (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (4*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_two_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^2) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e a h => by
      rw [observed_endpointWeight_eq]
      have H₁ := observedLoss_two_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hy : D a e.2 ≤ T := hE a e.2 h.2
      exact H₁.trans (show 2 * (D e.1 a + D a e.2) ≤ 4*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_two] at H
  rw [Fintype.sum_prod_type] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold twoVoteLoss
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ x : Word n, ∑ a : Word n, ∑ y : Word n,
      P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      change P a * (if E a x ∧ E a y then K a x * K a y * D x y else 0) =
        P x * D x y * (if E a x ∧ E a y then K x a * K a y else 0)
      by_cases h : E a x ∧ E a y
      · rw [ite_eq_left h, ite_eq_left h]
        have hbal : P a * K a x = P x * K x a := biasedWord_detailed_balance p ℓ a x
        calc
          _ = (P a * K a x) * (K a y * D x y) := by ring
          _ = _ := by rw [hbal]; ring
      · simp [h]

theorem threeVoteLoss_global (p ℓ M T : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let γ := localCond (localThree p ℓ) true (true,true) true
    (∑ q : Word n × Word n, VoteGoodEdges.edgeMass (bernoulliWordMass p) K q *
      threeVoteLoss K E D q) ≤ 2*(12*T)/γ + 4*M/γ := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  let G (e : Word n × Word n) (z : Fin n → Bool × Bool) :=
    let a := fun i => (z i).1
    let c := fun i => (z i).2
    E a e.1 ∧ E a c ∧ E c e.2
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have H := avg_raw_endpoint_discrepancy_le (localThree p ℓ) (localThree_pos p ℓ hp hp1 hℓ hℓ1)
    (Prod.fst : Word n × Word n → Word n) Prod.snd (fun e => endpointMask e.1 e.2)
    (true,true) (fun e => endpointWeight F d e.1 e.2) (fun e => P e.1) M (12*T) G
    (fun e i h => (mem_endpointMask e.1 e.2 i).mp h) (fun e => hP e.1) (by
      simp only [wordRaw_three_endpoint]
      exact (bernoulli_endpoint_total p (ℓ^3) n).le)
    hM (by positivity) (fun e i => ⟨h0 _ _,hM' _ _⟩)
    (fun e z h => by
      rw [observed_endpointWeight_eq]
      let a : Word n := fun i => (z i).1
      let c : Word n := fun i => (z i).2
      have H₁ := observedLoss_three_path (fun i (b : Word n) => b i) F d h0 hs ht e.1 a c e.2
      have hx : D e.1 a ≤ T := by
        rw [show D e.1 a = D a e.1 from mismatch_symm _ _ _ hs _ _]
        exact hE a e.1 h.1
      have hc : D a c ≤ T := hE a c h.2.1
      have hy : D c e.2 ≤ T := hE c e.2 h.2.2
      have heq : (∑ i : Fin n, if e.1 i = true ∧ z i = (true,true) ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0) =
        ∑ i : Fin n, if e.1 i = true ∧ a i = true ∧ c i = true ∧ e.2 i = true
        then d (F i e.1) (F i e.2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a,c,Prod.ext_iff,and_assoc]
      rw [heq]
      exact H₁.trans (show 4 * (D e.1 a + D a c + D c e.2) ≤ 12*T by linarith))
  simp only [full_endpointWeight_eq, wordRaw_three] at H
  refine le_trans ?_ H
  apply le_of_eq
  unfold threeVoteLoss
  simp_rw [Finset.mul_sum]
  have hPair :
      (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) =
      ∑ q : Word n × Word n, ∑ e : Word n × Word n,
        (P q.1 * K q.1 q.2) *
        (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.sum_prod_type]
  change (∑ q : Word n × Word n, ∑ x : Word n, ∑ y : Word n,
    (P q.1 * K q.1 q.2) *
    (if E q.1 x ∧ E q.1 q.2 ∧ E q.2 y then K q.1 x * K q.2 y * D x y else 0)) = _
  rw [hPair, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let zip := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  refine Fintype.sum_equiv zip _ _ ?_
  intro q
  change (P q.1 * K q.1 q.2) *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K q.1 e.1 * K q.2 e.2 * D e.1 e.2 else 0) =
    P e.1 * D e.1 e.2 *
      (if E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2 then K e.1 q.1 * K q.1 q.2 * K q.2 e.2 else 0)
  by_cases h : E q.1 e.1 ∧ E q.1 q.2 ∧ E q.2 e.2
  · rw [ite_eq_left h, ite_eq_left h]
    have hbal : P q.1 * K q.1 e.1 = P e.1 * K e.1 q.1 :=
      biasedWord_detailed_balance p ℓ q.1 e.1
    calc
      _ = (P q.1 * K q.1 e.1) * (K q.1 q.2 * K q.2 e.2 * D e.1 e.2) := by ring
      _ = _ := by rw [hbal]; ring
  · simp [h]

 
theorem biased_vote_select_good_edges (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (F : Fin n → Word n → L) (d : L → L → ℝ) (E : Word n → Word n → Prop)
    (h0 : ∀ v z, 0 ≤ d v z) (hM' : ∀ v z, d v z ≤ M)
    (hs : ∀ v z, d v z = d z v)
    (ht : ∀ v z q, d v q ≤ 2 * (d v z + d q z))
    (hE : ∀ a x, E a x → mismatch (fun i (b : Word n) => b i) F d a x ≤ T)
    (hSym : ∀ a x, E a x ↔ E x a)
    (hcons : ε ≤ finitePairEventMass
      (VoteGoodEdges.edgeMass (bernoulliWordMass p) (tensorWordNoise (bitNoiseKernel p ℓ)))
      (fun q => E q.1 q.2)) :
    let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
    let D := mismatch (fun i (b : Word n) => b i) F d
    let U := twoVoteLoss K E D
    let V := threeVoteLoss K E D
    let γ₂ := localCond (localTwo p ℓ) true true true
    let γ₃ := localCond (localThree p ℓ) true (true,true) true
    let B₂ := 2*(4*T)/γ₂ + 4*M/γ₂
    let B₃ := 2*(12*T)/γ₃ + 4*M/γ₃
    let a := ε / 8
    let T₂ := (B₂+1)/a
    let T₃ := (B₃+1)/a
    let G := fun x => a ≤ VoteGoodEdges.degree K E x ∧ U x ≤ T₂
    (3*ε)/8 ≤ finitePairEventMass (VoteGoodEdges.edgeMass (bernoulliWordMass p) K)
      (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ V q ≤ T₃) := by
  dsimp only
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let D := mismatch (fun i (b : Word n) => b i) F d
  let P := bernoulliWordMass p (I := Fin n)
  have hP (a : Word n) : 0 ≤ P a := by
    apply Finset.prod_nonneg
    intro i _
    cases a i <;> simp [bernoulliBitMass, hp.le, hp1.le]
  have hK (a x : Word n) : 0 ≤ K a x := by
    apply Finset.prod_nonneg
    intro i _
    exact (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _).le
  have hD (a x : Word n) : 0 ≤ D a x := mismatch_nonneg _ _ _ h0 a x
  have h₂ := localTwo_on_pos p ℓ hp hp1 hℓ hℓ1
  have h₃ := localThree_on_pos p ℓ hp hp1 hℓ hℓ1
  exact VoteGoodEdges.select_good_edges P K E (twoVoteLoss K E D) (threeVoteLoss K E D) ε _ _
    hε (by positivity) (by positivity) hP (bernoulliWordMass_total p) hK
    (biasedWord_kernel_total p ℓ) (biasedWord_detailed_balance p ℓ) hSym
    (twoVoteLoss_nonneg K E D hK hD) (threeVoteLoss_nonneg K E D hK hD)
    (twoVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    (threeVoteLoss_global p ℓ M T hp hp1 hℓ hℓ1 hM hT F d E h0 hM' hs ht hE)
    hcons

end VoteBridge
end Green17
end

-- Green17/NoisyVoteGlue.lean
section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]

noncomputable def Dg (p ℓ : ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool)) : ℝ :=
  avg (noisyMaskMass p ℓ a) (indicator (E a))

noncomputable def twoPathCost (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool)) : ℝ :=
  avg (noisyMaskMass p ℓ a) (fun b => indicator (E a) b *
    avg (noisyMaskMass p ℓ a) (fun c => indicator (E a) c * mismatch (fun i x => x i) F d b c))

noncomputable def crossPathCost (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : (I → Bool)) : ℝ :=
  avg (noisyIntersectionMass p ℓ a c) (fun q =>
    indicator (fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2) q * mismatch (fun i x => x i) F d q.1 q.2)

theorem Dg_le_one (p ℓ : ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1) : Dg p ℓ E a ≤ 1 := by
  rw [← avg_const (noisyMaskMass p ℓ a) (noisyMaskMass_total p ℓ a) (1 : ℝ)]
  exact avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => by by_cases h : E a x <;> simp [indicator,h])

theorem selfError_le_of_consistency (p ℓ M D a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hE : ∀ x, E a x → mismatch (fun i x => x i) F d a x ≤ D) :
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := concrete_vote_error p ℓ M F d E a a hp hp1 he he1 hg hM hb ht
  dsimp only at H
  have hcost : avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d a x) ≤ D := by
    calc
      _ ≤ avg w (fun x => indicator (E a) x * D) := by
        apply avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
        intro x
        by_cases hx : E a x
        · simpa [indicator,hx] using hE x hx
        · simp [indicator,hx]
      _ = g * D := avg_mul_const _ _ _
      _ ≤ D := mul_le_of_le_one_left hD (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' : selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(k*g) := H.trans (div_le_div_of_nonneg_right (by linarith) (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))

theorem avg_selfError_le (p ℓ M U a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hpath : twoPathCost p ℓ F d E a ≤ U) :
    avg (noisyMaskMass p ℓ a) (fun x => indicator (E a) x *
      selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) x) ≤
      (8*U+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := average_vote_error_le w (fun i x => x i) (E a) F d k M
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) hg hk
    (fun x => concrete_vote_error p ℓ M F d E a x hp hp1 he he1 hg hM hb ht)
  change _ ≤ (8 * twoPathCost p ℓ F d E a + 4*M*g) / (k*g) at H
  have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 4*M)
    (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' := H.trans (div_le_div_of_nonneg_right
    (show 8*twoPathCost p ℓ F d E a+4*M*g ≤ 8*U+4*M by linarith)
    (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))

theorem good_edge_vote_bound (p ℓ M U V a₀ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : (I → Bool))
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hda : a₀ ≤ Dg p ℓ E a) (hdc : a₀ ≤ Dg p ℓ E c)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (ha : twoPathCost p ℓ F d E a ≤ U) (hc : twoPathCost p ℓ F d E c ≤ U)
    (hV' : crossPathCost p ℓ F d E a c ≤ V) :
    let k := (1-ℓ)*p
    let S := (8*U+4*M)/(k*a₀)
    let H := 4*(2*S+V)/a₀^2
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k^2/2) + (4 * (1/a₀^2) / k^2)*M := by
  dsimp only
  let k := (1-ℓ)*p
  let S := (8*U+4*M)/(k*a₀)
  let H := 4*(2*S+V)/a₀^2
  let w := noisyMaskMass p ℓ a
  let v := noisyMaskMass p ℓ c
  let ga := noisyVote p ℓ F d E a
  let gc := noisyVote p ℓ F d E c
  let u := avg w (fun x => indicator (E a) x * selfError (fun i x => x i) F d ga x)
  let z := avg v (fun x => indicator (E c) x * selfError (fun i x => x i) F d gc x)
  let aD := Dg p ℓ E a
  let cD := Dg p ℓ E c
  have aD₀ : 0 < aD := ha₀.trans_le hda
  have cD₀ : 0 < cD := ha₀.trans_le hdc
  have aD₁ : aD ≤ 1 := Dg_le_one p ℓ E a hp hp1 he he1
  have cD₁ : cD ≤ 1 := Dg_le_one p ℓ E c hp hp1 he he1
  have hmin : a₀^2 ≤ aD*cD := by rw [pow_two]; exact mul_le_mul hda hdc ha₀.le aD₀.le
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hu : u ≤ S := avg_selfError_le p ℓ M U a₀ F d E a hp hp1 he he1 ha₀ hda hU hM hb ht ha
  have hz : z ≤ S := avg_selfError_le p ℓ M U a₀ F d E c hp hp1 he he1 ha₀ hdc hU hM hb ht hc
  have hleft := mul_le_mul hu cD₁ cD₀.le hS
  have hright := mul_le_mul aD₁ hz (show 0 ≤ z from by
    apply avg_nonneg _ _ (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1)
    intro x
    by_cases hx : E c x
    · simp only [indicator,hx,ite_true,one_mul]
      apply Finset.sum_nonneg
      intro i _
      split <;> simp [(hb _ _).1]
    · simp [indicator,hx]) (by norm_num : 0 ≤ (1:ℝ))
  have havg := average_observed_vote_difference_le w v (E a) (E c) (fun i x => x i)
    F d ga gc (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1) (fun x y => (hb x y).1) hs ht
  have hO : _ ≤ (aD*cD)*H := havg.trans (show
      4*(u*cD + crossPathCost p ℓ F d E a c + aD*z) ≤ (aD*cD)*H by
    calc
      _ ≤ 4*(2*S+V) := by linarith
      _ = (a₀^2)*H := by dsimp only [H]; field_simp [ha₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hmin hH)
  have hcond : avg (noisyIntersectionMass p ℓ a c)
    (indicator (fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2)) = aD*cD :=
      product_condition_mass w v (E a) (E c)
  rw [← hcond] at hO
  have HH := noisy_vote_difference_le p ℓ M H F d E a c hp hp1 he he1 aD₀ cD₀ hM hb hO
  dsimp only at HH
  apply HH.trans
  change H/(k^2/2)+(4*(1/(aD*cD)-1)/k^2)*M ≤ H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hh : 1/(aD*cD) ≤ 1/a₀^2 := one_div_le_one_div_of_le (sq_pos_of_pos ha₀) hmin
  gcongr
  linarith

end NoisyVoteStability
end Green17
end
