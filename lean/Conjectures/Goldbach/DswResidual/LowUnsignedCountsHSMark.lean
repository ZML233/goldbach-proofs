import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSDefs

-- Copy of OddtwinLowUnsignedCounts.HSMark by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

namespace HalfSelectedLow

open Hat EightSecondProof Finset
open scoped Classical

noncomputable section

def W (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) : Hat.Mark := by
  intro n ι inst deg S
  let A := S.filter fun x => Hat.y κ n < deg x
  let B := S \ A
  exact if (∑ x ∈ A, (deg x : ℝ) / n) ∈ I ∧ (∑ x ∈ B, (deg x : ℝ) / n) ≤ 1/100
    then g (∑ x ∈ A, (deg x : ℝ) / n) else 0

lemma valid (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 9/20) :
    Valid (6/25) (46/100) (W I g κ) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hmass (A : Finset ι) :
        (∑ x ∈ A.image f, (deg x : ℝ) / n) = ∑ x ∈ A, (deg (f x) : ℝ) / n :=
      sum_image hf.injOn
    simp only [W, Function.comp_apply, filter_image, ← image_sdiff _ _ hf, hmass]
  · intro n ι _ deg S hnz
    dsimp only [W] at hnz
    split at hnz
    next ht =>
      let A := S.filter fun x => Hat.y κ n < deg x
      have hA : (∑ x ∈ A, (deg x : ℝ) / n) ∈ I := ht.1
      have hB : (∑ x ∈ S \ A, (deg x : ℝ) / n) ≤ 1/100 := ht.2
      have hB0 : 0 ≤ ∑ x ∈ S \ A, (deg x : ℝ) / n := sum_nonneg fun _ _ => by positivity
      have hAS : A ⊆ S := filter_subset _ _
      rw [← sum_sdiff hAS]
      obtain ⟨hl, hr⟩ := hI _ hA
      exact ⟨by linarith only [hl, hB0], by linarith only [hr, hB]⟩
    next => exact (hnz rfl).elim

lemma W_bound (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (n : ℕ) {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |W I g κ n deg S| ≤ 1 := by
  dsimp only [W]
  split
  next ht => exact hg _ ht.1
  next => norm_num

private lemma cancel_label {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (f : Finset α → ℝ) (hf : ∀ S, f (insert a S) = f S) :
    (∑ S, f S * (-1 : ℝ)^Sᶜ.card) = 0 := by
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset α => a ∈ S),
    ← eq_neg_iff_add_eq_zero, ← sum_neg_distrib]
  refine sum_bij' (fun S _ => S.erase a) (fun T _ => insert a T)
    (fun S _ => by simp) (fun T _ => by simp)
    (fun S hS => insert_erase (mem_filter.mp hS).2)
    (fun T hT => erase_insert (mem_filter.mp hT).2) ?_
  intro S hS
  have ha : a ∈ S := (mem_filter.mp hS).2
  have hc : a ∉ Sᶜ := by simp [ha]
  have h := hf (S.erase a)
  rw [insert_erase ha] at h
  rw [h, compl_erase, card_insert_of_notMem hc, pow_succ]
  ring

private lemma small_mass (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hk : 0 < κ) (hm : κ * m.card ≤ 1/100) (S : Finset ↥(mLabels m)) :
    (∑ x ∈ S \ S.filter (fun x => Hat.y κ n < x.1.1), (x.1.1 : ℝ) / n) ≤ 1/100 := by
  let B := S \ S.filter (fun x => Hat.y κ n < x.1.1)
  have hsmall (x : ↥(mLabels m)) (hx : x ∈ B) : (x.1.1 : ℝ) / n ≤ κ := by
    obtain ⟨hS, hnA⟩ := mem_sdiff.mp hx
    have hy : x.1.1 ≤ Hat.y κ n := le_of_not_gt fun h => hnA (mem_filter.mpr ⟨hS, h⟩)
    have hf : x.1.1 ≤ ⌊κ * (n : ℝ)⌋₊ := hy.trans (min_le_left _ _)
    by_cases hn : n = 0
    · simp [hn, hk.le]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hf).trans (Nat.floor_le (by positivity)))
  have hcard : B.card ≤ m.card := by
    simpa only [Fintype.card_coe, card_mLabels] using card_le_univ B
  calc
    _ ≤ ∑ _ ∈ B, κ := sum_le_sum hsmall
    _ = κ * B.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ κ * m.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hk.le
    _ ≤ _ := hm

lemma equal (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hk : 0 < κ) (hm : κ * m.card ≤ 1/100) :
    Hat.Z (W I g κ) n m = restricted I g κ n m := by
  let p := fun x : ↥(mLabels m) => Hat.y κ n < x.1.1
  let : DecidablePred p := fun x => inferInstanceAs (Decidable (Hat.y κ n < x.1.1))
  have hw (S : Finset ↥(mLabels m)) :
      W I g κ n (fun x : ↥(mLabels m) => x.1.1) S =
        if mass n m (S.filter p) ∈ I then g (mass n m (S.filter p)) else 0 := by
    simp only [W, p, mass, small_mass κ n m hk hm S, and_true] <;>
      exact if_congr Iff.rfl rfl rfl
  unfold Hat.Z restricted
  by_cases hall : ∀ j ∈ m, Hat.y κ n < j
  · rw [ite_eq_left hall, raw]
    refine sum_congr rfl fun S _ => ?_
    have he : S.filter p = S := filter_eq_self.mpr fun x _ =>
      hall x.1.1 (Multiset.count_pos.mp ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))
    rw [hw, he, ite_mul, zero_mul]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j, hj, hjy⟩ := hall
    let a : ↥(mLabels m) := ⟨(j, 0), (mem_mLabels m (j, 0)).mpr (Multiset.count_pos.mpr hj)⟩
    have ha : ¬ p a := not_lt.mpr hjy
    refine cancel_label a _ fun S => ?_
    rw [hw, hw, filter_insert, ite_eq_right ha]

end
end HalfSelectedLow
