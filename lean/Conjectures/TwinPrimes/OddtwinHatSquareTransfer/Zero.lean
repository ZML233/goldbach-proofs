import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat
open Finset EightSecondProof
open scoped Classical

private lemma label_ge (cut : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n) (x : ↥(mLabels m)) :
    cut ≤ (x.1.1:ℝ)/n := by
  have hx : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
  exact hm _ (Multiset.count_pos.mp (by omega))

lemma plain_zero (i a : ℕ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n) :
    plain i a 0 n m = plain i a cut n m := by
  unfold plain
  refine sum_congr rfl fun U _ => ?_
  have h0 : ∀ x ∈ U, (0:ℝ) ≤ (x.1.1:ℝ)/n := fun _ _ => by positivity
  have hc : ∀ x ∈ U, cut ≤ (x.1.1:ℝ)/n := fun x _ => label_ge cut n m hm x
  exact if_congr ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨h0, h.2⟩⟩ rfl rfl

private lemma p_one (cut h gap : ℝ) (hg : 0 < gap) (hgh : gap ≤ h)
    (hh : h < cut) (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n)
    (U : Finset ↥(mLabels m)) : P h gap n m U = 1 := by
  unfold P
  rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
  · have h1 : 1 ≤ h/gap := (one_le_div hg).mpr hgh
    simp [mass, ramp, max_eq_left (hg.le.trans hgh), min_eq_left h1]
  · intro V _ hV
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hV
    have hmass : (x.1.1:ℝ)/n ≤ mass n m V :=
      single_le_sum (f := fun y : ↥(mLabels m) => (y.1.1:ℝ)/n)
        (fun _ _ => by positivity) hx
    have ht : h ≤ mass n m V := hh.le.trans ((label_ge cut n m hm x).trans hmass)
    simp [ramp, max_eq_right (sub_nonpos.mpr ht)]
  · simp

lemma piece_zero (i a : ℕ) (cut h k gap : ℝ) (hg : 0 < gap)
    (hgh : gap ≤ h) (hgk : gap ≤ k) (hh : h < cut) (hk : k < cut)
    (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n) :
    plain i a 0 n m = piece i a cut h k gap n m := by
  rw [plain_zero i a cut n m hm]
  unfold plain piece
  refine sum_congr rfl fun U _ => ?_
  rw [p_one cut h gap hg hgh hh n m hm U, p_one cut k gap hg hgk hk n m hm U,
    mul_one, mul_one]

lemma height_ge {m : ℕ} {gap : ℝ} (hg : 0 < gap) (r : Fin m) :
    gap ≤ ((r.val:ℝ)+1)*gap :=
  le_mul_of_one_le_left hg.le (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Hat
