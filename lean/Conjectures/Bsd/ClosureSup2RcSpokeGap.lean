import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Bsd.ClosureSup2RcSpokeGap : (by classical exact ∀ {m r : ℕ}, (0 < m ∧ r ∣ m) → ∀ {θ : ℝ}, 0 < θ →
  (let tooth : ℕ → ℕ → ℕ → ℕ := fun m r i => i / (m / r);
   let toll : ℕ → ℕ → ℝ := fun r j => ((j : ℝ) + 1 / 2) / (r : ℝ);
   let center : ℕ → ℕ → ℕ → ℝ := fun m r i => toll r (tooth m r i);
   let clip : ℝ → ℝ → ℝ := fun a x => (|a + x| - |a - x|) / 2;
   let spoke : ℕ → ℝ → ℕ → ℝ := fun r θ i => clip 1 ((1 - center m r i) / θ);
   (∑ i : Fin (2 * m), (spoke r θ i.val - (if i.val < m then (1 : ℝ) else -1)) ^ 2)) ≤
    16 * (m : ℝ) * (θ + 1 / (r : ℝ))) := by
  intro m r h θ ht
  let tooth : ℕ → ℕ → ℕ → ℕ := fun m r i => i / (m / r)
  let toll : ℕ → ℕ → ℝ := fun r j => ((j : ℝ) + 1 / 2) / (r : ℝ)
  let center : ℕ → ℕ → ℕ → ℝ := fun m r i => toll r (tooth m r i)
  let clip : ℝ → ℝ → ℝ := fun a x => (|a + x| - |a - x|) / 2
  let spoke : ℕ → ℝ → ℕ → ℝ := fun r θ i => clip 1 ((1 - center m r i) / θ)
  let w := m / r
  have hr : 0 < r := Nat.pos_of_dvd_of_pos h.2 h.1
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd h.1 h.2) hr
  have mr : (m : ℝ) = (w : ℝ) * r := by exact_mod_cast (Nat.div_mul_cancel h.2).symm
  have rm : (0 : ℝ) < m := Nat.cast_pos.mpr h.1
  have rr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have rw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  let R := (m : ℝ) * (θ + 1 / (r : ℝ))
  have radius : R = (m : ℝ) * θ + w := by
    dsimp [R]
    rw [mul_add, ← mul_div_assoc, mul_one, mr, mul_div_cancel_right₀ _ rr.ne']
  have R1 : 1 ≤ R := by linarith [mul_pos rm ht]
  have band (i : ℕ) :
      (i : ℝ) - w ≤ m * center m r i ∧ m * center m r i ≤ (i : ℝ) + w := by
    have eq : (m : ℝ) * center m r i = ((↑(i/w) : ℝ) + 1/2) * w := by
      change (m : ℝ) * (((↑(i/w) : ℝ) + 1/2) / r) = _
      rw [mr, mul_assoc, mul_div_cancel₀ _ rr.ne', mul_comm]
    rw [eq]
    have lo : (↑(i/w) : ℝ) * w ≤ i := by exact_mod_cast Nat.div_mul_le_self i w
    have hi : (i : ℝ) < (↑(i/w) : ℝ) * w + w := by exact_mod_cast Nat.lt_div_mul_add hw
    constructor <;> linarith
  have right (z : ℝ) (hz : 1 ≤ z) : clip 1 z = 1 := by
    dsimp [clip]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+z), abs_of_nonpos (by linarith : 1-z ≤ 0)]
    ring
  have left (z : ℝ) (hz : z ≤ -1) : clip 1 z = -1 := by
    dsimp [clip]
    rw [abs_of_nonpos (by linarith : 1+z ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 1-z)]
    ring
  have clip_bdd (z : ℝ) : -1 ≤ clip 1 z ∧ clip 1 z ≤ 1 := by
    rcases le_total 1 z with hz | hz
    · rw [right z hz]; constructor <;> norm_num
    rcases le_total z (-1) with hn | hn
    · rw [left z hn]; constructor <;> norm_num
    dsimp [clip]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+z), abs_of_nonneg (by linarith : 0 ≤ 1-z)]
    constructor <;> linarith
  let E (i : ℕ) := (spoke r θ i - (if i < m then (1 : ℝ) else -1)) ^ 2
  let S := (Finset.range (2*m)).filter fun (i : ℕ) => (m : ℝ) - R ≤ i ∧ (i : ℝ) ≤ m + R
  have vanishes (i : ℕ) (hi : i ∈ Finset.range (2*m)) (hn : i ∉ S) : E i = 0 := by
    have bad : ¬ ((m : ℝ) - R ≤ i ∧ (i : ℝ) ≤ m + R) :=
      fun hi' => hn (Finset.mem_filter.mpr ⟨hi, hi'⟩)
    by_cases lt : i < m
    · have lti : (i : ℝ) < m := by exact_mod_cast lt
      have h1 : 1 ≤ (1 - center m r i) / θ := by
        apply (le_div_iff₀ ht).mpr
        apply le_of_mul_le_mul_left _ rm
        have h2 := lt_of_not_ge (fun z => bad ⟨z, by linarith⟩)
        linarith [(band i).2]
      simp [E, spoke, lt, right _ h1]
    · have ge : (m : ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt lt
      have h1 : (1 - center m r i) / θ ≤ -1 := by
        apply (div_le_iff₀ ht).mpr
        apply le_of_mul_le_mul_left _ rm
        have h2 := lt_of_not_ge (fun z => bad ⟨by linarith, z⟩)
        linarith [(band i).1]
      simp [E, spoke, lt, left _ h1]
  have card : (S.card : ℝ) ≤ 4 * R := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.card_empty, Nat.cast_zero]; linarith
    have incl : S ⊆ Finset.Icc (S.min' hs) (S.max' hs) := fun i hi =>
      Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hc := Finset.card_le_card incl
    rw [Nat.card_Icc] at hc
    have hspan : S.card + S.min' hs ≤ S.max' hs + 1 := by
      have hh := S.min'_le_max' hs
      omega
    have hspan' : (S.card : ℝ) + S.min' hs ≤ (S.max' hs : ℝ) + 1 := by exact_mod_cast hspan
    linarith [(Finset.mem_filter.mp (S.min'_mem hs)).2.1,
      (Finset.mem_filter.mp (S.max'_mem hs)).2.2]
  change (∑ i : Fin (2*m), E i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_subset (Finset.filter_subset _ _) vanishes]
  calc
    _ ≤ ∑ _i ∈ S, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hclip : -1 ≤ spoke r θ i ∧ spoke r θ i ≤ 1 := clip_bdd _
      dsimp [E]
      split <;> nlinarith [hclip.1, hclip.2]
    _ = S.card * (4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * (m : ℝ) * (θ + 1 / (r : ℝ)) := by unfold R at card; linarith only [card]

