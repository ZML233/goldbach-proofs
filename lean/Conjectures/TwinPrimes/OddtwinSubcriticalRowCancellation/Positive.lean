import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect
import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Lift
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SubCompress

open Hat EightSecondProof Finset
open DswCubicOT DswCubicOT.Mark DswCubicOT.RoughDiscrepancy
open scoped Classical
noncomputable section

private def mainPart (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if (∀ x ∈ m, 1/10 ≤ (x:ℝ)/n) ∧ (m.sum:ℝ)/n ∈ I then 1 else 0

private lemma major_bundle (I : Set ℝ) (n : ℕ) :
    major I n = HatBox.bundle (mainPart I n)
      (HatBox.probe (1/100) (1/100) n) (HatBox.probe (1/100) (1/100) n) := by
  funext m
  let d : ↥(mLabels m) → ℕ := fun x => x.1.1
  let v := HatBox.probe (1/100) (1/100) n
  have hd : (univ : Finset ↥(mLabels m)).val.map d = m := TPLowSq.stored m
  have he := OddtwinHalfOddPeelingProof.as_fin d univ
    (fun a z => mainPart I n a * (RemainderLift.tr v z * RemainderLift.tr v z))
  rw [hd, show (univ : Finset ↥(mLabels m)).powerset = univ by
    ext S
    exact iff_of_true (mem_powerset.mpr (subset_univ S)) (mem_univ S)] at he
  refine Eq.trans ?_ he
  unfold major
  refine sum_congr rfl fun U _ => ?_
  have hsum : ((U.val.map d).sum:ℝ)/n = Hat.mass n m U := by
    unfold Hat.mass
    rw [← sum_div, ← Nat.cast_sum]
    rfl
  have hu : (∀ x ∈ U.val.map d, 1/10 ≤ (x:ℝ)/n) ↔
      (∀ x ∈ U, 1/10 ≤ (x.1.1:ℝ)/n) := by simp [d]
  have hv : RemainderLift.tr v ((univ \ U).val.map d) = Hat.P (1/100) (1/100) n m U :=
    HatBox.tr_eq (1/100) (1/100) n d U
  simp only [mainPart, hsum, hu, hv, sq, ite_mul, one_mul, zero_mul]

private lemma gate_bd (J : Set ℝ) (n : ℕ) (m : Multiset ℕ) :
    |gate J n m| ≤ 1 * (2:ℝ)^m.card := by
  unfold gate
  split
  · refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => (1:ℝ)) fun U _ => ?_).trans_eq ?_)
    · split <;> norm_num
    · simp [Fintype.card_finset, card_mLabels]
  · rw [abs_zero]
    positivity

private lemma model_measure_eq (κ : ℝ) (n : ℕ) (g : Multiset ℕ → ℝ) :
    model κ n g = modelMeasure κ n g := by
  unfold model modelMeasure lambdaWeight
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]

set_option maxHeartbeats 900000 in
lemma positive (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (I J : Set ℝ) (hi : Inside I) (_hj : Inside J) :
    Hat.Vanish (F := F) (fun κ n s h => Hat.dir κ n s h (major I n) (gate J n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  let R : ℝ := 42/100 + (1/100 + 1/100)
  have hs : ∀ (n : ℕ) (m : Multiset ℕ), R < (m.sum:ℝ)/n → RemainderLift.tr (major I n) m = 0 := by
    intro n m hm
    rw [major_bundle]
    refine HatBox.bundle_high n _ _ _ (42/100) (1/100) ?_ ?_ ?_ m hm
    · intro a ha
      unfold mainPart at ha
      split at ha
      next h => exact (hi _ h.2).2
      next => exact (ha rfl).elim
    · exact HatBox.probe_sup le_rfl _ _
    · exact HatBox.probe_sup le_rfl _ _
  have hb : ∀ n (m : Multiset ℕ), |RemainderLift.tr (major I n) m| ≤ 8^m.card := by
    intro n m
    rw [major_bundle]
    have hv := HatBox.probe_bd (1/100) (1/100) (by norm_num) n
    refine HatBox.bundle_bd _ _ _ ?_ hv hv m
    intro s
    unfold mainPart
    split <;> norm_num
  have hv := HatBox.vanishBundle hq (R := R) (by unfold R; norm_num)
    (by unfold R; norm_num) zero_le_one (major I) (gate J) hs hb (gate_bd J)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  unfold Hat.dir
  rw [model_measure_eq, model_measure_eq]
  exact hn s h ((BoxUnsigned.good_iff n s h).mp hh)

end
end SubCompress
