import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Odd
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.ReducedPeel

namespace Compress
open Hat LowerRectSelected EightSecondProof Finset
open scoped Classical
noncomputable section

private def lowMark (c : ℝ) : Hat.Mark :=
  fun n {_} [_] deg S =>
    let t := ∑ j ∈ S, (deg j : ℝ) / n
    if t ∈ low then w c t else 0

private lemma low_valid (c : ℝ) : Valid (6/25) (1/3) (lowMark c) := by
  constructor
  · intro n ι η _ _ f deg S hf
    simp only [lowMark, Function.comp_apply, sum_image hf.injOn]
  · intro n ι _ deg S h
    dsimp only [lowMark] at h
    split at h
    next ht => exact ⟨ht.1, ht.2.le⟩
    next => exact (h rfl).elim

private lemma low_mark_eq (c : ℝ) (n : ℕ) : Hat.Z (lowMark c) n = B c low n := by
  funext m
  unfold Hat.Z B raw
  refine sum_congr rfl fun S _ => ?_
  simp only [lowMark, mass, ite_mul, zero_mul]
  exact if_congr Iff.rfl rfl rfl

private def remainder (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if 0 < n ∧ m.sum = n then B c high n m - sel (φ c) (1/2) n m else 0

private lemma remainder_zero (c : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hmin : ∀ j ∈ m, 3/10 ≤ (j : ℝ) / n) : remainder c n m = 0 := by
  unfold remainder
  split
  next h => exact sub_eq_zero.mpr (high_eq c n h.1 m h.2 hmin)
  next => rfl

private lemma remainder_growth (c : ℝ) (hc : 0 < c) : Growth (remainder c) (lowMark c) := by
  refine Or.inr ⟨?_, ?_⟩
  · intro n m
    unfold remainder
    split
    · have hw : ∀ t ∈ high, |w c t| ≤ 1 := by
        intro t ht
        apply w_bound c hc
        unfold high at ht
        constructor <;> linarith only [ht.1, ht.2]
      refine (abs_sub _ _).trans ?_
      have ha : |B c high n m| ≤ (2 : ℝ)^m.card := raw_bound high (w c) hw n m
      have hb := sel_bound (φ c) (φ_bound c hc) (1/2) n m
      have hpow : (2 : ℝ)^m.card ≤ (8 : ℝ)^m.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith only [ha, hb, hpow, abs_nonneg (B c high n m)]
    · rw [abs_zero]
      positivity
  · intro n ι _ deg S
    dsimp only [lowMark]
    split
    next ht =>
      apply w_bound c hc
      unfold low at ht
      constructor <;> linarith only [ht.1, ht.2]
    next => norm_num

private lemma enc_sum {F : Type} [Field F] [Fintype F] (n : ℕ) (x : Fin n → F) :
    (Hat.typ (Hat.enc n x)).sum = n := by
  have hx : Hat.enc n x ∈ FqtShort.mon F n := by
    rw [FqtShort.mon, FqtShort.low, image_image]
    exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
  exact (Polynomial.sum_natDegree_normalizedFactors (Hat.enc n x)).trans
    (FqtShort.mem_mon.mp hx).2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private lemma remainder_emp {F : Type} [Field F] [Fintype F] (c κ : ℝ)
    (n : ℕ) (hn : 0 < n) (s : Fˣ) (h : Polynomial F) :
    emp κ n s h (B c high n) (B c low n) - emp κ n s h (sel (φ c) (1/2) n) (B c low n) =
      emp κ n s h (remainder c n) (Hat.Z (lowMark c) n) := by
  rw [low_mark_eq]
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  have hx : 0 < n ∧ (typ (enc n x)).sum = n := ⟨hn, enc_sum n x⟩
  rw [remainder, ite_eq_left hx, ite_sub_ite, sub_self, sub_mul]

-- 上游估计用筛比的 512 次方，取正实数根即可还原原筛比。
private lemma remove_power {F : Type} [Field F] (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ)
    (hv : Vanish (F := F) (fun κ => H (κ^512))) : Vanish (F := F) H := by
  intro ε hε
  obtain ⟨k, hk, hk'⟩ := hv ε hε
  refine ⟨k^512, pow_pos hk _, fun κ hκ hκk => ?_⟩
  let η := κ ^ ((↑(512 : ℕ) : ℝ)⁻¹)
  have hη : 0 < η := Real.rpow_pos_of_pos hκ _
  have he : η^512 = κ := Real.rpow_inv_natCast_pow hκ.le (by decide : (512 : ℕ) ≠ 0)
  have hηk : η ≤ k := (pow_le_pow_iff_left₀ hη.le hk.le (by decide : (512 : ℕ) ≠ 0)).mp
    (he.trans_le hκk)
  simpa only [he] using hk' η hη hηk

lemma peel (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    Vanish (F := F) (fun κ n s h =>
      emp κ n s h (B c high n) (B c low n) - emp κ n s h (sel (φ c) (1/2) n) (B c low n)) := by
  have hv : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (remainder c n) (Hat.Z (lowMark c) n)) := by
    apply remove_power
    exact LowerRectClosed.peel F h2 (3/10) (6/25) (1/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => remainder c) (fun _ => lowMark c)
      (fun _ _ _ => low_valid c) (fun _ _ _ => remainder_zero c)
      (fun _ _ _ => remainder_growth c hc)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk, Filter.eventually_gt_atTop (0 : ℕ)] with n hn hn0 s h hh
  rw [remainder_emp c κ n hn0 s h]
  exact hn s h hh

end
end Compress
