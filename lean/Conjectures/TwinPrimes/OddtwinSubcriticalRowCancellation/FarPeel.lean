import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.ReducedPeel

namespace SubCompress
open Hat SubRectSelected Finset EightSecondProof
open scoped Classical
noncomputable section

private def rectMark (c : ℝ) (J : Set ℝ) : Hat.Mark :=
  fun n {_} [_] deg S =>
    let t := ∑ j ∈ S, (deg j : ℝ) / n
    if t ∈ J then w c t else 0

private lemma rect_valid (c : ℝ) (J : Set ℝ) (l e : ℝ)
    (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e) : Valid l e (rectMark c J) := by
  constructor
  · intro n ι η _ _ f deg S hf
    simp only [rectMark, Function.comp_apply, sum_image hf.injOn]
  · intro n ι _ deg S h
    dsimp only [rectMark] at h
    split at h
    next ht => exact hJ _ ht
    next => exact (h rfl).elim

private lemma rect_mark_eq (c : ℝ) (J : Set ℝ) (n : ℕ) :
    Hat.Z (rectMark c J) n = B c J n := by
  funext m
  unfold Hat.Z B raw
  refine sum_congr rfl fun S _ => ?_
  simp only [rectMark, mass, ite_mul, zero_mul]
  exact if_congr Iff.rfl rfl rfl

private def supported (f : ℕ → Multiset ℕ → ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if 0 < n ∧ m.sum = n then f n m else 0

lemma rect_w_bound (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J) (t : ℝ) (ht : t ∈ J) :
    |w c t| ≤ 1 :=
  w_bound c hc t ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) (hj t ht).1,
      (hj t ht).2.trans (by norm_num)⟩

private lemma supported_growth (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J)
    (f : ℕ → Multiset ℕ → ℝ) (hf : ∀ n m, |f n m| ≤ 6*(8:ℝ)^m.card) :
    Growth (supported f) (rectMark c J) := by
  refine Or.inr ⟨?_, ?_⟩
  · intro n m
    unfold supported
    split
    · exact hf n m
    · rw [abs_zero]
      positivity
  · intro n ι _ deg S
    dsimp only [rectMark]
    split
    next ht => exact rect_w_bound c hc J hj _ ht
    next => norm_num

private lemma supported_emp {F : Type} [Field F] [Fintype F] (c : ℝ) (J : Set ℝ)
    (f : ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (hn : 0 < n) (s : Fˣ) (h : Polynomial F) :
    emp κ n s h (f n) (B c J n) =
      emp κ n s h (supported f n) (Hat.Z (rectMark c J) n) := by
  rw [rect_mark_eq]
  unfold emp
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  have hx : Hat.enc n x ∈ FqtShort.mon F n := by
    rw [FqtShort.mon, FqtShort.low, image_image]
    exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hs : (Hat.typ (Hat.enc n x)).sum = n :=
    (Polynomial.sum_natDegree_normalizedFactors (Hat.enc n x)).trans (FqtShort.mem_mon.mp hx).2
  rw [supported, ite_eq_left (And.intro hn hs)]

private lemma remove_power_gen {F : Type} [Field F] (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ)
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

lemma peel_rect (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (c : ℝ) (hc : 0 < c)
    (J : Set ℝ) (hj : Inside J) (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hle : l < e)
    (he : d + 2*e < 1) (h4 : 4*d < 1+l) (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e)
    (f : ℕ → Multiset ℕ → ℝ) (hf : ∀ n m, |f n m| ≤ 6*(8:ℝ)^m.card)
    (hs : ∀ n : ℕ, 0 < n → ∀ m : Multiset ℕ, m.sum = n →
      (∀ j ∈ m, d ≤ (j : ℝ) / n) → f n m = 0) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (f n) (B c J n)) := by
  have hz (n : ℕ) (m : Multiset ℕ) (hm : ∀ j ∈ m, d ≤ (j : ℝ) / n) :
      supported f n m = 0 := by
    unfold supported
    split
    next h => exact hs n h.1 m h.2 hm
    next => rfl
  have hv : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (supported f n) (Hat.Z (rectMark c J) n)) := by
    apply remove_power_gen
    exact SubRectClosed.peel F h2 d l e hd hl h4 hle he
      (fun _ => supported f) (fun _ => rectMark c J)
      (fun _ _ _ => rect_valid c J l e hJ) (fun _ _ _ => hz)
      (fun _ _ _ => supported_growth c hc J hj f hf)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ, Filter.eventually_gt_atTop (0 : ℕ)] with n hn hn0 s h hh
  rw [supported_emp c J f κ n hn0 s h]
  exact hn s h hh

end
end SubCompress
