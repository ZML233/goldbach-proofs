import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem total_lt_modulus {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    (e : E) (he : e ∈ box A B P Q) : total e < Y ^ 4801 := by
  simp only [box, mem_product, pr, mem_filter, mem_Ioc] at he
  have hY : 32 < Y := lt_of_lt_of_le (by decide : 32 < 10^10) s.big
  calc
    total e ≤ 4*A * (4*P) + 4*B * (4*Q) :=
      Nat.add_le_add (Nat.mul_le_mul he.1.1.2 he.2.1.1.2)
        (Nat.mul_le_mul he.1.2.1.2 he.2.2.1.2)
    _ = 16 * (A*P) + 16 * (B*Q) := by ring
    _ = 32 * Y^4800 := by rw [s.ap, s.bq, ← add_mul]
    _ < Y ^ 4801 := by
      rw [pow_succ Y 4800, mul_comm (Y ^ 4800)]
      exact Nat.mul_lt_mul_of_pos_right hY (pow_pos (by omega) _)

private theorem parse_groups (ha : parseGoal) (F : Finset E) (k : E → ℕ)
    (J : Finset ℕ) (z : E → ℝ) (N : ℕ)
    (hn : ∀ e ∈ F, total e < N) (hk : ∀ e ∈ F, k e ∈ J) :
    (N : ℝ) * sdev F (fun e => (total e, k e)) z =
      ∑ r ∈ range N, ∑ p ∈ J,
        ‖∑ e ∈ F.filter (fun e => k e = p), (z e : ℂ) * ph (total e * freq N r)‖^2 := by
  have sub : F.image (fun e => (total e, k e)) ⊆ range N ×ˢ J := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_range.mpr (hn e he), hk e he⟩
  unfold sdev
  rw [sum_subset sub, sum_product_right, mul_sum, sum_comm (s := range N)]
  · refine sum_congr rfl fun p _ => ?_
    rw [ha _ total z N (fun e he => hn e (mem_filter.mp he).1)]
    simp only [filter_filter, Prod.mk.injEq, and_comm]
  · intro i _ hi
    have hempty : F.filter (fun e => (total e, k e) = i) = ∅ := by
      exact filter_eq_empty_iff.mpr fun e he hi' => hi (mem_image.mpr ⟨e, he, hi'⟩)
    simp [hempty]

private theorem ph_add_pair (a b p q : ℕ) (t : ℝ) :
    ph ((total ((a,b),(p,q)) : ℝ) * t) = ph (a * (p*t)) * ph (b * (q*t)) := by
  simp only [total, ph, Nat.cast_add, Nat.cast_mul]
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem sum_pairs (Y A B : ℕ) (J K : Finset ℕ) (t : ℝ) :
    (∑ e ∈ (Ioc A (4*A) ×ˢ pr B) ×ˢ (J ×ˢ K),
      (weight Y e : ℂ) * ph (total e * t)) =
    full (Ioc A (4*A)) J (x Y) t * full (pr B) K (fun _ => 1) t := by
  unfold full
  rw [sum_product_right, sum_product, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold series
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [weight, ph_add_pair, Complex.ofReal_one, one_mul, mul_assoc]

theorem parseBox (ha : parseGoal) {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
    let N := Y^4801
    (N:ℝ) * sdev (box A B P Q) row (weight Y) =
      (∑ r ∈ range N, ‖vq B Q (freq N r)‖^2 * leftE Y A P (freq N r)) ∧
    (N:ℝ) * sdev (box A B P Q) col (weight Y) =
      (∑ r ∈ range N, ‖u Y A P (freq N r)‖^2 * rightE B Q (freq N r)) := by
  let N := Y^4801
  constructor
  · unfold row
    rw [parse_groups ha _ (fun e => e.2.1) (pr P) _ N (total_lt_modulus s)
      (fun e he => (mem_product.mp (mem_product.mp he).2).1)]
    refine sum_congr rfl fun r _ => ?_
    unfold leftE spec
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hrow : (box A B P Q).filter (fun e => e.2.1 = p) =
        (Ioc A (4*A) ×ˢ pr B) ×ˢ ({p} ×ˢ pr Q) := by
      ext e
      simp only [box, mem_filter, mem_product, mem_singleton]
      grind
    rw [hrow, sum_pairs, norm_mul, mul_pow, mul_comm]
    simp only [N, vq, full, sum_singleton]
  · unfold col
    rw [parse_groups ha _ (fun e => e.2.2) (pr Q) _ N (total_lt_modulus s)
      (fun e he => (mem_product.mp (mem_product.mp he).2).2)]
    refine sum_congr rfl fun r _ => ?_
    unfold rightE spec
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hcol : (box A B P Q).filter (fun e => e.2.2 = q) =
        (Ioc A (4*A) ×ˢ pr B) ×ˢ (pr P ×ˢ {q}) := by
      ext e
      simp only [box, mem_filter, mem_product, mem_singleton]
      grind
    rw [hcol, sum_pairs, norm_mul, mul_pow]
    simp only [N, u, full, sum_singleton]

end Mx
