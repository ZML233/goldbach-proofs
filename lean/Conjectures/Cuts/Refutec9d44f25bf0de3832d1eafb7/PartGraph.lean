import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private def nearRows (u : V → ℝ) (K : ℕ) (W : ℝ) (i : V) : Finset ℕ :=
  (range (K+1)).filter fun j => |u (i.1, j) - u i| ≤ 2*W

private theorem neighbor_bound (L : Finset E) (u v : V → ℝ) (K R : ℕ) (W : ℝ)
    (hp : ∀ e ∈ L, e.2.1 ≤ K)
    (hL : ∀ e ∈ L, |u (row e) - -v (col e)| ≤ W ∧ (nearRows u K W (row e)).card < R)
    (i : V) (hi : i ∈ L.image row) :
    ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  refine le_trans (card_le_card (t := (nearRows u K W (row a)).image
    (fun j => ((row a).1, j))) ?_) (card_image_le.trans (hL a ha).2.le)
  intro b hb
  obtain ⟨e, he, rfl⟩ := mem_image.mp hb
  obtain ⟨heL, f, hfL, hrow, hcol⟩ := mem_filter.mp he
  have ht : (row a).1 = (row e).1 := by
    rw [← hrow]
    change (col f).1 = (col e).1
    exact congrArg Prod.fst hcol
  refine mem_image.mpr ⟨(row e).2, ?_, by rw [ht]⟩
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (hp e heL)), ?_⟩
  rw [ht, Prod.mk.eta, ← hrow]
  calc
    _ ≤ |u (row e) - -v (col f)| + |-v (col f) - u (row f)| := abs_sub_le _ _ _
    _ ≤ W + W := by
      have hec := (hL e heL).1
      rw [← hcol] at hec
      rw [abs_sub_comm (-v (col f))]
      exact add_le_add hec (hL f hfL).1
    _ = 2*W := (two_mul W).symm

private theorem edge_error (x t y W : ℝ) (p : Prop) [Decidable p]
    (hx : |x| ≤ W / 2) (hy : |t - y| ≤ |t|)
    (hsmall : |t| ≤ W → ¬p → y = t) :
    |x - y| ≤ 3 * |x - t| + (if p then W else 0) := by
  have hn := abs_nonneg (x - t)
  refine (abs_sub_le x t y).trans ?_
  by_cases ht : |t| ≤ W
  · by_cases hp : p
    · rw [ite_eq_left hp]
      linarith only [hn, hy, ht]
    · rw [ite_eq_right hp, hsmall ht hp, sub_self, abs_zero]
      linarith only [hn]
  · have hb := abs_sub_le t x 0
    rw [sub_zero, sub_zero, abs_sub_comm t x] at hb
    split <;> linarith only [hx, hy, ht, hb, abs_nonneg x]

private theorem deviation_bound (F : Finset E) (r : E → V) (z : E → ℝ)
    (a : V → ℝ) (B : ℝ) (ha : ∀ i, |a i| ≤ B) :
    |∑ e ∈ F, z e * a (r e)| ≤ B * dev F r z := by
  have hmap : ∀ e ∈ F, r e ∈ F.image r := fun _ he => mem_image_of_mem r he
  rw [← sum_fiberwise_of_maps_to hmap (fun e => z e * a (r e))]
  unfold dev
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have hf : (∑ e ∈ F.filter (fun e => r e = i), z e * a (r e)) =
      (∑ e ∈ F.filter (fun e => r e = i), z e) * a i := by
    rw [sum_mul]
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [hf, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)

private theorem graph_sum (F : Finset E) (u v a b : V → ℝ) (z : E → ℝ) (W B : ℝ)
    (P : E → Prop) [DecidablePred P] (hz : ∀ e ∈ F, |z e| ≤ 10)
    (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (herr : ∀ e ∈ F, |w e - (a (row e) - b (col e))| ≤
      3 * err u v e + (if P e then W else 0)) :
    |∑ e ∈ F, z e * w e| ≤ 30 * (∑ e ∈ F, err u v e) + 10*W*(F.filter P).card +
      B * (dev F row z + dev F col z) := by
  let d (e : E) := w e - (a (row e) - b (col e))
  have hd : |∑ e ∈ F, z e * d e| ≤
      30 * (∑ e ∈ F, err u v e) + 10*W*(F.filter P).card := by
    calc
      _ ≤ ∑ e ∈ F, |z e * d e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ F, 10 * (3 * err u v e + (if P e then W else 0)) := by
        refine sum_le_sum fun e he => ?_
        rw [abs_mul]
        exact mul_le_mul (hz e he) (herr e he) (abs_nonneg _) (by norm_num)
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter P (fun _ => W),
          sum_const, nsmul_eq_mul]
        ring
  have heq : (∑ e ∈ F, z e * w e) = (∑ e ∈ F, z e * d e) +
      ((∑ e ∈ F, z e * a (row e)) - ∑ e ∈ F, z e * b (col e)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold d
    ring
  rw [heq, mul_add B]
  refine (abs_add_le _ _).trans (add_le_add hd ?_)
  exact (abs_sub _ _).trans (add_le_add (deviation_bound F row z a B ha)
    (deviation_bound F col z b B hb))

theorem graph (F : Finset E) (u v : V → ℝ) (z : E → ℝ) (W : ℝ) (R K : ℕ) (hw : 0 < W) (hr : 0 < R)
 (hp : ∀ e ∈ F, e.2.1 ≤ K) (hz : ∀ e ∈ F, |z e| ≤ 10) (hc : ∀ e ∈ F, |w e| ≤ W/2)
 (compress : ∀ (s : Finset ℕ) (U : ℕ → ℝ) (W : ℝ), 0 < W → ∀ R : ℕ, 0 < R →
 ∃ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 8 * W * (s.card:ℝ) / R) ∧ (∀ t v, |(t-v)-(φ t-φ v)| ≤ |t-v|) ∧ ∀ i ∈ s, R ≤ (s.filter fun j => |U j - U i| ≤ 2*W).card → ∀ v, |U i - v| ≤ W → φ (U i) - φ v = U i - v)
 (light : ∀ (F L : Finset E) (R : ℕ), L ⊆ F → (∀ i ∈ L.image row, ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R) → L.card ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2) :
 ∃ l : ℕ, l ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2 ∧
 |∑ e ∈ F, z e * w e| ≤ 30 * (∑ e ∈ F, err u v e) + 10*W*l + (8*W*((K:ℝ)+1)/R) * (dev F row z + dev F col z) := by
  let P (e : E) := |u (row e) - -v (col e)| ≤ W ∧ (nearRows u K W (row e)).card < R
  let L := F.filter P
  have hsub : L ⊆ F := filter_subset _ _
  have hL : ∀ e ∈ L, P e := fun _ he => (mem_filter.mp he).2
  refine ⟨L.card, light F L R hsub (neighbor_bound L u v K R W
    (fun e he => hp e (hsub he)) hL), ?_⟩
  choose φ hφ using fun n : ℕ =>
    compress (range (K+1)) (fun j => u (n, j)) W hw R hr
  let a (i : V) := φ i.1 (u i)
  let b (i : V) := φ i.1 (-v i)
  have hbound (n : ℕ) (t : ℝ) : |φ n t| ≤ 8*W*((K:ℝ)+1)/R := by
    simpa only [card_range, Nat.cast_add, Nat.cast_one] using (hφ n).1 t
  refine graph_sum F u v a b z W (8*W*((K:ℝ)+1)/R) P hz
    (fun i => hbound i.1 (u i)) (fun i => hbound i.1 (-v i)) ?_
  intro e he
  have heq : err u v e = |w e - (u (row e) - -v (col e))| := by
    unfold err
    rw [sub_neg_eq_add, sub_add_eq_sub_sub]
  rw [heq]
  refine edge_error _ _ _ W (P e) (hc e he)
    ((hφ (total e)).2.1 (u (row e)) (-v (col e))) ?_
  intro ht hP
  have hmany : R ≤ (nearRows u K W (row e)).card :=
    le_of_not_gt fun h => hP ⟨ht, h⟩
  exact (hφ (total e)).2.2 e.2.1 (mem_range.mpr (Nat.lt_succ_of_le (hp e he)))
    hmany (-v (col e)) ht

end Mx
