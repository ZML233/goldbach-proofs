import Mathlib
open Finset
private theorem layers (x : ℤ) (M : ℕ) (hx : |x| ≤ (M:ℤ)) :
    (∑ h ∈ range M, if (h:ℤ) < |x| then (1:ℤ) else 0) = |x| := by
  have eq : (range M).filter (fun h : ℕ => (h:ℤ) < |x|) = range x.natAbs := by
    ext h
    simp only [mem_filter,mem_range]
    have a : (x.natAbs : ℤ) = |x| := by simp
    omega
  rw [← sum_filter,eq]
  simp

private theorem swap (E J : Finset ℕ) (A : ℕ → Finset ℕ) (x : ℕ → ℤ) :
    (∑ i ∈ E, ((J.filter (fun j => i ∈ A j)).card:ℤ) * |x i|) =
      ∑ j ∈ J, ∑ i ∈ E ∩ A j, |x i| := by
  calc
    _ = ∑ i ∈ E, ∑ j ∈ J, if i ∈ A j then |x i| else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_filter,filter_mem_eq_inter]

set_option maxHeartbeats 1400000 in
private theorem cancelLayers : (by
  classical
  exact
    ∀ (E J : Finset ℕ) (A : ℕ → Finset ℕ),
      let deg := fun i => ((J.filter (fun j => i ∈ A j)).card : ℤ)
      let loss := fun T : Finset ℕ => (∑ i ∈ T, deg i) -
        ((J.filter (fun j => (T ∩ A j).Nonempty)).card : ℤ)
      ∀ (x : ℕ → ℤ) (M : ℕ), (∀ i ∈ E, |x i| ≤ (M : ℤ)) →
      (∑ i ∈ E, deg i * |x i|) ≤
        (∑ j ∈ J, |∑ i ∈ E ∩ A j, x i|) +
        2 * ∑ h ∈ Finset.range M, loss (E.filter (fun i => (h : ℤ) < |x i|))) := by
  classical
  intro E J A deg loss x M hx
  let T := fun h : ℕ => E.filter (fun i => (h:ℤ) < |x i|)
  let y := fun (h j : ℕ) => if (T h ∩ A j).Nonempty then (1:ℤ) else 0
  have total : (∑ h ∈ range M, ∑ i ∈ T h, deg i) = ∑ i ∈ E, deg i * |x i| := by
    unfold T
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have h := congrArg (deg i * ·) (layers (x i) M (hx i hi))
    simpa only [mul_sum,mul_ite,mul_one,mul_zero] using h
  have gap : (∑ h ∈ range M, loss (T h)) = (∑ i ∈ E, deg i * |x i|) -
      ∑ j ∈ J, ∑ h ∈ range M, y h j := by
    unfold loss
    rw [sum_sub_distrib,total,sum_comm (s:=J) (t:=range M)]
    congr 1
    exact sum_congr rfl fun h _ => by unfold y; rw [← sum_filter]; simp
  have point (j : ℕ) :
      2 * (∑ h ∈ range M, y h j) ≤ |∑ i ∈ E ∩ A j, x i| + ∑ i ∈ E ∩ A j, |x i| := by
    by_cases ne : (E ∩ A j).Nonempty
    · obtain ⟨i,hi,large⟩ := (E ∩ A j).exists_max_image (fun k => |x k|) ne
      have l : (∑ h ∈ range M, y h j) ≤ |x i| := by
        refine le_trans ?_ (layers (x i) M (hx i (mem_inter.mp hi).1)).le
        refine sum_le_sum fun h _ => ?_
        unfold y
        split
        · next q =>
            obtain ⟨k,hk⟩ := q
            obtain ⟨hk,ha⟩ := mem_inter.mp hk
            obtain ⟨he,lt⟩ := mem_filter.mp hk
            rw [if_pos (lt_of_lt_of_le lt (large k (mem_inter.mpr ⟨he,ha⟩)))]
        split <;> omega
      rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun i => |x i|) hi]
      have a := abs_sum_le_sum_abs x ((E ∩ A j).erase i)
      have b := abs_sub (x i + ∑ k ∈ (E ∩ A j).erase i, x k) (∑ k ∈ (E ∩ A j).erase i, x k)
      rw [add_sub_cancel_right] at b
      linarith!
    have z (h) : y h j = 0 := by
      unfold y
      refine if_neg ?_
      rintro ⟨k,hk⟩
      obtain ⟨ht,ha⟩ := mem_inter.mp hk
      exact ne ⟨k,mem_inter.mpr ⟨(mem_filter.mp ht).1,ha⟩⟩
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp [z]
  have a := sum_le_sum (s:=J) fun j _ => point j
  rw [← mul_sum,sum_add_distrib,← swap] at a
  change (∑ i ∈ E, deg i * |x i|) ≤ _ + 2 * ∑ h ∈ range M, loss (T h)
  rw [gap]
  unfold deg
  omega

set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Hpw23aTailAudit : (by
  classical
  exact
    ∀ (E J : Finset ℕ) (A : ℕ → Finset ℕ),
      let deg := fun i => ((J.filter (fun j => i ∈ A j)).card : ℤ)
      let loss := fun T : Finset ℕ => (∑ i ∈ T, deg i) -
        ((J.filter (fun j => (T ∩ A j).Nonempty)).card : ℤ)
      ∀ (S : Finset ℕ) (x : ℕ → ℤ) (M : ℕ) (d D b z : ℤ),
      S ⊆ E → 0 ≤ b → 2*b < d →
      (∀ i ∈ S, |x i| ≤ (M : ℤ) ∧ d ≤ deg i) →
      (∀ i ∈ E \ S, deg i ≤ D) →
      (∀ T ⊆ S, loss T ≤ b * (T.card : ℤ) + z) →
      (d - 2*b) * (∑ i ∈ S, |x i|) ≤
        (∑ j ∈ J, |∑ i ∈ E ∩ A j, x i|) +
        D * (∑ i ∈ E \ S, |x i|) + 2 * (M : ℤ) * z) := by
  classical
  intro E J A deg loss S x M d D b z hs hb hd hn hu hL
  have low := cancelLayers S J A x M (fun i hi => (hn i hi).1)
  let T := fun h : ℕ => S.filter (fun i => (h:ℤ) < |x i|)
  have total : (∑ h ∈ range M, ((T h).card : ℤ)) = ∑ i ∈ S, |x i| := by
    trans ∑ h ∈ range M, ∑ i ∈ S, if (h:ℤ) < |x i| then (1:ℤ) else 0
    · exact sum_congr rfl fun h _ => by rw [← sum_filter]; simp [T]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => layers _ _ (hn i hi).1
  have up : (∑ h ∈ range M, loss (T h)) ≤ b * (∑ i ∈ S, |x i|) + M*z := by
    have w := sum_le_sum (s:=range M) fun h _ => hL (T h) (filter_subset _ _)
    rw [sum_add_distrib,← mul_sum,total] at w
    simpa using w
  have lo : d * (∑ i ∈ S, |x i|) ≤ ∑ i ∈ S, deg i * |x i| := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hn i hi).2 (abs_nonneg _)
  have tail : (∑ j ∈ J, ∑ i ∈ (E \ S) ∩ A j, |x i|) ≤ D * ∑ i ∈ E \ S, |x i| := by
    rw [← swap,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hu i hi) (abs_nonneg _)
  have tri : (∑ j ∈ J, |∑ i ∈ S ∩ A j, x i|) ≤ (∑ j ∈ J, |∑ i ∈ E ∩ A j, x i|) +
      ∑ j ∈ J, ∑ i ∈ (E \ S) ∩ A j, |x i| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have sub : S ∩ A j ⊆ E ∩ A j := inter_subset_inter hs Subset.rfl
    have w := sum_sdiff (f:=x) sub
    have e : (E ∩ A j) \ (S ∩ A j) = (E \ S) ∩ A j := by
      ext; simp only [mem_sdiff,mem_inter]; tauto
    rw [e] at w
    have a := abs_sum_le_sum_abs x ((E \ S) ∩ A j)
    have p := abs_sub (∑ i ∈ E ∩ A j, x i) (∑ i ∈ (E \ S) ∩ A j, x i)
    rw [show (∑ i ∈ E ∩ A j, x i) - (∑ i ∈ (E \ S) ∩ A j, x i) =
      (∑ i ∈ S ∩ A j, x i) by linarith] at p
    exact p.trans (add_le_add le_rfl a)
  change (∑ i ∈ S, deg i * |x i|) ≤ (∑ j ∈ J, |∑ i ∈ S ∩ A j, x i|) +
    2 * ∑ h ∈ range M, loss (T h) at low
  linarith
