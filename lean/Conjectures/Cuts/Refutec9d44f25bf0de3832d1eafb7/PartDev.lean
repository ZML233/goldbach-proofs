import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEstimates
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem sdev_edges_le_box {A B P Q : ℕ} (r : E → V)
    (hr : ∀ e, (r e).1 = total e) (z : E → ℝ) :
    sdev (edges A B P Q) r z ≤ sdev (box A B P Q) r z := by
  have hsub : edges A B P Q ⊆ box A B P Q := filter_subset _ _
  unfold sdev
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (image_subset_image hsub) (fun _ _ _ => sq_nonneg _))
  intro i hi
  obtain ⟨e, he, hei⟩ := mem_image.mp hi
  have hiEven : Even i.1 := by
    rw [← hei, hr]
    exact (mem_filter.mp he).2
  have hf : (edges A B P Q).filter (fun e => r e = i) =
      (box A B P Q).filter (fun e => r e = i) := by
    ext f
    simp only [edges, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [← hr f, h.2]
    exact hiEven
  rw [hf]

private theorem vertex_card_le {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    (r : E → V) (hr : ∀ e, r e = row e ∨ r e = col e) :
    ((edges A B P Q).image r).card ≤ Y^8005 := by
  have hY : 128 ≤ Y := le_trans (by decide) s.big
  have hpow (i j : ℕ) (hij : i ≤ j) (hi : Q ≤ Y^i) : Q ≤ Y^j :=
    hi.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hY) hij)
  have hQ : Q ≤ Y^3204 := hpow 3202 3204 (by decide) s.qh
  let S := Ioc 0 (32 * Y^4800) ×ˢ Ioc 0 (4 * Y^3204)
  have hsub : (edges A B P Q).image r ⊆ S := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    have hb := (mem_filter.mp he).1
    simp only [box, pr, mem_product, mem_filter, mem_Ioc] at hb
    obtain ⟨⟨⟨ha, ha'⟩, ⟨⟨hb, hb'⟩, _⟩⟩, ⟨⟨⟨hp, hp'⟩, _⟩, ⟨⟨hq, hq'⟩, _⟩⟩⟩ := hb
    have hp0 := lt_of_le_of_lt (Nat.zero_le _) hp
    have hq0 := lt_of_le_of_lt (Nat.zero_le _) hq
    have hn : total e ∈ Ioc 0 (32 * Y^4800) := by
      refine mem_Ioc.mpr ⟨?_, ?_⟩
      · exact Nat.add_pos_left (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) ha) hp0) _
      calc
        total e ≤ 4*A * (4*P) + 4*B * (4*Q) :=
          Nat.add_le_add (Nat.mul_le_mul ha' hp') (Nat.mul_le_mul hb' hq')
        _ = 16 * (A*P) + 16 * (B*Q) := by ring
        _ = 32 * Y^4800 := by rw [s.ap, s.bq, ← add_mul]
    rcases hr e with h | h
    · rw [h]
      exact mem_product.mpr ⟨hn, mem_Ioc.mpr ⟨hp0, hp'.trans (Nat.mul_le_mul_left _ s.ph)⟩⟩
    · rw [h]
      exact mem_product.mpr ⟨hn, mem_Ioc.mpr ⟨hq0, hq'.trans (Nat.mul_le_mul_left _ hQ)⟩⟩
  calc
    _ ≤ S.card := card_le_card hsub
    _ = (32 * Y^4800) * (4 * Y^3204) := by
      simp only [S, card_product, Nat.card_Ioc, Nat.sub_zero]
    _ = (32 * 4) * (Y^4800 * Y^3204) := mul_mul_mul_comm _ _ _ _
    _ ≤ Y * (Y^4800 * Y^3204) := Nat.mul_le_mul_right _ hY
    _ = Y^8005 := by rw [← pow_add, ← pow_succ']

private theorem dev_le_of_sdev_le {Y : ℕ} (hY : 1 ≤ (Y : ℝ))
    {F : Finset E} {r : E → V} {z : E → ℝ}
    (hc : (F.image r).card ≤ Y^8005) (hs : sdev F r z ≤ (Y : ℝ)^10988) :
    dev F r z ≤ (Y : ℝ)^9499 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    dev F r z ^ 2 ≤ ((F.image r).card : ℝ) * sdev F r z := by
      unfold dev sdev
      simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := F.image r)
        (f := fun i => |∑ e ∈ F.filter (fun e => r e = i), z e|)
    _ ≤ (Y : ℝ)^8005 * (Y : ℝ)^10988 :=
      mul_le_mul (by exact_mod_cast hc) hs (by unfold sdev; positivity) (by positivity)
    _ ≤ ((Y : ℝ)^9499)^2 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hY (by decide)

theorem deviations (hx : xBoundGoal)
 (he : ∀ {Y A B P Q : ℕ}, Scale Y A B P Q → (∀ a ∈ Ioc A (4*A), |x Y a| ≤ 10) →
 sdev (box A B P Q) row (weight Y) ≤ (Y:ℝ)^10988 ∧ sdev (box A B P Q) col (weight Y) ≤ (Y:ℝ)^10988)
 {Y A B P Q : ℕ} (s : Scale Y A B P Q)  :
 dev (edges A B P Q) row (weight Y) + dev (edges A B P Q) col (weight Y) ≤ (Y:ℝ)^9500 := by
  rcases (box A B P Q).eq_empty_or_nonempty with h | ⟨e, he'⟩
  · simp only [edges, h, filter_empty, dev, image_empty, sum_empty, add_zero]
    positivity
  have hx' : ∀ a ∈ Ioc A (4*A), |x Y a| ≤ 10 := by
    intro a ha
    obtain ⟨hab, hpq⟩ := mem_product.mp he'
    exact hx s ((a, e.1.2), e.2)
      (mem_product.mpr ⟨mem_product.mpr ⟨ha, (mem_product.mp hab).2⟩, hpq⟩)
  obtain ⟨hrow, hcol⟩ := he s hx'
  have hY : 2 ≤ (Y : ℝ) := by
    exact_mod_cast (show 2 ≤ Y from le_trans (by decide) s.big)
  have hY' : 1 ≤ (Y : ℝ) := le_trans (by norm_num) hY
  calc
    _ ≤ (Y : ℝ)^9499 + (Y : ℝ)^9499 := add_le_add
      (dev_le_of_sdev_le hY' (vertex_card_le s row (fun _ => Or.inl rfl))
        ((sdev_edges_le_box row (fun _ => rfl) _).trans hrow))
      (dev_le_of_sdev_le hY' (vertex_card_le s col (fun _ => Or.inr rfl))
        ((sdev_edges_le_box col (fun _ => rfl) _).trans hcol))
    _ = 2 * (Y : ℝ)^9499 := (two_mul _).symm
    _ ≤ (Y : ℝ) * (Y : ℝ)^9499 := mul_le_mul_of_nonneg_right hY (by positivity)
    _ = (Y : ℝ)^9500 := (pow_succ' _ 9499).symm

end Mx
