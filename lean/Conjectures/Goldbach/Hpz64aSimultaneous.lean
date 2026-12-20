import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz64aSimultaneous : (by
  classical
  exact
    ∀ (n k m : ℕ) (X : Fin m → Finset (Fin n) → ℚ) (t : Fin m → ℚ)
        (C : Finset (Fin n) → ℚ), k ≤ n →
      let A := (Finset.univ : Finset (Fin n)).powersetCard k
      (∀ i, (∑ S ∈ A, X i S) = 0) → (∀ i, 0 < t i) → (∀ S ∈ A, 0 ≤ C S) →
      let V := fun i => (∑ S ∈ A, (X i S)^2) / (A.card : ℚ)
      let L := 1 - ∑ i, V i / (V i + (t i)^2)
      let G := A.filter fun S => ∀ i, -t i < X i S
      L * (A.card : ℚ) ≤ (G.card : ℚ) ∧
        (0 < L → ∃ S ∈ G, L * (A.card : ℚ) * C S ≤ ∑ T ∈ A, C T)) := by
  classical
  intro n k m X t C hk A hx ht hc V L G
  have ha : 0 < (A.card : ℚ) := by
    have h : A.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
    exact_mod_cast card_pos.mpr h
  have hv (i) : 0 ≤ V i := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) ha.le
  have hd (i) : 0 < V i + t i ^ 2 := add_pos_of_nonneg_of_pos (hv i) (pow_pos (ht i) _)
  let f := fun i S => (V i - t i * X i S)^2 / (V i + t i^2)^2
  have hf (i S) : 0 ≤ f i S := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have tot (i) : ∑ S ∈ A, f i S = V i / (V i + t i^2) * A.card := by
    have eq := (div_eq_iff ha.ne').mp (show (∑ S ∈ A, (X i S)^2) / (A.card : ℚ) = V i from rfl)
    unfold f
    rw [← sum_div]
    simp_rw [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, eq, sum_const, nsmul_eq_mul]
    have h := hd i
    field_simp
    ring
  have bound : L * A.card ≤ (G.card : ℚ) := by
    have h : ∑ S ∈ A, (1 - ∑ i, f i S) ≤ ∑ S ∈ A, if ∀ i, -t i < X i S then (1 : ℚ) else 0 := by
      refine sum_le_sum fun S _ => ?_
      split
      · exact sub_le_self _ (sum_nonneg fun i _ => hf i S)
      next h =>
        push Not at h
        obtain ⟨i,hi⟩ := h
        apply sub_nonpos.mpr
        apply le_trans _ (single_le_sum (f := fun j => f j S) (fun j _ => hf j S) (mem_univ i))
        apply (one_le_div (pow_pos (hd i) 2)).mpr
        exact pow_le_pow_left₀ (hd i).le (by nlinarith [mul_le_mul_of_nonneg_left hi (ht i).le]) _
    rw [sum_sub_distrib, sum_comm, ← sum_filter] at h
    simp only [tot, ← sum_mul, sum_const, nsmul_eq_mul, mul_one] at h
    simpa only [L, G, sub_mul, one_mul] using h
  refine ⟨bound, fun hl => ?_⟩
  have hg : G.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hl ha).trans_le bound)
  obtain ⟨S,hs,hm⟩ := exists_min_image G C hg
  have sub : G ⊆ A := filter_subset _ _
  refine ⟨S,hs,(mul_le_mul_of_nonneg_right bound (hc S (sub hs))).trans ?_⟩
  calc
    _ = ∑ _ ∈ G, C S := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ G, C T := sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i hi _ => hc i hi


