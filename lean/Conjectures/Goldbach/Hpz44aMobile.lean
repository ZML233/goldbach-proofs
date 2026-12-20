import Mathlib

theorem Conjectures.Goldbach.Hpz44aMobile : (by
  classical
  exact
    ∀ (T : Finset ℤ) (I : Finset ℕ) (J : ℕ → Finset ℤ)
        (f : ℤ → ℤ) (w : ℤ → ℚ) (B : ℚ),
      let D := fun i => T.filter (fun x => ¬ (x ∈ J i ↔ f x ∈ J i))
      let R := fun i (g : ℤ → ℤ) => ∑ x ∈ T.filter (fun x => g x ∈ J i), w x
      0 ≤ B → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (J i) (J j)) →
      (∀ i ∈ I, (∑ x ∈ D i, |w x|) ≤ B) →
      (∑ i ∈ I, (R i id - R i f)^2) ≤ 2 * B * ∑ x ∈ I.biUnion D, |w x|) := by
  classical
  intro T I J f w B D R hB₀ hdis hB
  let U := I.biUnion D
  have hR (i : ℕ) (g : ℤ → ℤ) :
      R i g = ∑ x ∈ T, if g x ∈ J i then w x else 0 := by
    change (∑ x ∈ T.filter (fun x => g x ∈ J i), w x) = _
    rw [Finset.sum_filter]
  have habs (i : ℕ) : |R i id - R i f| ≤ ∑ x ∈ D i, |w x| := by
    calc
      _ = |∑ x ∈ T, ((if x ∈ J i then w x else 0) - (if f x ∈ J i then w x else 0))| := by
        simp only [hR, id_eq, Finset.sum_sub_distrib]
      _ ≤ ∑ x ∈ T, |(if x ∈ J i then w x else 0) - (if f x ∈ J i then w x else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        change _ = ∑ x ∈ T.filter (fun x => ¬ (x ∈ J i ↔ f x ∈ J i)), |w x|
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ J i <;> by_cases hy : f x ∈ J i <;> simp [hx,hy,abs_neg]
  have hsquare (i : ℕ) (hi : i ∈ I) :
      (R i id - R i f)^2 ≤ B * (∑ x ∈ D i, |w x|) := by
    calc
      _ = |R i id - R i f| * |R i id - R i f| := by rw [← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul ((habs i).trans (hB i hi)) (habs i) (abs_nonneg _) hB₀
  have hsum (i : ℕ) (hi : i ∈ I) :
      (∑ x ∈ D i, |w x|) = ∑ x ∈ U, if x ∈ D i then |w x| else 0 := by
    have hU : U.filter (fun x => x ∈ D i) = D i := by
      ext x
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
    rw [← Finset.sum_filter, hU]
  have hone (x y : ℤ) : (∑ i ∈ I, if y ∈ J i then |w x| else 0) ≤ |w x| := by
    have hc : (I.filter (fun i => y ∈ J i)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hiI,hiy⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjI,hjy⟩ := Finset.mem_filter.mp hj
      by_contra hn
      exact Finset.disjoint_left.mp (hdis i hiI j hjI hn) hiy hjy
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc' : ((I.filter (fun i => y ∈ J i)).card : ℚ) ≤ 1 := by exact_mod_cast hc
    simpa using mul_le_mul_of_nonneg_right hc' (abs_nonneg (w x))
  have hpoint (x : ℤ) : (∑ i ∈ I, if x ∈ D i then |w x| else 0) ≤ 2 * |w x| := by
    calc
      _ ≤ ∑ i ∈ I, ((if x ∈ J i then |w x| else 0) + (if f x ∈ J i then |w x| else 0)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hx : x ∈ J i <;> by_cases hy : f x ∈ J i
        all_goals simp [D, Finset.mem_filter, hx, hy, abs_nonneg]
        all_goals split_ifs <;> simp [abs_nonneg]
      _ = (∑ i ∈ I, if x ∈ J i then |w x| else 0) +
          (∑ i ∈ I, if f x ∈ J i then |w x| else 0) := Finset.sum_add_distrib
      _ ≤ |w x| + |w x| := add_le_add (hone x x) (hone x (f x))
      _ = _ := by ring
  have hm : (∑ i ∈ I, ∑ x ∈ D i, |w x|) ≤ 2 * ∑ x ∈ U, |w x| := by
    calc
      _ = ∑ i ∈ I, ∑ x ∈ U, if x ∈ D i then |w x| else 0 :=
        Finset.sum_congr rfl hsum
      _ = ∑ x ∈ U, ∑ i ∈ I, if x ∈ D i then |w x| else 0 := Finset.sum_comm
      _ ≤ ∑ x ∈ U, 2 * |w x| := Finset.sum_le_sum fun x _ => hpoint x
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ I, B * ∑ x ∈ D i, |w x| := Finset.sum_le_sum hsquare
    _ = B * (∑ i ∈ I, ∑ x ∈ D i, |w x|) := by rw [Finset.mul_sum]
    _ ≤ B * (2 * ∑ x ∈ U, |w x|) := mul_le_mul_of_nonneg_left hm hB₀
    _ = _ := by change B * (2 * ∑ x ∈ U, |w x|) = 2 * B * ∑ x ∈ U, |w x|; ring

