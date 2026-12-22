import Mathlib

open Finset in
theorem Conjectures.Bsd.ClosureGridDerivativeBound : (by classical exact ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}, 0 < m → n ≤ 2 * m → ∀ (i : ι) {f : (ι → ℕ) → ℝ} {C : ℝ}, (∀ x ∈ Fintype.piFinset (fun _ : ι => Finset.range (m + 1)), |f x| ≤ C) → |Finset.expect (Fintype.piFinset (fun _ : ι => Finset.range m)) (fun x => (n : ℝ) * (f x - f (x + (fun j : ι => if j = i then (1 : ℕ) else 0))))| ≤ 4 * C) := by
  intro ι _ _ m n hm hn i f C hf
  let S := Fintype.piFinset (fun _ : ι => range m)
  let A := S ×ˢ range m
  let put := fun (x : ι → ℕ) (k : ℕ) (j : ι) => if j = i then k else x j
  let sw := fun z : (ι → ℕ) × ℕ => (put z.1 z.2,z.1 i)
  let D := fun x => (n : ℝ) * (f x - f (x + fun j => if j = i then 1 else 0))
  have hs : S.Nonempty := ⟨fun _ => 0,Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hm⟩
  have ht : (range m).Nonempty := ⟨0,mem_range.mpr hm⟩
  have inv (z) : sw (sw z) = z := by
    apply Prod.ext
    · funext j; by_cases h : j = i <;> simp [sw,put,h]
    · simp [sw,put]
  have mm (z) (hz : z ∈ A) : sw z ∈ A := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hw := Fintype.mem_piFinset.mp ha
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,hw i⟩
    change (if j = i then z.2 else z.1 j) ∈ range m
    split <;> [exact hb; exact hw j]
  have avg : A.expect (fun z => D z.1) = A.expect (fun z => D (put z.1 z.2)) := by
    apply expect_bij (fun z _ => sw z) mm
    · intro z _
      exact congrArg (fun u => D u.1) (inv z).symm
    · exact fun x _ y _ h => Function.LeftInverse.injective (show Function.LeftInverse sw sw from inv) h
    · exact fun z hz => ⟨sw z,mm z hz,inv z⟩
  dsimp only [A] at avg
  rw [expect_product,expect_product] at avg
  simp only [expect_const ht] at avg
  change |S.expect D| ≤ 4*C
  rw [avg]
  apply le_trans (abs_expect_le ..)
  apply expect_le hs
  intro x hx
  have edge (k : ℕ) (hk : k ≤ m) : |f (put x k)| ≤ C := by
    apply hf
    refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
    have := mem_range.mp (Fintype.mem_piFinset.mp hx j)
    unfold put
    split <;> omega
  have trans (k : ℕ) : D (put x k) = n * (f (put x k) - f (put x (k+1))) := by
    have e : put x k + (fun j => if j = i then 1 else 0) = put x (k+1) := by
      funext j
      by_cases h : j = i <;> simp [put,h]
    unfold D
    rw [e]
  simp_rw [trans]
  rw [expect_eq_sum_div_card,← mul_sum,sum_range_sub' (fun k => f (put x k)),card_range,
    abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hC : 0 ≤ C := (abs_nonneg _).trans (edge 0 (Nat.zero_le _))
  have ha : |f (put x 0) - f (put x m)| ≤ 2*C := by
    linarith [abs_sub (f (put x 0)) (f (put x m)),edge 0 (Nat.zero_le _),edge m le_rfl]
  have hnm : (n : ℝ) ≤ 2*m := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
