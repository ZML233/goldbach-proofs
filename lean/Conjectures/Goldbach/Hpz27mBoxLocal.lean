import Mathlib

private theorem dotMixedTerm {n : ℕ} (H : Fin n → Fin n → ℚ)
    (s r : Fin n → ℤ)
    (hSym : ∀ i j, H i j = H j i)
    (hDD : ∀ j, ∑ i ∈ Finset.univ.erase j, |H j i| ≤ H j j)
    (hs : ∀ i, |s i| ≤ 1)
    (hsr : ∀ j, s j * r j = |r j|) :
    0 ≤ ∑ i, ∑ j, (s i : ℚ) * H i j * (r j : ℚ) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro j hj
  have hdiag : (s j : ℚ) * H j j * (r j : ℚ) = H j j * |(r j : ℚ)| := by
    have hc : (s j : ℚ) * (r j : ℚ) = |(r j : ℚ)| := by
      exact_mod_cast hsr j
    calc
      _ = H j j * ((s j : ℚ) * (r j : ℚ)) := by ring
      _ = _ := by rw [hc]
  have hoff (i : Fin n) :
      -(|H j i| * |(r j : ℚ)|) ≤ (s i : ℚ) * H i j * (r j : ℚ) := by
    have hsQ : |(s i : ℚ)| ≤ 1 := by exact_mod_cast hs i
    have hprod : |(s i : ℚ) * H i j * (r j : ℚ)| ≤ |H j i| * |(r j : ℚ)| := by
      rw [abs_mul, abs_mul, hSym i j]
      calc
        _ ≤ (1 : ℚ) * |H j i| * |(r j : ℚ)| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsQ (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by simp
    exact (abs_le.mp hprod).1
  have hsumoff : -(∑ i ∈ Finset.univ.erase j, |H j i|) * |(r j : ℚ)| ≤
      ∑ i ∈ Finset.univ.erase j, (s i : ℚ) * H i j * (r j : ℚ) := by
    have hh := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => hoff i)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hh
    rw [neg_mul]
    exact hh
  have hsplit :
      (∑ i, (s i : ℚ) * H i j * (r j : ℚ)) =
        (∑ i ∈ Finset.univ.erase j, (s i : ℚ) * H i j * (r j : ℚ)) +
          (s j : ℚ) * H j j * (r j : ℚ) := by
    exact (Finset.sum_erase_add Finset.univ
      (fun i => (s i : ℚ) * H i j * (r j : ℚ)) (Finset.mem_univ j)).symm
  rw [hsplit, hdiag]
  have hmul := mul_le_mul_of_nonneg_right (hDD j) (abs_nonneg (r j : ℚ))
  linarith

set_option maxHeartbeats 2000000 in
private theorem DotBoxMain (n : ℕ) (H : Fin n → Fin n → ℚ)
    (hsym : ∀ i j, H i j = H j i)
    (hmix : ∀ (s r : Fin n → ℤ), (∀ i, |(s i : ℚ)| ≤ 1) →
      (∀ i, (s i : ℚ) * (r i : ℚ) = |(r i : ℚ)|) →
      0 ≤ ∑ i, ∑ j, (s i : ℚ) * H i j * (r j : ℚ))
    (b : Fin n → ℚ) (L U : Fin n → ℤ) :
      let ok := fun x : Fin n → ℤ => ∀ i, L i ≤ x i ∧ x i ≤ U i
      let q := fun x : Fin n → ℤ => (∑ i, b i * (x i : ℚ)) +
        ∑ i, ∑ j, (x i : ℚ) * H i j * (x j : ℚ)
      ∀ x, ok x →
      (∀ y, ok y → (∀ i, |y i - x i| ≤ 1) → q x ≤ q y) →
      ∀ z, ok z → q x ≤ q z := by
  classical
  dsimp only
  intro x hx hlocal
  let ok := fun z : Fin n → ℤ => ∀ i, L i ≤ z i ∧ z i ≤ U i
  let lin := fun z : Fin n → ℤ => ∑ i, b i * (z i : ℚ)
  let B := fun u v : Fin n → ℤ => ∑ i, ∑ j, (u i : ℚ) * H i j * (v j : ℚ)
  let q := fun z : Fin n → ℤ => lin z + B z z
  change ∀ z, ok z → q x ≤ q z
  have hlin (u v : Fin n → ℤ) : lin (u + v) = lin u + lin v := by
    simp only [lin, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  have hBl (u v w : Fin n → ℤ) : B (u + v) w = B u w + B v w := by
    simp only [B, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hBr (u v w : Fin n → ℤ) : B u (v + w) = B u v + B u w := by
    simp only [B, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  have hBs (u v : Fin n → ℤ) : B u v = B v u := by
    dsimp [B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
    ring
  have hexp (s r : Fin n → ℤ) :
      q (x + s + r) + q x = q (x + s) + q (x + r) + 2 * B s r := by
    simp only [q, hlin, hBl, hBr]
    rw [hBs r s]
    ring
  have hbound : ∀ m : ℕ, ∀ z : Fin n → ℤ, ok z →
      (∀ i, |z i - x i| ≤ (m : ℤ)) → q x ≤ q z := by
    intro m
    induction m with
    | zero =>
      intro z hz hb
      have he : z = x := by
        funext i
        have hh := abs_le.mp (hb i)
        omega
      rw [he]
    | succ m ih =>
      intro z hz hb
      let s : Fin n → ℤ := fun i =>
        if x i < z i then 1 else if z i < x i then -1 else 0
      let r : Fin n → ℤ := fun i => z i - x i - s i
      have he : x + s + r = z := by
        funext i
        simp only [Pi.add_apply, r]
        omega
      have hstep (i : Fin n) :
          (|s i| ≤ 1) ∧ (|r i| ≤ (m : ℤ)) ∧
          (L i ≤ (x + s) i ∧ (x + s) i ≤ U i) ∧
          (L i ≤ (x + r) i ∧ (x + r) i ≤ U i) ∧
          (s i * r i = |r i|) := by
        have hxi := hx i
        have hzi := hz i
        have hbi := abs_le.mp (hb i)
        by_cases hpos : x i < z i
        · have hr : 0 ≤ z i - x i - 1 := by omega
          simp [s, r, hpos, abs_of_nonneg hr]
          omega
        · by_cases hneg : z i < x i
          · have hr : z i - x i + 1 ≤ 0 := by omega
            simp [s, r, hpos, hneg, abs_of_nonpos hr]
            omega
          · have heq : z i = x i := by omega
            simp [s, r, hpos, hneg, heq, hxi]
      have hy : ok (x + s) := fun i => (hstep i).2.2.1
      have hw : ok (x + r) := fun i => (hstep i).2.2.2.1
      have hys : ∀ i, |(x+s) i - x i| ≤ 1 := by
        intro i
        simpa only [Pi.add_apply, add_sub_cancel_left] using (hstep i).1
      have hwr : ∀ i, |(x+r) i - x i| ≤ (m : ℤ) := by
        intro i
        simpa only [Pi.add_apply, add_sub_cancel_left] using (hstep i).2.1
      have hyl : q x ≤ q (x+s) := hlocal _ hy hys
      have hwl : q x ≤ q (x+r) := ih _ hw hwr
      have hmr : 0 ≤ B s r := by
        apply hmix s r
        · intro i
          exact_mod_cast (hstep i).1
        · intro i
          exact_mod_cast (hstep i).2.2.2.2
      have h := hexp s r
      rw [he] at h
      linarith
  intro z hz
  let m := ∑ i, (z i - x i).natAbs
  apply hbound m z hz
  intro i
  have hi : (z i - x i).natAbs ≤ m := by
    exact Finset.single_le_sum (f := fun i => (z i - x i).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hiZ : ((z i - x i).natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast hi
  simpa only [Int.natCast_natAbs] using hiZ

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Hpz27mBoxLocal : by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      (∀ i, (∑ j ∈ Finset.univ.erase i, |H i j|) ≤ H i i) →
      ∀ (b : Fin n → ℚ) (L U : Fin n → ℤ),
      let ok := fun x : Fin n → ℤ => ∀ i, L i ≤ x i ∧ x i ≤ U i
      let q := fun x : Fin n → ℤ => (∑ i, b i * (x i : ℚ)) +
        ∑ i, ∑ j, (x i : ℚ) * H i j * (x j : ℚ)
      ∀ x, ok x →
      (∀ y, ok y → (∀ i, |y i - x i| ≤ 1) → q x ≤ q y) →
      ∀ z, ok z → q x ≤ q z := by
  classical
  intro n H hsym hDD b L U
  have hm : ∀ (s r : Fin n → ℤ), (∀ i, |(s i : ℚ)| ≤ 1) →
      (∀ i, (s i : ℚ) * (r i : ℚ) = |(r i : ℚ)|) →
      0 ≤ ∑ i, ∑ j, (s i : ℚ) * H i j * (r j : ℚ) := by
    intro s r hs hsr
    apply dotMixedTerm H s r hsym hDD
    · intro i
      exact_mod_cast hs i
    · intro i
      exact_mod_cast hsr i
  exact DotBoxMain n H hsym hm b L U
