import Mathlib

private noncomputable def hform (n : ℕ) (d v : Fin n → ℝ) (r : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, d i * x i * y i) + r * (∑ i, v i * x i) * (∑ i, v i * y i)

private lemma hform_symm (n : ℕ) (d v : Fin n → ℝ) (r : ℝ) (x y : Fin n → ℝ) :
    hform n d v r x y = hform n d v r y x := by
  simp only [hform]
  have h1 : (∑ i, d i * x i * y i) = ∑ i, d i * y i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1]
  ring

private lemma hform_eq_Q (n : ℕ) (d v : Fin n → ℝ) (r : ℝ) (a : Fin n → ℝ) :
    hform n d v r a a = (∑ i, d i * (a i)^2) + r * (∑ i, v i * a i)^2 := by
  simp only [hform, pow_two]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

private lemma sum_sub_smul (n : ℕ) (v x y : Fin n → ℝ) (c : ℝ) :
    (∑ i, v i * (x i - c * y i)) = (∑ i, v i * x i) - c * ∑ i, v i * y i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma diag_sub_smul (n : ℕ) (d x y : Fin n → ℝ) (c : ℝ) :
    (∑ i, d i * (x i - c * y i) * (x i - c * y i)) =
      (∑ i, d i * x i * x i) + c^2 * (∑ i, d i * y i * y i) -
        2 * c * ∑ i, d i * x i * y i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma hform_sub_smul (n : ℕ) (d v : Fin n → ℝ) (r : ℝ) (x y : Fin n → ℝ) (c : ℝ) :
    hform n d v r (x - c • y) (x - c • y) =
      hform n d v r x x + c^2 * hform n d v r y y - 2 * c * hform n d v r x y := by
  simp only [hform, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_sub_smul n v x y c, diag_sub_smul n d x y c]
  ring

private lemma main_cs (n : ℕ) (d v : Fin n → ℝ) (hd : ∀ i, 0 < d i) (x : Fin n → ℝ) :
    (∑ i, v i * x i)^2 ≤ (∑ i, (v i)^2 / d i) * (∑ i, d i * x i * x i) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => v i / Real.sqrt (d i)) (fun i => Real.sqrt (d i) * x i)
  have hL : (∑ i, (v i / Real.sqrt (d i)) * (Real.sqrt (d i) * x i)) = ∑ i, v i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_ne_zero').mpr (hd i)
    field_simp
  have hA : (∑ i, (v i / Real.sqrt (d i))^2) = ∑ i, (v i)^2 / d i := by
    apply Finset.sum_congr rfl
    intro i _
    have hd0 : 0 ≤ d i := (hd i).le
    rw [div_pow, Real.sq_sqrt hd0]
  have hB : (∑ i, (Real.sqrt (d i) * x i)^2) = ∑ i, d i * x i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    have hd0 : 0 ≤ d i := (hd i).le
    rw [mul_pow, Real.sq_sqrt hd0]
    ring
  rw [hL, hA, hB] at hh
  exact hh

private lemma hform_self_nonneg (n : ℕ) (d v : Fin n → ℝ) (r : ℝ)
    (hd : ∀ i, 0 < d i) (hC : 0 < 1 + r * (∑ i, (v i)^2 / d i))
    (x : Fin n → ℝ) : 0 ≤ hform n d v r x x := by
  simp only [hform]
  set S : ℝ := ∑ i, v i * x i with hS
  set T : ℝ := ∑ i, d i * x i * x i with hT
  set A : ℝ := ∑ i, (v i)^2 / d i with hA
  have hT0 : 0 ≤ T := by
    rw [hT]
    apply Finset.sum_nonneg
    intro i _
    have h : d i * (x i * x i) = d i * x i * x i := by ring
    rw [← h]
    exact mul_nonneg (hd i).le (mul_self_nonneg (x i))
  have hcs : S * S ≤ A * T := by
    have h := main_cs n d v hd x
    rw [pow_two] at h
    exact h
  have hC' : 0 < 1 + r * A := by rw [hA]; exact hC
  rcases le_total 0 r with hr | hr
  · have h2 : 0 ≤ r * (S * S) := mul_nonneg hr (mul_self_nonneg S)
    nlinarith [hT0, h2]
  · have h1 : 0 ≤ (1 + r * A) * T := mul_nonneg hC'.le hT0
    have h2 : 0 ≤ r * (S * S - A * T) :=
      mul_nonneg_of_nonpos_of_nonpos hr (by linarith [hcs])
    have hid : T + r * S * S = (1 + r * A) * T + r * (S * S - A * T) := by ring
    nlinarith [h1, h2, hid]

private lemma hform_eq_zero (n : ℕ) (d v : Fin n → ℝ) (r : ℝ)
    (hd : ∀ i, 0 < d i) (hC : 0 < 1 + r * (∑ i, (v i)^2 / d i))
    (x : Fin n → ℝ) (hx : hform n d v r x x = 0) : x = 0 := by
  simp only [hform] at hx
  set S : ℝ := ∑ i, v i * x i with hS
  set T : ℝ := ∑ i, d i * x i * x i with hT
  set A : ℝ := ∑ i, (v i)^2 / d i with hA
  have hxTS : T + r * S * S = 0 := hx
  have hT0 : 0 ≤ T := by
    rw [hT]
    apply Finset.sum_nonneg
    intro i _
    have h : d i * (x i * x i) = d i * x i * x i := by ring
    rw [← h]
    exact mul_nonneg (hd i).le (mul_self_nonneg (x i))
  have hcs : S * S ≤ A * T := by
    have h := main_cs n d v hd x
    rw [pow_two] at h
    exact h
  have hC' : 0 < 1 + r * A := by rw [hA]; exact hC
  have hTzero : T = 0 := by
    rcases le_total 0 r with hr | hr
    · have h2 : 0 ≤ r * (S * S) := mul_nonneg hr (mul_self_nonneg S)
      nlinarith [hT0, h2, hxTS]
    · have h1 : 0 ≤ (1 + r * A) * T := mul_nonneg hC'.le hT0
      have h2 : 0 ≤ r * (S * S - A * T) :=
        mul_nonneg_of_nonpos_of_nonpos hr (by linarith [hcs])
      have hid : T + r * S * S = (1 + r * A) * T + r * (S * S - A * T) := by ring
      nlinarith [h1, h2, hid, hxTS]
  funext i
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun j : Fin n => d j * x j * x j)
      (fun j _ => by
        have h : d j * (x j * x j) = d j * x j * x j := by ring
        rw [← h]
        exact mul_nonneg (hd j).le (mul_self_nonneg (x j)))).mp hTzero
  have hterm := hall i (Finset.mem_univ i)
  rw [mul_assoc] at hterm
  have h2 : x i * x i = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h (ne_of_gt (hd i))
    · exact h
  exact mul_self_eq_zero.mp h2

private lemma hform_cauchy (n : ℕ) (d v : Fin n → ℝ) (r : ℝ)
    (hd : ∀ i, 0 < d i) (hC : 0 < 1 + r * (∑ i, (v i)^2 / d i))
    (x y : Fin n → ℝ) :
    (hform n d v r x y)^2 ≤ hform n d v r x x * hform n d v r y y := by
  by_cases hw : hform n d v r y y = 0
  · have hy0 : y = 0 := hform_eq_zero n d v r hd hC y hw
    subst hy0
    simp [hform]
  · have hwpos : 0 < hform n d v r y y :=
      lt_of_le_of_ne (hform_self_nonneg n d v r hd hC y) (Ne.symm hw)
    have hnn := hform_self_nonneg n d v r hd hC
      (x - (hform n d v r x y / hform n d v r y y) • y)
    rw [hform_sub_smul n d v r x y (hform n d v r x y / hform n d v r y y)] at hnn
    have key : 0 ≤ hform n d v r x x * hform n d v r y y - hform n d v r x y ^ 2 := by
      have h := mul_nonneg (le_of_lt hwpos) hnn
      have e : hform n d v r y y * (hform n d v r x x +
          (hform n d v r x y / hform n d v r y y)^2 * hform n d v r y y
          - 2 * (hform n d v r x y / hform n d v r y y) * hform n d v r x y)
          = hform n d v r x x * hform n d v r y y - hform n d v r x y ^ 2 := by
        field_simp
        ring
      rw [e] at h
      exact h
    linarith

theorem Conjectures.Goldbach.Hpz76vPenalty : (by
  classical
  exact
    ∀ (n : ℕ) (d v : Fin n → ℝ) (r : ℝ),
      0 < n → (∀ i, 0 < d i) →
      let B := ∑ i, v i / d i
      let C := 1 + r * (∑ i, (v i)^2 / d i)
      0 < C →
      let H := (∑ i, 1 / d i) - r*B^2/C
      let W := fun i => (1 - r*B*v i/C)/(d i*H)
      let Q := fun a : Fin n → ℝ => (∑ i, d i*(a i)^2) + r*(∑ i, v i*a i)^2
      0 < H ∧ (∑ i, W i) = 1 ∧ Q W = 1/H ∧
        ∀ a, (∑ i, a i) = 1 → 1/H ≤ Q a ∧ (Q a = 1/H → a = W)) := by
  classical
  intro n d v r hn hd
  dsimp only
  intro hC
  set A : ℝ := ∑ i, (v i)^2 / d i with hA
  set B : ℝ := ∑ i, v i / d i with hB
  set C : ℝ := 1 + r * A with hCdef
  have hCpos : 0 < C := by rw [hCdef, hA]; exact hC
  have hCne : C ≠ 0 := ne_of_gt hCpos
  set D : ℝ := ∑ i, 1 / d i with hD
  set H : ℝ := D - r * B^2 / C with hHdef
  set W : Fin n → ℝ := fun i => (1 - r * B * v i / C)/(d i * H) with hWdef
  simp only [← hform_eq_Q]
  have hCsum : 0 < 1 + r * (∑ i, (v i)^2 / d i) := by
    rw [← hA, ← hCdef]; exact hCpos
  have hDpos : 0 < D := by
    rw [hD]
    apply Finset.sum_pos
    · intro i _
      exact one_div_pos.mpr (hd i)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hBD : B^2 ≤ A * D := by
    rw [hB, hD, hA]
    have h := main_cs n d v hd (fun i => (1 : ℝ) / d i)
    have h1 : (∑ i, v i * (1 / d i)) = ∑ i, v i / d i := by
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 : (∑ i, d i * (1 / d i) * (1 / d i)) = ∑ i, 1 / d i := by
      apply Finset.sum_congr rfl
      intro i _
      have hdi : d i ≠ 0 := ne_of_gt (hd i)
      field_simp
    rw [h1, h2] at h
    exact h
  have hnum_pos : 0 < D * C - r * B^2 := by
    have hid : D * C - r * B^2 = D + r * (D * A - B^2) := by rw [hCdef]; ring
    rw [hid]
    rcases le_total 0 r with hr | hr
    · have h1 : 0 ≤ r * (D * A - B^2) := mul_nonneg hr (by linarith)
      linarith
    · have hle : D * A - B^2 ≤ D * A := by nlinarith [sq_nonneg B]
      have h2 : r * (D * A) ≤ r * (D * A - B^2) := mul_le_mul_of_nonpos_left hle hr
      have h3 : D * C = D + r * (D * A) := by rw [hCdef]; ring
      have hDCpos : 0 < D * C := mul_pos hDpos hCpos
      linarith
  have hHpos : 0 < H := by
    have hHeq : H = (D * C - r * B^2) / C := by
      rw [hHdef]
      field_simp
    rw [hHeq]
    exact div_pos hnum_pos hCpos
  have hHne : H ≠ 0 := ne_of_gt hHpos
  have hdW : ∀ i, d i * W i = (1 - r * B * v i / C) / H := by
    intro i
    have hdi : d i ≠ 0 := ne_of_gt (hd i)
    simp only [hWdef]
    field_simp
  have hWsum : (∑ i, W i) = 1 := by
    have hterm : ∀ i, W i = ((1 - r * B * v i / C) / d i) / H := by
      intro i
      have hdi : d i ≠ 0 := ne_of_gt (hd i)
      simp only [hWdef]
      field_simp
    have hterm2 : ∀ i, (1 - r * B * v i / C) / d i =
        1 / d i - (r * B / C) * (v i / d i) := by
      intro i
      have hdi : d i ≠ 0 := ne_of_gt (hd i)
      field_simp
    calc (∑ i, W i) = ∑ i, (((1 - r * B * v i / C) / d i) / H) := by
          apply Finset.sum_congr rfl; intro i _; exact hterm i
      _ = (∑ i, ((1 - r * B * v i / C) / d i)) / H := by rw [Finset.sum_div]
      _ = (D - (r * B / C) * B) / H := by
            congr 1
            calc (∑ i, (1 - r * B * v i / C) / d i)
                = ∑ i, (1 / d i - (r * B / C) * (v i / d i)) := by
                    apply Finset.sum_congr rfl; intro i _; exact hterm2 i
              _ = (∑ i, 1 / d i) - ∑ i, (r * B / C) * (v i / d i) := by
                    rw [Finset.sum_sub_distrib]
              _ = D - (r * B / C) * B := by
                    rw [← Finset.mul_sum, hD, hB]
      _ = 1 := by
            have hDH : D - (r * B / C) * B = H := by rw [hHdef]; ring
            rw [hDH, div_self hHne]
  have hW_rep : ∀ x : Fin n → ℝ, hform n d v r W x = (1/H) * ∑ i, x i := by
    intro x
    simp only [hform]
    have hA1 : (∑ i, d i * W i * x i) =
        (1/H) * (∑ i, x i) - (1/H) * (r * B / C) * (∑ i, v i * x i) := by
      have hterm : ∀ i, d i * W i * x i =
          (1/H) * x i - (1/H) * (r * B / C) * (v i * x i) := by
        intro i
        rw [hdW i]
        ring
      calc (∑ i, d i * W i * x i)
          = ∑ i, ((1/H)*x i - (1/H)*(r*B/C)*(v i*x i)) := by
              apply Finset.sum_congr rfl; intro i _; exact hterm i
        _ = (∑ i, (1/H)*x i) - (∑ i, (1/H)*(r*B/C)*(v i*x i)) := by
              rw [Finset.sum_sub_distrib]
        _ = (1/H) * (∑ i, x i) - (1/H)*(r*B/C)*(∑ i, v i * x i) := by
              simp only [Finset.mul_sum]
    have hBsum : (∑ i, v i * W i) = (B / C) / H := by
      have hterm : ∀ i, v i * W i =
          (1/H) * (v i / d i) - (1/H) * (r * B / C) * (v i^2 / d i) := by
        intro i
        have hdi : d i ≠ 0 := ne_of_gt (hd i)
        have hWval : W i = (1 - r * B * v i / C) / (d i * H) := by simp only [hWdef]
        rw [hWval]
        field_simp
      calc (∑ i, v i * W i)
          = ∑ i, ((1/H)*(v i/d i) - (1/H)*(r*B/C)*(v i^2/d i)) := by
              apply Finset.sum_congr rfl; intro i _; exact hterm i
        _ = (1/H)*(∑ i, v i/d i) - (1/H)*(r*B/C)*(∑ i, v i^2/d i) := by
              simp only [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (1/H)*B - (1/H)*(r*B/C)*A := by rw [hB, hA]
        _ = (B / C) / H := by
              have hCA : C - r * A = 1 := by rw [hCdef]; ring
              have he : B - (r * B / C) * A = B / C := by
                field_simp
                rw [hCA]
                ring
              calc (1/H)*B - (1/H)*(r*B/C)*A = (1/H)*(B - (r*B/C)*A) := by ring
                _ = (1/H)*(B/C) := by rw [he]
                _ = (B/C)/H := by ring
    rw [hA1, hBsum]
    ring
  have hWW : hform n d v r W W = 1/H := by
    rw [hW_rep W, hWsum, mul_one]
  refine ⟨hHpos, hWsum, hWW, ?_⟩
  intro a ha
  have hWa : hform n d v r W a = 1/H := by rw [hW_rep a, ha, mul_one]
  have hsym : hform n d v r a W = 1/H := by rw [hform_symm]; exact hWa
  have hsub := hform_sub_smul n d v r a W 1
  have hEq : hform n d v r (a - (1:ℝ) • W) (a - (1:ℝ) • W) = hform n d v r a a - 1/H := by
    rw [hsub, hsym, hWW]
    ring
  have hnn : 0 ≤ hform n d v r (a - (1:ℝ) • W) (a - (1:ℝ) • W) :=
    hform_self_nonneg n d v r hd hCsum _
  constructor
  · have hdiff : 0 ≤ hform n d v r a a - 1/H := by rw [← hEq]; exact hnn
    linarith
  · intro heq
    have hzero : a - (1:ℝ) • W = 0 := by
      apply hform_eq_zero n d v r hd hCsum
      rw [hEq, heq]
      ring
    have h1 : a = (1:ℝ) • W := sub_eq_zero.mp hzero
    rw [h1, one_smul]
