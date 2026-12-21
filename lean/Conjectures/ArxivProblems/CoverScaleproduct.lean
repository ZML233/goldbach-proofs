import Mathlib

theorem Conjectures.ArxivProblems.CoverScaleproduct : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (B : Fin n → ℝ) (d m : ℕ) (j : Fin n), 16 ≤ m → m^2 ≤ d →
(∀ i, 0 ≤ B i) →
(∏ i ∈ Finset.univ.filter (fun i => i < j), B i)^8 ≤ (2:ℝ)^d →
B j ≤ 2*(1/4:ℝ)^d →
(∏ i ∈ Finset.univ.filter (fun i => j < i), B i) ≤ 2 →
(2:ℝ)^m * (∏ i, B i) < (1/2:ℝ)^(m^2)) := by
  intro n
  classical
  intro B d m j hm hd hB hL hJ hR
  have h16 : 16*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right m hm
  let a := d-(m+3)
  have ha : d ≤ a*8 := by unfold a; omega
  let L := ∏ i ∈ Finset.univ.filter (fun i => i < j), B i
  let R := ∏ i ∈ Finset.univ.filter (fun i => j < i), B i
  have tr (p : Fin n → Prop) [DecidablePred p] :
      @Finset.filter (Fin n) p (fun i => Classical.propDecidable (p i)) Finset.univ =
      Finset.univ.filter p := by ext i; simp
  have hLL : L^8 ≤ (2:ℝ)^d := by
    unfold L
    rw [← tr (fun i => i < j)]
    exact hL
  have hRR : R ≤ 2 := by
    unfold R
    rw [← tr (fun i => j < i)]
    exact hR
  have hL' : L ≤ (2:ℝ)^a := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by positivity) (by norm_num : (8:ℕ) ≠ 0)
    rw [← pow_mul] at ht
    exact (not_lt.mpr (hLL.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha))) ht
  have split : (∏ i, B i) = L * B j * R := by
    have e : Finset.univ.filter (fun i => ¬ i < j) =
        insert j (Finset.univ.filter (fun i => j < i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ) (fun i => i < j) B,
        e, Finset.prod_insert (by simp), mul_assoc]
  have l0 : 0 ≤ L := Finset.prod_nonneg fun i _ => hB i
  have r0 : 0 ≤ R := Finset.prod_nonneg fun i _ => hB i
  rw [split]
  calc
    _ ≤ (2:ℝ)^m * ((2:ℝ)^a * (2*(1/4:ℝ)^d) * 2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul hL' hJ (hB j) (by positivity)) hRR r0 (by positivity)) (by positivity)
    _ = (2:ℝ)^(m+a+2) / (2:ℝ)^(2*d) := by
      rw [pow_add, pow_add, pow_mul, show (2:ℝ)^2 = 4 by norm_num, div_pow, one_pow]
      ring
    _ < (1/2:ℝ)^(m^2) := by
      rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by unfold a; omega)
