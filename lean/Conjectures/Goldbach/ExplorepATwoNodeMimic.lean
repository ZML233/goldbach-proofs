import Mathlib
import Conjectures.Goldbach.ZpFactorGap

open Finset

namespace Mimic

private lemma bounds (A : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1/2)
    (hn : ∀ t : ℝ, ∃ i ∈ A, x i ≠ t) (t : ℝ) :
    let z := (A.card : ℝ)
    let l := ∑ i ∈ A, x i
    let q := ∑ i ∈ A, (x i)^2
    let c := ∑ i ∈ A, (x i)^3
    0 < q - 2*t*l + t^2*z ∧
    0 ≤ c - 2*t*q + t^2*l ∧
    c - 2*t*q + t^2*l ≤ (q - 2*t*l + t^2*z)/2 := by
  intro z l q c
  have hv : q - 2*t*l + t^2*z = ∑ i ∈ A, (x i-t)^2 := by
    dsimp only [q,l,z]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← sum_mul, ← mul_sum]
    ring
  have hw : c - 2*t*q + t^2*l = ∑ i ∈ A, x i*(x i-t)^2 := by
    dsimp only [c,q,l]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hv, hw]
  refine ⟨?_, sum_nonneg (fun i hi => mul_nonneg (hx i hi).1 (sq_nonneg _)), ?_⟩
  · obtain ⟨i, hi, hne⟩ := hn t
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  · rw [sum_div]
    apply sum_le_sum
    intro i hi
    simpa only [div_eq_inv_mul, mul_one] using
      mul_le_mul_of_nonneg_right (hx i hi).2 (sq_nonneg (x i-t))

private lemma nodes (z l q c : ℝ) (hz : 0 < z)
    (hb : ∀ t : ℝ, 0 < q - 2*t*l + t^2*z ∧
      0 ≤ c - 2*t*q + t^2*l ∧
      c - 2*t*q + t^2*l ≤ (q - 2*t*l + t^2*z)/2) :
    ∃ a b u v : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1/2 ∧ 0 ≤ u ∧ 0 ≤ v ∧
      z = u+v ∧ l = u*a + v*b ∧ q = u*a^2 + v*b^2 ∧ c = u*a^3 + v*b^3 := by
  have hD : 0 < z*q - l^2 := by
    have h := (hb (l/z)).1
    have he : q - 2*(l/z)*l + (l/z)^2*z = (z*q-l^2)/z := by
      field_simp
      ring
    rw [he] at h
    exact (div_pos_iff_of_pos_right hz).mp h
  let s := (z*c-l*q)/(z*q-l^2)
  let p := (l*c-q^2)/(z*q-l^2)
  have hs0 : s*(z*q-l^2) = z*c-l*q := div_mul_cancel₀ _ hD.ne'
  have hp0 : p*(z*q-l^2) = l*c-q^2 := div_mul_cancel₀ _ hD.ne'
  have he : q - s*l + p*z = 0 := by
    apply mul_right_cancel₀ hD.ne'
    linear_combination z*hp0 - l*hs0
  have hf : c - s*q + p*l = 0 := by
    apply mul_right_cancel₀ hD.ne'
    linear_combination l*hp0 - q*hs0
  have hd : 0 < s^2-4*p := by
    have h := (hb (s/2)).1
    apply pos_of_mul_pos_right _ hz.le
    linarith only [h, he]
  let a := (s - Real.sqrt (s^2-4*p))/2
  let b := (s + Real.sqrt (s^2-4*p))/2
  have hab : a < b := by
    dsimp only [a,b]
    linarith only [Real.sqrt_pos.mpr hd]
  have hs : s = a+b := by dsimp only [a,b]; ring
  have hp : p = a*b := by
    dsimp only [a,b]
    linarith only [Real.sq_sqrt hd.le]
  rw [hs,hp] at he hf
  have ha : 0 ≤ a := by
    apply nonneg_of_mul_nonneg_left _ (hb b).1
    have heq : a*(q - 2*b*l + b^2*z) = c - 2*b*q + b^2*l := by
      linear_combination b * he - hf
    rw [heq]
    exact (hb b).2.1
  have hbh : b ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (hb a).1
    have heq : b*(q - 2*a*l + a^2*z) = c - 2*a*q + a^2*l := by
      linear_combination a * he - hf
    rw [heq]
    linarith only [(hb a).2.2]
  have hba := sub_pos.mpr hab
  let u := (b*z-l)/(b-a)
  let v := (l-a*z)/(b-a)
  have hu : 0 ≤ u := by
    apply div_nonneg _ hba.le
    apply nonneg_of_mul_nonneg_left _ hba
    linarith only [he, (hb b).1]
  have hv : 0 ≤ v := by
    apply div_nonneg _ hba.le
    apply nonneg_of_mul_nonneg_left _ hba
    linarith only [he, (hb a).1]
  have h0 : z = u + v := by dsimp only [u,v]; field_simp; ring
  have h1 : l = u*a + v*b := by dsimp only [u,v]; field_simp; ring
  have h2 : q = u*a^2 + v*b^2 := by
    rw [h0,h1] at he
    linarith only [he]
  have h3 : c = u*a^3 + v*b^3 := by
    rw [h1,h2] at hf
    linarith only [hf]
  exact ⟨a,b,u,v,ha,hab.le,hbh,hu,hv,h0,h1,h2,h3⟩

end Mimic

theorem Conjectures.Goldbach.ExplorepATwoNodeMimic : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let M := fun k : ℕ => ∑ m ∈ A, (x m)^k
    B = ∅ → ∃ a b u v : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1/2 ∧ 0 ≤ u ∧ 0 ≤ v ∧ ∀ k : ℕ, k ≤ 3 → M k = u*a^k + v*b^k) := by
  classical
  intro N hN _ A x B M hB
  have hx (i : ℕ) (hi : i ∈ A) : 0 ≤ x i ∧ x i ≤ 1/2 := by
    have hlow := (mem_filter.mp hi).2.1
    have hnp : ¬i.Prime := by
      intro hpr
      have hm : i ∈ B := mem_filter.mpr ⟨hi, hpr⟩
      rw [hB] at hm
      exact notMem_empty i hm
    have h := (Conjectures.Goldbach.ZpFactorGap i (by omega)).2 hnp
    exact ⟨h.1.le, h.2.1⟩
  rcases A.eq_empty_or_nonempty with hem | hA
  · refine ⟨0,0,0,0,le_rfl,le_rfl,by norm_num,le_rfl,le_rfl,?_⟩
    intro k _
    simp [M, hem]
  by_cases hn : ∀ t : ℝ, ∃ i ∈ A, x i ≠ t
  · have hz : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    obtain ⟨a,b,u,v,ha,hab,hb,hu,hv,h0,h1,h2,h3⟩ :=
      Mimic.nodes _ _ _ _ hz (Mimic.bounds A x hx hn)
    refine ⟨a,b,u,v,ha,hab,hb,hu,hv,?_⟩
    intro k hk
    interval_cases k
    · simpa [M] using h0
    · simpa [M] using h1
    · exact h2
    · exact h3
  · push Not at hn
    obtain ⟨t, ht⟩ := hn
    obtain ⟨i, hi⟩ := hA
    have h := hx i hi
    rw [ht i hi] at h
    refine ⟨t,t,A.card,0,h.1,le_rfl,h.2,by positivity,le_rfl,?_⟩
    intro k _
    calc
      M k = ∑ _i ∈ A, t^k := sum_congr rfl fun j hj => by rw [ht j hj]
      _ = _ := by simp
