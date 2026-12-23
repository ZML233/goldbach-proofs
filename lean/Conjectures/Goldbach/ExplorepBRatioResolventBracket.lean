import Mathlib
import Conjectures.Goldbach.ExplorepBRatioAtomGap

theorem Conjectures.Goldbach.ExplorepBRatioResolventBracket : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let R : ℝ → ℝ := fun t => G + ∑ a ∈ S, (1 + t * y a)⁻¹
    let d : ℝ := 2 * (Real.log 4 / Real.log (N : ℝ))^2
    ∀ s t : ℝ, 0 ≤ s → s < t →
      (1 + t*d)*R t - (1 + s*d)*R s ≤ (t-s)*d*G ∧
      2*(t-s)*G ≤ (1 + 2*t)*R t - (1 + 2*s)*R s) := by
  classical
  intro N hN hEven S G x y R d s t hs ht
  have hd : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hyt (a : ℕ × ℕ) (ha : a ∈ S) : d ≤ y a ∧ y a ≤ 2 := by
    have h := Conjectures.Goldbach.ExplorepBRatioAtomGap N hN hEven a ha
    exact ⟨h.1,h.2.1⟩
  have ht0 : 0 ≤ t := hs.trans ht.le
  have hsp (a : ℕ × ℕ) (ha : a ∈ S) : 0 < 1+s*y a := by
    have h := mul_nonneg hs (hd.trans (hyt a ha).1)
    linarith
  have htp (a : ℕ × ℕ) (ha : a ∈ S) : 0 < 1+t*y a := by
    have h := mul_nonneg ht0 (hd.trans (hyt a ha).1)
    linarith
  have step (c : ℝ) (a : ℕ × ℕ) (ha : a ∈ S) :
      (1+t*c)*(1+t*y a)⁻¹ - (1+s*c)*(1+s*y a)⁻¹ =
        (t-s)*(c-y a)/((1+t*y a)*(1+s*y a)) := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,
      div_sub_div _ _ (htp a ha).ne' (hsp a ha).ne']
    congr 1
    ring
  have key (c : ℝ) :
      (1+t*c)*R t - (1+s*c)*R s - (t-s)*c*G =
        ∑ a ∈ S, (t-s)*(c-y a)/((1+t*y a)*(1+s*y a)) := by
    calc
      _ = ∑ a ∈ S, ((1+t*c)*(1+t*y a)⁻¹ - (1+s*c)*(1+s*y a)⁻¹) := by
        dsimp only [R]
        simp only [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
        ring
      _ = _ := Finset.sum_congr rfl fun a ha => step c a ha
  have hlow : (∑ a ∈ S, (t-s)*(d-y a)/((1+t*y a)*(1+s*y a))) ≤ 0 :=
    Finset.sum_nonpos fun a ha =>
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (sub_nonpos.mpr (hyt a ha).1))
        (mul_pos (htp a ha) (hsp a ha)).le
  have hupp : 0 ≤ ∑ a ∈ S, (t-s)*(2-y a)/((1+t*y a)*(1+s*y a)) :=
    Finset.sum_nonneg fun a ha =>
      div_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr (hyt a ha).2))
        (mul_pos (htp a ha) (hsp a ha)).le
  rw [← key d] at hlow
  rw [← key 2] at hupp
  refine ⟨sub_nonpos.mp hlow,?_⟩
  calc
    2*(t-s)*G = (t-s)*2*G := by ring
    _ ≤ (1+t*2)*R t - (1+s*2)*R s := sub_nonneg.mp hupp
    _ = _ := by ring
