import Conjectures.Goldbach.RoughAverageGcdOfCrossProductDifferences.Moduli
open Finset
namespace BoxGcd

variable {P : ℕ} {U : Finset Pt}

lemma powerBound (hP : 1 ≤ P) : ∑ d ∈ Icc 1 P, tau d^2 ≤ (P:ℝ)*lg P^8 := by
  have hl : 1 ≤ lg P := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast hP : (1:ℝ) ≤ P))
  calc
    _ ≤ ∑ d ∈ Icc 1 P, (EP.D 2 d:ℝ)^2 := by
      apply sum_le_sum
      intro d hd
      unfold tau
      gcongr
      exact_mod_cast divisor d
    _ ≤ (P:ℝ)*lg P^3 := moment P 2 hP (by decide)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by positivity)

lemma distPower (hP : 1 ≤ P) {x : ℕ} (hx : x ∈ Icc 1 P) :
    ∑ y ∈ Icc 1 P, tau (Nat.dist x y)^2 ≤ 2*((P:ℝ)*lg P^8) := by
  have inD (y : ℕ) (hy : y ∈ Icc 1 P) : Nat.dist x y ∈ Icc 0 P := by
    have a := (mem_Icc.mp hx).2
    have b := (mem_Icc.mp hy).2
    rw [dd,mem_Icc];omega
  have N : (∑ d ∈ Icc 0 P, tau d^2) = ∑ d ∈ Icc 1 P, tau d^2 := by
    have eq : Icc 0 P = insert 0 (Icc 1 P) := by ext x;simp;omega
    rw [eq,sum_insert (by simp)]
    simp [tau]
  rw [← sum_fiberwise_of_maps_to inD]
  refine le_trans (b := ∑ d ∈ Icc 0 P, 2*tau d^2) ?_ ?_
  · apply sum_le_sum
    intro d hd
    let V := (Icc 1 P).filter fun y => Nat.dist x y=d
    have sub : V ⊆ {x-d,x+d} := by
      intro y hy
      have := (mem_filter.mp hy).2
      rw [dd] at this
      simp;omega
    have cnt : (V.card:ℝ) ≤ 2 := by
      have c : V.card ≤ 2 := (card_le_card sub).trans
        ((card_insert_le _ _).trans (by simp))
      exact_mod_cast c
    calc
      _ = ∑ _ ∈ V, tau d^2 := by
        apply sum_congr rfl
        intro y hy
        rw [(mem_filter.mp hy).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cnt (sq_nonneg _)
  · rw [← mul_sum,N]
    exact mul_le_mul_of_nonneg_left (powerBound hP) (by norm_num)

lemma collect (H : ∀ u ∈ U, val u ∈ Icc 1 P) (f : ℕ → ℝ) :
    ∑ u ∈ U, f (val u) = ∑ x ∈ Icc 1 P, mult U x * f x := by
  rw [← sum_fiberwise_of_maps_to H]
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ _ ∈ U.filter (fun u => val u = x), f x := by
      apply sum_congr rfl
      intro u hu
      rw [(mem_filter.mp hu).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

lemma multMoment (hP : 1 ≤ P)
    (M : ∀ u ∈ U, 1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2) :
    ∑ x ∈ Icc 1 P, mult U x^2 ≤ (P:ℝ)*lg P^8 := by
  refine le_trans ?_ (moment P 3 hP (by decide))
  apply sum_le_sum
  intro x hx
  exact pow_le_pow_left₀ (by unfold mult;positivity) (counts U M x) 2

lemma rowBound (hP : 1 ≤ P)
    (H : ∀ u ∈ U, val u ∈ Icc 1 P)
    (M : ∀ u ∈ U, 1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2) (x : ℕ) (hx : x ∈ Icc 1 P) :
    ∑ v ∈ U, 2*tau (Nat.dist x (val v)) ≤ 4*((P:ℝ)*lg P^8) := by
  rw [collect H (fun y => 2*tau (Nat.dist x y))]
  calc
    _ ≤ ∑ y ∈ Icc 1 P, (mult U y^2 + tau (Nat.dist x y)^2) := by
      apply sum_le_sum
      intro y hy
      nlinarith only [sq_nonneg (mult U y-tau (Nat.dist x y))]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [multMoment hP M,distPower hP hx,
        show 0 ≤ (P:ℝ)*lg P^8 by positivity]

end BoxGcd
