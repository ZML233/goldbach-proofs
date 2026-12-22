import Conjectures.Goldbach.RoughJacobiSumContractionAtFixedProduct.Bound
open Finset
set_option maxHeartbeats 1300000 in

theorem Conjectures.Goldbach.RoughJacobiSumContractionAtFixedProduct : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (N : ZMod p), N ≠ 0 →
    let J := fun (χ ψ : DirichletCharacter ℂ p) =>
      ∑ x : ZMod p, star (χ x * ψ (N-x))
    (∀ χ ψ : DirichletCharacter ℂ p, χ ≠ 1 ∨ ψ ≠ 1 → ‖J χ ψ‖^2 ≤ (p : ℝ)) ∧
    ∀ (η : DirichletCharacter ℂ p) (F : ZMod p → ZMod p → ℂ),
      (∑ χ : DirichletCharacter ℂ p, J χ (η * χ⁻¹) *
        ∑ n : ZMod p, ∑ m : ZMod p, F n m * χ n * (η * χ⁻¹) m) =
      ((p : ℂ)-1) * ∑ n : ZMod p, ∑ m : ZMod p,
        if n = 0 ∨ m = 0 then 0 else F n m * η ((n+m)/N)) := by
  classical
  intro p hp N hN J
  refine ⟨Jac.bound hN,?_⟩
  intro η F
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hn : n = 0
  · simp [hn,MulChar.map_zero]
  by_cases hm : m = 0
  · simp [hm,MulChar.map_zero]
  rw [ite_eq_right (not_or.mpr ⟨hn,hm⟩)]
  let weight := fun x : ZMod p => F n m * (η⁻¹ (N-x) * η m)
  have factor (χ : DirichletCharacter ℂ p) (x : ZMod p) :
      star (χ x * (η * χ⁻¹) (N-x)) * (F n m * χ n * (η * χ⁻¹) m) =
      weight x * (χ⁻¹ (x*m) * χ (n*(N-x))) := by
    unfold weight
    rw [MulChar.mul_apply, MulChar.mul_apply,star_mul',star_mul',
      MulChar.star_apply',MulChar.star_apply',MulChar.star_apply',inv_inv,
      map_mul,map_mul]
    ring
  unfold J
  simp only [sum_mul,factor]
  rw [sum_comm]
  have hh (x : ZMod p) : x*m = 0 → n*(N-x) ≠ 0 := by
    intro e
    have hx := (mul_eq_zero.mp e).resolve_right hm
    exact mul_ne_zero hn (by simpa [hx] using hN)
  simp_rw [← mul_sum, Jac.ortho _ _ (hh _)]
  by_cases hnm : n+m = 0
  · have hbad (x : ZMod p) : x*m ≠ n*(N-x) := by
      intro hx
      have hz : n*N = 0 := by linear_combination x * hnm - hx
      exact mul_ne_zero hn hN hz
    simp [hbad,hnm,MulChar.map_zero]
  let t := n*N/(n+m)
  have ht : t*(n+m) = n*N := div_mul_cancel₀ _ hnm
  have hiff (x : ZMod p) : x*m = n*(N-x) ↔ x = t := by
    rw [show t = n*N/(n+m) from rfl,eq_div_iff hnm]
    constructor <;> intro hx <;> linear_combination hx
  have hnt : N-t ≠ 0 := by
    intro e
    have hz : m*N = 0 := by linear_combination (n+m)*e + ht
    exact mul_ne_zero hm hN hz
  have scale : (N-t)⁻¹ * m = (n+m)/N := by
    rw [inv_mul_eq_div,div_eq_div_iff hnt hN]
    linear_combination ht
  rw [sum_eq_single t]
  · rw [ite_eq_left ((hiff t).mpr rfl)]
    unfold weight
    rw [MulChar.inv_apply',← map_mul,scale,mul_comm]
  · intro x _ hx
    rw [ite_eq_right (mt (hiff x).mp hx),mul_zero]
  · simp
