import Mathlib

open Finset Matrix

theorem Conjectures.Goldbach.Hpr18mSlackJoint : (by
  classical
  exact
    ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℚ), C.PosSemidef →
    let B := fun x y : Fin n → ℚ => ∑ i, ∑ j, x i * C i j * y j

    ∀ (m : ℕ) (z : Fin m → Fin n → ℚ) (w : Fin m → ℚ), (∀ i, 0 < w i) →
    let F := fun (a : Fin m → ℚ) (j : Fin n) => ∑ i, a i * z i j
    ((∀ x : Fin n → ℚ, (∑ i, w i * (B x (z i))^2) ≤ B x x) ↔
      (∀ a : Fin m → ℚ, B (F a) (F a) ≤ ∑ i, (a i)^2 / w i))) := by

  classical
  intro n C hc B m z w hw F
  have pos (x : Fin n → ℚ) : 0 ≤ B x x := by
    have t := hc.dotProduct_mulVec_nonneg x
    simpa [B, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using t
  have sym (x y : Fin n → ℚ) : B x y = B y x := by
    unfold B
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have he : C i j = C j i := by simpa using hc.isHermitian.apply j i
    rw [he]
    ring
  have master (x y : Fin n → ℚ) : 2*B x y ≤ B x x + B y y := by
    have e : B (x-y) (x-y) = B x x - B y x - (B x y - B y y) := by
      simp only [B,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    have h := pos (x-y)
    rw [e,sym y x] at h
    linarith
  have expand (x : Fin n → ℚ) (a : Fin m → ℚ) :
      B x (F a) = ∑ i, a i * B x (z i) := by
    unfold B F
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
      ∑ k : Fin n, a i * (x j * C j k * z i k))]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  constructor
  · intro h a
    have e : 2 * B (F a) (F a) ≤
        (∑ i, (a i)^2 / w i) + ∑ i, w i * (B (F a) (z i))^2 := by
      rw [expand, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ (hw i)]
      nlinarith [sq_nonneg (a i - w i * B (F a) (z i))]
    linarith [h (F a)]
  · intro h x
    let a := fun i => w i * B x (z i)
    have e : B x (F a) = ∑ i, w i * (B x (z i))^2 := by
      rw [expand]
      exact sum_congr rfl fun i _ => by unfold a; ring
    have u : (∑ i, (a i)^2 / w i) = ∑ i, w i * (B x (z i))^2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [div_eq_iff (hw i).ne']
      unfold a
      ring
    have p := h a
    rw [u] at p
    have q := master x (F a)
    rw [e] at q
    linarith
