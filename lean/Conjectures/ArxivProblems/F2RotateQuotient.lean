import Mathlib

open GCDMonoid

set_option maxHeartbeats 1000000 in
theorem Conjectures.ArxivProblems.F2RotateQuotient :
∀ (K : Type) [Field K] [CharP K 2],
letI := Classical.decEq K
∀ A B P : Polynomial K,
let T : Polynomial K := Polynomial.X
let F := A ^ 2 + T * B ^ 2
let C := T + P ^ 2
let U := A + P * B
B ≠ 0 → U ≠ 0 → C ≠ 0 → IsCoprime A B →
let E := GCDMonoid.gcd U C
GCDMonoid.gcd F C = E ∧
  (∀ M J : Polynomial K, U = E * M → C = E * J →
    let X := P * M + J * B
    C * F = E ^ 2 * (X ^ 2 + T * M ^ 2)) ∧
  (∀ Z W V H : Polynomial K, B * Z + U * W = V →
    let G := U * Z + P * V + C * B * W + F * H
    B * G = V * A + F * W + B * F * H ∧
    G ^ 2 + T * V ^ 2 = F * ((Z + P * W) ^ 2 + T * W ^ 2 + F * H ^ 2)) := by
  intro K _ _ A B P T F C U _ _ _ _ E
  classical
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hs : C.Separable := by
    unfold Polynomial.Separable C T
    simp [Polynomial.derivative_pow, h2, isCoprime_one_right]
  have hf : F = U ^ 2 + C * B ^ 2 := by
    dsimp [F, U, C]
    grind
  refine ⟨?_, ?_, ?_⟩
  · unfold E
    rw [hf]
    apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
    · refine dvd_gcd ?_ (gcd_dvd_right _ _)
      have h := gcd_dvd_right (U ^ 2 + C * B ^ 2) C
      apply (hs.squarefree.squarefree_of_dvd h).isRadical 2 U
      exact (dvd_add_left (dvd_mul_of_dvd_left h (B ^ 2))).mp (gcd_dvd_left _ _)
    · exact dvd_gcd (dvd_add ((gcd_dvd_left U C).pow (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_left (gcd_dvd_right U C) _)) (gcd_dvd_right _ _)
  · intro M J hM hJ X
    rw [hf, hM, hJ]
    have h : T + P ^ 2 = E * J := hJ
    dsimp [X]
    grind
  · intro Z W V H hv G
    dsimp [G]
    rw [← hv]
    dsimp [F, U, C]
    constructor <;> grind
