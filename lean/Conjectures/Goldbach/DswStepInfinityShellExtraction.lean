import Mathlib
-- Uses Polynomial.mod_eq_self_iff, Polynomial.add_mod and translation of a finite sum.
-- For the coprime branch of DSW, Theorem 6.2, subtract consecutive averages
-- to isolate the initial monomial reaching the top coefficient.
open Finset Polynomial
namespace InfinityShell
noncomputable section
variable {K : Type} [Field K] [Fintype K]
def val {k : ℕ} (x : Fin k → K) := ∑ i, C (x i) * X ^ i.val

lemma val_inj (k : ℕ) : Function.Injective (val (K:=K) (k:=k)) := by
  have ha (x : Fin k → K) (i : Fin k) : (val x).coeff i.val = x i := by
    rw [val, finsetSum_coeff, sum_eq_single i]
    · simp [coeff_C_mul_X_pow]
    · intro b _ hb
      exact (coeff_C_mul_X_pow _ _ _).trans (if_neg fun h => hb (Fin.ext h.symm))
    · simp
  intro x y h
  funext i
  rw [← ha x i, h, ha]

lemma free (D p : Polynomial K) (hD : D.Monic) (hp : p.natDegree < D.natDegree) :
    p % D = p := by
  apply (Polynomial.mod_eq_self_iff hD.ne_zero).mpr
  rw [degree_eq_natDegree hD.ne_zero]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)

lemma avg (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (hex : ∃ x, ψ x ≠ 1)
    (D P : Polynomial K) (hD : D.Monic) (hP : P ≠ 0) (hdeg : P.natDegree < D.natDegree)
    (k : ℕ) :
    (∑ x : Fin k → K, ψ (((val x * P) % D).coeff (D.natDegree-1))) /
      (Fintype.card K : ℂ)^k =
      if P.natDegree + k < D.natDegree then 1 else 0 := by
  classical
  have hz : ψ 0 = 1 := by
    have h : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact mul_left_cancel₀ h (by simpa only [add_zero, mul_one] using (ha 0 0).symm)
  split_ifs with hk
  · have hv (x : Fin k → K) : ψ (((val x * P) % D).coeff (D.natDegree-1)) = 1 := by
      by_cases hk0 : k = 0
      · subst k
        simp [val,hz]
      have hl : (val x).natDegree ≤ k-1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X_pow]
        omega
      have hl' := natDegree_mul_le (p:=val x) (q:=P)
      rw [free _ _ hD (by omega), coeff_eq_zero_of_natDegree_lt (by omega), hz]
    simp only [hv, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow]
    exact div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  · obtain ⟨z,hz'⟩ := hex
    let i : Fin k := ⟨D.natDegree - 1 - P.natDegree, by omega⟩
    let c := z / P.leadingCoeff
    let y : Fin k → K := fun b => if b = i then c else 0
    have hy : val y = C c * X ^ i.val := by
      rw [val, sum_eq_single i]
      · simp [y]
      · intro b _ hb
        simp [y,hb]
      · simp
    have hi : (X ^ i.val * P).natDegree = D.natDegree - 1 := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hP, natDegree_X_pow]
      dsimp [i]
      omega
    have htop : ((val y * P % D).coeff (D.natDegree-1)) = z := by
      rw [hy, mul_assoc, free _ _ hD ((natDegree_C_mul_le _ _).trans_lt (by omega)),
        coeff_C_mul, ← hi, coeff_natDegree, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
      exact div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hP)
    let f := fun x : Fin k → K => ψ (((val x * P) % D).coeff (D.natDegree-1))
    have hf (x : Fin k → K) : f (x + y) = f x * ψ z := by
      have hval : val (x+y) = val x + val y := by
        simp only [val, Pi.add_apply, map_add, add_mul, sum_add_distrib]
      unfold f
      rw [hval, add_mul, Polynomial.add_mod, coeff_add, htop, ha]
    have hsum : (∑ x, f x) * ψ z = ∑ x, f x := by
      rw [sum_mul]
      simp only [← hf]
      exact Equiv.sum_comp (Equiv.addRight y) f
    have hzero : (∑ x, f x) = 0 := by
      by_contra h
      exact hz' (mul_left_cancel₀ h (by rw [hsum, mul_one]))
    exact (congrArg (fun u : ℂ => u / (Fintype.card K : ℂ)^k) hzero).trans (zero_div _)
end
end InfinityShell
open InfinityShell
theorem Conjectures.Goldbach.DswStepInfinityShellExtraction : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    ∀ (D X : Polynomial K) (a H j : ℕ), 1 ≤ H → H ≤ a → D.Monic →
      D.natDegree = 4*a → X.natDegree < 3*a+H →
    let A := fun k : ℕ => (∑ u ∈ V k, E D (Polynomial.X^(a-H)*u*X)) / (q : ℂ)^k
    A j - A (j+1) = if X ≠ 0 ∧ X.natDegree + j + 1 = 3*a+H then 1 else 0) := by
  classical
  intro K _ _
  dsimp only
  intro ψ ha hn hex
  intro D Z a H j hH hHa hD hd hZ
  let A := fun k : ℕ =>
    (∑ u ∈ (univ : Finset (Fin k → K)).image InfinityShell.val,
      ψ (((X^(a-H)*u*Z) % D).coeff (D.natDegree-1))) / (Fintype.card K : ℂ)^k
  change A j - A (j+1) = _
  by_cases h : Z = 0
  · have he (k : ℕ) : A k = ψ 0 := by
      unfold A
      rw [sum_image (val_inj k).injOn]
      simp only [h, mul_zero, EuclideanDomain.zero_mod, coeff_zero, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))]
    simp [he,h]
  let P := X^(a-H) * Z
  have hp : P ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) h
  have hdeg : P.natDegree = a-H+Z.natDegree := by
    rw [show P = X^(a-H) * Z from rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow]
  have he (k : ℕ) : A k = if P.natDegree + k < D.natDegree then 1 else 0 := by
    unfold A
    rw [sum_image (val_inj k).injOn, ← InfinityShell.avg ψ ha hn hex D P hD hp (by omega) k]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [mul_comm (X^(a-H)) (InfinityShell.val x), mul_assoc]
    <;> rfl
  rw [he, he]
  simp only [h, ne_eq, not_false_eq_true, true_and]
  split_ifs <;> first | norm_num <;> omega | omega
