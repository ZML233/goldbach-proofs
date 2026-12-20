import Conjectures.Erdos.P451.Matrix

/-!
Polynomial avoidance and size estimates for the integral bases used in Erdős 451.
-/

noncomputable section
namespace Erdos451

open Matrix MvPolynomial

variable {ι β : Type} [Fintype ι] [DecidableEq ι]

def form (N : Change ι) (i : ι) : MvPolynomial ι ℚ :=
  ∑ k, C (N.val i k : ℚ) * X k

lemma form_eval (N : Change ι) (i : ι) (z : ι → ℤ) :
    aeval (fun k => (z k : ℚ)) (form N i) = ((N.val *ᵥ z) i : ℚ) := by
  simp [form, mulVec, dotProduct]

lemma form_ne (N : Change ι) (i : ι) : form N i ≠ 0 := by
  intro he
  have h := form_eval N i ((N⁻¹).val *ᵥ (fun _ => 1))
  rw [he, map_zero, mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  norm_num at h

variable [Fintype β]

def enlarge (M : β → Change ι) (P : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  P * ∏ j : β × ι, form (M j.1) j.2

lemma enlarge_ne (M : β → Change ι) {P : MvPolynomial ι ℚ} (hp : P ≠ 0) :
    enlarge M P ≠ 0 :=
  mul_ne_zero hp <| Finset.prod_ne_zero_iff.mpr fun _ _ => form_ne _ _

lemma enlarge_eval (M : β → Change ι) {P : MvPolynomial ι ℚ} {z : ι → ℤ}
    (h : aeval (fun k => (z k : ℚ)) (enlarge M P) ≠ 0) :
    aeval (fun k => (z k : ℚ)) P ≠ 0 ∧ ∀ j, point M z j ≠ 0 := by
  rw [enlarge, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  refine ⟨h.1, fun j => ?_⟩
  simpa only [form_eval, point, values] using h.2 j (Finset.mem_univ _)

def stretch (M : β → Change ι) : ℝ :=
  1 + ∑ j : β × ι, ∑ k, ‖(M j.1).val j.2 k‖

lemma stretch_pos (M : β → Change ι) : 0 < stretch M := by
  unfold stretch
  positivity

lemma norm_values (M : β → Change ι) {z : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ i, ‖z i‖ ≤ H) (j : β × ι) : ‖values M z j‖ ≤ stretch M * H := by
  calc
    ‖values M z j‖ ≤ ∑ k, ‖(M j.1).val j.2 k * z k‖ :=
      norm_sum_le Finset.univ (fun k => (M j.1).val j.2 k * z k)
    _ ≤ ∑ k, ‖(M j.1).val j.2 k‖ * H := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz k) (norm_nonneg _)
    _ ≤ stretch M * H := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hH
      unfold stretch
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      exact Finset.single_le_sum (f := fun l : β × ι => ∑ k, ‖(M l.1).val l.2 k‖)
        (fun _ _ => by positivity) (Finset.mem_univ j)

lemma finite_bases [Nonempty ι] (Y : Finset (ι → ℤ)) :
    ∃ M : Option Y → Change ι, M none = 1 ∧
      ∀ (z : ι → ℤ) (p : ℕ), (∃ y ∈ Y, ∃ c : ℤ, ∀ i, (p : ℤ) ∣ z i - c * y i) →
      ∃ (b : Option Y) (i : ι), ∀ j, j ≠ i → (p : ℤ) ∣ values M z (b, j) := by
  classical
  choose N e hn using fun y : Y => basis_exists y.val
  refine ⟨fun o => o.elim 1 N, rfl, ?_⟩
  rintro z p ⟨y, hy, c, hc⟩
  let u : Y := ⟨y, hy⟩
  exact ⟨some u, e u, fun j hj => basis_dvd (N u) z y p c hc (hn u j hj)⟩

end Erdos451
