import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

noncomputable section
namespace Large
open Matrix NumberField ProfiniteInt

/-- On a plane, any nonzero balanced skew pairing detects the determinant,
even with values in the ground field. -/
theorem det_of_pair {F k : Type} [Field F] [Field k] (h2 : (2 : F) ≠ 0)
    (b : (Fin 2 → k) → (Fin 2 → k) → F)
    (ha : ∀ x y z, b (x + y) z = b x z + b y z)
    (hs : ∀ x y, b x y = -b y x)
    (hb : ∀ t : k, ∀ x y, b (t • x) y = b x (t • y))
    (hn : ∃ x y, b x y ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) k} {c : k}
    (hm : ∀ x y, b (M *ᵥ x) (M *ᵥ y) = b (c • x) y) : M.det = c := by
  let f : Fin 2 → k := ![1, 0]
  let g : Fin 2 → k := ![0, 1]
  have spl (x : Fin 2 → k) : x = x 0 • f + x 1 • g := by
    funext i
    fin_cases i <;> simp [f, g]
  have har (x y z) : b x (y + z) = b x y + b x z := by
    rw [hs x, ha, hs y x, hs z x, neg_add, neg_neg, neg_neg]
  have hadd (a d : k) (x y) : b ((a - d) • x) y = b (a • x) y - b (d • x) y := by
    rw [eq_sub_iff_add_eq, ← ha, ← add_smul, sub_add_cancel]
  have zero (a : k) x : b (a • x) x = 0 := by
    apply (mul_eq_zero.mp (show 2 * b (a • x) x = 0 from ?_)).resolve_left h2
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp ((hb a x x).trans (hs x (a • x)))
  have scale (a d : k) (x y) : b (a • x) (d • y) = b ((a * d) • x) y := by
    rw [← hb, smul_smul, mul_comm]
  have form (x y) : b x y = b ((x 0 * y 1 - x 1 * y 0) • f) g := by
    calc
      _ = b (x 0 • f + x 1 • g) (y 0 • f + y 1 • g) := congrArg₂ b (spl x) (spl y)
      _ = _ := by
        rw [ha, har, har, scale, scale, scale, scale, zero, zero, zero_add, add_zero, hadd,
          hs _ f, ← hb, mul_comm (x 1) (y 0), sub_eq_add_neg]
  have det (x y) : b (M *ᵥ x) (M *ᵥ y) = b (M.det • x) y := by
    rw [form, form (M.det • x)]
    congr 2
    simp [Matrix.mulVec_fin_two, Matrix.det_fin_two]
    ring
  by_contra he
  obtain ⟨x, y, hxy⟩ := hn
  let z := (M.det - c)⁻¹ • x
  have hz : (M.det - c) • z = x := smul_inv_smul₀ (sub_ne_zero.mpr he) x
  apply hxy
  rw [← hz, hadd, ← det, hm, sub_self]

variable {κ F : Type} [Fintype κ] [Field F]

theorem form_twist (D B : Matrix κ κ F) (x y : κ → F) :
    (D *ᵥ x) ⬝ᵥ B *ᵥ y = x ⬝ᵥ (Dᵀ * B) *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

theorem coord_det {k : Type} [Field k] [Algebra F k] (h2 : (2 : F) ≠ 0)
    (W : Submodule F (κ → F)) (v : (κ → F) →ₗ[F] (Fin 2 → k))
    (hv : Set.BijOn v W Set.univ)
    {U B : Matrix κ κ F} {c : F} {M : Matrix (Fin 2) (Fin 2) k}
    (hs : Bᵀ = -B) (hsim : Uᵀ * B * U = c • B)
    (hu : ∀ x ∈ W, U *ᵥ x ∈ W) (hm : ∀ x ∈ W, v (U *ᵥ x) = M *ᵥ v x)
    (hb : ∀ a : k, ∃ D : Matrix κ κ F, Dᵀ * B = B * D ∧
      ∀ x ∈ W, D *ᵥ x ∈ W ∧ v (D *ᵥ x) = a • v x)
    (hn : ∃ x ∈ W, ∃ y ∈ W, x ⬝ᵥ B *ᵥ y ≠ 0) :
    M.det = algebraMap F k c := by
  choose w hw hvw using (fun x => hv.surjOn (Set.mem_univ x))
  have hwv (x : κ → F) (hx : x ∈ W) : w (v x) = x := hv.injOn (hw _) hx (hvw _)
  have wa (x y : Fin 2 → k) : w (x + y) = w x + w y := by
    apply hv.injOn (hw _) (W.add_mem (hw _) (hw _))
    rw [map_add, hvw, hvw, hvw]
  let b (x y : Fin 2 → k) := w x ⬝ᵥ B *ᵥ w y
  apply det_of_pair h2 b
  · intro x y z
    unfold b
    rw [wa, add_dotProduct]
  · intro x y
    unfold b
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec, neg_dotProduct, dotProduct_comm]
  · intro a x y
    obtain ⟨D, hD, hDV⟩ := hb a
    have he (t : Fin 2 → k) : w (a • t) = D *ᵥ w t := by
      apply hv.injOn (hw _) (hDV _ (hw t)).1
      rw [hvw, (hDV _ (hw t)).2, hvw]
    unfold b
    rw [he, he, form_twist, hD, ← mulVec_mulVec]
  · obtain ⟨x, hx, y, hy, hnz⟩ := hn
    refine ⟨v x, v y, ?_⟩
    unfold b
    rw [hwv x hx, hwv y hy]
    exact hnz
  · intro x y
    have hem (t : Fin 2 → k) : w (M *ᵥ t) = U *ᵥ w t := by
      apply hv.injOn (hw _) (hu _ (hw t))
      rw [hvw, hm _ (hw t), hvw]
    have hec : w (algebraMap F k c • x) = c • w x := by
      apply hv.injOn (hw _) (W.smul_mem _ (hw _))
      rw [hvw, map_smul, hvw, algebraMap_smul]
    unfold b
    rw [hem, hem, form_twist, mulVec_mulVec, hsim, hec, smul_mulVec, dotProduct_smul,
      smul_dotProduct]

end Large
end
