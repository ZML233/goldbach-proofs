import Mathlib

open Finset

namespace FerrCoset

variable {N : ℕ} [NeZero N]

noncomputable def annDual (H : Subgroup (ZMod N)ˣ) :
    Subgroup (DirichletCharacter ℂ N) :=
  OrderDual.ofDual (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H)

lemma mem_annDual {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annDual (N := N) H ↔ ∀ h ∈ H, χ (h : ZMod N) = 1 := by
  unfold annDual
  exact MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff

noncomputable def annFinset (H : Subgroup (ZMod N)ˣ) : Finset (DirichletCharacter ℂ N) := by
  classical
  exact (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
    (fun χ => ∀ h ∈ H, χ (h : ZMod N) = 1)

lemma mem_annFinset {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annFinset H ↔ χ ∈ annDual H := by
  classical
  simp [annFinset, mem_annDual]

lemma double_annDual {H : Subgroup (ZMod N)ˣ} {x : (ZMod N)ˣ} :
    (∀ χ ∈ annDual (N := N) H, χ (x : ZMod N) = 1) ↔ x ∈ H := by
  have h := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
      (M := ZMod N) (R := ℂ) (X := annDual (N := N) H) (m := x))
  rw [← h]
  congr 1
  have h' : OrderDual.toDual (annDual (N := N) H) =
      MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H := by
    simp [annDual]
  rw [h', OrderIso.symm_apply_apply]

lemma sum_annDual_mem (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∈ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = ((annFinset H).card : ℂ) := by
  classical
  have h1 : ∀ χ ∈ annFinset H, χ (x : ZMod N) = 1 := by
    intro χ hχ
    exact (mem_annDual.mp (mem_annFinset.mp hχ)) x hx
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma sum_annDual_not (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∉ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = 0 := by
  classical
  have hne : ∃ χ₀ ∈ annDual (N := N) H, χ₀ (x : ZMod N) ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact hx (double_annDual.mp hall)
  obtain ⟨χ₀, hχ₀, hval⟩ := hne
  set A := annFinset H with hAdef
  have hχ₀A : χ₀ ∈ A := mem_annFinset.mpr hχ₀
  have hsub : χ₀ (x : ZMod N) - 1 ≠ 0 := sub_ne_zero.mpr hval
  have himg : A.image (fun χ => χ₀ * χ) = A := by
    ext η
    constructor
    · intro hη
      rcases Finset.mem_image.mp hη with ⟨χ, hχ, rfl⟩
      exact mem_annFinset.mpr ((annDual H).mul_mem (mem_annFinset.mp hχ₀A) (mem_annFinset.mp hχ))
    · intro hη
      refine Finset.mem_image.mpr ⟨χ₀⁻¹ * η, ?_, ?_⟩
      · rw [mem_annFinset] at hη ⊢
        exact (annDual H).mul_mem ((annDual H).inv_mem hχ₀) hη
      · group
  have hinj : Function.Injective (fun χ : DirichletCharacter ℂ N => χ₀ * χ) := by
    intro a b hab
    exact mul_left_cancel hab
  have hmul : χ₀ (x : ZMod N) * (∑ χ ∈ A, χ (x : ZMod N)) =
      ∑ χ ∈ A, χ (x : ZMod N) := by
    rw [Finset.mul_sum]
    have h1 : (∑ χ ∈ A, χ₀ (x : ZMod N) * χ (x : ZMod N))
        = ∑ χ ∈ A, (χ₀ * χ) (x : ZMod N) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [MulChar.mul_apply]
    rw [h1]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have hfac : (χ₀ (x : ZMod N) - 1) * (∑ χ ∈ A, χ (x : ZMod N)) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left hsub

lemma char_mul_star {u v : (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ (u : ZMod N) * star (χ (v : ZMod N)) = χ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hs : star (χ (v : ZMod N)) = χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have h : χ (v : ZMod N) * χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul]
      congr 1
      simp
    exact inv_eq_of_mul_eq_one_right h
  rw [hs, ← map_mul]
  congr 1

end FerrCoset


theorem Conjectures.Goldbach.FerrNextCosetCollision :
    (by
      classical
      exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
        let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
        let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
        let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
        ∀ H : Subgroup (ZMod N)ˣ,
        let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
        let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
        ((∑ χ ∈ A, ‖S χ‖^2) = (A.card : ℝ) * ∑ a ∈ P, (C a : ℝ))) := by
  classical
  intro N _ hN heven
  dsimp only
  intro H
  set P : Finset (ZMod N)ˣ := (Finset.univ : Finset (ZMod N)ˣ).filter
    (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime) with hP
  set A : Finset (DirichletCharacter ℂ N) :=
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1) with hA
  set C : (ZMod N)ˣ → ℕ := fun u : (ZMod N)ˣ =>
    (P.filter (fun a => u⁻¹ * a ∈ H)).card with hC
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  have hAann : A = FerrCoset.annFinset H := by
    rw [hA]
    rfl
  have hcast : ((∑ χ ∈ A, ‖S χ‖ ^ 2 : ℝ) : ℂ) = ∑ χ ∈ A, S χ * star (S χ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.mul_conj]
  have hstarS : ∀ χ : DirichletCharacter ℂ N,
      star (S χ) = ∑ b ∈ P, star (χ (b : ZMod N)) := by
    intro χ
    rw [hS]
    exact map_sum (starRingEnd ℂ) _ _
  have hSexp : ∀ χ : DirichletCharacter ℂ N,
      S χ = ∑ a ∈ P, χ (a : ZMod N) := by
    intro χ
    rw [hS]
  have hexp : (∑ χ ∈ A, S χ * star (S χ)) =
      ∑ χ ∈ A, ∑ a ∈ P, ∑ b ∈ P, χ (a : ZMod N) * star (χ (b : ZMod N)) := by
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [hstarS χ, hSexp χ, Finset.sum_mul_sum]
  have hswap : (∑ χ ∈ A, ∑ a ∈ P, ∑ b ∈ P, χ (a : ZMod N) * star (χ (b : ZMod N))) =
      ∑ a ∈ P, ∑ b ∈ P, ∑ χ ∈ A, χ (a : ZMod N) * star (χ (b : ZMod N)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have hinner : ∀ a ∈ P, ∀ b ∈ P,
      (∑ χ ∈ A, χ (a : ZMod N) * star (χ (b : ZMod N))) =
        if a * b⁻¹ ∈ H then ((A.card : ℕ) : ℂ) else 0 := by
    intro a ha b hb
    rw [Finset.sum_congr rfl (fun χ hχ => FerrCoset.char_mul_star (u := a) (v := b) (χ := χ))]
    by_cases hm : a * b⁻¹ ∈ H
    · rw [if_pos hm]
      rw [hAann, FerrCoset.sum_annDual_mem H (a * b⁻¹) hm]
    · rw [if_neg hm]
      rw [hAann, FerrCoset.sum_annDual_not H (a * b⁻¹) hm]
  have hcond : ∀ a b : (ZMod N)ˣ, a * b⁻¹ ∈ H ↔ a⁻¹ * b ∈ H := by
    intro a b
    constructor
    · intro h
      have h' : (a * b⁻¹)⁻¹ ∈ H := H.inv_mem h
      have heq : (a * b⁻¹)⁻¹ = a⁻¹ * b := by rw [mul_inv_rev, inv_inv, mul_comm]
      rwa [heq] at h'
    · intro h
      have h' : (a⁻¹ * b)⁻¹ ∈ H := H.inv_mem h
      have heq : (a⁻¹ * b)⁻¹ = a * b⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
      rwa [heq] at h'
  have hinner2 : ∀ a ∈ P,
      (∑ b ∈ P, (if a * b⁻¹ ∈ H then ((A.card : ℕ) : ℂ) else 0)) =
        (A.card : ℂ) * (C a : ℂ) := by
    intro a ha
    simp_rw [hcond a]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [hC]
    push_cast
    ring
  have hT : (∑ χ ∈ A, S χ * star (S χ)) =
      (A.card : ℂ) * ∑ a ∈ P, (C a : ℂ) := by
    rw [hexp, hswap]
    trans ∑ a ∈ P, ∑ b ∈ P, (if a * b⁻¹ ∈ H then ((A.card : ℕ) : ℂ) else 0)
    · apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hinner a ha b hb
    · rw [Finset.sum_congr rfl (fun a ha => hinner2 a ha), Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [hcast, hT]
  push_cast
  ring
