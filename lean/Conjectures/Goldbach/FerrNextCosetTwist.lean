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

lemma star_apply_unit (u : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have h : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul]
    congr 1
    simp
  exact inv_eq_of_mul_eq_one_right h

end FerrCoset



theorem Conjectures.Goldbach.FerrNextCosetTwist :
    (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    (∀ (ψ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ), (∑ χ ∈ A, star (χ (u : ZMod N)) * S (ψ*χ)) = (A.card : ℂ) * ∑ a ∈ P.filter (fun a => u⁻¹ * a ∈ H), ψ (a : ZMod N))
    ) := by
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
  intro ψ u
  have h1 : ∀ χ : DirichletCharacter ℂ N,
      star (χ (u : ZMod N)) * S (ψ * χ) =
        ∑ a ∈ P, ψ (a : ZMod N) * χ ((u⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
    intro χ
    rw [FerrCoset.star_apply_unit u χ,
      show S (ψ * χ) = ∑ a ∈ P, (ψ * χ) (a : ZMod N) from by rw [hS]]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [MulChar.mul_apply]
    have hmul : χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N) =
        χ ((u⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
      rw [← map_mul]
      congr 1
    calc χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (ψ (a : ZMod N) * χ (a : ZMod N))
        = ψ (a : ZMod N) * (χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (a : ZMod N)) := by ring
      _ = ψ (a : ZMod N) * χ ((u⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by rw [hmul]
  have hexpand : (∑ χ ∈ A, star (χ (u : ZMod N)) * S (ψ * χ)) =
      ∑ a ∈ P, ∑ χ ∈ A, ψ (a : ZMod N) * χ ((u⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
    simp_rw [h1]
    rw [Finset.sum_comm]
  have hinner : ∀ a ∈ P,
      (∑ χ ∈ A, ψ (a : ZMod N) * χ ((u⁻¹ * a : (ZMod N)ˣ) : ZMod N)) =
        if u⁻¹ * a ∈ H then ψ (a : ZMod N) * ((A.card : ℕ) : ℂ) else 0 := by
    intro a ha
    rw [← Finset.mul_sum]
    by_cases hm : u⁻¹ * a ∈ H
    · rw [if_pos hm, hAann, FerrCoset.sum_annDual_mem H (u⁻¹ * a) hm]
    · rw [if_neg hm, hAann, FerrCoset.sum_annDual_not H (u⁻¹ * a) hm]
      simp
  have hsum : (∑ a ∈ P, if u⁻¹ * a ∈ H then ψ (a : ZMod N) * ((A.card : ℕ) : ℂ) else 0) =
      (A.card : ℂ) * ∑ a ∈ P.filter (fun a => u⁻¹ * a ∈ H), ψ (a : ZMod N) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_mul]
    ring
  rw [hexpand, Finset.sum_congr rfl (fun a ha => hinner a ha), hsum]
