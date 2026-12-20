import Mathlib

namespace Hpz46vMarginsAux

open Finset

private lemma part_sum (V : Finset ℕ) (f : ℕ → Bool) (P : ℕ → ℕ → ℚ) (b : Bool) :
    (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x = b then P x y else 0) else 0) =
    (∑ x ∈ V.filter (fun x => f x = b),
      ∑ y ∈ V.filter (fun y => f y = b), P x y) := by
  classical
  let S := V.filter (fun x => f x = b)
  have hSV : S ⊆ V := Finset.filter_subset _ _
  have hzero : ∀ x ∈ V, x ∉ S →
      (∑ y ∈ V, if f x = f y then (if f x = b then P x y else 0) else 0) = 0 := by
    intro x hxV hxS
    have hxb : f x ≠ b := by
      intro h
      exact hxS (Finset.mem_filter.mpr ⟨hxV, h⟩)
    apply Finset.sum_eq_zero
    intro y hyV
    cases b <;> cases hfx : f x <;> simp_all
  have h1 : (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x = b then P x y else 0) else 0) =
      ∑ x ∈ S, ∑ y ∈ V,
        if f x = f y then (if f x = b then P x y else 0) else 0 := by
    exact (Finset.sum_subset hSV hzero).symm
  rw [h1]
  refine Finset.sum_congr rfl ?_
  intro x hxS
  have hxb : f x = b := (Finset.mem_filter.mp hxS).2
  have hxV : x ∈ V := (Finset.mem_filter.mp hxS).1
  have hinner : (∑ y ∈ V, if f x = f y then (if f x = b then P x y else 0) else 0) =
      ∑ y ∈ V, if y ∈ S then P x y else 0 := by
    refine Finset.sum_congr rfl ?_
    intro y hyV
    have hyS : y ∈ S ↔ f y = b := by
      simp [S, hyV]
    rw [hxb]
    by_cases h : f y = b
    · have hmem : y ∈ S := hyS.mpr h
      have hb : b = f y := h.symm
      rw [if_pos hb, if_pos hmem, if_pos rfl]
    · have hmem : y ∉ S := fun hy => h (hyS.mp hy)
      have hb : ¬ b = f y := fun hh => h hh.symm
      rw [if_neg hb, if_neg hmem]
  rw [hinner, ← Finset.sum_filter]
  congr 1
  ext y
  simp [S]

private lemma sum_eq_part_true_false (V : Finset ℕ) (f : ℕ → Bool)
    (P : ℕ → ℕ → ℚ) :
    (∑ x ∈ V, ∑ y ∈ V, if f x = f y then P x y else 0) =
      (∑ x ∈ V.filter (fun x => f x = true),
        ∑ y ∈ V.filter (fun y => f y = true), P x y) +
      (∑ x ∈ V.filter (fun x => f x = false),
        ∑ y ∈ V.filter (fun y => f y = false), P x y) := by
  classical
  have hsplit : (∑ x ∈ V, ∑ y ∈ V, if f x = f y then P x y else 0) =
      (∑ x ∈ V, ∑ y ∈ V, if f x = f y then (if f x = true then P x y else 0) else 0) +
      (∑ x ∈ V, ∑ y ∈ V, if f x = f y then (if f x = false then P x y else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro y hy
    cases hfx : f x <;> cases hfy : f y <;> simp
  rw [hsplit, part_sum V f P true, part_sum V f P false]


end Hpz46vMarginsAux

open Hpz46vMarginsAux

private lemma branch_sum (V : Finset ℕ) (f : ℕ → Bool) (A B : ℕ → ℕ → ℚ) :
    (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x then A x y else B x y) else 0) =
    (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x = true then A x y else 0) else 0) +
    (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x = false then B x y else 0) else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  cases hfx : f x <;> cases hfy : f y <;> simp

private lemma split_zero_relation (V S C : Finset ℕ) (G : ℕ → ℕ → ℚ)
    (hdisj : Disjoint S C) (hunion : S ∪ C = V) :
    (∑ x ∈ S, ∑ y ∈ V, (G x y + G y x)) =
      2 * (∑ x ∈ S, ∑ y ∈ S, G x y) +
        (∑ x ∈ S, ∑ y ∈ C, G x y) +
        (∑ x ∈ C, ∑ y ∈ S, G x y) := by
  classical
  have hsplit : ∀ x : ℕ,
      (∑ y ∈ V, (G x y + G y x)) =
        (∑ y ∈ S, (G x y + G y x)) + (∑ y ∈ C, (G x y + G y x)) := by
    intro x
    rw [← hunion, Finset.sum_union hdisj]
  calc
    (∑ x ∈ S, ∑ y ∈ V, (G x y + G y x)) =
        (∑ x ∈ S,
          ((∑ y ∈ S, (G x y + G y x)) + (∑ y ∈ C, (G x y + G y x)))) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact hsplit x
    _ = (∑ x ∈ S, ∑ y ∈ S, (G x y + G y x)) +
          (∑ x ∈ S, ∑ y ∈ C, (G x y + G y x)) := by
      rw [Finset.sum_add_distrib]
    _ = ((∑ x ∈ S, ∑ y ∈ S, G x y) + (∑ x ∈ S, ∑ y ∈ S, G y x)) +
          ((∑ x ∈ S, ∑ y ∈ C, G x y) + (∑ x ∈ S, ∑ y ∈ C, G y x)) := by
      simp_rw [Finset.sum_add_distrib]
    _ = 2 * (∑ x ∈ S, ∑ y ∈ S, G x y) +
          (∑ x ∈ S, ∑ y ∈ C, G x y) +
          (∑ x ∈ C, ∑ y ∈ S, G x y) := by
      have hSS : (∑ x ∈ S, ∑ y ∈ S, G y x) = ∑ x ∈ S, ∑ y ∈ S, G x y := by
        rw [Finset.sum_comm]
      have hCS : (∑ x ∈ S, ∑ y ∈ C, G y x) = ∑ x ∈ C, ∑ y ∈ S, G x y := by
        rw [Finset.sum_comm]
      rw [hSS, hCS]
      ring

theorem Conjectures.Goldbach.Hpz46vMargins : (by
  classical
  exact
    ∀ (V : Finset ℕ) (A B : ℕ → ℕ → ℚ) (f : ℕ → Bool),
      (∀ x ∈ V, (∑ y ∈ V, (A x y + A y x)) = ∑ y ∈ V, (B x y + B y x)) →
      2 * (∑ x ∈ V, ∑ y ∈ V, if f x = f y then (if f x then A x y else B x y) else 0) =
        ∑ x ∈ V, ∑ y ∈ V, if f x = f y then A x y + B x y else 0) := by
  classical
  intro V A B f hmargin
  let G : ℕ → ℕ → ℚ := fun x y => A x y - B x y
  let S := V.filter (fun x => f x = true)
  let C := V.filter (fun x => f x = false)
  have hSV : S ⊆ V := Finset.filter_subset _ _
  have hCV : C ⊆ V := Finset.filter_subset _ _
  have hpart_union : S ∪ C = V := by
    ext x
    simp only [S, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      cases h : f x
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    exact absurd ((Finset.mem_filter.mp hxS).2) (by
      have h := (Finset.mem_filter.mp hxC).2
      simp [h])
  have hGzero : ∀ x ∈ V, (∑ y ∈ V, (G x y + G y x)) = 0 := by
    intro x hx
    have hxeq := hmargin x hx
    have hsum : (∑ y ∈ V, (G x y + G y x)) =
        (∑ y ∈ V, (A x y + A y x)) - (∑ y ∈ V, (B x y + B y x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro y hy
      dsimp [G]
      ring
    rw [hsum, hxeq, sub_self]
  have hZS : (∑ x ∈ S, ∑ y ∈ V, (G x y + G y x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxS
    exact hGzero x (hSV hxS)
  have hZC : (∑ x ∈ C, ∑ y ∈ V, (G x y + G y x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxC
    exact hGzero x (hCV hxC)
  have hrelS := split_zero_relation V S C G hdisj hpart_union
  have hrelC := split_zero_relation V C S G hdisj.symm
    (by rw [Finset.union_comm]; exact hpart_union)
  rw [hZS] at hrelS
  rw [hZC] at hrelC
  have hGrel : (∑ x ∈ S, ∑ y ∈ S, G x y) = ∑ x ∈ C, ∑ y ∈ C, G x y := by
    linarith
  have hGSS : (∑ x ∈ S, ∑ y ∈ S, G x y) =
      (∑ x ∈ S, ∑ y ∈ S, A x y) - (∑ x ∈ S, ∑ y ∈ S, B x y) := by
    simp only [G]
    simp_rw [Finset.sum_sub_distrib]
  have hGCC : (∑ x ∈ C, ∑ y ∈ C, G x y) =
      (∑ x ∈ C, ∑ y ∈ C, A x y) - (∑ x ∈ C, ∑ y ∈ C, B x y) := by
    simp only [G]
    simp_rw [Finset.sum_sub_distrib]
  have hABrel :
      (∑ x ∈ S, ∑ y ∈ S, A x y) - (∑ x ∈ S, ∑ y ∈ S, B x y) =
        (∑ x ∈ C, ∑ y ∈ C, A x y) - (∑ x ∈ C, ∑ y ∈ C, B x y) := by
    rw [← hGSS, ← hGCC]
    exact hGrel
  have hL : (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then (if f x then A x y else B x y) else 0) =
      (∑ x ∈ S, ∑ y ∈ S, A x y) + (∑ x ∈ C, ∑ y ∈ C, B x y) := by
    rw [branch_sum V f A B]
    rw [part_sum V f A true]
    rw [part_sum V f B false]
  have hR : (∑ x ∈ V, ∑ y ∈ V,
      if f x = f y then A x y + B x y else 0) =
      (∑ x ∈ S, ∑ y ∈ S, A x y) + (∑ x ∈ C, ∑ y ∈ C, A x y) +
        (∑ x ∈ S, ∑ y ∈ S, B x y) + (∑ x ∈ C, ∑ y ∈ C, B x y) := by
    rw [sum_eq_part_true_false V f (fun x y => A x y + B x y)]
    simp_rw [Finset.sum_add_distrib]
    ring
  rw [hL, hR]
  linarith

