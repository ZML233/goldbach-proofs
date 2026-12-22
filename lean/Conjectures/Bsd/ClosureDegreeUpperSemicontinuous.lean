import Mathlib

theorem Conjectures.Bsd.ClosureDegreeUpperSemicontinuous : (by classical exact ∀ {X : Type*} [TopologicalSpace X] {cap : X → ℝ → Prop} {d : X → WithBot ℝ} {bias : ℝ}, (∀ {x : X} {t : ℝ}, cap x t → ↑(t - bias) ≤ d x) → (∀ {x : X} {t : ℝ}, d x = ↑t → cap x (t + bias)) → IsClosed {p : X × ℝ | cap p.1 p.2} → (∃ t : ℝ, ∀ x y, cap x y → y ≤ t) → ∀ r : ℝ, IsClosed {x : X | ↑r ≤ d x}) := by
  rintro X _ cap d b hlo hi hcl ⟨t,ht⟩ r
  let e : X × Set.Icc (r + b) t → X × ℝ := fun p => (p.1, p.2.val)
  have h := isClosedMap_fst_of_compactSpace _ (hcl.preimage (show Continuous e by unfold e; fun_prop))
  convert h using 1
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hr⟩ := WithBot.coe_le_iff.mp hx
    exact ⟨(x,⟨y+b,add_le_add_left hr b,ht _ _ (hi hy)⟩), hi hy, rfl⟩
  · rintro ⟨⟨z,y⟩,hy,rfl⟩
    exact (WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr y.property.1)).trans (hlo hy)
