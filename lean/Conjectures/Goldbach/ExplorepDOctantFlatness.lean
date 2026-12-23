import Mathlib

private theorem epFlat (X Y Z : Finset ℕ) (S : ℕ → ℕ → ℕ → ℤ)
    (hs : ∀ x y z, (S x y z)^2 = 1) :
    ((∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c = 1) ↔
     ∃ f g h : ℕ → ℕ → ℤ, (∀ i j, (f i j)^2 = 1) ∧ (∀ i j, (g i j)^2 = 1) ∧
     (∀ i j, (h i j)^2 = 1) ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, S x y z = f x y * g y z * h z x) := by
  constructor
  · intro hb
    by_cases hdom : X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty
    · obtain ⟨⟨a, ha⟩, ⟨b, hbb⟩, ⟨c, hc⟩⟩ := hdom
      let f := fun x y => S x y c
      let g := fun y z => S a y z * S a y c
      let h := fun z x => S x b z * S a b z * S x b c * S a b c
      refine ⟨f, g, h, ?_, ?_, ?_, ?_⟩
      · exact fun x y => hs x y c
      · intro y z
        simp only [g,mul_pow,hs,mul_one]
      · intro z x
        simp only [h,mul_pow,hs,mul_one]
      · intro x hx y hy z hz
        have e : S x y z * (f x y * g y z * h z x) = 1 := by
          calc
            _ = S x y z * S a y z * S x b z * S x y c * S a b z * S a y c * S x b c * S a b c := by dsimp [f,g,h]; ring
            _ = 1 := hb x hx y hy z hz a ha b hbb c hc
        linear_combination (f x y * g y z * h z x) * hs x y z - S x y z * e
    · refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, by simp, by simp, by simp, ?_⟩
      intro x hx y hy z hz
      exact (hdom ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩).elim
  · rintro ⟨f,g,h,hf,hg,hh,he⟩ x hx y hy z hz a ha b hb c hc
    rw [he x hx y hy z hz, he a ha y hy z hz, he x hx b hb z hz, he x hx y hy c hc, he a ha b hb z hz, he a ha y hy c hc, he x hx b hb c hc, he a ha b hb c hc]
    calc
      (f x y * g y z * h z x) * (f a y * g y z * h z a) * (f x b * g b z * h z x) * (f x y * g y c * h c x) * (f a b * g b z * h z a) * (f a y * g y c * h c a) * (f x b * g b c * h c x) * (f a b * g b c * h c a) = (f x y)^2 * (f a y)^2 * (f x b)^2 * (f a b)^2 * (g y z)^2 * (g b z)^2 * (g y c)^2 * (g b c)^2 * (h z x)^2 * (h z a)^2 * (h c x)^2 * (h c a)^2 := by ring
      _ = 1 := by simp only [hf,hg,hh,mul_one]

theorem Conjectures.Goldbach.ExplorepDOctantFlatness : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let S := fun x y z : ℕ => if T x y z = 0 then (-1 : ℤ) else 1
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let G := fun (f g h : ℕ → ℕ → ℤ) (x y z : ℕ) => f x y * g y z * h z x
    let sign := fun f : ℕ → ℕ → ℤ => ∀ i j : ℕ, (f i j)^2 = 1
    ((∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, B S x y z a b c = 1) ↔ (∃ f g h : ℕ → ℕ → ℤ, sign f ∧ sign g ∧ sign h ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, S x y z = G f g h x y z))) := by
  intro N _ _
  refine epFlat _ _ _ _ ?_
  intro x y z
  dsimp only
  split <;> norm_num
