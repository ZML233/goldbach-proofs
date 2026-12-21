import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddmarkSquareResidue : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let W := fun (g a Y : Polynomial F) =>
        (if g ∣ Y-a then (1 : ℝ) else 0) -
        (if IsCoprime Y g then (1 : ℝ) else 0) /
          (((Finset.univ : Finset (Fin g.natDegree → F)).filter
             (fun x => IsCoprime (mkV _ x) g)).card : ℝ)
      ∀ (g a R : Polynomial F), IsCoprime a g →
        (IsCoprime R g → ∃ b : Polynomial F, IsCoprime b g ∧ g ∣ R^2*b-a ∧
          ∀ Y : Polynomial F, W g a (R^2*Y) = W g b Y) ∧
        (¬ IsCoprime R g → ∀ Y : Polynomial F, W g a (R^2*Y) = 0)) := by
  classical
  intro F _ _ _ _q _v _m W g a R ha
  have lift (y : Polynomial F) (hy : g ∣ y-a) : IsCoprime y g := by
    obtain ⟨c,hc⟩ := hy
    rw [sub_eq_iff_eq_add'.mp hc]
    exact ha.add_mul_left_left _
  constructor
  · intro hr
    have hs : IsCoprime (R^2) g := hr.pow_left
    obtain ⟨u,v,h⟩ := (show IsCoprime (R^2) g from hr.pow_left)
    let b := u*a
    have hd : g ∣ R^2*b-a := by
      refine ⟨-(v*a),?_⟩
      have ht := congrArg (· * a) h
      unfold b
      linear_combination ht
    refine ⟨b,(IsCoprime.mul_left_iff.mp (lift _ hd)).2,hd,?_⟩
    intro Y
    have he : g ∣ R^2*Y-a ↔ g ∣ Y-b := by
      constructor
      · intro hh
        apply hs.symm.dvd_of_dvd_mul_left
        rw [mul_sub,← sub_sub_sub_cancel_right _ _ a]
        exact dvd_sub hh hd
      intro hh
      have ht := dvd_mul_of_dvd_right hh (R^2)
      rw [mul_sub] at ht
      simpa only [sub_add_sub_cancel] using dvd_add ht hd
    simp only [W,he,IsCoprime.mul_left_iff,hs,true_and]
  intro hr Y
  have hs : ¬ IsCoprime (R^2*Y) g := by
    intro hh
    have ht := hh.of_mul_left_left
    rw [pow_two] at ht
    exact hr ht.of_mul_left_left
  have hd : ¬ g ∣ R^2*Y-a := mt (lift _) hs
  simp [W,hd,hs]
