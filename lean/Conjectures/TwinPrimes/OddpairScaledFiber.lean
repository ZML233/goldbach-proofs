import Mathlib
import Conjectures.TwinPrimes.OddmarkWeightedProducts

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddpairScaledFiber : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
      ∀ (N d : ℕ) (g h T K : Polynomial F), d ≤ N → IsCoprime (T*K) g → IsCoprime h g →
        ∃ a : Polynomial F, IsCoprime a g ∧ g ∣ T*K*a-h ∧
          (∑ J : Fin d → F, ∑ C : Fin (N-d) → F,
            if g ∣ T*K*(mkM _ J * mkM _ C)-h then (mu (mkM _ C) : ℝ) else 0) =
          ∑ Y : Fin N → F, if g ∣ mkM _ Y-a then gamma N d (mkM _ Y) else 0) := by
  classical
  intro F _ _ ho _q _v M mu gamma N d g h T K hd hr hh
  have he := hr
  obtain ⟨u,v,hv⟩ := he
  let a := u*h
  have ha : g ∣ T*K*a-h := by
    refine ⟨-(v*h),?_⟩
    have ht := congrArg (· * h) hv
    unfold a
    linear_combination ht
  have hc : IsCoprime (T*K*a) g := by
    obtain ⟨c,hc⟩ := (show g ∣ T*K*a-h from ha)
    rw [sub_eq_iff_eq_add'.mp hc]
    exact hh.add_mul_left_left _
  refine ⟨a,(IsCoprime.mul_left_iff.mp hc).2,ha,?_⟩
  let w := fun X : Polynomial F => if g ∣ X-a then (1:ℝ) else 0
  have he : (∑ Y : Fin N → F, gamma N d (M N Y) * w (M N Y)) =
      ∑ C : Fin (N-d) → F, ∑ B : Fin d → F, (mu (M _ C) : ℝ) * w (M _ C * M _ B) :=
    Conjectures.TwinPrimes.OddmarkWeightedProducts F ho N d w hd
  simp only [w,mul_ite,mul_one,mul_zero] at he
  rw [he,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (M _ j) (M _ c)]
  have hi (x : Polynomial F) : g ∣ T*K*x-h ↔ g ∣ x-a := by
    constructor
    · intro ht
      apply hr.symm.dvd_of_dvd_mul_left
      rw [mul_sub,← sub_sub_sub_cancel_right _ _ h]
      exact dvd_sub ht ha
    intro ht
    have ht' := dvd_mul_of_dvd_right ht (T*K)
    rw [mul_sub] at ht'
    simpa only [sub_add_sub_cancel] using dvd_add ht' ha
  rw [hi]
