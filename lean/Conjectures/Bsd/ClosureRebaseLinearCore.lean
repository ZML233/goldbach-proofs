import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Bsd.ClosureRebaseLinearCore : (by
  classical
  exact
    (∀ (ι : Type) [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)]
            [∀ i, Module ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
            (w : ι → ℝ) (unit : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V]
            [FiniteDimensional ℝ V] (π : V →ₗ[ℝ] (∀ i, W i)) (r : ℝ),
          (∀ i, Module.finrank ℝ (W i) = unit * w i) →
          Module.finrank ℝ V = unit * r →
          0 ≤ r → 0 ≤ ∑ i, w i →
          (0 < r → ∑ i, w i ≤ r → Function.Surjective π) →
          (0 < r → r ≤ ∑ i, w i →
            ∃ (φ : (∀ i, W i) →ₗ[ℝ] V) (ρ : V →ₗ[ℝ] V),
              Function.Surjective ρ ∧ ρ = φ.comp π) →
          Module.finrank ℝ (LinearMap.range π) = unit * min r (∑ i, w i)) ∧
        (∀ (X Y : Type) [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
            (U : Submodule ℝ X) (V : Submodule ℝ Y) (n : ℕ) (g : Y →ₗ[ℝ] Y),
          (∀ y ∈ V, g y ∈ V) →
          ∀ (p : ℕ → Y →ₗ[ℝ] Y), p 0 = LinearMap.id →
            (∀ i, p (i + 1) = (p i).comp g) → p n = 0 →
            ∀ (f : ℕ → X →ₗ[ℝ] Y),
              (∀ i, ∃ t : X →ₗ[ℝ] Y,
                (∀ x ∈ U, t x ∈ V) ∧ f i = t + g.comp (f (i + 1))) →
              (∀ i, ∀ y ∈ V, p i y ∈ V) ∧ (∀ x ∈ U, f 0 x ∈ V))) := by
  constructor
  · intro ι _ W _ _ _ w unit V _ _ _ π r hw hv hr hs sur lift
    rcases hr.eq_or_lt with e|rp
    · subst r
      rw [min_eq_left hs,mul_zero]
      have z : Module.finrank ℝ V = 0 := by simpa using hv
      have b := LinearMap.finrank_range_le π
      exact_mod_cast (show Module.finrank ℝ (LinearMap.range π) = 0 by omega)
    rcases le_total (∑ i, w i) r with a|a
    · rw [min_eq_right a,LinearMap.range_eq_top.mpr (sur rp a),finrank_top,Module.finrank_pi_fintype,
        Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hw i
    · obtain ⟨φ,ρ,hρ,eq⟩ := lift rp a
      have inj : Function.Injective π := by
        intro x y e
        apply (LinearMap.injective_iff_surjective.mpr hρ)
        rw [eq,LinearMap.comp_apply,LinearMap.comp_apply,e]
      rw [min_eq_left a,LinearMap.finrank_range_of_inj inj,hv]
  · intro X Y _ _ _ _ U V n g hg p p0 recu pn f hf
    have h (i : ℕ) : ∀ y ∈ V, p i y ∈ V := by
      induction i with
      | zero => simpa [p0]
      | succ i ih =>
        intro y hy
        rw [recu,LinearMap.comp_apply]
        exact ih _ (hg y hy)
    refine ⟨h,?_⟩
    intro x hx
    have b (k i : ℕ) (e : i+k=n) : p i (f i x) ∈ V := by
      induction k generalizing i with
      | zero => simp [show i=n by omega,pn]
      | succ k ih =>
        obtain ⟨t,ht,eq⟩ := hf i
        have a := ih (i+1) (by omega)
        rw [recu,LinearMap.comp_apply] at a
        rw [eq,LinearMap.add_apply,LinearMap.comp_apply,map_add]
        exact V.add_mem (h _ _ (ht x hx)) a
    simpa [p0] using b n 0 (by omega)
