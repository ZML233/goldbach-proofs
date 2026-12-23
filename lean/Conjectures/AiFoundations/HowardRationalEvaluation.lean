import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace HowardLinear
variable {n : ℕ} {d : ℚ}
abbrev Val (n : ℕ) := Fin n → ℚ
abbrev Pol (n : ℕ) := Fin n → Bool

-- A strictly positive maximum of v-w cannot survive a discounted step.
theorem order (hd : 0 < d) (hd' : d < 1) (v w : Val n) (F : Fin n → Fin n)
    (h : ∀ i, v i - w i ≤ d * (v (F i) - w (F i))) (i : Fin n) : v i ≤ w i := by
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun a => v a-w a)
    ⟨i, Finset.mem_univ _⟩
  have ha := hm i (Finset.mem_univ i)
  have hs := hm (F j) (Finset.mem_univ _)
  by_contra! hlt
  have hpos : 0 < v j - w j := (sub_pos.mpr hlt).trans_le ha
  have he := (h j).trans (mul_le_mul_of_nonneg_left hs hd.le)
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_left hpos hd')

end HowardLinear
open HowardLinear

theorem Conjectures.AiFoundations.HowardRationalEvaluation : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p, ∃ v, E p v) := by
  intro n f r d hd hd'
  dsimp only
  intro p
  let F := fun i => f i (p i)
  let L : Val n →ₗ[ℚ] Val n :=
    { toFun := fun v i => v i - d * v (F i)
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro a x
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have cmp : ∀ v w, L v = L w → ∀ i, v i ≤ w i := by
    intro v w eq
    apply order hd hd' v w F
    intro i
    have h : v i - d * v (F i) = w i - d * w (F i) := congrFun eq i
    linarith only [h]
  have inj : Function.Injective L := by
    intro v w eq
    exact funext fun i => le_antisymm (cmp v w eq i) (cmp w v eq.symm i)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp inj (fun i => r i (p i))
  refine ⟨v,fun i => ?_⟩
  have h : v i - d*v (f i (p i)) = r i (p i) := congrFun hv i
  linarith only [h]
