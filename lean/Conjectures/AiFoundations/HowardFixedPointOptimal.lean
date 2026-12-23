import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace HowardFixed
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

variable (f : Fin n → Bool → Fin n) (r : Fin n → Bool → ℚ)
def B (d : ℚ) (v : Val n) (i : Fin n) (a : Bool) := r i a + d * v (f i a)
def E (d : ℚ) (p : Pol n) (v : Val n) := ∀ i, v i = B f r d v i (p i)
def H (d : ℚ) (p : Pol n) (v : Val n) (i : Fin n) :=
  if B f r d v i (!(p i)) > v i then !(p i) else p i

end HowardFixed
open HowardFixed

theorem Conjectures.AiFoundations.HowardFixedPointOptimal : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p q v w, E p v → E q w → H p v = p → ∀ i, w i ≤ v i) := by
  intro n f r d hd hd'
  dsimp only
  intro p q v w ep eq fixed i
  have maxv (j : Fin n) (a : Bool) : B f r d v j a ≤ v j := by
    by_cases same : a = p j
    · subst a
      exact (ep j).ge
    have other : a = !(p j) := by
      revert same; cases p j <;> cases a <;> decide
    rw [other]
    by_contra! bad
    have fix := congrFun fixed j
    change H f r d p v j = p j at fix
    simp [H, bad] at fix
  apply order hd hd' w v (fun j => f j (q j)) _ i
  intro j
  have a := maxv j (q j)
  unfold B at a
  linarith only [a,eq j]
