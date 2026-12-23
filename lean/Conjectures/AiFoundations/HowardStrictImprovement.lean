import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace HowardAscent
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

theorem improve (hd : 0 < d) (hd' : d < 1) (p : Pol n) (v w : Val n)
    (ep : E f r d p v) (eh : E f r d (H f r d p v) w)
    (i : Fin n) : v i ≤ w i ∧ (H f r d p v i ≠ p i → v i < w i) := by
  have best : ∀ j, v j ≤ B f r d v j (H f r d p v j) := by
    intro j
    unfold H
    split
    · exact le_of_lt (by assumption)
    · exact (ep j).le
  have all := order hd hd' v w (fun j => f j (H f r d p v j)) (by
    intro j
    have a := best j
    have b := eh j
    unfold B at a b
    linarith)
  refine ⟨all i, fun sw => ?_⟩
  have h : v i < B f r d v i (H f r d p v i) := by
    unfold H at sw ⊢
    split
    · assumption
    · rename_i hn; simp [hn] at sw
  apply h.trans_le
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (all _) hd.le) _).trans (eh i).ge
end HowardAscent
open HowardAscent

theorem Conjectures.AiFoundations.HowardStrictImprovement : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p v w, E p v → E (H p v) w →
    ∀ i, v i ≤ w i ∧ (H p v i ≠ p i → v i < w i)) := by
  intro n f r d hd hd'
  dsimp only
  intro p v w ep ew
  exact improve f r hd hd' p v w ep ew
