import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace HowardCount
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

theorem no_repeat (hd : 0 < d) (hd' : d < 1) (P : ℕ → Pol n) (V : ℕ → Val n)
    (ev : ∀ t, E f r d (P t) (V t)) (up : ∀ t, P (t+1) = H f r d (P t) (V t))
    (s t : ℕ) (st : s < t) (moved : P (s+1) ≠ P s) : P t ≠ P s := by
  have step (u : ℕ) (i : Fin n) :
      V u i ≤ V (u+1) i ∧ (P (u+1) i ≠ P u i → V u i < V (u+1) i) := by
    rw [up u]
    apply improve f r hd hd' _ _ _ (ev u)
    rw [← up]
    exact ev _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp moved
  have mono : Monotone (fun u => V u i) := monotone_nat_of_le_succ (fun u => (step u i).1)
  have strict : V s i < V t i := ((step s i).2 hi).trans_le (mono st)
  intro heq
  have et := ev t
  rw [heq] at et
  apply (not_le.mpr strict)
  apply order hd hd' (V t) (V s) (fun j => f j (P s j)) _ i
  intro j
  have a := et j
  have b := ev s j
  unfold B at a b
  linarith
end HowardCount
open HowardCount

theorem Conjectures.AiFoundations.HowardPolicyCountBound : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ (P : ℕ → Fin n → Bool) (V : ℕ → Fin n → ℚ),
    (∀ t, E (P t) (V t)) → (∀ t, P (t+1) = H (P t) (V t)) →
    ∃ t : ℕ, t < 2^n ∧ P (t+1) = P t) := by
  intro n f r d hd hd'
  dsimp only
  intro P V ev up
  by_contra h
  push Not at h
  let p : Fin (2^n+1) → (Fin n → Bool) := fun i => P i.val
  have inj : Function.Injective p := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with lt|eq|gt
    · exact (no_repeat f r hd hd' P V ev up _ _ lt (h _ (by omega)) hab.symm).elim
    · exact Fin.ext eq
    · exact (no_repeat f r hd hd' P V ev up _ _ gt (h _ (by omega)) hab).elim
  have sz := Fintype.card_le_of_injective _ inj
  simp at sz
