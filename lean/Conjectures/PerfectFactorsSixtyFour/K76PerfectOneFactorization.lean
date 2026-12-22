import Mathlib

namespace Cyclic76

/-- Entry v is the partner of vertex v. In particular, 0 is paired with infinity (75). -/
private def starter (v : Fin 76) : Fin 76 :=
  let mates : List (Fin 76) := [
    75,  7, 60, 34, 67, 31, 56,  1, 30, 74, 64, 72, 68, 40, 51, 26, 58, 21, 50,
    55, 54, 17, 45, 63, 71, 49, 15, 35, 46, 32,  8,  5, 29, 38,  3, 27, 65, 52,
    33, 41, 13, 39, 62, 73, 57, 22, 28, 48, 47, 25, 18, 14, 37, 69, 20, 19,  6,
    44, 16, 66,  2, 70, 42, 23, 10, 36, 59,  4, 12, 53, 61, 24, 11, 43,  9,  0
  ]
  mates.getD v.val v

private def shift (i : Fin 75) (v : Fin 76) : Fin 76 :=
  if h : v.val < 75 then (i + (⟨v.val, h⟩ : Fin 75)).castSucc else v

/-- Conjugating the starter by translation adds i to each finite endpoint. -/
private def mate (i : Fin 75) (v : Fin 76) : Fin 76 :=
  shift i (starter (shift (-i) v))

private theorem starter_matching : ∀ v, starter (starter v) = v ∧ starter v ≠ v := by
  decide +kernel

private theorem add_inverse (i j : Fin 75) :
    -i + (i + j) = j ∧ i + (-i + j) = j := by
  constructor <;> apply Fin.ext <;>
    simp only [Fin.neg_def, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  · rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  · rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt i.isLt),
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private theorem shift_zero (v : Fin 76) : shift 0 v = v := by
  unfold shift
  split
  · rw [Fin.zero_add]
    rfl
  · rfl

private theorem shift_add (i j : Fin 75) (v : Fin 76) :
    shift (i + j) v = shift i (shift j v) := by
  by_cases h : v.val < 75
  · simp only [shift, h, Fin.val_castSucc, Fin.isLt, ↓reduceDIte]
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.add_assoc]
  · simp [shift, h]

private theorem shift_inverse (i : Fin 75) (v : Fin 76) :
    shift (-i) (shift i v) = v ∧ shift i (shift (-i) v) = v := by
  have h := add_inverse i 0
  rw [Fin.add_zero, Fin.add_zero] at h
  rw [← shift_add, ← shift_add, h.1, h.2, shift_zero]
  exact ⟨rfl, rfl⟩

private theorem shift_inj (i : Fin 75) {v w : Fin 76} (h : shift i v = shift i w) : v = w := by
  have e := congrArg (shift (-i)) h
  rw [(shift_inverse i v).1, (shift_inverse i w).1] at e
  exact e

private theorem mate_shift (k i : Fin 75) (v : Fin 76) :
    mate (k + i) (shift k v) = shift k (mate i v) := by
  have h : shift (-(k + i)) (shift k v) = shift (-i) v := by
    apply shift_inj (k + i)
    rw [(shift_inverse (k + i) _).2, shift_add, (shift_inverse i v).2]
  unfold mate
  rw [h, shift_add]

private theorem factors (i : Fin 75) :
    (∀ v, mate i (mate i v) = v) ∧ ∀ v, mate i v ≠ v := by
  constructor
  · intro v
    unfold mate
    rw [(shift_inverse i _).1, (starter_matching _).1, (shift_inverse i _).2]
  · intro v hv
    have e := congrArg (shift (-i)) hv
    unfold mate at e
    rw [(shift_inverse i _).1] at e
    exact (starter_matching _).2 e

private theorem representatives : ∀ u : Fin 76, ∃ k, shift k u = 0 ∨ shift k u = 75 := by
  decide +kernel

private theorem anchored :
    ∀ u : Fin 76, (u = 0 ∨ u = 75) → ∀ v : Fin 76, u ≠ v →
      ∃ i, mate i u = v ∧ ∀ j, mate j u = v → j = i := by
  decide +kernel

private theorem coverage (u v : Fin 76) (huv : u ≠ v) :
    ∃ i, mate i u = v ∧ ∀ j, mate j u = v → j = i := by
  obtain ⟨k, hk⟩ := representatives u
  obtain ⟨i, hi, hu⟩ := anchored (shift k u) hk (shift k v) (fun e => huv (shift_inj k e))
  refine ⟨-k + i, shift_inj k ?_, ?_⟩
  · rw [← mate_shift, (add_inverse k i).2, hi]
  · intro j hj
    have h : k + j = i := hu _ (by rw [mate_shift, hj])
    rw [← h, (add_inverse k j).1]

/-- The set of vertices visited in n alternating pairs of steps, stored as a 76-bit Nat. -/
private def walk (f g : Fin 76 → Fin 76) : Nat → Fin 76 → Nat
  | 0, _ => 0
  | n + 1, x => 2 ^ x.val ||| 2 ^ (f x).val ||| walk f g n (g (f x))

private theorem visits_all :
    ∀ d : Fin 75, d ≠ 0 → walk starter (mate d) 38 75 = 2 ^ 76 - 1 := by
  decide +kernel

private theorem color_walk (f g : Fin 76 → Fin 76) (c : Fin 76 → Bool)
    (hf : ∀ v, c (f v) = c v) (hg : ∀ v, c (g v) = c v)
    (n : Nat) (x y : Fin 76) (h : (walk f g n x).testBit y.val = true) : c y = c x := by
  induction n generalizing x with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, Fin.val_inj] at h
    rcases h with (rfl | rfl) | h
    · rfl
    · exact hf x
    · exact (ih _ h).trans ((hg _).trans (hf _))

private theorem color_constant (i j : Fin 75) (hij : i ≠ j) (c : Fin 76 → Bool)
    (hi : ∀ v, c (mate i v) = c v) (hj : ∀ v, c (mate j v) = c v)
    (u v : Fin 76) : c u = c v := by
  let d := -i + j
  have hd : i + d = j := (add_inverse i j).2
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, Fin.add_zero] at hd
    exact hij hd
  let b := fun x => c (shift i x)
  have hs (x) : b (starter x) = b x := by
    have h := hi (shift i x)
    unfold mate at h
    rw [(shift_inverse i x).1] at h
    exact h
  have hm (x) : b (mate d x) = b x := by
    unfold b
    rw [← mate_shift, hd, hj]
  have hc (y : Fin 76) : c y = b 75 := by
    rw [← (shift_inverse i y).2]
    apply color_walk starter (mate d) b hs hm 38 75 (shift (-i) y)
    rw [visits_all d hd0, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact Fin.isLt _
  exact (hc u).trans (hc v).symm

end Cyclic76

theorem Conjectures.PerfectFactorsSixtyFour.K76PerfectOneFactorization : (∃ matching : Fin 75 → Fin 76 → Fin 76,
  (∀ row, Function.Involutive (matching row) ∧
    ∀ vertex, matching row vertex ≠ vertex) ∧
  (∀ left right : Fin 76, left ≠ right →
    ∃! row, matching row left = right) ∧
  (∀ first second : Fin 75, first ≠ second →
    ∀ color : Fin 76 → Bool,
      (∀ vertex, color (matching first vertex) = color vertex) →
      (∀ vertex, color (matching second vertex) = color vertex) →
      ∀ left right, color left = color right)) := by
  exact ⟨Cyclic76.mate, Cyclic76.factors, Cyclic76.coverage, Cyclic76.color_constant⟩
