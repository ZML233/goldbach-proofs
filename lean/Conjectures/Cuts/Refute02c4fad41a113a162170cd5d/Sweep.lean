import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Pulse

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Affine
variable (A : Affine)

theorem units {u : ℕ} (hu : u < A.m) (r x : ℕ) :
    A.Dual u 0 (x % A.m) (copies x (token r 1 1)) (copies (x/A.m) (token u 3 A.m)) := by
  induction x with
  | zero =>
    simp only [Nat.zero_mod, Nat.zero_div, copies.zero]
    exact ⟨[], .nil _, .nil _⟩
  | succ x ih =>
    have hx := Nat.mod_lt x A.pos
    have h := A.data_scan (r:=r) hx (Nat.zero_lt_one) (le_refl 1) (by decide)
    have d := A.dispatch_scan (i:=x % A.m) hu (le_refl 5) (by decide) (by omega)
    have hiff : A.m ∣ x+1 ↔ x % A.m + 1 = A.m := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
      by_cases e : x % A.m + 1 = A.m
      · simp [e]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    rw [Nat.mod_add_mod] at h
    rw [copies.last, Nat.succ_div]
    by_cases e : x % A.m + 1 = A.m
    · simp only [action, ite_true, e, A.token_shift hu (by decide : 3 < 10)] at d
      rw [ite_eq_left (hiff.mpr e), copies.last]
      exact ih.append ⟨_, h, d⟩
    · simp only [action, ite_true, ite_eq_right e] at d
      rw [ite_eq_right (mt hiff.mp e), Nat.add_zero]
      have dg : A.Dual u (x % A.m) ((x+1) % A.m) (token r 1 1) [] := ⟨_, h, d⟩
      simpa only [Nat.add_zero, List.append_nil] using! ih.append dg

theorem zero_fires (r x : ℕ) (hx : x % A.m = 0) :
    A.loom.Reaches 0 (dataWord r x) := by
  let u := (0+1) % A.m
  obtain ⟨z, h₁, h₂⟩ := A.units (Nat.mod_lt (0+1) A.pos) r x
  rw [hx] at h₁
  have h := h₁.append (A.data_scan (r:=r) A.pos Nat.zero_lt_one
    (by decide : 1 ≤ 2) (by decide))
  apply h.before
  apply h₂.back (token 0 (2+4) A.m)
  exact ⟨0, .now⟩

theorem count (r x : ℕ) (hx : x % A.m ≠ 0) :
    A.Dual ((x % A.m+1) % A.m) 0 ((x % A.m+1) % A.m)
      (dataWord r x) (A.stateWord ((x % A.m+1) % A.m) (x/A.m) (x % A.m)) := by
  have hu := Nat.mod_lt (x % A.m+1) A.pos
  apply (A.units hu r x).append
  have h := A.data_scan (r:=r) (Nat.mod_lt x A.pos) Nat.zero_lt_one
    (by decide : 1 ≤ 2) (by decide)
  have g := A.dispatch_scan (i:=x % A.m) hu (by decide : 5 ≤ 6) (by decide) (by omega)
  simp only [action, show ¬(6 = (5 : ℕ)) by decide, ite_false, ite_true,
    A.token_shift hu (by decide : 4 < 10)] at g
  exact ⟨_, h, g⟩

theorem undo {j : ℕ} (hj : j < A.m) : A.prev ((j+1) % A.m) = j := by
  by_cases e : j+1 = A.m
  · rw [e, Nat.mod_self]
    simp [prev]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [prev]

theorem expand {j u : ℕ} (hj : j < A.m) (hu : u = (j+1) % A.m) (k : ℕ) :
    A.Dual 0 u 0 (A.stateWord u k j) (dataWord 0 ((A.row j).1 * k + (A.row j).2)) := by
  have hu' : u < A.m := hu.symm ▸ Nat.mod_lt _ A.pos
  have hp : A.prev u = j := by rw [hu, A.undo hj]
  have hQ : A.Dual 0 u u (token u 3 A.m) (copies (A.row j).1 (token 0 1 1)) := by
    have a := A.data_scan (r:=u) hu' A.pos (by decide : 1 ≤ 3) (by decide)
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu'] at a
    have b := A.dispatch_scan (i:=u) A.pos (by decide : 5 ≤ 7) (by decide) (by omega)
    simp only [action, show ¬(7 = (5 : ℕ)) by decide, show ¬(7 = (6 : ℕ)) by decide,
      ite_false, ite_true, hp, A.copies_shift A.pos] at b
    exact ⟨_, a, b⟩
  have hR : A.Dual 0 u 0 (token u 4 (2*A.m-j-1)) (dataWord 0 (A.row j).2) := by
    have a := A.data_scan (r:=u) hu' (by omega : 0 < 2*A.m-j-1)
      (by decide : 1 ≤ 4) (by decide)
    have e : (u + (2*A.m-j-1)) % A.m = 0 := by
      rw [hu, Nat.mod_add_mod, show j+1+(2*A.m-j-1) = 2*A.m by omega, Nat.mul_mod_left]
    rw [e] at a
    have b := A.dispatch_scan (i:=u) A.pos (by decide : 5 ≤ 8) (by decide) (by omega)
    simp only [action, show ¬(8 = (5 : ℕ)) by decide, show ¬(8 = (6 : ℕ)) by decide,
      show ¬(8 = (7 : ℕ)) by decide, ite_false, ite_true, hp, A.data_shift A.pos] at b
    exact ⟨_, a, b⟩
  have hpow : copies k (copies (A.row j).1 (token 0 1 1)) =
      copies ((A.row j).1*k) (token 0 1 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [copies.last, ih, Nat.mul_succ, copies.add]
  have h := (hQ.repeat k).append hR
  rw [hpow] at h
  unfold dataWord
  rw [copies.add, List.append_assoc]
  exact h

theorem simulate (x r : ℕ) : A.loom.Reaches 0 (dataWord r x) ↔ A.Stops x := by
  constructor
  · rintro ⟨n, hn⟩
    induction n using Nat.strong_induction_on generalizing x r with
    | ind n ih =>
      by_cases h : x % A.m = 0
      · exact ⟨0, .stop h⟩
      obtain ⟨m, hm, hm'⟩ := (A.count r x h).fwd (by simp [dataWord, token]) hn
      obtain ⟨l, hl, hl'⟩ := (A.expand (Nat.mod_lt x A.pos) rfl (x/A.m)).fwd
        (by simp [stateWord, token]) hm'
      obtain ⟨c, hc⟩ := ih l (by omega) (A.step x) 0 hl'
      exact ⟨c+1, .more h hc⟩
  · rintro ⟨n, hn⟩
    induction hn generalizing r with
    | stop h => exact A.zero_fires _ _ h
    | @more x n h _ ih =>
      exact (A.count r x h).back ((A.expand (Nat.mod_lt x A.pos) rfl (x/A.m)).back (ih 0))

end ThreePCP.Affine
