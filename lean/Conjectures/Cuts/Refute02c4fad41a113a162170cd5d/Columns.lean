import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Geometry

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Board
variable (B : Board)

theorem last_mul : (B.D-1)*B.t + B.t = B.d := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := B.wide; omega)]
  rfl

theorem wrap_col : B.col (B.D-1) (B.t-1) = white (B.t+1) := by simp [B.last]

theorem long {i j z : ℕ} (hi : i < B.D) (hj : j < B.t)
    (hz : 1 ≤ z) (he : z+B.t = i*B.t+j+3) (hb : z+B.t < B.d) :
    B.sheet.Trace z [false] (z+B.t) (B.col i j) := by
  apply Sheet.Trace.single
  refine ⟨show z < B.d by omega, hb, ?_, ?_⟩
  · rw [B.size]
    change _ + (B.t+1)*B.d = _ + _
    have := B.long_len; omega
  · intro x hx
    rw [B.size] at hx
    change _ = _[z+x*B.d]?
    have hs : B.sheet.W.length + B.t + 1 = (B.t+1)*B.d := B.sheet.size
    have hl := B.sample_bound (z:=z+B.t-1) (by omega) hx
    rw [long_word, show z+x*B.d = z+x*B.d-1+1 by omega, List.getElem?_cons_succ]
    symm
    exact B.lookup (k:=x) hi hj hx (a:=z+B.t-1) (by omega)
      (by omega) (by omega) (by omega)

theorem long_wrap {z e j : ℕ} (hz : z+B.t = B.d+e) (he : e = 1 ∨ e = 2)
    (hj : j+3 = B.t+e) (hc : B.col (B.D-1) j = white (B.t+1)) :
    B.sheet.Trace z [false] e (white B.t) := by
  have ht := B.large
  have hd := B.dpos
  have hw := B.wide
  apply Sheet.Trace.single
  refine ⟨show z < B.d by omega, show e < B.d by omega, ?_, ?_⟩
  · rw [white_length]
    change z+B.t*B.d = _+e
    have h := B.long_len
    rw [Nat.succ_mul] at h
    omega
  · intro x hx
    rw [white_length] at hx
    have hs : B.sheet.W.length + B.t + 1 = (B.t+1)*B.d := B.sheet.size
    have hm := Nat.mul_le_mul_right B.d hx
    rw [Nat.succ_mul] at hm
    rw [Nat.succ_mul] at hs
    change _ = _[z+x*B.d]?
    rw [long_word, show z+x*B.d = z+x*B.d-1+1 by omega, List.getElem?_cons_succ, white_get hx]
    have h := B.lookup (y:=z+x*B.d-1) (i:=B.D-1) (j:=j) (k:=x) (x:=x+1) (a:=e-1)
      (by omega) (by omega) (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
      (by have := B.last_mul; omega) (by omega)
    rw [hc, white_get (by omega)] at h
    exact h.symm

theorem initial : B.sheet.Trace 1 [true] 2 (white (B.t+1)) := by
  have ht := B.large
  have hd := B.dpos
  have hw := B.wide
  apply Sheet.Trace.single
  refine ⟨show 1 < B.d by omega, show 2 < B.d by omega, ?_, ?_⟩
  · rw [white_length]
    change 1+(B.t+1)*B.d = _+2
    have := B.short_len; omega
  · intro x hx
    rw [white_length] at hx
    change _ = _[1+x*B.d]?
    rw [short_word, white_get hx]
    cases x with
    | zero => rw [List.getElem?_append_left (by simp; omega), white_get (by simp; omega)]
    | succ x =>
      have hs : B.sheet.W.length + B.t + 1 = (B.t+1)*B.d := B.sheet.size
      have hl := B.sample_bound (z:=1) (by omega) hx
      rw [Nat.succ_mul x] at hl ⊢
      rw [List.getElem?_append_right (by rw [white_length]; omega), white_length]
      have h := B.lookup (y:=1+(x*B.d+B.d)-B.t) (i:=B.D-1) (j:=B.t-1) (k:=x) (x:=x+1) (a:=1)
        (by omega) (by omega) hx (by omega) (by rw [Nat.succ_mul]; omega)
        (by have := B.last_mul; omega) (by omega)
      rw [B.wrap_col, white_get hx] at h
      exact h.symm

theorem last_mod : (B.D-1) % 32 = 31 := by
  have := Nat.mod_eq_zero_of_dvd B.aligned
  have := B.wide
  omega

theorem active_bound {i : ℕ} (hi : i < B.D) (ha : Active i) : i+1 < B.D := by
  have hw := B.wide
  have hl := B.last_mod
  unfold Active Writer Backup at ha
  by_contra h
  have : i = B.D-1 := by omega
  subst i
  omega

theorem twice {i : ℕ} (hi : i+1 < B.D) : i*B.t + 2*B.t ≤ B.d := by
  have h := Nat.mul_le_mul_right B.t hi
  rw [Nat.succ_mul, Nat.succ_mul] at h
  unfold d; omega

theorem short_live {i j : ℕ} (hi : i < B.D) (ha : Active i) (hj : j < B.t) :
    B.sheet.Trace (i*B.t+j+2) [true] (i*B.t+j+3) (B.col i j) := by
  have := B.twice (B.active_bound hi ha)
  have := B.large
  exact B.short hi hj (by omega)

theorem dead {i : ℕ} (hi : i < B.D) (ha : ¬ Active i) :
    B.sheet.Trace (i*B.t+2) [true] (i*B.t+3) (black (B.t+1)) := by
  have := B.large
  have hb := B.limits hi (j:=3) (by omega)
  rw [← B.dark i 0 ha (by omega)]
  exact B.short hi (j:=0) (by omega) hb

theorem early {i j : ℕ} (hi : i < B.D) (ha : Active i) (hj : 1 ≤ j)
    (hk : j ≤ B.t-3) :
    B.sheet.Trace (i*B.t+j+2) [false] (i*B.t+j+2+B.t) (black (B.t+1)) := by
  have hw := B.active_bound hi ha
  have hd := B.twice hw
  have ht := B.large
  have hna : ¬ Active (i+1) := by unfold Active Writer Backup at *; omega
  rw [← B.dark (i+1) (j-1) hna (by omega)]
  exact B.long hw (by omega) (by omega) (by rw [Nat.succ_mul]; omega) (by omega)

def phase (i : ℕ) := i % B.D * B.t + 2
def bright (i : ℕ) := i % B.D * B.t + 1
def rowY (i : ℕ) :=
  if i % B.D = B.D-1 then white B.t else B.col (i % B.D) (B.t-1)

theorem dgt : 0 < B.D := by have := B.wide; omega
theorem index (i : ℕ) : i % B.D < B.D := Nat.mod_lt _ B.dgt
theorem idx32 (i : ℕ) : i % B.D % 32 = i % 32 := Nat.mod_mod_of_dvd _ B.aligned
theorem phase_lt (i : ℕ) : B.phase i < B.d :=
  B.limits (B.index i) (by have := B.large; omega)
theorem bright_lt (i : ℕ) : B.bright i < B.d :=
  B.limits (B.index i) (by have := B.large; omega)

theorem next_eq {i : ℕ} (h : i % B.D ≠ B.D-1) :
    (i+1) % B.D = i % B.D + 1 := by
  have := B.index i
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem next_zero {i : ℕ} (h : i % B.D = B.D-1) : (i+1) % B.D = 0 := by
  rw [← Nat.mod_add_mod, h, Nat.sub_add_cancel B.dgt, Nat.mod_self]

theorem y_trace (i : ℕ) : B.sheet.Trace (B.phase i) [false] (B.phase (i+1)) (B.rowY i) := by
  have ht := B.large
  have hi := B.index i
  unfold phase rowY
  by_cases h : i % B.D = B.D-1
  · rw [ite_eq_left h, B.next_zero h, Nat.zero_mul, Nat.zero_add, h]
    exact B.long_wrap (by have := B.last_mul; omega) (Or.inr rfl) (by omega) B.wrap_col
  · have hd := B.twice (i:=i % B.D) (by omega)
    rw [ite_eq_right h, B.next_eq h, Nat.succ_mul,
      show i % B.D*B.t+B.t+2 = i % B.D*B.t+2+B.t by omega]
    exact B.long hi (by omega) (by omega) (by omega) (by omega)

theorem drain_trace (i : ℕ) : ∃ n,
    B.sheet.Trace (B.bright i) [false] (B.bright (i+1)) (white n) := by
  have ht := B.large
  have hi := B.index i
  unfold bright
  by_cases h : i % B.D = B.D-1
  · rw [B.next_zero h, Nat.zero_mul, Nat.zero_add, h]
    exact ⟨_, B.long_wrap (by have := B.last_mul; omega) (Or.inl rfl) (by omega)
      (B.penult (B.D-1))⟩
  · have hd := B.twice (i:=i % B.D) (by omega)
    rw [B.next_eq h, Nat.succ_mul, show i % B.D*B.t+B.t+1 = i % B.D*B.t+1+B.t by omega]
    refine ⟨B.t+1, ?_⟩
    rw [← B.penult (i % B.D)]
    exact B.long hi (by omega) (by omega) (by omega) (by omega)

end ThreePCP.Board
