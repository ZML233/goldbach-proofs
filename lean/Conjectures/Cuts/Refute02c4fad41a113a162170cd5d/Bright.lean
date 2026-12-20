import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Band

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem Form.backup {i j : ℕ} {v : Word} (h : Form Writer i v)
    (he : j % 32 = (i+2) % 32) : Form Backup j v :=
  h.shift (fun n => by unfold Writer Backup; omega)

namespace Board
variable (B : Board)

theorem trace_longs (i k : ℕ) : ∃ n,
    B.sheet.Trace (B.bright i) (black k) (B.bright (i+k)) (white n) := by
  induction k generalizing i with
  | zero => exact ⟨0, Sheet.Trace.nil (B.bright_lt i)⟩
  | succ k ih =>
    obtain ⟨n,h⟩ := B.drain_trace i
    obtain ⟨m,g⟩ := ih (i+1)
    exact ⟨n+m, by rw [white_add, show i+(k+1) = i+1+k by omega]; exact h.join g⟩

theorem drain (i n : ℕ) (hn : 0 < n) : B.sheet.Can (B.bright i) (white n) := by
  let k := n*B.D - i % B.D
  have hk : i % B.D + k = n*B.D := Nat.add_sub_of_le
    (le_trans (B.index i).le (Nat.le_mul_of_pos_left B.D hn))
  obtain ⟨m, ht⟩ := B.trace_longs i k
  have e : B.bright (i+k) = 1 := by
    rw [bright, ← Nat.mod_add_mod, hk, Nat.mul_mod_left, Nat.zero_mul]
  rw [e] at ht
  refine ⟨black k, white m, ht, ?_⟩
  rw [← white_add]
  apply B.sheet.read_white
  rw [Sheet.walk_black]
  have hlen : (B.sheet.text (black k)).length + k*B.t = k * ((B.t+1)*B.d) := by
    generalize k = l
    induction l with
    | zero => simp [Sheet.text,black]
    | succ l ih =>
      have hl := B.long_len
      rw [show B.sheet.text (black (l+1)) =
        B.sheet.write false ++ B.sheet.text (black l) by rfl, List.length_append,
        Nat.succ_mul l, Nat.succ_mul l]
      omega
  have hb := Window.bal ht
  rw [white_length] at hb
  change i % B.D * B.t + 1 + m * B.d = _ at hb
  change n+m = k*(B.t+1)
  apply Nat.eq_of_mul_eq_mul_right (lt_of_lt_of_le (by decide) B.dlarge)
  have h₁ : i % B.D*B.t + k*B.t = n*B.d := by
    rw [← Nat.add_mul, hk, Nat.mul_assoc]; rfl
  rw [Nat.add_mul, Nat.mul_assoc k]
  omega

theorem white_fan {i : ℕ} (hi : Backup i) (k : ℕ) (hk : k ≤ B.t-1) :
    B.fan i k = white (k*(B.t+1)) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    have ht := B.large
    have h : B.col i k = white (B.t+1) := by
      by_cases e : k = B.t-2
      · rw [e, B.penult]
      · exact B.light _ _ hi (by omega)
    rw [fan_succ, ih (by omega), h, Nat.succ_mul, ← white_add]

theorem switch {i : ℕ} (hi : Backup i) :
    B.sheet.Trace (B.phase i) (white (B.t-1)) (B.bright (i+1)) (white ((B.t-1)*(B.t+1))) := by
  have h := B.backup_phase hi
  have ha : Active (i % B.D) := .inr (.inr h)
  have hd := B.active_bound (B.index i) ha
  have ht := B.large
  have e : B.bright (i+1) = i % B.D*B.t+(B.t-1)+2 := by
    rw [bright, B.next_eq (by omega), Nat.succ_mul]
    omega
  rw [e, ← B.white_fan h _ (le_refl _)]
  exact B.shorts ha _ (by omega)

theorem flash {i : ℕ} (hi : Backup i) :
    B.sheet.Trace (B.bright i) (white B.t) (B.bright (i+1)) (white ((B.t+1)+(B.t-1)*(B.t+1))) := by
  have h := B.backup_phase hi
  have h0 : 0 < i % B.D := by unfold Backup at h; omega
  have hp : Plain (i % B.D-1) := by unfold Plain; unfold Backup at h; omega
  have h₁ := B.index i
  have ht := B.large
  have hd := B.phase_lt i
  have e : (i % B.D-1)*B.t+B.t = i % B.D*B.t := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  have hh := B.short (i:=i % B.D-1) (j:=B.t-1) (by omega) (by omega)
    (by unfold phase at hd; omega)
  rw [B.last, ite_eq_left (Or.inr hp),
    show (i % B.D-1)*B.t+(B.t-1)+2 = B.bright i by unfold bright; omega,
    show (i % B.D-1)*B.t+(B.t-1)+3 = B.phase i by unfold phase; omega] at hh
  rw [white_add, show white B.t = [true] ++ white (B.t-1) by
    rw [show [true] = white 1 from rfl, ← white_add, show 1+(B.t-1) = B.t by omega]]
  exact hh.join (B.switch hi)

theorem shine {i : ℕ} {v : Word} (h : Form Backup i v) : ∃ n,
    B.sheet.Trace (B.bright i) (moves B.t v) (B.bright (i+v.length)) (white n) := by
  induction v generalizing i with
  | nil => exact ⟨0, Sheet.Trace.nil (B.bright_lt i)⟩
  | cons a v ih =>
    rw [Form] at h
    obtain ⟨m, hm⟩ := ih h.2
    have hc : ∃ n, B.sheet.Trace (B.bright i) (cmd B.t a) (B.bright (i+1)) (white n) := by
      cases a with
      | false => exact B.drain_trace _
      | true => exact ⟨_, B.flash (h.1 rfl)⟩
    obtain ⟨n, hn⟩ := hc
    exact ⟨n+m, by rw [white_add, moves_cons, List.length_cons,
      show i+(v.length+1) = i+1+v.length by omega]; exact hn.join hm⟩

theorem close {i : ℕ} {v x : Word} (hi : Backup i)
    (hf : Form Backup (i+1) v) (hr : B.sheet.Read (moves B.t v) x) :
    B.sheet.Can (B.phase i) (white (B.t-1) ++ x) := by
  obtain ⟨m, hm⟩ := B.shine hf
  have ha := B.switch hi
  let n := (B.t-1)*(B.t+1)
  have hpos : 0 < n + m := Nat.add_pos_left (Nat.mul_pos
    (by have := B.large; omega) (by omega)) _
  have hd := B.drain (i+1+v.length) _ hpos
  rw [white_add] at hd
  have hw := B.sheet.read_white (white (B.t-1)) _ (B.sheet.walk_white _).symm
  have e := Sheet.Can.prepend (b:=[]) (by exact hd : B.sheet.Can (B.bright (i+1+v.length))
    ([] ++ (white n ++ white m))) (ha.join hm) (hw.join hr)
  simpa using e

end Board
end ThreePCP
