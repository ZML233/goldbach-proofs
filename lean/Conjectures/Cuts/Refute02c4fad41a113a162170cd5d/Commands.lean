import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Columns

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem white_succ (n : ℕ) : white (n+1) = true :: white n := List.replicate_succ

theorem short_cases (n : ℕ) (v : Word) : (∃ w, v = white n ++ w) ∨
    ∃ j < n, v = white j ∨ ∃ w, v = white j ++ false::w := by
  induction n generalizing v with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    cases v with
    | nil => exact .inr ⟨0, by omega, .inl rfl⟩
    | cons a v =>
      cases a with
      | false => exact .inr ⟨0, by omega, .inr ⟨v,rfl⟩⟩
      | true =>
        rcases ih v with ⟨w, rfl⟩ | ⟨j,hj,h⟩
        · exact .inl ⟨w, by rw [white_succ]; rfl⟩
        · refine .inr ⟨j+1, by omega, ?_⟩
          rw [white_succ]
          rcases h with rfl | ⟨w, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨w,rfl⟩

def cmd (t : ℕ) (b : Bool) := if b then white t else [false]
def moves (t : ℕ) (cs : Word) := cs.flatMap (cmd t)
@[simp] theorem moves_empty (t : ℕ) : moves t [] = [] := rfl
theorem moves_cons (t : ℕ) (b : Bool) (cs : Word) :
    moves t (b::cs) = cmd t b ++ moves t cs := rfl
theorem moves_add (t : ℕ) (u v : Word) :
    moves t (u++v) = moves t u ++ moves t v := List.flatMap_append

def Marks (t : ℕ) (w : Word) := ∀ j, Pin t j → w[j]? = some false

def ShortHole (t : ℕ) (w : Word) := ∃ j < t-2, w[j]? = some false

namespace Sheet
variable {S : Sheet} {i j : ℕ} {x v w y : Word}

@[simp] theorem walk_white (S : Sheet) (n : ℕ) : S.walk (white n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [white_succ, walk_cons, ih]; simp [stride, Nat.add_comm]

@[simp] theorem walk_black (S : Sheet) (n : ℕ) : S.walk (black n) = n*(S.t+1) := by
  induction n with
  | zero => simp [black]
  | succ n ih =>
    rw [show black (n+1) = false :: black n by rfl, walk_cons, ih, Nat.succ_mul]
    simp [stride, Nat.add_comm]

theorem read_white (S : Sheet) (v : Word) (n : ℕ) (h : n = S.walk v) : S.Read v (white n) := by
  refine ⟨by rw [white_length, h], ?_⟩
  have all (w : Word) : S.Visits w (fun _ => True) := by
    induction w with
    | nil => trivial
    | cons m w ih => exact ⟨trivial, ih⟩
  exact (S.visit_congr v fun j hj => iff_of_true trivial (white_get (by omega : j < n))).mp (all v)

theorem Sol.first {m : Bool} (h : S.Sol i x (v++m::w)) (ht : S.Trace i v j y) :
    ∃ a, S.Trace j (m::w) 1 a ∧
      (x++(y++a))[S.walk v+(S.stride m-1)]? = some true := by
  obtain ⟨_, hu, hr⟩ := h
  obtain ⟨r, rfl, he⟩ := ht.factor hu
  have hv := (S.visit_add _ _ _).mp hr.legal
  exact ⟨r, he, hv.2.1⟩

theorem Sol.on_mask {m : Bool} (h : S.Sol i x (v++m::w))
    (ht : S.walk v+(S.stride m-1) < x.length) :
    x[S.walk v+(S.stride m-1)]? = some true := by
  obtain ⟨_, _, hr⟩ := h
  have hv := (S.visit_add _ _ _).mp hr.legal
  have he := hv.2.1
  change (_++_)[S.walk v+(S.stride m-1)]? = some true at he
  rwa [List.getElem?_append_left ht] at he

theorem Sol.too_short (h : S.Sol i x v) (hl : S.walk v < x.length) : False := by
  obtain ⟨_, _, hr⟩ := h
  have := hr.size
  rw [List.length_append] at this
  omega

theorem Sol.blocks {m : Bool} (h : S.Sol i x (v++m::w)) (hv : S.Trace i v j y)
    {k : ℕ} (hm : S.Trace j [m] k (black (S.t+1))) : False := by
  have g := hv.join hm
  have hh : S.Sol i x ((v++[m])++w) := by simpa using h
  exact hh.forbid (a:=y) (b:=[]) (by simpa [black] using g)

end Sheet

namespace Board
variable (B : Board)

def fan (i : ℕ) (n : ℕ) := (List.range n).flatMap (B.col i)
theorem fan_succ (i n : ℕ) : B.fan i (n+1) = B.fan i n ++ B.col i n := by
  simp [fan, List.range_succ]

theorem active_phase {i : ℕ} (h : Writer i) : Active (i % B.D) :=
  Or.inr (Or.inl (by unfold Writer at *; rwa [B.idx32]))

theorem backup_phase {i : ℕ} (h : Backup i) : Backup (i % B.D) := by
  unfold Backup at *; rwa [B.idx32]

theorem shorts {i : ℕ} (ha : Active (i % B.D)) (n : ℕ) (hn : n ≤ B.t) :
    B.sheet.Trace (B.phase i) (white n) (i % B.D*B.t+n+2) (B.fan (i % B.D) n) := by
  induction n with
  | zero => exact Sheet.Trace.nil (B.phase_lt i)
  | succ n ih =>
    have h := (ih (by omega)).join (B.short_live (B.index i) ha (show n < B.t by omega))
    rw [white_add, fan_succ]
    exact h

def rowX (i : ℕ) := B.fan (i % B.D) B.t

theorem x_trace {i : ℕ} (ha : Active (i % B.D)) :
    B.sheet.Trace (B.phase i) (white B.t) (B.phase (i+1)) (B.rowX i) := by
  have h := B.active_bound (B.index i) ha
  have e : B.phase (i+1) = i % B.D*B.t+B.t+2 := by
    rw [phase, B.next_eq (by omega), Nat.succ_mul]
  rw [e]
  exact B.shorts ha _ (le_refl _)

theorem early_forbid {i j : ℕ} {x w : Word} (ha : Active (i % B.D)) (hj : 1 ≤ j)
    (hk : j ≤ B.t-3) (h : B.sheet.Sol (B.phase i) x (white j ++ false::w)) : False :=
  h.blocks (B.shorts ha j (by omega)) (B.early (B.index i) ha hj hk)

theorem force_x {i : ℕ} {r v : Word} (ha : Active (i % B.D)) (hr : Marks B.t r)
    (h : B.sheet.Sol (B.phase i) (white B.t ++ r) v) : ∃ w, v = white B.t ++ w := by
  rcases short_cases B.t v with g | ⟨j, hj, h'⟩
  · exact g
  exfalso
  rcases h' with rfl | ⟨w, rfl⟩
  · exact h.too_short (by rw [Sheet.walk_white, List.length_append, white_length]; omega)
  by_cases e : Pin B.t j
  · have h₁ := hr j e
    have hl := slot_ok h₁
    have eq : B.sheet.walk (white j) + (B.sheet.stride false-1) = (white B.t).length + j := by
      rw [Sheet.walk_white, white_length]
      change j + (B.t+1-1) = B.t + j
      omega
    have hg := h.on_mask (by rw [eq, List.length_append]; omega)
    rw [eq, at_append, h₁] at hg
    contradiction
  · unfold Pin at e
    exact B.early_forbid ha (by omega) (by omega) h

theorem force_y {i : ℕ} {r x v : Word} (hl : x.length = B.t+1)
    (hh : Hot i → ShortHole B.t x) (h : B.sheet.Sol (B.phase i) (x++r) v) :
    ∃ w, v = false :: w := by
  have ht := B.large
  cases v with
  | nil => exact False.elim (h.nonempty (by rw [List.length_append, hl]; omega) rfl)
  | cons a v =>
    cases a with
    | false => exact ⟨_,rfl⟩
    | true =>
      exfalso
      by_cases ha : Active (i % B.D)
      · have hh' : Hot i := by
          have h32 := B.idx32 i
          unfold Hot Writer Backup
          unfold Active Writer Backup at ha
          omega
        obtain ⟨e, he, hole⟩ := hh hh'
        rcases short_cases (e+1) (true::v) with ⟨w, hw⟩ | ⟨j, hj, hw⟩
        · rw [white_add, List.append_assoc] at hw
          have hg : B.sheet.Sol (B.phase i) (x++r) (white e ++ true::w) := hw ▸ h
          have eq : B.sheet.walk (white e) + (B.sheet.stride true-1) = e := by
            rw [Sheet.walk_white]; rfl
          have hb := hg.on_mask (by rw [eq, List.length_append]; omega)
          rw [eq, List.getElem?_append_left (by omega), hole] at hb
          contradiction
        · rcases hw with hw | ⟨w, hw⟩
          · rw [hw] at h
            exact h.too_short (by rw [Sheet.walk_white, List.length_append]; omega)
          · have hne : j ≠ 0 := by intro ej; subst j; simp [white] at hw
            exact B.early_forbid ha (by omega) (by omega) (hw ▸ h)
      · exact h.wall (B.dead (B.index i) ha)

end Board
end ThreePCP
