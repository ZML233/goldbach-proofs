import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Sim

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Board
variable (B : Board)

theorem phase_zero : B.phase 0 = 2 := by simp [phase]
theorem y_zero : B.rowY 0 = mesh B.t := by
  have := B.wide
  simp [rowY, B.last, Plain, show 0 ≠ B.D-1 by omega]

theorem after_first : solves B.sheet.tiles ↔ B.sheet.Can (B.phase 0) (white B.t) := by
  rw [Sheet.finite_can, phase_zero]
  have hread : B.sheet.Read [true] [true] := ⟨rfl,rfl,trivial⟩
  have h₁ : B.sheet.Trace 1 [true] 2 (white (B.t+1)) := B.initial
  constructor
  · rintro ⟨v, u, ht, hr⟩
    obtain ⟨y, rfl, hy⟩ := Sheet.Trace.factor (w:=v) h₁ ht
    change B.sheet.Read ([true] ++ v) (white (B.t+1)++y) at hr
    rw [white_succ, List.cons_append] at hr
    exact ⟨v, y, hy, ((Sheet.Read.split (w:=v) (y:=white B.t++y) hread.size).mp hr).2⟩
  · rintro ⟨v, y, hy, hr⟩
    refine ⟨v, _, h₁.join hy, ?_⟩
    rw [List.nil_append, white_succ]
    exact hread.join hr

theorem fan_head {j : ℕ} (hj : 0 < j) : ∃ w, B.fan 0 j = B.col 0 0 ++ w := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [fan_succ]
    by_cases h : j = 0
    · subst j; exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨w, hw⟩ := ih (by omega)
    rw [hw,List.append_assoc]
    exact ⟨_,rfl⟩

def Punched := ∀ j, j = B.t-2 ∨ j = B.t-1 → (B.col 0 0)[j]? = some false

theorem force_zero {v : Word} (hp : B.Punched) (h : B.sheet.Sol (B.phase 0) (white B.t) v) :
    ∃ w, v = white B.t ++ w := by
  have ht := B.large
  have ha : Active (0 % B.D) := .inl (Nat.zero_mod _)
  rcases short_cases B.t v with g | ⟨j,hj,h'⟩
  · exact g
  exfalso
  rcases h' with rfl | ⟨w,rfl⟩
  · exact h.too_short (by rw [Sheet.walk_white,white_length]; omega)
  obtain ⟨u,hu,he⟩ := h.first (B.shorts ha j hj.le)
  rw [Sheet.walk_white, show j+(B.sheet.stride false-1)=(white B.t).length+j by
    rw [white_length]; change j+(B.t+1-1) = B.t+j; omega, at_append, Nat.zero_mod] at he
  by_cases e : j = 0
  · subst j
    rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_add, ← B.phase_zero] at hu
    obtain ⟨r, rfl, _⟩ := Sheet.Trace.factor (w:=w) (B.y_trace 0) hu
    rw [B.y_zero, show B.fan 0 0 = [] by rfl, List.nil_append, List.getElem?_append_left
      (by simp), mesh_get (by omega)] at he
    simp [Pin] at he
  · by_cases hj' : j ≤ B.t-3
    · exact B.early_forbid ha (by omega) hj' h
    obtain ⟨r, er⟩ := B.fan_head (show 0 < j by omega)
    rw [er,List.append_assoc,List.getElem?_append_left (by rw [B.size]; omega),
      hp _ (by omega)] at he
    contradiction

theorem after_zero (hp : B.Punched) : solves B.sheet.tiles ↔ B.sheet.Can (B.phase 1) (B.rowX 0) := by
  have hX := B.x_trace (i:=0) (Or.inl (Nat.zero_mod _))
  have hR := B.sheet.read_white (white B.t) _ (B.sheet.walk_white B.t).symm
  rw [B.after_first]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := B.force_zero hp hv
    nth_rw 1 [← List.append_nil (white B.t)] at hv
    exact ⟨_, (Sheet.Sol.cut (b:=[]) hv hX hR.size).2⟩
  · intro h
    simpa using Sheet.Can.prepend (b:=[]) h hX hR

def Start (l : List ℕ) := B.Punched ∧ ∃ (a b c : Word),
  B.rowX 0 = a++b ∧ Band B.t true 1 false startWord a false ∧
  Chain B.D (1+startWord.length) c l ∧
  Ready B (1+startWord.length) 0 c (b++B.emit 1 startWord)

theorem correct {L : Loom} {l : List ℕ} (hR : Relay B L) (h : B.Start l) :
    solves B.sheet.tiles ↔ L.Reaches 0 l := by
  obtain ⟨hp,a,b,c,he,hb,hc,hs⟩ := h
  rw [B.after_zero hp, he, ← hR.equiv hc hs]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,_,hv⟩ := B.forced hb (by simp) hw
    exact ⟨v,hv⟩
  · intro hh
    exact hh.prepend (B.trace hb.form) (hb.read (S:=B.sheet))

end ThreePCP.Board
