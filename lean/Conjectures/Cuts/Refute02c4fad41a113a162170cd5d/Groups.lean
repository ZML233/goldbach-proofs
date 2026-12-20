import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Design

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Board

def Supply (B : Board) (R c base l i n : ℕ) (s : Bool) :=
  ∀ u < n, ∀ k, Aligned (i+32*u) k c (l+u) base s →
    Installed B R c (l+u) k s [false] [] (B.rowX (i+32*u))

variable {B : Board} {i k R c base l n : ℕ} {a : Word} {s : Bool}

theorem group_next (h : Aligned i k c l base s) (hl : n + credit c l =
    B.t+31 + credit c (l+1)) : Aligned (i+32) (k+n) c (l+1) base s := by
  have := B.t32
  exact ⟨by have := h.1; omega,h.2⟩

theorem groups (hq : Quota B.t R c) (hi : i % B.D + 32*n < B.D)
    (hw : Writer i) (ha : a.length = lane R c l) (hk : Aligned i k c l base s)
    (hs : Supply B R c base l i n s) :
    ∃ v x b, a++B.emit i (copies n group32) = x++b ∧ Band B.t s k false v x false ∧
      Chain B.D k v [] ∧ v.length + credit c l = n*(B.t+31) + credit c (l+n) ∧
      b.length = lane R c (l+n) := by
  induction n generalizing i k l a with
  | zero =>
    exact ⟨[],[],a,by simp [emit],.nil _ _,.nil _,by simp,ha⟩
  | succ n ih =>
    have h := hs 0 (by omega) k hk
    obtain ⟨v,x,b,eq,hx,hv,hl,hb⟩ := group_turn hq (i:=i) (by omega) hw ha hk h
    have hg : (i+32) % B.D + 32*n < B.D := by
      rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]; omega
    have hw' : Writer (i+32) := by unfold Writer at *; omega
    have hs' : Supply B R c base (l+1) (i+32) n s := by
      intro u hu p hp
      have e : i+32+32*u = i+32*(u+1) := by omega
      have f : l+1+u=l+(u+1) := by omega
      rw [e,f] at hp ⊢
      exact hs _ (by omega) p hp
    obtain ⟨w,y,d,ey,hy,hc,hwlen,hd⟩ := ih hg hw' hb (group_next (B:=B) hk hl) hs'
    rw [show l+1+n=l+(n+1) by omega] at hwlen hd
    have hv' : Chain B.D k v [] := Content.plain (n:=1) hv
    refine ⟨v++w,x++y,d,?_,hx.append hy,hv'.join hc,?_,hd⟩
    · rw [copies.succ,emit_add,group_length,← List.append_assoc,eq,List.append_assoc,
        ey,List.append_assoc]
    · rw [List.length_append,Nat.succ_mul n];omega

theorem burst {pre : Word} {u : List ℕ}
    (hq : Quota B.t R c) (hi : i % B.D + 32*(n+1) < B.D)
    (hw : Writer i) (hk : Aligned i k c 0 base s)
    (h : Installed B R c 0 k s pre u (B.rowX i))
    (hs : Supply B R c base 1 (i+32) n s)
    (hn : 128*c ≤ n+1) :
    ∃ v, Band B.t s k false v (B.emit i (copies (n+1) group32)) false ∧
      Content B.D k pre v u ∧ v.length = (n+1)*(B.t+31)+c := by
  obtain ⟨v,x,b,eq,hx,hv,hl,hb⟩ := group_turn (a:=[]) hq (by omega) hw
    (lane_zero _ _).symm hk h
  have hg : (i+32) % B.D + 32*n < B.D := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)];omega
  have hw' : Writer (i+32) := by unfold Writer at *; omega
  obtain ⟨w,y,d,ey,hy,hc,hwlen,hd⟩ := groups hq hg hw' hb (group_next (B:=B) hk hl) hs
  have hne : 128*c ≤ 1+n := by omega
  rw [lane_end _ hne] at hd
  have := List.length_eq_zero_iff.mp hd
  subst d
  rw [List.append_nil] at ey
  rw [List.nil_append] at eq
  refine ⟨v++w,?_,hv.append hc,?_⟩
  · rw [copies.succ,emit_add,group_length,eq,List.append_assoc,ey]
    exact hx.append hy
  · rw [credit_end hne] at hwlen
    rw [credit_zero] at hl
    rw [List.length_append,Nat.succ_mul n]; omega

end ThreePCP.Board
