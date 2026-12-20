import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Core

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Design
variable (G : Design) {i k : ℕ}

theorem plain_moves (t n : ℕ) : moves t (black n) = black n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show black (n+1) = false::black n from rfl, moves_cons,ih];rfl

theorem alt_walk (S : Sheet) :
    S.walk (moves S.t (black 11 ++ alt)) = 11*(S.t+1) + 22*(S.t+1) + (S.t-1) := by
  have ht := S.ht
  have h : moves S.t [true] = white S.t := by rw [moves_cons,moves_empty,List.append_nil];rfl
  simp only [alt,moves_add,plain_moves,h,Sheet.walk_add,Sheet.walk_white,Sheet.walk_black]
  omega

theorem light_core (hi : i % G.D=qSize*G.L.target) :
    ∃ y, G.board.emit i (core 11) = G.board.emit i (black 11) ++
      white (22*(G.t+1)) ++ white (G.t-1) ++ y := by
  have hw : Writer ((i+11) % G.D) := .inr (.inr (.inl
    (G.wback hi (r:=11) (u:=0) (.inl rfl) (by decide)).1))
  have hf : G.free ((i+11) % G.D) = white ((G.t-2)*(G.t+1)) := G.clear_free hi (u:=0) (by decide)
  have hr := G.row (.inr hw) (by rw [hf,white_length])
  rw [hf] at hr
  have ht := G.large
  have hh := Nat.mul_le_mul_right (G.t+1) (show 23 ≤ G.t-2 by omega)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 22*(G.t+1)+(G.t-1) ≤ (G.t-2)*(G.t+1) by omega)
  rw [core,Board.emit_add,black_length,copies.succ (n:=4095),Board.emit_add,group32,Board.emit,
    show G.board.printCmd (i+11) true = G.board.rowX (i+11) from rfl,hr,hn,white_add,white_add]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem splice (hi : i % G.D=qSize*G.L.target) (hk : k % 32=(i+4) % 32) :
    Splice G.board k (11+4096*(G.t+31)+32) (G.board.emit i (core 11)) := by
  obtain ⟨w,hw,⟨z,rfl,hz⟩,hl⟩ := G.alternate_core hi hk
  obtain ⟨x,b,p,eq,hx,hb⟩ := hw.split
  have h₁ : (black 11 ++ alt).length = 34 := by rw [List.length_append,black_length,alt_length]
  rw [List.length_append,h₁] at hl
  rw [h₁] at hb
  obtain ⟨y,ey⟩ := G.light_core hi
  have hd := (G.sector_bound hi).2.1
  unfold qSize at hd
  have he := G.board.zero_blanks (s:=false) (k:=k) (by decide : 0<11)
    (show i % G.D+11<G.D by omega) (by simp)
  have hr := he.read (S:=G.board.sheet)
  have hlen := hr.size
  rw [plain_moves,Sheet.walk_black] at hlen
  have hlx := (hx.read (S:=G.board.sheet)).size
  rw [alt_walk] at hlx
  let a := G.board.emit i (black 11) ++ white (22*(G.t+1))
  have hef : (a++white (G.t-1)).length = x.length := by
    unfold a;rw [List.length_append,List.length_append,white_length,white_length,hlen];exact hlx.symm
  have eqb : y=b := by
    have hy := congrArg (List.drop x.length) (ey.symm.trans eq)
    rw [List.drop_left,← hef,List.drop_left] at hy
    exact hy
  subst y
  refine ⟨a,b,z,by rw [ey,List.append_assoc];rfl,?_,?_,hb.read,hb.form.backup (by omega),by omega⟩
  · rw [ey];simp only [a,List.length_append];omega
  · rw [show black 33 = black 11 ++ black 22 from rfl,moves_add]
    exact hr.join (G.board.sheet.read_white _ _ (by rw [plain_moves,Sheet.walk_black];rfl))

end ThreePCP.Design
