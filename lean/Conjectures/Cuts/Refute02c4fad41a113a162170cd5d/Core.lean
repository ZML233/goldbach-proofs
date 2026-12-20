import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Install

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Design
variable (G : Design) {i k j r v c base : ℕ} {s : Bool}

theorem core_run {pre : Word} {l : List ℕ}
    (hi : i % G.D=qSize*v) (hr : r=11 ∨ r=7) (hq : Quota G.t G.R c)
    (h0 : s=true → k % 32=(i+4) % 32)
    (ha : Board.Aligned (i+r) (k+r) c 0 base s)
    (h : Installed G.board G.R c 0 (k+r) s pre l (G.board.rowX (i+r)))
    (hs : Board.Supply G.board G.R c base 1 (i+r+32) 4095 s) :
    ∃ w, Band G.board.t s k (pending G.D i) w (G.board.emit i (core r)) false ∧
      Content G.D k (black r ++ pre) w l ∧ w.length = r+4096*(G.t+31)+c := by
  have ⟨_,hd,h32⟩ := G.sector_bound hi
  unfold qSize at hd
  have hnr : (i+r) % G.board.D+32*(4095+1)<G.board.D := by
    change (i+r) % G.D+32*(4095+1)<G.D
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)];omega
  have hbl := G.board.zero_blanks (n:=r) (by omega)
    (show i % G.D+r<G.D by omega) h0
  obtain ⟨w,hw,hc,hl⟩ := Board.burst hq hnr (by unfold Writer;omega) ha h hs
    (by have := hq.cap; omega)
  obtain ⟨a,rfl,ha'⟩ := hc
  refine ⟨black r ++ (pre++a),?_,⟨a,(List.append_assoc _ _ _).symm,?_⟩,?_⟩
  · rw [core,Board.emit_add,black_length]
    apply hbl.append
    rw [black_length];exact hw
  · rw [List.length_append,black_length,← Nat.add_assoc];exact ha'
  · rw [List.length_append,black_length,hl,show G.board.t=G.t from rfl];omega

theorem normal_core (hi : i % G.D=qSize*v) (hr : r=11 ∨ r=7)
    (hk : k % 32=(i+4) % 32) (he : r=11 → agreeClock G.D i k j)
    (hs : s=true → r=11 → v≠G.L.target) :
    ∃ w, Band G.board.t s k (pending G.D i) w (G.board.emit i (core r)) false ∧
      Content G.D k (black r ++ front r 0) w (shift G.L.p j (G.data r 0 v)) ∧
      w.length = r+4096*(G.t+31)+32 := by
  have h : Board.Aligned (i+r) (k+r) 32 0 4 s := ⟨by rw [credit_zero];omega,by intro;decide⟩
  refine G.core_run hi hr G.quota32 (fun _ => hk) h (G.normal hi hr (by decide : 0<4096) h ?_ hs) ?_
  · intro e _
    have hh := he e
    change k+r ≡ i+r+32*0+4+qSize*j [MOD G.D]
    rw [show i+r+32*0+4+qSize*j=i+4+qSize*j+r by omega]
    exact Nat.ModEq.add_right _ hh
  · intro u hu x hx
    rw [show i+r+32+32*u=i+r+32*(1+u) by omega] at hx ⊢
    have hf := G.normal (j:=j) hi hr (show 1+u <4096 by omega) hx (by intro;omega) hs
    simp only [front,data,show 1+u≠0 by omega,and_false,ite_false,shift,List.map_nil] at hf
    exact hf

theorem alternate_core (hi : i % G.D=qSize*G.L.target)
    (hk : k % 32=(i+4) % 32) :
    ∃ w, Band G.board.t false (k+30) (pending G.D i) w (G.board.emit i (core 11)) false ∧
      Content G.D (k+30) (black 11 ++ alt) w [] ∧
      w.length = 11+4096*(G.t+31)+2 := by
  have h : Board.Aligned (i+11) (k+30+11) 2 0 34 false := ⟨by rw [credit_zero];omega,by simp⟩
  refine G.core_run hi (.inl rfl) G.quota2 (by simp) h (G.alternate hi (by decide : 0<4096) h) ?_
  intro u hu x hx
  rw [show i+11+32+32*u=i+11+32*(1+u) by omega] at hx ⊢
  have hf := G.alternate hi (show 1+u <4096 by omega) hx
  rw [ite_eq_right (by omega : 1+u≠0)] at hf
  exact hf

end ThreePCP.Design
