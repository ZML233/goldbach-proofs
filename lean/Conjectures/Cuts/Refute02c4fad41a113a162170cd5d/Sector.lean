import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Splice

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
namespace Board
variable (B : Board) {i k : ℕ}

theorem blank_step (s : Bool) (h32 : k % 32=(i+4) % 32) :
    ∃ c, Band B.t s k (pending B.D i) c (B.emit i [false]) (pending B.D (i+1)) ∧
      Chain B.D k c [] ∧ c.length = 1 := by
  have hi := B.index i
  by_cases e : i % B.D = B.D-1
  · have hk : k % 32 = 3 := by
      have h := B.idx32 i
      rw [e,B.last_mod] at h; omega
    refine ⟨[true],?_,(Chunk.dummy hk).single,rfl⟩
    have hw := B.wide
    have h₁ : pending B.D i = false := by simp [pending,e,show B.D-1 ≠ 0 by omega]
    have h₂ : pending B.D (i+1) = true := by simp [pending,B.next_zero e]
    rw [h₁,h₂,B.emit_one,show B.printCmd i false = B.rowY i from rfl,rowY,ite_eq_left e]
    exact Band.oneX (.inl hk)
  · refine ⟨[false],?_,(Chunk.blank _).single,rfl⟩
    rw [B.after_pending (by omega)]
    exact B.zero_blanks (by decide : 0 < 1) (by omega) (fun _ => h32)

theorem blank_path (s : Bool) (h32 : k % 32=(i+4) % 32) (n : ℕ) :
    ∃ c, Band B.t s k (pending B.D i) c (B.emit i (black n)) (pending B.D (i+n)) ∧
      Chain B.D k c [] ∧ c.length = n := by
  induction n generalizing i k with
  | zero => exact ⟨[],.nil _ _,.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨c,hc,h₁,h₂⟩ := B.blank_step s h32
    obtain ⟨d,hd,h₃,h₄⟩ := ih (i:=i+1) (k:=k+c.length) (by omega)
    refine ⟨c++d,?_,h₁.join h₃,by rw [List.length_append,h₂,h₄];omega⟩
    rw [show black (n+1)=[false]++black n from rfl,emit_add,show i+(n+1)=i+1+n by omega]
    exact hc.append hd
end Board

namespace Design
variable (G : Design) {i k j r v : ℕ} {s : Bool}

def extra := 4096*(G.t-1)+32

theorem gain32 : G.extra % 32 = 0 := by unfold extra;omega

theorem sector_run (hi : i % G.D=qSize*v) (hr : r=11 ∨ r=7)
    (hk : k % 32=(i+4) % 32) (he : r=11 → agreeClock G.D i k j)
    (hs : s=true → r=11 → v≠G.L.target) :
    ∃ w, Band G.board.t s k (pending G.D i) w (G.board.emit i (sector r))
        (pending G.D (i+qSize)) ∧
      Chain G.D k w (shift G.L.p j (G.data r 0 v)) ∧ w.length = qSize+G.extra ∧
      (r=11 → v=G.L.target → Splice G.board k w.length (G.board.emit i (sector r))) := by
  obtain ⟨a,ha,hc,hl⟩ := G.normal_core hi hr hk he hs
  have hchain : Chain G.D k a (shift G.L.p j (G.data r 0 v)) := by
    rcases hr with rfl | rfl
    · exact Content.plain (n:=33) hc
    · exact Content.plain (n:=8) hc
  have hnr : i % G.D+(core r).length < G.D := by
    have hd := (G.sector_bound hi).2.1;unfold qSize at hd;rw [core_length];omega
  have hp : pending G.D (i+(core r).length)=false := by
    unfold pending;rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt hnr,core_length]
    simp
  obtain ⟨b,hb,hc',hl'⟩ := G.board.blank_path (i:=i+(core r).length) (k:=k+a.length) s
    (by rw [core_length];omega) (128-r)
  change Band _ _ _ (pending G.D _) _ _ (pending G.D _) at hb
  rw [hp,show i+(core r).length+(128-r)=i+qSize by rw [core_length,qSize];omega] at hb
  refine ⟨a++b,?_,hchain.join hc',?_,?_⟩
  · rw [sector,Board.emit_add];exact ha.append hb
  · rw [List.length_append,extra,qSize];have := G.large;omega
  · rintro rfl rfl
    have hcut := G.splice hi hk
    rw [← hl] at hcut
    rw [sector,Board.emit_add,List.length_append]
    exact hcut.append hb

theorem next_sector (hi : i % G.D=qSize*v) : ∃ v', (i+qSize) % G.D=qSize*v' := by
  have hd := (G.sector_bound hi).2.1
  rw [← Nat.mod_add_mod]
  rcases hd.eq_or_lt with e|h
  · exact ⟨0,by rw [e,Nat.mod_self,Nat.mul_zero]⟩
  · exact ⟨v+1,by rw [Nat.mod_eq_of_lt h,hi,Nat.mul_succ]⟩

end Design
end ThreePCP
