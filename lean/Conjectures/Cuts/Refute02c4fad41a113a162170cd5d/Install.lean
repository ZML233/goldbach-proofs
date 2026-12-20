import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Startup

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Design
variable (G : Design) {i k j r u v c : ℕ} {s : Bool}

theorem sector_bound (hi : i % G.D = qSize*v) :
    v < G.L.p ∧ i % G.D+qSize ≤ G.D ∧ i % 32 = 0 := by
  have ha := Nat.mod_lt i (show 0 < G.D from lt_of_lt_of_le (by decide) G.width)
  have he : i % G.D % 32 = i % 32 := G.board.idx32 i
  unfold D qSize at *
  omega

theorem wback (hi : i % G.D = qSize*v) (hr : r = 11 ∨ r = 7) (hu : u < 4096) :
    (i+r+32*u) % G.D % 32 = r ∧ (i+r+32*u) % G.D/qSize = v ∧
    (i+r+32*u) % G.D % qSize/32 = u := by
  have hh := (G.sector_bound hi).2.1
  rw [Nat.add_assoc,← Nat.mod_add_mod,Nat.mod_eq_of_lt (show i % G.D + (r + 32*u) < G.D by unfold qSize at hh;omega)]
  unfold qSize at *; omega

theorem clear_page {x : ℕ} {pre w : Word} {l : List ℕ}
    (hw : Writer (x % G.D)) (hf : G.free (x % G.D) = white ((G.t-2)*(G.t+1)))
    (hq : Quota G.t G.R c) (hp : Page G.D k (slots G.t c u) (load G.R c u) pre w l)
    (hs : s ≠ true) : Installed G.board G.R c u k s pre l (G.board.rowX x) := by
  refine ⟨w,2,hp,by simp,by intro h; contradiction,?_⟩
  rw [G.row (.inr hw) (by rw [hf,white_length]),hf]
  exact congrArg (fun a => a ++ white (G.t+1) ++ mesh G.t) (film_clear hq hp).symm

def front (r u : ℕ) := if r = 11 ∧ u = 0 then black 22 else [false]
def data (r u v : ℕ) := if r = 11 ∧ u = 0 then G.L.table v else []

theorem normal (hi : i % G.D = qSize*v) (hr : r = 11 ∨ r = 7) (hu : u < 4096)
    (hk : Board.Aligned (i+r+32*u) k 32 u 4 s)
    (he : r = 11 → u = 0 → agreeClock G.D (i+r+32*u) k j)
    (hs : s = true → r = 11 → v ≠ G.L.target) :
    Installed G.board G.R 32 u k s (front r u) (shift G.L.p j (G.data r u v))
      (G.board.rowX (i+r+32*u)) := by
  let x := i+r+32*u
  let y := x % G.D
  let a := y+4+credit 32 u
  let w := tailPage G.D G.t G.R 32 u a (front r u) (G.data r u v)
  obtain ⟨h₁,h₂,h₃⟩ : y % 32=r ∧ y/qSize=v ∧ y % qSize/32=u := G.wback hi hr hu
  have hw : Writer y := by unfold Writer;omega
  have hp : Page G.D k (slots G.t 32 u) (load G.R 32 u) (front r u) w
      (shift G.L.p j (G.data r u v)) := by
    refine make_page rfl G.wide G.aligned G.quota32 ?_ ?_ ?_ ?_ ?_ (by intro h;omega)
    · have hmod : y % 32 = x % 32 := G.board.idx32 _
      have h := hk.1
      change k % 32=(x+4+credit 32 u) % 32 at h
      change k % 32=a % 32
      unfold a;omega
    · intro h
      have e : r=11 ∧ u=0 := by by_contra e;simp [data,e] at h
      have f := he e.1 e.2
      change k % G.D = (x+4+qSize*j) % G.D at f
      change k % G.D = (y+4+credit 32 u+qSize*j) % G.D
      rw [e.2,credit_zero,Nat.add_zero,Nat.add_assoc, Nat.mod_add_mod,← Nat.add_assoc];exact f
    · unfold front; split
      · exact Form.blank _ _ _
      · exact Form.blank _ _ 1
    · unfold front; split
      · exact ⟨black 21,rfl⟩
      · exact ⟨[],rfl⟩
    · unfold front data;split
      · rw [black_length];exact G.room v (G.sector_bound hi).1
      · simp; have := G.big;omega
  have hf : G.free y = if r = 11 ∧ v = G.L.target then white ((G.t-2)*(G.t+1))
      else film G.t 0 (lane G.R 32 u) (lane G.R 32 (u+1)) w := by
    rw [free,interior,ite_eq_right (by omega : y ≠ 0),ite_eq_right (by omega : y % 32 ≠ 3),
      ite_eq_right (by omega : y % 32 ≠ 19),h₁,h₂,h₃]
    simp only [decide_eq_true_eq];rfl
  split at hf
  next h => exact G.clear_page hw hf G.quota32 hp (fun e => hs e h.1 h.2)
  next =>
    refine ⟨w,0,hp,by simp,by simp,?_⟩
    have hlen : (G.free y).length = (G.t-2)*(G.t+1) := by rw [hf];exact film_len G.quota32 hp
    rw [G.row (.inr hw) hlen,hf];rfl


def alt : Word := black 6 ++ [true] ++ black 15 ++ [true]

theorem alt_length : alt.length = 23 := by simp [alt]
theorem alt_form (h : k % 32 = 13) : Form Writer k alt := by
  simp only [alt,Form.add,List.length_append,black_length,List.length_singleton]
  exact ⟨⟨⟨Form.blank _ _ _,⟨by intro;unfold Writer;omega,trivial⟩⟩,
    Form.blank _ _ _⟩,⟨by intro;unfold Writer;omega,trivial⟩⟩

theorem clear_free (hi : i % G.D = qSize*G.L.target) (hu : u < 4096) :
    G.free ((i+11+32*u) % G.D) = white ((G.t-2)*(G.t+1)) := by
  obtain ⟨h₁,h₂,_⟩ := G.wback hi (r:=11) (Or.inl rfl) hu
  rw [free,interior,ite_eq_right (by omega : (i+11+32*u) % G.D ≠ 0),h₁,h₂]
  simp

theorem alternate (hi : i % G.D = qSize*G.L.target) (hu : u < 4096)
    (hk : Board.Aligned (i+11+32*u) k 2 u 34 false) :
    Installed G.board G.R 2 u k false (if u=0 then alt else [false]) []
      (G.board.rowX (i+11+32*u)) := by
  have hw : Writer ((i+11+32*u) % G.D) := .inr (.inr (.inl (G.wback hi (.inl rfl) hu).1))
  refine G.clear_page hw (G.clear_free hi hu) G.quota2
    (make_page (P:=G.L.p) (l:=[]) (j:=0) rfl G.wide G.aligned G.quota2 rfl
      (by simp) ?_ ?_ ?_ ?_) (by decide)
  · split
    next e =>
      have := hk.1
      rw [e,credit_zero] at this
      have := (G.sector_bound hi).2.2
      exact alt_form (by omega)
    next => exact Form.blank _ _ 1
  · split
    · exact ⟨black 5 ++ [true] ++ black 15 ++ [true],rfl⟩
    · exact ⟨[],rfl⟩
  · have := G.big
    split <;> simp [alt_length] <;> omega
  · intro h;simp [show u≠0 by omega]

theorem dummy {i : ℕ} (hi : i % 32=3) : G.board.rowX i =
    copies (G.board.t-2) (mesh G.board.t) ++ white (G.board.t+1) ++ mesh G.board.t := by
  have hj : i % G.D % 32=3 := (G.board.idx32 _).trans hi
  have hf : G.free (i % G.D) = copies (G.t-2) (mesh G.t) := by
    rw [free,interior,ite_eq_right (by omega : i % G.D≠0),ite_eq_left hj]
  rw [G.row (.inr (.inl hj)) (by rw [hf,copies.length];simp),hf];rfl

end ThreePCP.Design
