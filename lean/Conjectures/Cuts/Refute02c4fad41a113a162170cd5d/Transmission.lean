import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Sector

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Design
variable (G : Design) {i k j v : ℕ} {s : Bool}

theorem train (hi : i % G.D=qSize*v) (hk : k % 32=(i+4) % 32) (s : Bool) (n : ℕ) :
    ∃ w, Band G.board.t s k (pending G.D i) w (G.board.emit i (copies n (sector 7)))
        (pending G.D (i+n*qSize)) ∧
      Chain G.D k w [] ∧ w.length = n*(qSize+G.extra) := by
  induction n generalizing i k v with
  | zero => rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul];exact ⟨[],.nil _ _,.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,hc,hl,_⟩ := G.sector_run (j:=0) (s:=s) hi (.inr rfl) hk (by simp) (by simp)
    obtain ⟨v',hv'⟩ := G.next_sector hi
    obtain ⟨b,hb,hd,hl'⟩ := ih (k:=k+a.length) hv' (by have := G.gain32;omega)
    refine ⟨a++b,?_,Chain.join (l:=[]) hc hd,?_⟩
    · rw [copies.succ,Board.emit_add,sector_length (by decide),Nat.succ_mul n,
        show i+(n*qSize+qSize)=i+qSize+n*qSize by omega]
      exact ha.append hb
    · rw [List.length_append,hl,hl',Nat.succ_mul n, Nat.add_comm]

theorem new_clock (h : agreeClock G.D i k j) :
    agreeClock G.D (i+packSize) (k+4100*(qSize+G.extra)) ((j+1) % G.L.p) := by
  have he : qSize*(j+1) ≡ qSize*((j+1) % G.L.p) [MOD G.D] := by
    unfold Nat.ModEq D
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  have hf : 4100*(qSize+G.extra) ≡ packSize+qSize [MOD G.D] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by unfold packSize extra qSize;omega :
        packSize+qSize ≤ 4100*(qSize+G.extra))).mpr
    rw [show 4100*(qSize+G.extra)-(packSize+qSize) = (4100*4096)*(G.t-1) by
      unfold extra packSize qSize;omega]
    exact dvd_mul_of_dvd_right G.period _
  exact (Nat.ModEq.add h hf).trans (by
    rw [show i+4+qSize*j+(packSize+qSize)=i+packSize+4+qSize*(j+1) by rw [Nat.mul_succ];omega]
    exact Nat.ModEq.add_left _ he)

theorem packet (hi : i % G.D=qSize*v) (hk : agreeClock G.D i k j)
    (hs : s=true → [v]≠[G.L.target]) : ∃ w, Turn G.board G.L s i k j pulse [v] w := by
  have h32 := clock32 G.aligned hk
  obtain ⟨a,ha,hc,hl,cut⟩ := G.sector_run (s:=s) hi (.inl rfl) h32 (fun _ => hk)
    (by intro e _ hv;exact hs e (by rw [hv]))
  obtain ⟨v',hv'⟩ := G.next_sector hi
  obtain ⟨b,hb,hd,hl'⟩ := G.train (k:=k+a.length) hv' (by have := G.gain32;omega) s 4099
  have hlen : (a++b).length = 4100*(qSize+G.extra) := by rw [List.length_append,hl,hl'];omega
  refine ⟨a++b,⟨?_,hc.join hd,?_,?_,?_⟩⟩
  · rw [pulse_length,pulse,Board.emit_add,sector_length (by decide),
      show i+packSize = i+qSize+4099*qSize by unfold packSize qSize;omega]
    exact ha.append hb
  · rw [pulse_length,hlen,packSize,qSize];omega
  · rw [pulse_length,hlen];exact G.new_clock hk
  · intro e
    rw [pulse,Board.emit_add,sector_length (by decide),List.length_append]
    exact (cut rfl (List.cons.inj e).1).append hb

theorem relay : Relay G.board G.L := by
  intro i k j a l s hc he hs
  cases hc with
  | blank => exact G.board.one_blank s he
  | dummy hi => exact G.board.one_dummy s hi he (G.dummy hi)
  | packet hi => exact G.packet hi he hs

theorem correct (h : ∀ v ∈ G.seed, v < G.L.p) :
    solves G.board.sheet.tiles ↔ G.L.Reaches 0 G.seed :=
  G.board.correct G.relay (G.startup h)

end ThreePCP.Design
