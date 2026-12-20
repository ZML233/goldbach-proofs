import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Groups

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem Band.last_flag {t k : ℕ} {s p q : Bool} {v x : Word}
    (h : Band t s k p v x q) : v.getLast?.getD p = q := by
  induction h with
  | nil => rfl
  | @x i v w q _ _ ih => cases v <;> exact ih
  | @y i v w q p a _ _ ih => cases v <;> exact ih

theorem start_last : startWord.getLast?.getD false = false := by
  rw [startWord, copies.last (n:=382), ← List.append_assoc,List.getLast?_append]
  rfl

namespace Design
variable (G : Design)
theorem start_supply : Board.Supply G.board G.R 3 1 1 19 383 true := by
  intro u hu k hk
  let i := 19 + 32*u
  have hi : i < G.D := by have := G.wide; unfold qSize at this;unfold i; omega
  have hj : i % 32=19 := by unfold i;omega
  have ha : i/32=u := by unfold i;omega
  have hw : Writer (i % G.D) := by rw [Nat.mod_eq_of_lt hi];unfold Writer;omega
  let v := tailPage G.D G.t G.R 3 (1+u) (i+1+credit 3 (1+u)) [false] []
  have hpage : Page G.D k (slots G.t 3 (1+u)) (load G.R 3 (1+u)) [false] v [] :=
    make_page (P:=G.L.p) (j:=0) (l:=[]) rfl G.wide G.aligned G.quota3 hk.1
      (by simp) (Form.blank _ _ 1) ⟨[],rfl⟩ (by simp;have := G.big;omega) (by simp)
  have hf : G.free (i % G.D) =
      film G.t 0 (lane G.R 3 (1+u)) (lane G.R 3 (1+u+1)) v := by
    rw [Nat.mod_eq_of_lt hi,free,interior,ite_eq_right (by omega : i ≠ 0),
      ite_eq_right (by omega : i % 32 ≠ 3),ite_eq_left hj,ha]
    rfl
  have hs : (G.free (i % G.D)).length = (G.t-2)*(G.t+1) := by
    rw [hf]; exact film_len G.quota3 hpage
  refine ⟨v,0,hpage,by simp,by simp,?_⟩
  rw [G.row (.inr hw) hs,hf];rfl

theorem start_install (hseed : ∀ v ∈ G.seed, v < G.L.p) :
    Installed G.board G.R 3 0 1 true startWord G.seed (G.board.rowX 0) := by
  have he : shift G.L.p 0 G.seed = G.seed := by
    unfold shift
    exact (List.map_congr_left (g:=id) (l:=G.seed) (fun i hi => by rw [Nat.zero_add,Nat.mod_eq_of_lt (hseed i hi)];rfl)).trans (List.map_id _)
  have hp := G.seed_page
  rw [he] at hp
  refine ⟨_,1,hp,by simp,by simp,?_⟩
  rw [G.row (.inl (Nat.zero_mod _)) (by rw [Nat.zero_mod];exact G.free_size),Nat.zero_mod,
    G.free_zero];rfl

theorem startup (hseed : ∀ v ∈ G.seed, v < G.L.p) : G.board.Start G.seed := by
  have hD : 131200 ≤ G.board.D := G.wide
  have ht : G.board.t % 32 = 1 := G.board.t32
  have hq : Quota G.board.t G.R 3 := G.quota3
  have hc : credit 3 1 = 0 := rfl
  have hn (e : lane G.R 3 1 = 0) : False := by have := (hq.accounting 1).2.2 e;omega
  obtain ⟨v,x,b,eq,hx,hv,hl,hb,hd⟩ := Board.writer_turn (a:=[]) hq (lane_zero _ _).symm
    (by intro _ e;exact (hn e).elim) (G.start_install hseed)
  rw [List.nil_append] at eq
  have hvl : v.length = G.board.t := by
    have := hq.counts 0;rw [credit_zero,hc] at this;omega
  obtain ⟨y,d,ey,hy,hd',_⟩ := G.board.blanks (i:=1) (k:=1+v.length) (p:=false)
    (by decide : 0 < 18) (by rw [Nat.mod_eq_of_lt (by omega)];omega)
    (by rw [hb];exact hq.safe _) (fun _ => hd) (by simp) (by intro _ e;exact (hn (hb.symm.trans e)).elim)
  rw [hb] at hd'
  have ha : Board.Aligned 19 (1+v.length+18) 3 1 1 true := ⟨by rw [hc];omega,by decide⟩
  obtain ⟨w,z,f,ez,hz,hw,hwlen,hf⟩ := Board.groups hq
    (by rw [Nat.mod_eq_of_lt (by omega)];omega) (by unfold Writer;decide) hd' ha G.start_supply
  rw [lane_end _ (by decide : 128*3 ≤ 1+383)] at hf
  rw [credit_end (by decide : 128*3 ≤ 1+383),hc] at hwlen
  have := List.length_eq_zero_iff.mp hf
  subst f
  rw [List.append_nil] at ez
  obtain ⟨r,rfl,hr⟩ := hv
  obtain ⟨a,b',p,rfl,ha',hb'⟩ := hx.split
  have hp := ha'.last_flag
  rw [start_last] at hp
  subst p
  rw [List.length_append,← Nat.add_assoc] at hy hz hw
  have hbz := (hb'.append hy)
  rw [← black_length 18] at hw hz
  rw [Nat.add_assoc _ r.length, ← List.length_append] at hw hz
  have hready := hbz.append hz
  have hrest := (hr.join (Chain.pad _ 18)).join hw
  refine ⟨G.punched,a,b'++b,_,by rw [eq,List.append_assoc],ha',hrest,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,black_length,packSize]
    have hlarge : 256*1000000000+1 ≤ G.board.t := by change _ ≤ 256*G.R+1;have := G.big;omega
    omega
  · rw [List.length_append,List.length_append,black_length]
    rw [List.length_append,start_length] at hvl
    have htime : r.length + 18 + w.length = 4 + 384 * (G.board.t-1) := by omega
    rw [htime]
    unfold agreeClock
    rw [← Nat.add_assoc,Nat.mul_zero,Nat.add_zero]
    exact Nat.modEq_iff_dvd' (by omega) |>.mpr (by
      rw [Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_right G.board.period _ ) |>.symm
  · have hpend : pending G.board.D (1+startWord.length) = false := by
      rw [start_length]; simp [pending,Nat.mod_eq_of_lt (show 1+12274 < G.board.D by omega)]
    refine ⟨false,?_⟩
    rw [hpend,startWord,G.board.emit_add,black_length,← List.append_assoc,List.append_assoc b',ey,
      List.append_assoc b',List.append_assoc y,show 1+18=19 by decide,ez,← List.append_assoc b']
    rw [show black 18 ++ copies 383 group32 = startWord from rfl]
    exact hready

end Design
end ThreePCP
