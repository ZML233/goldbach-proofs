import Conjectures.Goldbach.TmInwardFactorScan.Params
open Finset
namespace Inward

variable {T : Table} {r w : Bool} {b : ℤ} {f : Tape} {n j : ℕ}

def tailTape (r w : Bool) (b : ℤ) (f : Tape) (n j : ℕ) : Tape :=
  band b f n (fun i =>
    if edge b n j+1 < i then w else if i = edge b n j+1 then false else
    if i < spot b n j then decide (i ≠ spot b n j-j-1 ∧ i < spot b n j-↑(off n j)) else
    if i=spot b n j then !r else r)

set_option maxHeartbeats 2600000 in
lemma scanEnd (r w : Bool) (b : ℤ) (f : Tape) (hn : 4 ≤ n) (R : Ready n j) :
    cut r (common w b f n j) (startAt b n j) j (ini n j) (dist n j) (dist n j) =
      (8,edge b n j+1,tailTape r w b f n j) := by
  obtain ⟨L,A,B,C,D,E⟩ := fields hn b R
  have Ho := (eqn hn R.1.1).2.2.2
  have F : startAt b n j + 2 + (dist n j:ℤ) = edge b n j+1 := by
    unfold startAt;omega
  simp only [cut,Nat.cast_zero,add_zero,← A,B,F]
  congr 2
  funext i
  simp only [common,band,tailTape]
  split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp;omega)

set_option maxHeartbeats 2400000 in
lemma rewind (L : Rules T r w) (b : ℤ) (f : Tape) (hn : 4 ≤ n) (R : Ready n j) :
    Leg T (Good b n) (gap n j+3) (8,edge b n j+1,tailTape r w b f n j) (cp w b f n j) := by
  obtain ⟨lb,_,_,he,hu,eh⟩ := fields hn b R
  let u := spot b n j
  let e := edge b n j
  let F := tailTape r w b f n j
  have el : e = edge b n j := rfl
  have ul : u = spot b n j := rfl
  have ll : b ≤ u-j-1 := by unfold u;omega
  have ep : e = u+↑(gap n j)+1 := he
  have er : e ≤ b+n := eh
  have A := single (P := Good b n) (i := e+1) (f := F) L.h8
    (by simp only [F,tailTape,band]
        split_ifs <;> first | rfl | omega)
    (by simp [Good,Guard];omega)
  rw [show e+1+(if false then 1 else -1 : ℤ)=e by simp] at A
  let F1 := mark F (e+1) w
  have B := single (P := Good b n) (i := e) (f := F1) L.h13
    (by simp only [F1,mark,F,tailTape,band]
        split_ifs <;> first | rfl | omega)
    (by simp [Good,Guard];omega)
  let F2 := mark F1 e false
  have C := left (P := Good b n) L.h0 F2 (e-1) (gap n j)
    (by intro i a c
        simp only [F2,F1,mark,F,tailTape,band]
        split_ifs <;> first | rfl | omega)
    (by intro i g a c d; simp [Good,Guard];omega)
  rw [show e-1-↑(gap n j)=u by omega,show e-1+1=e by omega] at C
  let F3 := paint F2 (u+1) e true
  have D := single (P := Good b n) (i := u) (f := F3) L.h0b
    (by simp only [F3,paint,F2,F1,mark,F,tailTape,band]
        split_ifs <;> first | rfl | omega)
    (by simp [Good,Guard];omega)
  have E : mark F3 u false = surf w b f n j := by
    funext i
    simp only [F3,paint,F2,F1,mark,F,tailTape,surf,band]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp;omega)
  rw [E] at D
  have H := ((A.trans B).trans C).trans D
  rw [show 1+1+gap n j+1=gap n j+3 by omega] at H
  exact H

end Inward
