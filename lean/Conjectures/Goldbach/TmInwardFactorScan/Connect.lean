import Conjectures.Goldbach.TmInwardFactorScan.Entry
open Finset
namespace Inward

variable {T : Table} {r w : Bool} {b : ℤ} {f : Tape} {n j : ℕ}

lemma test (L : Rules T r w) (b : ℤ) (f : Tape) (hn : 4 ≤ n)
    (R : Ready n j) (O : 0 < off n j) :
    Leg T (Good b n) 2 (cp w b f n j) (3,spot b n j+1,surf w b f n j) := by
  obtain ⟨lb,_,_,he,hu,eh⟩ := fields hn b R
  let u := spot b n j
  have B : b ≤ u-j-1 := by unfold u;omega
  have U : u=spot b n j := rfl
  have x : surf w b f n j (u-1) = false := by
    simp only [surf,band];rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    exact decide_eq_false_iff_not.mpr (by omega)
  have y : surf w b f n j u = false := by
    simp only [surf,band];rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    exact decide_eq_false_iff_not.mpr (by omega)
  have A := single (P := Good b n) L.h10 x (by simp [Good,Guard,x];omega)
  rw [same _ _ _ x,show u-1+(if true then 1 else -1 : ℤ)=u by simp] at A
  have C := single (P := Good b n) L.h9b y (by simp [Good,Guard];omega)
  rw [same _ _ _ y] at C
  exact A.trans C

lemma continueScan (L : Rules T r w) (b : ℤ) (f : Tape) (hn : 4 ≤ n)
    (R : Ready n j) (M : more n j) :
    Leg T (Good b n) 4 (cp w b f n j) (beginAt r w b f n (j+1)) := by
  obtain ⟨D,U,Q,O,_⟩ := prior M
  have A := test L b f hn R O
  have hj := M.1
  have H : startAt b n (j+1) = spot b n j+1 := by
    simp only [startAt,edge,dist,ite_eq_right (show j+1≠2 by omega),Nat.add_sub_cancel,D,spot];omega
  have I : ini n (j+1) = off n j+1 := by
    have := (eqn hn hj).2.1
    simp only [ini,ite_eq_right (show j+1≠2 by omega),Nat.add_sub_cancel,U,off];omega
  have E : edge b n (j+1) = edge b n j-1 := by unfold edge;omega
  have F := (fields hn b R).2.2.2.1
  have B : j > off n j := (eqn hn hj).2.2.2
  have C : 2 ≤ gap n j := by unfold gap;omega
  have G := entry L b f (surf w b f n j) (afterReady M) (by
    intro i
    simp only [surf,band]
    rw [H,I,E]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp;omega))
  rw [H] at G
  exact A.trans G

lemma quit (L : Rules T r w) (b : ℤ) (f : Tape) (hn : 4 ≤ n) (R : Ready n j) (E : tgt n j) :
    Leg T (Good b n) (if n.Prime then 2+gap n j else 0) (cp w b f n j) (out r w b f n j) := by
  unfold tgt at E
  unfold out
  by_cases p : n.Prime
  · rw [ite_eq_left p] at E
    rw [ite_eq_left p,ite_eq_left p]
    have A := test L b f hn R (posit hn p R.1)
    obtain ⟨lb,_,_,he,hu,eh⟩ := fields hn b R
    by_cases z : gap n j = 0
    · rw [ite_eq_left z,z,he,z,Nat.cast_zero,add_zero,add_zero]
      exact A
    · have one : gap n j = 1 := by have := E.2.2;omega
      have x : surf w b f n j (spot b n j+1) = true := by
        simp only [surf,band];rw [ite_eq_left (by omega),ite_eq_right (by omega)]
        exact decide_eq_true (by omega)
      have B := single (P := Good b n) L.h3 x (by simp [Good,Guard,x];omega)
      rw [ite_eq_right z,he,one,Nat.cast_one]
      exact A.trans B
  · rw [ite_eq_right p,ite_eq_right p]
    exact Leg.zero _ _ _

end Inward
