import Conjectures.Goldbach.TmInwardFactorScan.Params
open Finset
namespace Inward

variable {T : Table} {r w : Bool} {b : ℤ} {f : Tape} {n j : ℕ}

lemma same (f : Tape) (i : ℤ) (a : Bool) (h : f i = a) : mark f i a = f := by
  funext l
  by_cases hl : l = i
  · subst l; simp [mark,h]
  · simp [mark,hl]

lemma points (b : ℤ) (R : Ready n j) :
    b ≤ startAt b n j-j-1 ∧ startAt b n j+1 ≤ edge b n j ∧ edge b n j ≤ b+n := by
  have N := R.2.2.1
  have J := R.1.1
  unfold startAt edge; omega

set_option maxHeartbeats 2500000 in
lemma entry (L : Rules T r w) (b : ℤ) (f g : Tape) (R : Ready n j)
    (eq : ∀ i, g i = if b ≤ i ∧ i ≤ b+n+1 then
      if edge b n j+1 < i then w else
      decide (i ≤ edge b n j ∧ i ≠ startAt b n j-j-1 ∧
        (i < startAt b n j-↑(ini n j) ∨ startAt b n j ≤ i))
      else f i) :
    Leg T (Good b n) 2 (3,startAt b n j,g) (beginAt r w b f n j) := by
  obtain ⟨a,c,d⟩ := points b R
  let t := startAt b n j
  have ht : t=startAt b n j := rfl
  have X : g t = true := by
    rw [eq,ite_eq_left (by omega),ite_eq_right (by omega)]; exact decide_eq_true (by omega)
  have Y : mark g t (!r) (t+1) = true := by
    rw [mark,ite_eq_right (by omega),eq,ite_eq_left (by omega),ite_eq_right (by omega)]
    exact decide_eq_true (by omega)
  have A := single (P := Good b n) L.h3 X (by simp [Good,Guard,X];omega)
  have B := single (P := Good b n) L.h4 Y (by simp [Good,Guard,Y];omega)
  have E : beginAt r w b f n j =
      (8,t+1+1,mark (mark g t (!r)) (t+1) r) := by
    have H := R.2.1
    have U : t+2+↑(dist n j)=edge b n j+1 := by unfold t startAt;omega
    have V : startAt b n j+2+↑(dist n j)=edge b n j+1 := U
    simp only [beginAt,cut,Nat.cast_zero,add_zero,Nat.div_eq_of_lt H,Nat.mod_eq_of_lt H,V]
    rw [show startAt b n j+2=t+1+1 by omega]
    congr 2
    funext i
    simp only [common,band,mark]
    rw [eq i]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp;omega)
  rw [E]
  exact A.trans B

def raw (b : ℤ) (f : Tape) (n : ℕ) := band b f n (fun i => decide (i ≤ b+n))
def boot (b : ℤ) (f : Tape) (n : ℕ) : Z := (9,b+1,mark (raw b f n) b false)
lemma init (L : Rules T r w) (b : ℤ) (f : Tape) (hn : 4 ≤ n) :
    tick T (14,b,raw b f n) = some (boot b f n) ∧
    Leg T (Good b n) 4 (boot b f n) (beginAt r w b f n 2) := by
  have X : raw b f n b = true := by simp [raw,band];omega
  let g := mark (raw b f n) b false
  have Y : g (b+1) = true := by
    unfold g mark raw band;rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have Z1 : g (b+1+1) = true := by
    unfold g mark raw band;rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_true (by omega)
  have A := single (P := Good b n) L.h9 Y (by simp [Good,Guard])
  have B := single (P := Good b n) L.h1 Z1 (by simp [Good,Guard];omega)
  rw [same _ _ _ Y] at A
  rw [same _ _ _ Z1] at B
  have H : startAt b n 2=b+1+1+1 := by simp [startAt,edge,dist];omega
  have C := entry L b f g (twoReady hn) (by
    intro i
    have sz : edge b n 2=b+n := by simp [edge]
    simp only [H,sz,g,mark,raw,band,ini,ite_true,tsub_self,Nat.cast_zero]
    split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp;omega))
  rw [H] at C
  exact ⟨step L.h14 X,(A.trans B).trans C⟩

end Inward
