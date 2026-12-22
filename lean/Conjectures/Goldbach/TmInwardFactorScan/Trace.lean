import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Goldbach.TmInwardFactorScan.Rewind
open Finset
namespace Inward

variable {T : Table} {r w : Bool} {b : ℤ} {f : Tape} {n j : ℕ}

lemma pass (L : Rules T r w) (S : Scan T r) (b : ℤ) (f : Tape) (hn : 4 ≤ n)
    (R : Ready n j) : Leg T (Good b n) (fee n j) (beginAt r w b f n j) (cp w b f n j) := by
  obtain ⟨v,v0,ve,vh⟩ := S (common w b f n j) (startAt b n j) j (ini n j) (dist n j)
    R.1.1 R.2.1
  rw [scanEnd r w b f hn R] at ve
  have a : Leg T (Good b n) (steps j (ini n j) 0 (dist n j)) (beginAt r w b f n j)
      (8,edge b n j+1,tailTape r w b f n j) := by
    refine ⟨v,v0,ve,fun i hi => ?_⟩
    obtain ⟨⟨ht,g⟩,lo,up⟩ := vh i hi
    have lb := (fields hn b R).1
    have eh := (fields hn b R).2.2.2.2.2
    have F : startAt b n j + 2 + (dist n j:ℤ) = edge b n j+1 := by
      unfold startAt;omega
    exact ⟨ht,g,by omega,by omega⟩
  unfold fee;rw [add_assoc]
  exact a.trans (rewind L b f hn R)

def Run (T : Table) (b : ℤ) (n : ℕ) (c : ℕ) (v : ℕ → Z) :=
  ∀ i < c, (i=0 ∨ tick T (v i) = some (v (i+1)) ∧ Guard (v i)) ∧
    tick T (v i) = some (v (i+1)) ∧ b ≤ (v i).2.1 ∧ (v i).2.1 ≤ b+n+1

lemma append {v : ℕ → Z} {p q : ℕ} {y : Z} (A : Run T b n p v)
    (B : Leg T (Good b n) q (v p) y) :
    ∃ u : ℕ → Z, (∀ i ≤ p, u i = v i) ∧ u (p+q) = y ∧ Run T b n (p+q) u := by
  obtain ⟨w,hw,hy,F⟩ := B
  let u := fun i => if i ≤ p then v i else w (i-p)
  have l (i : ℕ) (hi : i ≤ p) : u i = v i := ite_eq_left hi
  have h (i : ℕ) : u (p+i) = w i := by
    by_cases hi : i=0
    · subst i;simpa [hw] using (l p le_rfl)
    · simp [u,show ¬ p+i ≤ p by omega]
  refine ⟨u,l,(h q).trans hy,?_⟩
  intro i hi
  by_cases c : i < p
  · rw [l _ c.le,l _ c];exact A i c
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt c)
  rw [h,Nat.add_assoc,h]
  obtain ⟨a,g,lb,ub⟩ := F k (by omega)
  exact ⟨Or.inr ⟨a,g⟩,a,lb,ub⟩

lemma time_next (n : ℕ) (hj : 2 ≤ j) :
    time n (j+1) = time n j + (4+fee n (j+1)) := by
  unfold time
  rw [sum_Ico_succ_top hj]
  omega

lemma later (n : ℕ) {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ j) :
    time n i ≤ time n j := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => rw [time_next _ (by omega)];omega

end Inward
