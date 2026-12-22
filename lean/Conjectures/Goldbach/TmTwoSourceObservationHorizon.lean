import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 1500000 in

theorem Conjectures.Goldbach.TmTwoSourceObservationHorizon : (by
  exact
    ∀ m n : ℕ, 0 < m → 0 < n →
      let overlap := fun (A : Fin m → Bool → Fin m → Prop) (B : Fin n → Bool → Fin n → Prop)
          (t : ℕ) =>
        ∃ (u : ℕ → Fin m) (v : ℕ → Fin n) (w : ℕ → Bool),
          ∀ i, i < t → A (u i) (w i) (u (i+1)) ∧ B (v i) (w i) (v (i+1))
      let forever := fun (A : Fin m → Bool → Fin m → Prop) (B : Fin n → Bool → Fin n → Prop) =>
        ∃ (u : ℕ → Fin m) (v : ℕ → Fin n) (w : ℕ → Bool),
          ∀ i, A (u i) (w i) (u (i+1)) ∧ B (v i) (w i) (v (i+1))
      (∀ A B, (overlap A B (m*n) ↔ forever A B)) ∧
      (∃ A B, overlap A B (m*n-1) ∧ ¬ forever A B)) := by
  intro m n hm hn overlap forever
  constructor
  · intro A B
    constructor
    · rintro ⟨u,v,w,h⟩
      let f (i : Fin (m*n+1)) := (u i.val,v i.val)
      obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have rep : ∃ a b : ℕ, a < b ∧ b ≤ m*n ∧ u b = u a ∧ v b = v a := by
        obtain ⟨e,g⟩ := Prod.mk.inj eq
        rcases lt_or_gt_of_ne hij with lt|gt
        · exact ⟨i.val,j.val,lt,by omega,e.symm,g.symm⟩
        · exact ⟨j.val,i.val,gt,by omega,e,g⟩
      obtain ⟨a,b,ab,bn,e,g⟩ := rep
      let l := b-a
      let z (t : ℕ) := a+t % l
      refine ⟨fun t => u (z t),fun t => v (z t),fun t => w (z t),?_⟩
      intro t
      have lm := Nat.mod_lt t (show 0 < l by omega)
      have r := h (z t) (by unfold z;omega)
      change A (u (z t)) (w (z t)) (u (z (t+1))) ∧ B (v (z t)) (w (z t)) (v (z (t+1)))
      by_cases hl : t % l + 1 < l
      · have ez : z (t+1) = z t + 1 := by
          unfold z
          rw [← Nat.mod_add_mod t l 1,Nat.mod_eq_of_lt hl,Nat.add_assoc]
        rw [ez]
        exact r
      · have ez : z (t+1)=a := by
          unfold z
          rw [← Nat.mod_add_mod t l 1,show t % l + 1=l by omega,Nat.mod_self,Nat.add_zero]
        rw [ez,← e,← g,← show z t + 1=b by unfold z;omega]
        exact r
    · rintro ⟨u,v,w,h⟩
      exact ⟨u,v,w,fun i _ => h i⟩
  · let A (p : Fin m) (b : Bool) (q : Fin m) :=
      if b then p.val+1=m ∧ q.val=0 else q.val=p.val+1
    let B (p : Fin n) (b : Bool) (q : Fin n) :=
      if b then q.val=p.val+1 else q.val=p.val
    refine ⟨A,B,?_,?_⟩
    · refine ⟨fun i => ⟨i % m,Nat.mod_lt _ hm⟩,fun i => ⟨(i/m) % n,Nat.mod_lt _ hn⟩,
        fun i => decide (i % m+1=m),?_⟩
      intro i hi
      have hi0 := (Nat.div_lt_iff_lt_mul hm).mpr (show i < n*m by rw [Nat.mul_comm];omega)
      have hi1 := (Nat.div_lt_iff_lt_mul hm).mpr (show i+1 < n*m by rw [Nat.mul_comm];omega)
      have e := Nat.mod_add_div i m
      have g := Nat.mod_add_div (i+1) m
      have lm := Nat.mod_lt i hm
      dsimp only [A,B]
      rw [Nat.mod_eq_of_lt hi0,Nat.mod_eq_of_lt hi1,← Nat.mod_add_mod i m 1]
      by_cases c : i % m+1=m
      · rw [← Nat.mod_add_mod i m 1,c,Nat.mod_self] at g
        rw [c,Nat.mod_self]
        simp only [decide_true,ite_true,and_self,eq_self_iff_true,true_and]
        exact Nat.eq_of_mul_eq_mul_left hm (by rw [Nat.mul_add,Nat.mul_one];omega)
      · have x : i % m+1<m := by omega
        rw [← Nat.mod_add_mod i m 1,Nat.mod_eq_of_lt x] at g
        rw [Nat.mod_eq_of_lt x]
        simp only [decide_eq_false c,Bool.false_eq_true,ite_false,true_and,eq_self_iff_true,true_and]
        exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    · rintro ⟨u,v,w,h⟩
      have lb (i : ℕ) : i ≤ (u i).val + m*(v i).val := by
        induction i with
        | zero => omega
        | succ i ih =>
          obtain ⟨a,b⟩ := h i
          cases e : w i <;> simp [A,B,e] at a b <;> rw [b] <;> first | omega | rw [Nat.mul_add,Nat.mul_one];omega
      have up := Nat.mul_le_mul_left m (show (v (m*n)).val+1 ≤ n from (v (m*n)).isLt)
      rw [Nat.mul_add,Nat.mul_one] at up
      have := lb (m*n)
      omega
