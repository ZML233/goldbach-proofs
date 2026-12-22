import Conjectures.Goldbach.TmJointReadonlyProbeEntries.Trace

namespace EntryRead

theorem move {k : ℕ} {M : Machine k} {s t : Fin k} {x y : ℤ} {g : ℤ → Bool} {d : Bool}
    (a : read M s (g x) = some (g x,d,t)) (h : x + (if d then 1 else -1) = y) :
    step M (s,x,g) = some (t,y,g) := by
  have e : (fun i => if i = x then g x else g i) = g := by
    funext i; split <;> simp [*]
  dsimp only [step]; rw [a]; simp only [Option.map_some,h,e]

set_option maxHeartbeats 1200000 in
theorem upper {n k R : ℕ} {r : Fin n → ℕ}
    (hi : ∀ i, 1 ≤ r i ∧ r i ≤ R) (hm : ∃ i, r i = R)
    (h : (List.ofFn r).sum + 2*R + 1 ≤ k) : Shared r k := by
  classical
  obtain ⟨m,em⟩ := hm
  have hR : 0 < R := em ▸ (hi m).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Code r R) ≤ Fintype.card (Fin k) by rw [card,Fintype.card_fin]; exact h)
  let B := fun (b : Bool) (j : ℕ) =>
    if b then e (.inr (.inr ⟨min j (R-1),by omega⟩))
    else e (.inr (.inl ⟨min j R,by omega⟩))
  let F := fun i (j : ℕ) =>
    if h : j < r i then e (.inl ⟨i,⟨j,h⟩⟩) else B false (r i)
  let op : Code r R → Bool → Option (Move k) := Sum.elim
    (fun p v => some (v,true,F p.1 (p.2.val+1)))
    (Sum.elim
      (fun j v => if j.val = 0 then none else some (v,false,B v (j.val-1)))
      (fun j v => if j.val = 0 then none else some (v,false,B true (j.val-1))))
  let M : Machine k := Function.extend e (fun c => (op c false,op c true)) (fun _ => (none,none))
  have rule (c : Code r R) (v : Bool) : read M (e c) v = op c v := by
    unfold read M
    rw [e.injective.extend_apply]
    cases v <;> rfl
  have go (i j) (v) (hj : j < r i) :
      read M (F i j) v = some (v,true,F i (j+1)) := by
    rw [show F i j = e (.inl ⟨i,⟨j,hj⟩⟩) from dif_pos hj,rule]; rfl
  have turn (j : ℕ) (v) (hj : 0 < j) (hh : j ≤ R) :
      read M (B false j) v = some (v,false,B v (j-1)) := by
    simp only [B, if_neg Bool.false_ne_true, if_pos (Eq.refl true)]
    rw [rule]
    simp only [op,Sum.elim_inr,Sum.elim_inl,min_eq_left hh,if_neg hj.ne']
    <;> rfl
  have back (b) (j : ℕ) (hj : 0 < j) (hh : j < R) :
      read M (B b j) false = some (false,false,B b (j-1)) := by
    cases b
    · exact turn _ _ hj hh.le
    · simp only [B, if_neg Bool.false_ne_true, if_pos (Eq.refl true)]
      rw [rule]
      simp only [op,Sum.elim_inr,min_eq_left (show j ≤ R-1 by omega),if_neg hj.ne']
      <;> rfl
  have stop (b) : read M (B b 0) false = none := by
    cases b <;> simp only [B, if_neg Bool.false_ne_true, if_pos (Eq.refl true)] <;>
      rw [rule] <;> simp [op]
  refine ⟨M,fun i => F i 0,fun b => B b 0,?_,?_⟩
  · intro b c eq
    cases b <;> cases c <;> first | rfl | have u := e.injective eq; simp at u
  intro i b
  obtain ⟨lo,up⟩ := hi i
  let z := fun t : ℕ =>
    if t ≤ r i then (F i t,(t : ℤ),f (r i) b)
    else (B b (2*r i-t),(↑(2*r i-t : ℕ) : ℤ),f (r i) b)
  have endz : z (2*r i) = (B b 0,0,f (r i) b) := by simp [z,show ¬2*r i ≤ r i by omega]
  refine ⟨z,⟨?_,?_⟩,by simp [z],endz,?_⟩
  · intro t ht
    rcases lt_trichotomy t (r i) with lt|eq|gt
    · unfold z
      rw [if_pos lt.le,if_pos (show t+1 ≤ r i by omega)]
      exact move (d := true) (go i t _ lt) (by simp)
    · subst t
      unfold z
      rw [if_pos le_rfl,if_neg (by omega),show 2*r i-(r i+1) = r i-1 by omega]
      have eq : F i (r i) = B false (r i) := dif_neg (by omega)
      apply move (d := false)
      · rw [eq,show f (r i) b (r i) = b by simp [f],turn _ _ lo up]
      · simp only [Bool.false_eq_true,ite_false]; omega
    · unfold z
      rw [if_neg gt.not_ge,if_neg (by omega)]
      apply move (d := false)
      · have v : f (r i) b (↑(2*r i-t : ℕ)) = false := if_neg (by omega)
        rw [v,back b _ (by omega) (by omega),show 2*r i-t-1 = 2*r i-(t+1) by omega]
      · simp only [Bool.false_eq_true,ite_false]; omega
  · rw [endz]
    dsimp only [step]
    rw [show f (r i) b 0 = false from if_neg (by omega),stop]; rfl
  · intro t _; unfold z; split <;> rfl

end EntryRead
