import Conjectures.Goldbach.TmCopyReturnControlCoalescence.Tape

namespace CopyBack

set_option maxHeartbeats 1000000 in
theorem upper {r l : ℕ} (hp : 1 ≤ l) (hl : l < r) : Copy r l (r+4) (2*r-l+1) := by
  let F := fun i : ℕ => (⟨min i r,by omega⟩ : Fin (r+4))
  let B := fun b : Bool => (⟨if b then r+2 else r+1,by split <;> omega⟩ : Fin (r+4))
  let s : Fin (r+4) := ⟨r+3,by omega⟩
  let C := fun b (j : ℕ) => if j < l then s else B b
  let op := fun (i : Fin (r+4)) (v : Bool) =>
    if i.val < r then some (decide (0 < i.val ∧ i.val ≠ l),true,F (i.val+1))
    else if i.val = r then some (v,false,B v)
    else if v then some (false,false,i)
    else if i.val = r+3 then none else some (decide (i.val = r+2),false,s)
  let M : Machine (r+4) := fun i => (op i false,op i true)
  have rule (i v) : read M i v = op i v := by cases v <;> rfl
  have go (i) (v) (hi : i < r) :
      read M (F i) v = some (decide (0 < i ∧ i ≠ l),true,F (i+1)) := by
    rw [rule]
    have h : (F i).val = i := min_eq_left hi.le
    unfold op; rw [h,if_pos hi]
  have turn (b) : read M (F r) b = some (b,false,C b (r-1)) := by
    rw [rule]
    have h : (F r).val = r := min_eq_left le_rfl
    unfold op C; rw [h,if_neg (by omega),if_pos rfl,if_neg (by omega)]
  have back (b) (j : ℕ) (hj : 0 < j) :
      read M (C b j) (decide (j ≠ l)) =
      some (if j = l then b else false,false,C b (j-1)) := by
    rw [rule]
    rcases lt_trichotomy j l with lt|eq|gt
    · rw [decide_eq_true lt.ne,if_neg lt.ne]
      unfold C
      rw [if_pos lt,if_pos (by omega)]
      unfold op
      rw [if_neg (show ¬s.val < r by simp [s] <;> omega),if_neg (show s.val ≠ r by simp [s] <;> omega)]
      rfl
    · subst j
      rw [decide_eq_false (not_not.mpr rfl),if_pos rfl]
      unfold C; rw [if_neg (by omega),if_pos (by omega)]
      have lt : ¬(B b).val < r := by cases b <;> simp [B] <;> omega
      have ne : (B b).val ≠ r := by cases b <;> simp [B] <;> omega
      have ns : (B b).val ≠ r+3 := by cases b <;> simp [B] <;> omega
      unfold op; rw [if_neg lt,if_neg ne,if_neg Bool.false_ne_true,if_neg ns]
      cases b <;> simp [B]
    · rw [decide_eq_true gt.ne',if_neg gt.ne']
      unfold C; rw [if_neg (by omega),if_neg (by omega)]
      have lt : ¬(B b).val < r := by cases b <;> simp [B] <;> omega
      have ne : (B b).val ≠ r := by cases b <;> simp [B] <;> omega
      unfold op; rw [if_neg lt,if_neg ne]; rfl
  have stop : read M s false = none := by
    rw [rule]
    unfold op; rw [if_neg (show ¬s.val < r by unfold s; dsimp; omega),
      if_neg (show s.val ≠ r by unfold s; dsimp; omega),if_neg Bool.false_ne_true,if_pos rfl]
  let z := fun b (t : ℕ) =>
    if t ≤ r then (F t,(t : ℤ),tape r l b t)
    else (C b (2*r-t),(↑(2*r-t : ℕ) : ℤ),tape r l b t)
  refine ⟨M,F 0,s,z,?_,?_⟩
  · intro b
    have endz : z b (2*r) = (s,0,g r l b) := by
      simp [z,show ¬2*r ≤ r by omega,tape_end hp hl,C,show l ≠ 0 by omega]
    refine ⟨⟨?_,?_⟩,by simp [z,tape_start hl],endz⟩
    · intro t ht
      rcases lt_trichotomy t r with lt|eq|gt
      · unfold z
        rw [if_pos lt.le,if_pos (show t+1 ≤ r by omega)]
        exact step_rule (go _ _ lt) (by simp) (tape_out hl lt)
      · subst t
        unfold z
        rw [if_pos le_rfl,if_neg (by omega),show 2*r-(r+1) = r-1 by omega]
        have val : tape r l b r r = b := by simp [tape,f,show r ≠ l by omega]
        apply step_rule (w := b) (d := false)
        · rw [val,turn]
        · simp only [Bool.false_eq_true,ite_false]; omega
        · exact tape_turn hl
      · unfold z
        rw [if_neg gt.not_ge,if_neg (by omega)]
        have val : tape r l b t (↑(2*r-t : ℕ)) = decide (2*r-t ≠ l) := by
          by_cases h : 2*r-t = l
          · rw [decide_eq_false (not_not.mpr h)]
            unfold tape; split_ifs <;> first | omega | rfl
          · rw [decide_eq_true h]
            unfold tape; split_ifs <;> first | omega | rfl
        apply step_rule (w := if 2*r-t = l then b else false) (d := false)
        · rw [val,back b _ (by omega),show 2*r-t-1 = 2*r-(t+1) by omega]
        · simp only [Bool.false_eq_true,ite_false]; omega
        · exact tape_back hl gt ht
    · rw [endz]
      dsimp only [step]
      have val : g r l b 0 = false := by unfold g f; split_ifs <;> first | rfl | omega
      rw [val,stop]; rfl
  · intro t ht tt
    simp [z,show ¬t ≤ r by omega,C,show 2*r-t < l by omega]

end CopyBack
