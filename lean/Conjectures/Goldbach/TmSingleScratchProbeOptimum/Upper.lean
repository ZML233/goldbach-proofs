import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Tape

namespace Scratch

set_option maxHeartbeats 950000 in
theorem upper {r k : ℕ} (hr : 5 ≤ r) (h : r+5 ≤ k) : Single r k := by
  classical
  let C := Fin (r+1) ⊕ Bool ⊕ Bool
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin k) by simp [C]; omega)
  let F := fun i => e (.inl ⟨min i r,by omega⟩)
  let B := fun b => e (.inr (.inl b))
  let A := fun b => e (.inr (.inr b))
  let G := fun b (i : ℕ) => if i = 0 then A b else B b
  let op : C → Bool → Option (Move k) := Sum.elim
    (fun i v => if i.val < r then some (decide (i.val = 1),true,F (i.val+1))
      else some (v,false,B v))
    (Sum.elim (fun b v => some (false,false,if v then A b else B b)) (fun _ _ => none))
  let M : Machine k := Function.extend e (fun c => (op c false,op c true)) (fun _ => (none,none))
  have rule (c : C) (v : Bool) : read M (e c) v = op c v := by
    unfold read M
    rw [e.injective.extend_apply]
    cases v <;> rfl
  have go (i : ℕ) (v : Bool) (hi : i < r) :
      read M (F i) v = some (decide (i = 1),true,F (i+1)) := by
    change read M (e (.inl ⟨min i r,by omega⟩)) v = _
    rw [rule]
    simp only [op,Sum.elim_inl,min_eq_left hi.le,if_pos hi]
  have turn (b) : read M (F r) b = some (b,false,G b (r-1)) := by
    unfold F
    rw [rule]
    simp [op,G,show r-1 ≠ 0 by omega]
  have back (b) (i : ℕ) (hi : 0 < i) :
      read M (G b i) (decide (i = 1)) = some (false,false,G b (i-1)) := by
    rw [show G b i = B b from if_neg hi.ne']
    unfold B; rw [rule]
    simp only [op,Sum.elim_inr,Sum.elim_inl,decide_eq_true_eq,G]
    split_ifs <;> first | rfl | omega
  have stop (b) : read M (A b) false = none := by
    unfold A; rw [rule]; rfl
  refine ⟨M,F 0,A,?_,?_⟩
  · intro b c eq
    exact Sum.inr.inj (Sum.inr.inj (e.injective eq))
  intro b
  let z := fun t : ℕ =>
    if t ≤ r then (F t,(t : ℤ),tape r b t)
    else (G b (2*r-t),(↑(2*r-t : ℕ) : ℤ),tape r b t)
  have endz : z (2*r) = (A b,0,f r b) := by
    have a : tape r b (2*r) = f r b := by funext i; simp [tape]
    simp [z,show ¬2*r ≤ r by omega,a,G]
  have st : tape r b 0 = f r b := by funext i; simp [tape]
  refine ⟨z,1,⟨?_,?_⟩,by simp [z,st],endz,?_⟩
  · intro t ht
    rcases lt_trichotomy t r with lt|eq|gt
    · unfold z
      rw [if_pos lt.le,if_pos (show t+1 ≤ r by omega)]
      exact step_rule (go _ _ lt) (by simp) (tape_out hr lt)
    · subst t
      unfold z
      rw [if_pos le_rfl,if_neg (by omega),show 2*r-(r+1) = r-1 by omega]
      have val : tape r b r r = b := by unfold tape f; split_ifs <;> first | omega | rfl
      apply step_rule (w := b) (d := false)
      · rw [val,turn]
      · simp only [Bool.false_eq_true,ite_false]; omega
      · exact tape_turn hr
    · unfold z
      rw [if_neg gt.not_ge,if_neg (by omega)]
      have val : tape r b t (↑(2*r-t : ℕ)) = decide (2*r-t = 1) := by
        unfold tape f
        by_cases v : 2*r-t = 1
        · rw [decide_eq_true v]; split_ifs <;> first | omega | rfl
        · rw [decide_eq_false v]; split_ifs <;> first | omega | rfl
      apply step_rule (w := false) (d := false)
      · rw [val,back b _ (by omega),show 2*r-t-1 = 2*r-(t+1) by omega]
      · simp only [Bool.false_eq_true,ite_false]; omega
      · exact tape_back hr gt ht
  · rw [endz]
    dsimp only [step]
    have val : f r b 0 = false := if_neg (by omega)
    rw [val,stop]; rfl
  · intro t _ i hi
    unfold z; split <;> simp [tape,hi]

end Scratch
