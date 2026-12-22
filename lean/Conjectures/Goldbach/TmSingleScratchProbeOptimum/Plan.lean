import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Trace

namespace Scratch

structure Plan (r k : ℕ) where
  M : Machine k
  F : ℕ → Fin k
  Y : Bool → ℕ → Fin k
  mark : ℕ → Bool
  scratch : ∃ x : ℤ, ∀ j : ℕ, j < r → (j : ℤ) ≠ x → mark j = false
  final : Y false 0 ≠ Y true 0
  halt : ∀ b, read M (Y b 0) false = none
  go : ∀ i, i < r → ∃ w, read M (F i) false = some (w,true,F (i+1))
  turn : ∀ b, read M (F r) b = some (b,false,Y b (r-1))
  back : ∀ b j, 0 < j → j < r → read M (Y b j) (mark j) = some (false,false,Y b (j-1))

set_option maxHeartbeats 1700000 in
theorem extract {r k : ℕ} (hr : 5 ≤ r) (hp : Single r k) : Nonempty (Plan r k) := by
  obtain ⟨M,q,a,ha,H⟩ := hp
  choose z x hz h0 he hs using H
  have h (b t) := (hz b).1 t
  have pos := reach M q a ha z h h0 he
  have sync (t : ℕ) (ht : t ≤ r) :
      (z false t).1 = (z true t).1 ∧ (z false t).2.1 = (z true t).2.1 ∧
      ∀ i, i ≠ (r : ℤ) → (z false t).2.2 i = (z true t).2.2 i := by
    induction t with
    | zero =>
      rw [h0,h0]
      exact ⟨rfl,rfl,fun i hne => by simp [f,hne]⟩
    | succ t ih =>
      obtain ⟨a,d,F⟩ := ih (by omega)
      have ne : (z false t).2.1 ≠ (r : ℤ) := by
        rw [pos false t (by omega),if_pos (by omega)]; omega
      have g := F (z false t).2.1 ne
      have e := h false t (by omega)
      have j := h true t (by omega)
      unfold step at e j
      rw [g,a,d] at e
      cases hr : read M (z true t).1 ((z true t).2.2 (z true t).2.1) with
      | none => rw [hr] at e; contradiction
      | some p =>
        rcases p with ⟨v,l,p⟩
        rw [hr] at e j
        rw [← Option.some.inj e,← Option.some.inj j]
        exact ⟨rfl,rfl,fun i hne => by simp [F i hne]⟩
  let F := fun i => (z false i).1
  let Y := fun b j => (z b (2*r-j)).1
  let mark := fun j : ℕ => (z false r).2.2 j
  have prior (b t) (ht : t ≤ r) (i : ℤ) (hi : (t : ℤ) ≤ i) :
      (z b t).2.2 i = f r b i := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      obtain ⟨_,_,_,_,_,hw⟩ := action (h b t (by omega))
      rw [hw,ih (by omega) (by omega)]
      rw [pos b t (by omega),if_pos (by omega)]; omega
  have ret (b j) (hj : 0 < j) (hu : j ≤ r) :
      read M (Y b j) ((z b r).2.2 j) = some (f r b j,false,Y b (j-1)) := by
    let T := 2*r-j
    have before (t) (ht : r ≤ t) (hy : t ≤ T) : (z b t).2.2 j = (z b r).2.2 j := by
      induction t,ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        obtain ⟨_,_,_,_,_,hw⟩ := action (h b t (by omega))
        rw [hw,ih (by omega)]
        rw [pos b t (by omega)]; split <;> omega
    have after (t) (ht : t ≤ 2*r) (hy : T < t) : (z b t).2.2 j = f r b j := by
      induction ht using Nat.decreasingInduction with
      | self => simp [he]
      | of_succ t ht ih =>
        obtain ⟨_,_,_,_,_,hw⟩ := action (h b t ht)
        rw [← hw,ih (by omega)]
        rw [pos b t (by omega)]; split <;> omega
    obtain ⟨w,d,eq,mv,hw,_⟩ := action (h b T (by omega))
    have xv : (z b T).2.1 = j := by rw [pos b T (by omega)]; split <;> omega
    rw [xv,after _ (by omega) (by omega)] at hw
    rw [xv,pos b (T+1) (by omega)] at mv
    have hd : d = false := by cases d <;> simp at mv ⊢ <;> split_ifs at mv <;> omega
    rw [xv,before T (by omega) le_rfl,← hw,hd,show T+1 = 2*r-(j-1) by omega] at eq
    exact eq
  refine ⟨⟨M,F,Y,mark,⟨x false,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · intro j hj hj'
    unfold mark; rw [hs false r (by omega) j hj']; simp [f]
  · unfold Y; rw [Nat.sub_zero,he,he]; exact fun e => Bool.false_ne_true (ha e)
  · intro b
    have e := (hz b).2
    unfold step at e
    rw [he] at e
    unfold Y
    rw [Nat.sub_zero,he]
    simpa [f,show (0 : ℤ) ≠ r by omega] using e
  · intro i hi
    obtain ⟨w,d,eq,mv,_,_⟩ := action (h false i (by omega))
    rw [pos false i (by omega),if_pos hi.le,prior _ _ hi.le _ le_rfl] at eq
    rw [pos false i (by omega),pos false (i+1) (by omega)] at mv
    have hd : d = true := by cases d <;> simp at mv ⊢ <;> split_ifs at mv <;> omega
    subst d
    exact ⟨w,by simpa [f,F] using eq⟩
  · intro b
    have e := ret b r (by omega) le_rfl
    rw [prior _ _ le_rfl _ le_rfl] at e
    have eq : Y b r = F r := by
      unfold F Y; rw [show 2*r-r = r by omega]
      cases b; rfl; exact (sync r le_rfl).1.symm
    rw [eq] at e; simpa [f] using e
  · intro b j hj hu
    have e := ret b j hj hu.le
    have ee : (z b r).2.2 j = mark j := by
      cases b; rfl; exact ((sync r le_rfl).2.2 j (by omega)).symm
    rw [ee] at e
    simpa [f,hu.ne] using e

end Scratch
