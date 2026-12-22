import Conjectures.Goldbach.TmCopyReturnControlCoalescence.Trace

namespace CopyBack

set_option maxHeartbeats 950000 in
theorem lower {r l k u : ℕ} (hp : 1 ≤ l) (hl : l < r) (hc : Copy r l k u) :
    2*r-l+1 ≤ u := by
  obtain ⟨M,q,s,z,hz,hu⟩ := hc
  have h (b t) := (hz b).1.1 t
  have h0 (b) := (hz b).2.1
  have he (b) := (hz b).2.2
  have pos := reach M q s hl z h h0 he
  let T := 2*r-l
  have eq : (z false r).2.2 l = (z true r).2.2 l := by
    let b := false
    let c := true
    have sync (t : ℕ) (ht : t ≤ r) :
        (z b t).1 = (z c t).1 ∧ (z b t).2.1 = (z c t).2.1 ∧
        ∀ i, i ≠ (r : ℤ) → (z b t).2.2 i = (z c t).2.2 i := by
      induction t with
      | zero =>
        rw [h0,h0]
        exact ⟨rfl,rfl,fun i hne => by simp [f,hne]⟩
      | succ t ih =>
        obtain ⟨a,d,F⟩ := ih (by omega)
        have ne : (z b t).2.1 ≠ (r : ℤ) := by
          rw [pos b t (by omega),if_pos (by omega)]; omega
        have g := F (z b t).2.1 ne
        have e := h b t (by omega)
        have j := h c t (by omega)
        unfold step at e j
        rw [g,a,d] at e
        cases hr : read M (z c t).1 ((z c t).2.2 (z c t).2.1) with
        | none => rw [hr] at e; contradiction
        | some p =>
          rcases p with ⟨v,l,p⟩
          rw [hr] at e j
          rw [← Option.some.inj e,← Option.some.inj j]
          exact ⟨rfl,rfl,fun i hne => by simp [F i hne]⟩
    exact (sync r le_rfl).2.2 _ (by omega)
  have before (b) (t : ℕ) (ht : r ≤ t) (hy : t ≤ T) :
      (z b t).2.2 l = (z b r).2.2 l := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      obtain ⟨_,_,_,_,hw⟩ := action (h b t (by omega))
      rw [hw,ih (by omega)]
      rw [pos b t (by omega)]; split <;> omega
  have after (b) (t : ℕ) (ht : t ≤ 2*r) (hy : T < t) : (z b t).2.2 l = b := by
    induction ht using Nat.decreasingInduction with
    | self => simp [he,g]
    | of_succ t ht ih =>
      obtain ⟨_,_,_,_,hw⟩ := action (h b t ht)
      rw [← hw,ih (by omega)]
      rw [pos b t (by omega)]; split <;> omega
  apply le_of_not_gt
  intro bad
  have p (b) : (z b T).2.1 = l := by rw [pos b T (by omega)]; split <;> omega
  have eq' : (z false T).2.2 l = (z true T).2.2 l := by
    rw [before false T (by omega) le_rfl,before true T (by omega) le_rfl,eq]
  have a := h false T (by omega)
  have b := h true T (by omega)
  unfold step at a b
  rw [p,eq',hu T (by omega) (by omega)] at a
  rw [p] at b
  cases e : read M (z true T).1 ((z true T).2.2 l) with
  | none => rw [e] at a; contradiction
  | some v =>
    rcases v with ⟨w,d,i⟩
    rw [e] at a b
    have y := after false (T+1) (by omega) (by omega)
    have x := after true (T+1) (by omega) (by omega)
    rw [← Option.some.inj a] at y
    rw [← Option.some.inj b] at x
    simp at x y
    simp [x] at y

end CopyBack
