import Conjectures.Goldbach.TmJointReadonlyProbeEntries.Trace

namespace EntryRead

set_option maxHeartbeats 1200000 in
theorem lower {n k R : ℕ} {r : Fin n → ℕ} (ir : Function.Injective r)
    (hi : ∀ i, 1 ≤ r i ∧ r i ≤ R) (hm : ∃ i, r i = R) (hp : Shared r k) :
    (List.ofFn r).sum + 2*R + 1 ≤ k := by
  obtain ⟨m,em⟩ := hm
  obtain ⟨M,q,a,ha,H⟩ := hp
  choose z hz h0 he hro using H
  have hs (i b t) := (hz i b).1 t
  have pos (i) := reach M (q i) a ha (z i) (hs i) (h0 i) (he i)
  let Y := fun i b j => (z i b (2*r i-j)).1
  have stop (i b) : (M (Y i b 0)).1 = none := by
    have e := (hz i b).2
    unfold step at e
    rw [he] at e
    unfold Y
    rw [Nat.sub_zero,he]
    have := (hi i).1
    simpa [read,f,show (0 : ℤ) ≠ r i by omega] using e
  have row (i b j) (hj : j+1 ≤ 2*r i) (hb : b = false ∨ j+1 < r i) :
      ∃ w, (M (Y i b (j+1))).1 = some (w,decide (r i < j+1),Y i b j) := by
    let t := 2*r i-(j+1)
    obtain ⟨w,d,h,e,_⟩ := action (hs i b t (by omega))
    have val : (z i b t).2.2 (z i b t).2.1 = false := by
      rw [hro i b t (by omega),pos i b t (by omega)]
      unfold f
      rcases hb with hb|hb
      · simp [hb]
      · split_ifs <;> first | rfl | omega
    rw [val,show t+1 = 2*r i-j by omega] at h
    rw [pos i b t (by omega),pos i b (t+1) (by omega)] at e
    have hd : d = decide (r i < j+1) := by
      cases d <;> simp at e ⊢ <;> split_ifs at e <;> omega
    subst d
    exact ⟨w,h⟩
  have inj (i b j v c l) (hj : j ≤ 2*r i) (hb : b = false ∨ j < r i)
      (hl : l ≤ 2*r v) (hc : c = false ∨ l < r v) (e : Y i b j = Y v c l) :
      j = l ∧ b = c ∧ min j (r i) = min l (r v) := by
    induction j generalizing l with
    | zero =>
      cases l with
      | zero =>
        unfold Y at e
        simp only [Nat.sub_zero,he] at e
        exact ⟨rfl,ha e,by simp⟩
      | succ l =>
        obtain ⟨w,h⟩ := row v c l hl hc
        rw [← e,stop] at h; contradiction
    | succ j ih =>
      obtain ⟨w,h⟩ := row i b j hj hb
      rw [e] at h
      cases l with
      | zero => rw [stop] at h; contradiction
      | succ l =>
        obtain ⟨w',h'⟩ := row v c l hl hc
        rw [h'] at h
        have eq := Option.some.inj h
        have eu : Y i b j = Y v c l := (congrArg (fun p => p.2.2) eq).symm
        have ed : decide (r v < l+1) = decide (r i < j+1) := congrArg (fun p => p.2.1) eq
        have eqd : r v < l+1 ↔ r i < j+1 := by simpa using ed
        obtain ⟨d,g,y⟩ := ih l (by omega) (hb.imp_right fun _ => by omega)
          (by omega) (hc.imp_right fun _ => by omega) eu
        exact ⟨by omega,g,by omega⟩
  let enc : Code r R → Fin k := Sum.elim (fun u => Y u.1 false (r u.1+u.2.val+1))
    (Sum.elim (fun j => Y m false j.val) (fun j => Y m true j.val))
  have sep (i : Fin n) (j : Fin (r i)) (b l) (hl : l ≤ R) (hb : b = false ∨ l < R)
      (e : Y i false (r i+j.val+1) = Y m b l) : False := by
    have u := inj i false (r i+j.val+1) m b l (by omega) (.inl rfl) (by omega)
      (by rw [em]; exact hb) e
    omega
  have ee : Function.Injective enc := by
    rintro (⟨i,j⟩|l|l) (⟨v,w⟩|u|u) e
    · have a := inj i false (r i+j.val+1) v false (r v+w.val+1)
        (by omega) (.inl rfl) (by omega) (.inl rfl) e
      have : i = v := ir (by omega)
      subst v; rw [show j = w from Fin.ext (by omega)]
    · exact (sep i j false u (by omega) (.inl rfl) e).elim
    · exact (sep i j true u (by omega) (.inr u.isLt) e).elim
    · exact (sep v w false l (by omega) (.inl rfl) e.symm).elim
    · have d := inj m false l m false u (by omega) (.inl rfl) (by omega) (.inl rfl) e
      rw [Fin.ext d.1]
    · have d := inj m false l m true u (by omega) (.inl rfl) (by omega) (.inr (by omega)) e
      exact Bool.false_ne_true d.2.1 |>.elim
    · exact (sep v w true l (by omega) (.inr l.isLt) e.symm).elim
    · have d := inj m true l m false u (by omega) (.inr (by omega)) (by omega) (.inl rfl) e
      exact Bool.false_ne_true d.2.1.symm |>.elim
    · have d := inj m true l m true u (by omega) (.inr (by omega)) (by omega) (.inr (by omega)) e
      rw [Fin.ext d.1]
  simpa only [card,Fintype.card_fin] using Fintype.card_le_of_injective enc ee

end EntryRead
