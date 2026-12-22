import Mathlib

theorem Conjectures.Goldbach.TmPromisedObservationClosedCover : (by
  exact
    ∀ (n k : ℕ) (E : Fin n → Bool → Fin n → Prop) (p : Fin n) (Y : Fin n → Option Bool),
      let reach := fun (w : List Bool) (v : Fin n) =>
        ∃ z : ℕ → Fin n, z 0 = p ∧ z w.length = v ∧
          ∀ i, (h : i < w.length) → E (z i) w[i] (z (i+1))
      let fits := ∃ (q : Fin k) (D : Fin k → Bool → Fin k) (W : Fin k → Bool),
        ∀ w v, reach w v → ∀ b, Y v = some b → W (w.foldl D q) = b
      (fits ↔ ∃ (C : Fin k → Fin n → Prop) (q : Fin k), C q p ∧
        (∀ i u v b c, C i u → C i v → Y u = some b → Y v = some c → b = c) ∧
        (∀ i a, ∃ j, ∀ u v, C i u → E u a v → C j v))) := by
  classical
  intro n k E p Y reach fits
  constructor
  · rintro ⟨q,D,W,h⟩
    let C := fun i v => ∃ w : List Bool, reach w v ∧ w.foldl D q = i
    refine ⟨C,q,⟨[],⟨fun _ => p,rfl,rfl,by simp⟩,rfl⟩,?_,?_⟩
    · rintro i u v b c ⟨w,hw,rfl⟩ ⟨t,ht,et⟩ hu hv
      rw [← h w u hw b hu, ← h t v ht c hv,et]
    intro i a
    refine ⟨D i a,?_⟩
    rintro u v ⟨w,⟨z,z0,zu,r⟩,rfl⟩ e
    refine ⟨w ++ [a],⟨fun j => if j ≤ w.length then z j else v,by simp [z0],by simp [show ¬ w.length + 1 ≤ w.length by omega],?_⟩,by simp⟩
    intro j hj
    simp only [List.length_append,List.length_cons,List.length_nil] at hj
    dsimp only
    rw [ite_eq_left (by omega)]
    by_cases l : j < w.length
    · rw [ite_eq_left (by omega),List.getElem_append_left l]
      exact r j l
    · have eq : j = w.length := by omega
      subst j
      simpa [zu,show ¬ w.length + 1 ≤ w.length by omega] using e
  · rintro ⟨C,q,cq,uniq,closed⟩
    choose D hd using closed
    let W := fun i => decide (∃ v, C i v ∧ Y v = some true)
    refine ⟨q,D,W,?_⟩
    intro w v hv b hb
    obtain ⟨z,z0,rfl,r⟩ := hv
    have walk (i : ℕ) (hi : i ≤ w.length) : C ((w.take i).foldl D q) (z i) := by
      induction i with
      | zero => simpa [z0] using cq
      | succ i ih =>
        have l : i < w.length := hi
        rw [List.take_add_one,List.getElem?_eq_getElem l,List.foldl_append]
        exact hd _ _ _ _ (ih (Nat.le_of_lt l)) (r i l)
    have a := walk w.length (Nat.le_refl _)
    rw [List.take_length] at a
    cases b
    · apply decide_eq_false
      rintro ⟨u,c,e⟩
      exact Bool.false_ne_true (uniq _ _ _ _ _ a c hb e)
    · exact decide_eq_true ⟨_,a,hb⟩
