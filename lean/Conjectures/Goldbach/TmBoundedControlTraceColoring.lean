import Mathlib

/- Realize consistent finite traces by a finite transition table and replay last writes. -/

section
namespace TraceCol
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k
abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) : Option (State k) :=
          let x := c.2.1
          let f := c.2.2
          let row := M c.1
          ((if f x then row.2 else row.1)).map fun (w, right, q) =>
            (q, x + (if right then (1 : ℤ) else -1),
              fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
        (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧
          stepAt M (z T) = none
def feasible (n k T : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool) :=
        ∃ (M : Machine k) (q : Fin k) (answer : Fin k → Bool),
        ∀ i, ∃ (d : ℕ) (z : ℕ → State k), d ≤ T ∧ valid M z d ∧
          z 0 = (q,0,f i) ∧ (z d).2 = (0,f i) ∧ answer (z d).1 = label i
def trace (n k T : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool) :=
        ∃ (d : Fin n → ℕ) (x : Fin n → ℕ → ℤ)
          (c : Fin n → ℕ → Fin k) (a w : Fin n → ℕ → Bool),
          (∀ i, d i ≤ T ∧ x i 0 = 0 ∧ x i (d i) = 0) ∧
          (∀ i j, c i 0 = c j 0) ∧
          (∀ i j, c i (d i) = c j (d j) → label i = label j) ∧
          (∀ i t, t < d i → (x i (t+1) = x i t + 1 ∨ x i (t+1) = x i t - 1)) ∧
          (∀ i t, t ≤ d i → (∀ s, s < t → x i s ≠ x i t) → a i t = f i (x i t)) ∧
          (∀ i s t, s < t → t ≤ d i → x i s = x i t →
            (∀ u, s < u → u < t → x i u ≠ x i t) → a i t = w i s) ∧
          (∀ i s, s < d i → (∀ u, s < u → u < d i → x i s ≠ x i u) →
            w i s = f i (x i s)) ∧
          (∀ i j s t, s ≤ d i → t ≤ d j → c i s = c j t → a i s = a j t →
            (s = d i ↔ t = d j) ∧
            (s < d i → w i s = w j t ∧
              x i (s+1) - x i s = x j (t+1) - x j t ∧ c i (s+1) = c j (t+1)))
end TraceCol
end

section
namespace TraceCol
theorem factor {α β γ : Type} [Nonempty γ] (u : α → β) (v : α → γ)
    (h : ∀ i j, u i = u j → v i = v j) : ∃ g : β → γ, ∀ i, g (u i) = v i := by
  classical
  refine ⟨fun y => if a : ∃ x, u x = y then v a.choose else Classical.arbitrary _, ?_⟩
  intro i
  dsimp only
  rw [dite_eq_left (show ∃ x, u x = u i from ⟨i,rfl⟩)]
  exact h _ _ (Exists.choose_spec (show ∃ x, u x = u i from ⟨i,rfl⟩))

theorem revp {n k T : ℕ} {f : Fin n → ℤ → Bool} {label : Fin n → Bool}
    (hk : 1 ≤ k)
    (tap : ∀ (f : ℤ → Bool) (d : ℕ) (x : ℕ → ℤ) (a w : ℕ → Bool)
       (_ : ∀ t, t ≤ d → (∀ s, s < t → x s ≠ x t) → a t = f (x t))
       (_ : ∀ s t, s < t → t ≤ d → x s = x t → (∀ u, s < u → u < t → x u ≠ x t) → a t = w s)
       (_ : ∀ s, s < d → (∀ u, s < u → u < d → x s ≠ x u) → w s = f (x s)),
        ∃ g : ℕ → ℤ → Bool, g 0 = f ∧ g d = f ∧ (∀ t, t ≤ d → g t (x t) = a t) ∧
          ∀ t, t < d → g (t+1) = fun y => if y = x t then w t else g t y)
    (h : trace n k T f label) : feasible n k T f label := by
  classical
  obtain ⟨d,x,c,a,w,hd,hc,hl,hm,h1,h2,h3,h4⟩ := h
  obtain ⟨answer,hans⟩ := factor (fun i => c i (d i)) label hl
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨start,hs⟩ := factor (fun _ : Fin n => ()) (fun i => c i 0) (fun i j _ => hc i j)
  let I := (i : Fin n) × Fin (d i + 1)
  let key : I → Fin k × Bool := fun ⟨i,t⟩ => (c i t.val,a i t.val)
  let out : I → Option (Move k) := fun ⟨i,t⟩ =>
    if t.val = d i then none else some (w i t.val,decide (x i (t.val+1) - x i t.val = 1),c i (t.val+1))
  have ho : ∀ u v, key u = key v → out u = out v := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    obtain ⟨he,hn⟩ := h4 i j s.val t.val (Nat.le_of_lt_succ s.isLt)
      (Nat.le_of_lt_succ t.isLt) (congrArg Prod.fst e) (congrArg Prod.snd e)
    dsimp [out]
    by_cases hsd : s.val = d i
    · rw [ite_eq_left hsd,ite_eq_left (he.mp hsd)]
    · obtain ⟨e1,e2,e3⟩ := hn (by omega)
      rw [ite_eq_right hsd,ite_eq_right (mt he.mpr hsd),e1,e2,e3]
  obtain ⟨g,hg⟩ := factor key out ho
  let M : Machine k := fun q => (g (q,false),g (q,true))
  refine ⟨M,start (),answer,fun i => ?_⟩
  obtain ⟨b,bi,be,ba,bw⟩ := tap (f i) (d i) (x i) (a i) (w i) (h1 i) (h2 i) (h3 i)
  have hrow (t : ℕ) (ht : t ≤ d i) :
      (if b t (x i t) then (M (c i t)).2 else (M (c i t)).1) =
      if t = d i then none else some (w i t,decide (x i (t+1) - x i t = 1),c i (t+1)) := by
    rw [ba _ ht]
    have e := hg ⟨i,⟨t,Nat.lt_succ_of_le ht⟩⟩
    dsimp [key,out] at e
    cases ha : a i t <;> rw [ha] at e <;> exact e
  refine ⟨d i, fun t => (c i t, x i t, b t), (hd i).1, ⟨?_,?_⟩, ?_, ?_, hans i⟩
  · intro t ht
    dsimp [stepAt]
    rw [hrow t ht.le,ite_eq_right ht.ne]
    have ex : x i t + (if decide (x i (t+1) - x i t = 1) then (1:ℤ) else -1) = x i (t+1) := by
      simp only [decide_eq_true_eq]
      have hx := hm i t ht
      split <;> omega
    dsimp
    rw [ex,bw _ ht]
  · dsimp [stepAt]
    rw [hrow _ le_rfl,ite_eq_left rfl]
    rfl
  · dsimp only
    rw [bi,(hd i).2.1,hs i]
  · dsimp
    rw [be,(hd i).2.2]
end TraceCol
end

section
namespace TraceCol
theorem tapes (f : ℤ → Bool) (d : ℕ) (x : ℕ → ℤ) (a w : ℕ → Bool)
    (h1 : ∀ t, t ≤ d → (∀ s, s < t → x s ≠ x t) → a t = f (x t))
    (h2 : ∀ s t, s < t → t ≤ d → x s = x t → (∀ u, s < u → u < t → x u ≠ x t) → a t = w s)
    (h3 : ∀ s, s < d → (∀ u, s < u → u < d → x s ≠ x u) → w s = f (x s)) :
    ∃ g : ℕ → ℤ → Bool, g 0 = f ∧ g d = f ∧ (∀ t, t ≤ d → g t (x t) = a t) ∧
      ∀ t, t < d → g (t+1) = fun y => if y = x t then w t else g t y := by
  let g : ℕ → ℤ → Bool := Nat.rec (motive := fun _ => ℤ → Bool) f
    (fun t v y => if y = x t then w t else v y)
  have go (t : ℕ) (y : ℤ) : g (t+1) y = if y = x t then w t else g t y := rfl
  have trace (t : ℕ) (y : ℤ) :
      ((∀ s < t, x s ≠ y) ∧ g t y = f y) ∨
      ∃ s < t, x s = y ∧ (∀ u, s < u → u < t → x u ≠ y) ∧ g t y = w s := by
    induction t with
    | zero => exact Or.inl ⟨fun s hs => False.elim (by omega),rfl⟩
    | succ t ih =>
      rw [go]
      by_cases ht : y = x t
      · exact Or.inr ⟨t,by omega,ht.symm,fun u h h' => False.elim (by omega),ite_eq_left ht⟩
      rw [ite_eq_right ht]
      rcases ih with ⟨ha,hb⟩|⟨s,hs,hx,hu,hg⟩
      · left
        refine ⟨fun u hul => ?_,hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hul) with h|rfl
        · exact ha u h
        · exact Ne.symm ht
      · right
        refine ⟨s,by omega,hx,fun u h hul => ?_,hg⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hul) with h'|rfl
        · exact hu u h h'
        · exact Ne.symm ht
  refine ⟨g,rfl,?_,?_,fun _ _ => rfl⟩
  · funext y
    rcases trace d y with ⟨_,he⟩|⟨s,hs,hx,hu,hg⟩
    · exact he
    · rw [hg,h3 s hs (fun u h h' => by rw [hx]; exact Ne.symm (hu u h h')),hx]
  · intro t ht
    rcases trace t (x t) with ⟨ha,hb⟩|⟨s,hs,hx,hu,hg⟩
    · exact hb.trans (h1 t ht ha).symm
    · exact hg.trans (h2 s t hs ht hx hu).symm
end TraceCol
end

section
namespace TraceCol

theorem fwd {n k T : ℕ} {f : Fin n → ℤ → Bool} {label : Fin n → Bool}
    (h : feasible n k T f label) : trace n k T f label := by
  obtain ⟨M,q,ans,h⟩ := h
  choose d z hz using h
  let x := fun i t => (z i t).2.1
  let c := fun i t => (z i t).1
  let a := fun i t => (z i t).2.2 (x i t)
  let w := fun i t => (z i (t+1)).2.2 (x i t)
  let act := fun i t => if a i t then (M (c i t)).2 else (M (c i t)).1
  have run (i : Fin n) (t : ℕ) (ht : t < d i) :
      ∃ u r v, act i t = some (u,r,v) ∧
        (v,x i t + (if r then 1 else -1 : ℤ),
          fun j => if j = x i t then u else (z i t).2.2 j) = z i (t+1) := by
    obtain ⟨⟨u,r,v⟩,hu,hv⟩ := Option.map_eq_some_iff.mp ((hz i).2.1.1 t ht)
    exact ⟨u,r,v,hu,hv⟩
  have halt (i : Fin n) : act i (d i) = none := by
    exact Option.map_eq_none_iff.mp (hz i).2.1.2
  have hold (i : Fin n) (s t : ℕ) (p : ℤ) (hs : s ≤ t) (ht : t ≤ d i)
      (hn : ∀ u, s ≤ u → u < t → x i u ≠ p) : (z i t).2.2 p = (z i s).2.2 p := by
    induction t, hs using Nat.le_induction with
    | base => rfl
    | succ t hst ih =>
      obtain ⟨u,r,v,_,hv⟩ := run i t ht
      rw [← hv]
      simpa only [ite_eq_right (hn t hst (by omega)).symm] using
        ih (by omega) (fun l hl hl' => hn l hl (by omega))
  refine ⟨d,x,c,a,w,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(hz i).1,by simp [x,(hz i).2.2.1],by simp [x,(hz i).2.2.2.1]⟩
  · intro i j
    simp [c,(hz i).2.2.1,(hz j).2.2.1]
  · intro i j he
    rw [← (hz i).2.2.2.2,← (hz j).2.2.2.2]
    exact congrArg ans he
  · intro i t ht
    obtain ⟨u,r,v,_,hv⟩ := run i t ht
    change (z i (t+1)).2.1 = _ ∨ (z i (t+1)).2.1 = _
    rw [← hv]
    cases r <;> simp [sub_eq_add_neg]
  · intro i t ht hn
    unfold a
    rw [hold i 0 t _ (by omega) ht (fun s _ h => hn s h),(hz i).2.2.1]
  · intro i s t hs ht he hn
    unfold a w
    rw [hold i (s+1) t _ hs ht (fun u hu h => hn u hu h),he]
  · intro i s hs hn
    have hh := hold i (s+1) (d i) (x i s) hs le_rfl (fun u hu h => (hn u hu h).symm)
    rw [(hz i).2.2.2.1] at hh
    exact hh.symm
  · intro i j s t hs ht hc ha
    have he : act i s = act j t := by simp only [act,hc,ha]
    have iff' : s = d i ↔ t = d j := by
      constructor
      · rintro rfl
        by_contra hne
        obtain ⟨u,r,v,hu,_⟩ := run j t (by omega)
        rw [← he,halt] at hu
        contradiction
      · rintro rfl
        by_contra hne
        obtain ⟨u,r,v,hu,_⟩ := run i s (by omega)
        rw [he,halt] at hu
        contradiction
    refine ⟨iff',fun h => ?_⟩
    obtain ⟨u,r,v,hu,hv⟩ := run i s h
    obtain ⟨u',r',v',hu',hv'⟩ := run j t (by omega)
    rw [he,hu'] at hu
    cases Option.some.inj hu
    simp [w,x,c,← hv,← hv']
end TraceCol
end

section
theorem Conjectures.Goldbach.TmBoundedControlTraceColoring : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (n k T : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool), 1 ≤ k →
      let feasible :=
        ∃ (M : Machine k) (q : Fin k) (answer : Fin k → Bool),
        let State := Fin k × ℤ × (ℤ → Bool)
        let stepAt := fun c : State =>
          let x := c.2.1
          let f := c.2.2
          let row := M c.1
          ((if f x then row.2 else row.1)).map fun (w, right, q) =>
            (q, x + (if right then (1 : ℤ) else -1),
              fun i : ℤ => if i = x then w else f i)
        let valid := fun (z : ℕ → State) (T : ℕ) =>
          (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
          stepAt (z T) = none
        ∀ i, ∃ (d : ℕ) (z : ℕ → State), d ≤ T ∧ valid z d ∧
          z 0 = (q,0,f i) ∧ (z d).2 = (0,f i) ∧ answer (z d).1 = label i
      let trace :=
        ∃ (d : Fin n → ℕ) (x : Fin n → ℕ → ℤ)
          (c : Fin n → ℕ → Fin k) (a w : Fin n → ℕ → Bool),
          (∀ i, d i ≤ T ∧ x i 0 = 0 ∧ x i (d i) = 0) ∧
          (∀ i j, c i 0 = c j 0) ∧
          (∀ i j, c i (d i) = c j (d j) → label i = label j) ∧
          (∀ i t, t < d i → (x i (t+1) = x i t + 1 ∨ x i (t+1) = x i t - 1)) ∧
          (∀ i t, t ≤ d i → (∀ s, s < t → x i s ≠ x i t) → a i t = f i (x i t)) ∧
          (∀ i s t, s < t → t ≤ d i → x i s = x i t →
            (∀ u, s < u → u < t → x i u ≠ x i t) → a i t = w i s) ∧
          (∀ i s, s < d i → (∀ u, s < u → u < d i → x i s ≠ x i u) →
            w i s = f i (x i s)) ∧
          (∀ i j s t, s ≤ d i → t ≤ d j → c i s = c j t → a i s = a j t →
            (s = d i ↔ t = d j) ∧
            (s < d i → w i s = w j t ∧
              x i (s+1) - x i s = x j (t+1) - x j t ∧ c i (s+1) = c j (t+1)))
      (feasible ↔ trace)) := by
  intro _ _ _ _ n k T f label hk
  exact Iff.intro (@TraceCol.fwd n k T f label) (@TraceCol.revp n k T f label hk TraceCol.tapes)
end
