import Mathlib

theorem Conjectures.Goldbach.TmFrozenReturn : (by
  classical
  exact
    ∀ (n k : ℕ) (T : Fin n → Bool → Option (Bool × Bool × Fin n)),
    let Z := Fin n × ℤ × (ℤ → Bool)
    let tick := fun (z : Z) =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,d,s) =>
        (s,z.2.1 + (if d then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let W := Fin (k+1) → Bool
    let view := fun (x : ℤ → Bool) (a : ℤ) (d : Bool) (i : Fin (k+1)) =>
      x (a + if d then (i.val : ℤ) else -(i.val : ℤ))
    let back := fun (d : Bool) (z : ℕ → Z) (t : ℕ) =>
      let δ : ℤ := if d then 1 else -1
      0 < t ∧ (z t).2.1 = (z 0).2.1 - δ ∧
        ∀ h < t, tick (z h) = some (z (h+1)) ∧
          0 ≤ δ * ((z h).2.1 - (z 0).2.1)
    let shift := fun (x y : W) => ∀ i : Fin k, y i.castSucc = x i.succ
    let F := fun (d : Bool) (R : Fin n → W → Fin n → W → Prop)
      (s : Fin n) (u : W) (t : Fin n) (v : W) =>
      ∃ (a b : Bool) (q : Fin n), T s (u 0) = some (a,b,q) ∧
        (if b = d then ∃ (x y w : W) (r : Fin n),
          shift u x ∧ R q x r y ∧ w 0 = a ∧ shift w y ∧ R r w t v
         else t = q ∧ v = Function.update u 0 a)
    let N := n^2 * 4^(k+1)
    let R := fun (d : Bool) =>
      Nat.rec (motive := fun _ => Fin n → W → Fin n → W → Prop)
        (fun _ _ _ _ => False) (fun _ A => F d A) N
    ∀ d : Bool, F d (R d) = R d ∧
      (∀ A : Fin n → W → Fin n → W → Prop,
        (∀ s u t v, F d A s u t v → A s u t v) →
        ∀ s u t v, R d s u t v → A s u t v) ∧
      ∀ (z : ℕ → Z) (t : ℕ), back d z t →
        let δ : ℤ := if d then 1 else -1
        let a := (z 0).2.1
        let u := view (z 0).2.2 a d
        let v := view (z t).2.2 a d
        R d (z 0).1 u (z t).1 v ∧
          ((∀ h < t, δ * ((z h).2.1 - a) ≤ (k : ℤ)) →
            ∀ s w, R d (z 0).1 u s w → s = (z t).1 ∧ w = v)) := by
  classical
  intro n k T Z tick W view back shift F N R d
  let P := Fin n → W → Fin n → W → Prop
  let S := fun l => Nat.rec (motive := fun _ => P)
        (fun _ _ _ _ => False) (fun _ A => F d A) l
  have advance (j) : S (j+1) = F d (S j) := rfl
  have fm : Monotone (F d) := by
    intro A B h s u t v H
    obtain ⟨a,b,q,he,H⟩ := H
    refine ⟨a,b,q,he,?_⟩
    by_cases hbd : b = d <;> simp only [hbd,↓reduceIte] at H ⊢
    · obtain ⟨x,y,w,r,h1,h2,h3,h4,h5⟩ := H
      exact ⟨x,y,w,r,h1,h _ _ _ _ h2,h3,h4,h _ _ _ _ h5⟩
    exact H
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => exact fun _ _ _ _ h => False.elim h
    | succ i ih => exact fm ih
  let V := Fin n × W × Fin n × W
  let U := fun j => Finset.univ.filter fun p : V => S j p.1 p.2.1 p.2.2.1 p.2.2.2
  have sz : Fintype.card V = N := by
    simp only [V,W,N,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [show (4:ℕ)=2*2 from rfl,mul_pow]
    ring
  have fx : F d (R d) = R d := by
    change S (N+1) = S N
    have mem (j) (p : V) : p ∈ U j ↔ S j p.1 p.2.1 p.2.2.1 p.2.2.2 := by simp [U]
    by_contra h
    have ne (j) (hj : j ≤ N) : S (j+1) ≠ S j := by
      intro e
      apply h
      have loop (m) (hm : j ≤ m) : S (m+1) = S m := by
        induction hm with
        | refl => exact e
        | step hj ih => exact congrArg (F d) ih
      exact loop N hj
    have bd (j) (hj : j ≤ N+1) : j ≤ (U j).card := by
      induction j with
      | zero => omega
      | succ j ih =>
        have ss : U j ⊂ U (j+1) := by
          refine ⟨fun p hp => (mem (j+1) p).mpr
            (mono (Nat.le_succ j) _ _ _ _ ((mem j p).mp hp)),fun H => ne j (by omega) (le_antisymm ?_ (mono (Nat.le_succ j)))⟩
          intro s u t v hh
          exact (mem j (s,u,t,v)).mp (H ((mem (j+1) (s,u,t,v)).mpr hh))
        exact (ih (by omega)).trans_lt (Finset.card_lt_card ss)
    exact (Nat.not_succ_le_self N) ((bd _ le_rfl).trans ((Finset.card_le_univ _).trans_eq sz))
  refine ⟨fx,?_,?_⟩
  · intro A ha
    have sm (i : ℕ) : S i ≤ A := by
      induction i with
      | zero => exact fun _ _ _ _ h => False.elim h
      | succ i ih => exact le_trans (fm ih) ha
    exact sm N
  let D : ℤ := if d then 1 else -1
  -- A nested call may see an arbitrary outermost bit. Preserve agreement
  -- only up to its remaining depth budget, decreasing on descent.
  let same := fun (j : ℕ) (x y : W) => ∀ i : Fin (k+1), i.val ≤ j → x i = y i
  have zero (x a) : view x a d 0 = x a := by simp [view]
  have move (x a) : shift (view x a d) (view x (a+D) d) := by
    intro i
    unfold view
    congr 1
    cases d <;> simp [D] <;> omega
  have aux (t : ℕ) (z : ℕ → Z) (hb : back d z t) :
      R d (z 0).1 (view (z 0).2.2 (z 0).2.1 d) (z t).1 (view (z t).2.2 (z 0).2.1 d) ∧
      ∀ j : ℕ, j ≤ k → (∀ h < t, D * ((z h).2.1 - (z 0).2.1) ≤ (j:ℤ)) →
        ∀ x s y, same j x (view (z 0).2.2 (z 0).2.1 d) → R d (z 0).1 x s y →
          s = (z t).1 ∧ same j y (view (z t).2.2 (z 0).2.1 d) := by
    induction t using Nat.strong_induction_on generalizing z with
    | ind t ih =>
      obtain ⟨ht,fin,run⟩ := hb
      change (z t).2.1 = (z 0).2.1 - D at fin
      have ticked := (run 0 ht).1
      unfold tick at ticked
      cases e : T (z 0).1 ((z 0).2.2 (z 0).2.1) with
      | none => simp [e] at ticked
      | some v =>
        obtain ⟨a,b,q⟩ := v
        rw [e] at ticked
        have h1 := (Option.some.inj ticked).symm
        have hq : (z 1).1 = q := congrArg Prod.fst h1
        have hi : (z 1).2.1 = (z 0).2.1 + (if b then 1 else -1 : ℤ) :=
          congrArg (fun p : Z => p.2.1) h1
        have ha (i : ℤ) : (z 1).2.2 i = if i = (z 0).2.1 then a else (z 0).2.2 i :=
          congrArg (fun p : Z => p.2.2 i) h1
        have hw : view (z 1).2.2 (z 0).2.1 d = Function.update
            (view (z 0).2.2 (z 0).2.1 d) 0 a := by
          funext i
          by_cases he : i = 0
          · subst i
            simp [zero,ha]
          rw [Function.update_of_ne he]
          unfold view
          rw [ha,ite_eq_right (by cases d <;> simp <;> omega)]
        have fmatch (j x s y) (hx : same j x (view (z 0).2.2 (z 0).2.1 d))
            (h : R d (z 0).1 x s y) :
            if b = d then ∃ l m w r, shift x l ∧ R d q l r m ∧ w 0 = a ∧
              shift w m ∧ R d r w s y
            else s = q ∧ y = Function.update x 0 a := by
          rw [← fx] at h
          obtain ⟨a',b',q',h',hh⟩ := h
          rw [hx 0 (Nat.zero_le _),zero,e] at h'
          simp only [Option.some.injEq,Prod.mk.injEq] at h'
          obtain ⟨rfl,rfl,rfl⟩ := h'
          exact hh
        by_cases bd : b = d
        case neg =>
          have one : t = 1 := by
            by_contra ne
            have hp := (run 1 (by omega)).2
            cases b <;> cases d <;> simp at bd hi hp <;> omega
          subst t
          refine ⟨?_,?_⟩
          · rw [← fx]
            exact ⟨a,b,q,by rw [zero,e],by rw [ite_eq_right bd];exact ⟨hq,hw⟩⟩
          · intro j _ _ x s y hx h
            have he := fmatch j x s y hx h
            rw [ite_eq_right bd] at he
            refine ⟨he.1.trans hq.symm,?_⟩
            intro i hi
            rw [he.2,hw]
            by_cases hh : i = 0
            · simp [hh]
            rw [Function.update_of_ne hh,Function.update_of_ne hh,hx i hi]
        subst b
        change (z 1).2.1 = (z 0).2.1 + D at hi
        let height := fun i => D * ((z i).2.1 - (z 0).2.1)
        have first : height 1 = 1 := by
          unfold height
          rw [hi]
          cases d <;> simp [D]
        have last : height t = -1 := by
          unfold height
          rw [fin]
          cases d <;> simp [D]
        have edge (i) (h : i < t) : height i - 1 ≤ height (i+1) := by
          have he := (run i h).1
          unfold tick at he
          cases hq : T (z i).1 ((z i).2.2 (z i).2.1) with
          | none => simp [hq] at he
          | some v =>
            obtain ⟨a',b',q'⟩ := v
            rw [hq] at he
            have h' : (z (i+1)).2.1 = (z i).2.1 + (if b' then 1 else -1 : ℤ) :=
              congrArg (fun p : Z => p.2.1) (Option.some.inj he).symm
            unfold height
            rw [h']
            cases d <;> cases b' <;> simp [D] <;> omega
        have ex : ∃ i : ℕ, 0 < i ∧ height i ≤ 0 := ⟨t,ht,by omega⟩
        let l := Nat.find ex
        obtain ⟨lp,ln⟩ := show 0 < l ∧ height l ≤ 0 from Nat.find_spec ex
        have le : l ≤ t := Nat.find_min' ex ⟨ht,by omega⟩
        have l1 : 1 < l := by by_contra h; rw [show l = 1 by omega] at ln;omega
        have early (i) (hi : 0 < i) (hil : i < l) : 0 < height i :=
          lt_of_not_ge fun hh => Nat.find_min ex hil ⟨hi,hh⟩
        have nl : height l = 0 := by
          have ep := early (l-1) (by omega) (by omega)
          have ed := edge (l-1) (by omega)
          rw [show l-1+1 = l by omega] at ed
          omega
        have lt : l < t := by
          by_contra h
          rw [show l = t by omega] at nl
          omega
        have loc : (z l).2.1 = (z 0).2.1 := by
          cases d <;> simp [height,D] at nl <;> omega
        have keep (i) (hi : 1 ≤ i) (hl : i ≤ l) : (z i).2.2 (z 0).2.1 = a := by
          induction i with
          | zero => omega
          | succ i ih =>
            by_cases h : i = 0
            · subst i
              simp [ha]
            have he := (run i (by omega)).1
            have ne : (z 0).2.1 ≠ (z i).2.1 := by
              have := early i (by omega) (by omega)
              intro ee
              simp [height,ee] at this
            unfold tick at he
            cases he' : T (z i).1 ((z i).2.2 (z i).2.1) with
            | none => simp [he'] at he
            | some v =>
              obtain ⟨a',b',q'⟩ := v
              rw [he'] at he
              rw [← Option.some.inj he]
              dsimp
              rw [ite_eq_right ne,ih (by omega) (by omega)]
        have child (i) : D * ((z i).2.1 - (z 1).2.1) = height i - 1 := by
          cases d <;> simp [height,D] at hi ⊢ <;> omega
        have b1 : back d (fun i => z (1+i)) (l-1) := by
          dsimp [back]
          rw [show 1+(l-1) = l by omega,loc]
          refine ⟨by omega,by rw [hi];dsimp [D];ring,fun h hh => ⟨(run (1+h) (by omega)).1,?_⟩⟩
          have ep := early (1+h) (by omega) (by omega)
          change 0 ≤ D * ((z (1+h)).2.1 - (z 1).2.1)
          rw [child]
          omega
        have b2 : back d (fun i => z (l+i)) (t-l) := by
          dsimp [back]
          rw [show l+(t-l) = t by omega,loc]
          exact ⟨by omega,fin,fun h hh => run _ (by omega)⟩
        have i1 := ih (l-1) (by omega) (fun i => z (1+i)) b1
        have i2 := ih (t-l) (by omega) (fun i => z (l+i)) b2
        dsimp only [Nat.add_zero] at i1 i2
        rw [show 1+(l-1) = l by omega,hq] at i1
        rw [show l+(t-l) = t by omega,loc] at i2
        have hm : shift (view (z l).2.2 (z 0).2.1 d) (view (z l).2.2 (z 1).2.1 d) := by
          rw [hi]
          exact move _ _
        have hu : shift (view (z 0).2.2 (z 0).2.1 d) (view (z 1).2.2 (z 1).2.1 d) := by
          have tmp := move (z 1).2.2 (z 0).2.1
          rw [← hi,hw] at tmp
          intro i
          rw [tmp i,Function.update_of_ne (Fin.succ_ne_zero i)]
        refine ⟨?_,?_⟩
        · rw [← fx]
          refine ⟨a,d,q,by rw [zero,e],?_⟩
          rw [ite_eq_left rfl]
          exact ⟨_,_,_,_,hu,i1.1,by rw [zero,keep l (by omega) le_rfl],hm,i2.1⟩
        intro j jk js x s y hx h
        have step := fmatch j x s y hx h
        rw [ite_eq_left rfl] at step
        obtain ⟨l',m',w,r,h1,h2,h3,h4,h5⟩ := step
        have jp : 1 ≤ j := by
          have hi' : height 1 ≤ j := js _ (by omega)
          omega
        have sub := i1.2 (j-1) (by omega) (by
          intro i hi'
          rw [child]
          have : height (1+i) ≤ j := js _ (by omega)
          omega) l' r m' (by
            intro i hi'
            let f : Fin k := ⟨i.val,by omega⟩
            have eq : i = f.castSucc := Fin.ext rfl
            rw [eq,h1 f,hu f,hx f.succ (by dsimp [f];omega)]) h2
        rw [sub.1] at h5
        apply i2.2 j jk (fun i hi' => js _ (by omega)) w s y _ h5
        intro i hi'
        cases i using Fin.cases with
        | zero => rw [h3,zero,keep l (by omega) le_rfl]
        | succ i =>
          rw [← h4 i,← hm i,sub.2 i.castSucc (by simp at hi' ⊢;omega)]
  intro z t hb
  have h := aux t z hb
  refine ⟨h.1,fun hj s w H => ?_⟩
  have hu := h.2 k le_rfl hj _ s w (fun _ _ => rfl) H
  exact ⟨hu.1,funext fun i => hu.2 i (by omega)⟩
