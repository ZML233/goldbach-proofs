import Mathlib

namespace TWindow
lemma settle {V : Type} [Fintype V] (S : ℕ → V → Prop)
    (m : Monotone S) (a : ∃ v, S 0 v)
    (st : ∀ j, S (j+1) = S j → S (j+2) = S (j+1)) :
    ∀ j x, S j x → S (Fintype.card V - 1) x := by
  classical
  let U := fun j => Finset.univ.filter (S j)
  have aux (j : ℕ) : S (j+1) = S j ∨ j+1 ≤ (U j).card := by
    induction j with
    | zero =>
      obtain ⟨v,h⟩ := a
      exact .inr (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    | succ j ih =>
      rcases ih with h|h
      · exact .inl (st j h)
      by_cases e : S (j+1) = S j
      · exact .inl (st j e)
      have ss : U j ⊂ U (j+1) := by
        refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m (Nat.le_succ j) v
          (Finset.mem_filter.mp hv).2⟩,fun H => e (le_antisymm ?_ (m (Nat.le_succ j)))⟩
        exact fun v hv => (Finset.mem_filter.mp (H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))).2
      exact .inr (Nat.succ_le_of_lt (h.trans_lt (Finset.card_lt_card ss)))
  intro j
  induction j with
  | zero => exact m (Nat.zero_le _)
  | succ j ih =>
    by_cases l : j+1 ≤ Fintype.card V - 1
    · exact m l
    rcases aux j with h|h
    · rw [h]
      exact ih
    have u := Finset.card_le_univ (U j)
    intro x hx
    by_contra h0
    have hn : x ∉ U j := fun hs => h0 (ih x (Finset.mem_filter.mp hs).2)
    have ht := Finset.card_lt_univ_of_notMem hn
    omega
end TWindow

theorem Conjectures.Goldbach.TmAnchoredWindow : (by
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
    ∀ (R : Fin n → W → Fin n → W → Prop),
    (∀ (z : ℕ → Z) (t : ℕ), back false z t →
      R (z 0).1 (view (z 0).2.2 (z 0).2.1 false)
        (z t).1 (view (z t).2.2 (z 0).2.1 false)) →
    ∀ (w : ℕ),
    let I := Fin (w+1)
    let V := Fin n × I × (I → Bool) × W
    let proj := fun (s : Fin n) (h : I) (a : ℤ → Bool) =>
      ((s,h,fun i : I => a i.val,view a (-1) false) : V)
    let edge := fun (x y : V) =>
      let i := x.2.1
      ∃ (a d : Bool) (s : Fin n), T x.1 (x.2.2.1 i) = some (a,d,s) ∧
        y.2.2.1 = Function.update x.2.2.1 i a ∧
        (((y.2.1.val : ℤ) = (i.val:ℤ) + (if d then 1 else -1 : ℤ) ∧
          y.1 = s ∧ y.2.2.2 = x.2.2.2) ∨
         (i.val = 0 ∧ d = false ∧ y.2.1.val = 0 ∧ R s x.2.2.2 y.1 y.2.2.2))
    ∀ (u : Fin n) (b : I) (A : ℤ → Bool),
    let seen := fun (l : ℕ) => Nat.rec (motive := fun _ => V → Prop)
      (fun x => x = proj u b A)
      (fun _ S x => S x ∨ ∃ y, S y ∧ edge y x) l
    let N := n * (w+1) * 2^(w+k+2)
    (∀ x : V, seen (N-1) x → x.2.1.val = w →
      ∀ a s, T x.1 (x.2.2.1 x.2.1) ≠ some (a,true,s)) →
    ∀ (z : ℕ → Z) (t : ℕ), z 0 = (u,(b.val:ℤ),A) →
    (∀ j < t, tick (z j) = some (z (j+1))) →
    (z t).2.1 ≤ (w:ℤ) ∧ (∀ i > (w:ℤ), (z t).2.2 i = A i) ∧
      (∀ h : I, (z t).2.1 = (h.val:ℤ) →
        seen (min t (N-1)) (proj (z t).1 h (z t).2.2)) ∧
      ((z t).2.1 < 0 → ∃ (x : V) (a : Bool) (s : Fin n),
        seen (min (t-1) (N-1)) x ∧ x.2.1.val = 0 ∧
        T x.1 (x.2.2.1 x.2.1) = some (a,false,s) ∧
        (fun i : I => (z t).2.2 i.val) = Function.update x.2.2.1 x.2.1 a)) := by
  classical
  intro n k T Z tick W view back R hr w I V proj edge u b A seen N stop z t h0 run
  have sz : Fintype.card V = N := by
    simp [V,I,W,N,pow_add]
    ring
  have mono : Monotone seen := monotone_nat_of_le_succ fun j x h => .inl h
  have step (j) : seen (j+1) = fun x => seen j x ∨ ∃ y, seen j y ∧ edge y x := rfl
  have sat : ∀ j x, seen j x → seen (N-1) x := by
    rw [← sz]
    refine TWindow.settle seen mono ⟨proj u b A,rfl⟩ ?_
    intro j h
    rw [step (j+1),h]
    exact (step j).symm.trans h
  have cap {j x} (h : seen j x) : seen (min j (N-1)) x := by
    rcases le_total j (N-1) with l|l
    · rwa [min_eq_left l]
    · rw [min_eq_right l]
      exact sat j x h
  let neg := fun t => ∃ (l : ℕ) (x : V) (a : Bool) (s : Fin n),
    l < t ∧ seen l x ∧ x.2.1.val = 0 ∧
    T x.1 (x.2.2.1 x.2.1) = some (a,false,s) ∧
    (fun i : I => (z t).2.2 i.val) = Function.update x.2.2.1 x.2.1 a ∧
    (z (l+1)).1 = s ∧ (z (l+1)).2.1 = -1 ∧
    view (z (l+1)).2.2 (-1) false = x.2.2.2 ∧
    ∀ j, l < j → j ≤ t → (z j).2.1 < 0
  suffices aux : (z t).2.1 ≤ (w:ℤ) ∧ (∀ i > (w:ℤ), (z t).2.2 i = A i) ∧
      (∀ h : I, (z t).2.1 = (h.val:ℤ) → seen t (proj (z t).1 h (z t).2.2)) ∧
      ((z t).2.1 < 0 → neg t) by
    refine ⟨aux.1,aux.2.1,fun h e => cap (aux.2.2.1 h e),fun lt => ?_⟩
    obtain ⟨l,x,a,s,hl,hx,hv,he,hw,_⟩ := aux.2.2.2 lt
    exact ⟨x,a,s,cap (mono (show l ≤ t-1 by omega) _ hx),hv,he,hw⟩
  induction t with
  | zero =>
    rw [h0]
    dsimp
    refine ⟨by exact_mod_cast Nat.le_of_lt_succ b.isLt,fun _ _ => rfl,?_,by omega⟩
    intro h e
    have eq : b = h := Fin.ext (by omega)
    subst h
    rfl
  | succ t ih =>
    obtain ⟨hw,he,hp,hn⟩ := ih (fun j hj => run j (by omega))
    have hstep := run t (by omega)
    unfold tick at hstep
    cases eq : T (z t).1 ((z t).2.2 (z t).2.1) with
    | none => simp [eq] at hstep
    | some v =>
      obtain ⟨a,d,s⟩ := v
      rw [eq] at hstep
      have hz := (Option.some.inj hstep).symm
      have hs : (z (t+1)).1 = s := congrArg Prod.fst hz
      have hi : (z (t+1)).2.1 = (z t).2.1 + (if d then 1 else -1 : ℤ) :=
        congrArg (fun p : Z => p.2.1) hz
      have ha (i : ℤ) : (z (t+1)).2.2 i =
          if i = (z t).2.1 then a else (z t).2.2 i :=
        congrArg (fun p : Z => p.2.2 i) hz
      have bound : (z (t+1)).2.1 ≤ (w:ℤ) := by
        by_contra! gt
        have pos : (z t).2.1 = (w:ℤ) := by split at hi <;> omega
        have dd : d = true := by cases d <;> simp at hi ⊢; omega
        let j : I := ⟨w,by omega⟩
        have h := hp j pos
        apply stop _ (sat t _ h) rfl a s
        rw [pos,dd] at eq
        exact eq
      refine ⟨bound,fun i h => ?_,?_⟩
      · rw [ha,ite_eq_right (by omega),he i h]
      by_cases left : (z t).2.1 < 0
      · obtain ⟨l,x,c,q,hl,hx,hv,ht,hm,hq,hl0,hview,hb⟩ := hn left
        have hm' : (fun i : I => (z (t+1)).2.2 i.val) = Function.update x.2.2.1 x.2.1 c := by
          rw [← hm]
          funext i
          rw [ha,ite_eq_right (by omega)]
        refine ⟨?_,fun lt =>
          ⟨l,x,c,q,by omega,hx,hv,ht,hm',hq,hl0,hview,fun j hj hjt => ?_⟩⟩
        · intro h e
          have zero : (z (t+1)).2.1 = 0 := by split at hi <;> omega
          let y := fun j => z (l+1+j)
          have ret : back false y (t-l) := by
            dsimp [back,y]
            rw [show l+1+(t-l) = t+1 by omega]
            refine ⟨by omega,by omega,fun j hj => ⟨run _ (by omega),?_⟩⟩
            have := hb (l+1+j) (by omega) (by omega)
            omega
          have H := hr y (t-l) ret
          dsimp [y] at H
          rw [show l+1+(t-l) = t+1 by omega,hq,hl0,hview] at H
          exact .inr ⟨x,mono (show l ≤ t by omega) _ hx,c,false,q,ht,hm',.inr
            ⟨hv,rfl,show h.val = 0 by omega,H⟩⟩
        · by_cases je : j = t+1
          · rwa [je]
          exact hb _ hj (by omega)
      · let i : I := ⟨(z t).2.1.toNat,by omega⟩
        have ei : (z t).2.1 = (i.val:ℤ) := by dsimp [i];omega
        let x := proj (z t).1 i (z t).2.2
        have hx : seen t x := hp i ei
        have hm : (fun j : I => (z (t+1)).2.2 j.val) = Function.update x.2.2.1 x.2.1 a := by
          funext j
          rw [ha,ei,Function.update_apply]
          change (if (j.val:ℤ) = i.val then a else (z t).2.2 j.val) =
            if j = i then a else (z t).2.2 j.val
          simp only [Int.natCast_inj, Fin.val_inj]
        have hv : view (z (t+1)).2.2 (-1) false = x.2.2.2 := by
          funext j
          dsimp [view,x,proj]
          rw [ha,ite_eq_right (by omega)]
        rw [ei] at eq
        refine ⟨fun h e => .inr ⟨x,hx,a,d,s,eq,hm,.inl ⟨?_,hs,hv⟩⟩,?_⟩
        · change (h.val:ℤ) = i.val + _
          rw [← e,← ei,hi]
        · intro lt
          have ed : d = false := by cases d <;> simp at hi ⊢; omega
          subst d
          simp at hi
          exact ⟨t,x,a,s,by omega,hx,show i.val = 0 by omega,eq,hm,hs,by omega,hv,
            fun j h1 h2 => by rwa [show j = t+1 by omega]⟩
