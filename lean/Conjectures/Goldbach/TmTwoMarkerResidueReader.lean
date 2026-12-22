import Mathlib

namespace Game44
abbrev Config := fun k : ℕ => Fin k × (ℤ → Bool)
abbrev Move := fun k : ℕ => Bool × Bool × Fin k
abbrev Row := fun k : ℕ => Option (Move k) × Option (Move k)
abbrev Machine := fun k : ℕ => Fin k → Row k

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1),fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
  (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧ stepAt M (z T) = none
def plan {n : ℕ} (f : Fin n → ℤ → Bool) (label : Fin n → Bool) :=
      let uniform := fun (S : Fin n → Prop) =>
        ∃ c, ∀ i, S i → label i = c
      Nat.rec (motive := fun _ => (Fin n → Prop) → ℤ → Prop)
        (fun S x => (∀ i, ¬ S i) ∨ (x = 0 ∧ uniform S))
        (fun _ prev S x => ∃ c : Bool, ∀ b : Bool,
          let U := fun i => S i ∧ f i x = b
          (∀ i, ¬ U i) ∨ (x = 0 ∧ ∀ i, U i → label i = c) ∨ prev U (x-1) ∨ prev U (x+1))
end Game44
namespace Game44

lemma markerUpper (m k : ℕ) (hm : 1 ≤ m) (h : 2*m+1 ≤ k) :
    ∃ (M : Machine k) (q : Fin k) (ans : Fin m → Fin k) (flag : Fin k → Bool),
      Function.Injective ans ∧ ∀ d : ℕ, 1 ≤ d →
        let f := fun x : ℤ => decide (x = 0 ∨ x = (d : ℤ))
        ∃ z : ℕ → State k, valid M z (2*d) ∧ z 0 = (q,0,f) ∧
          z (2*d) = (ans ⟨d % m, Nat.mod_lt d hm⟩,0,f) ∧
          (∀ t, t ≤ 2*d → (z t).2.2 = f) ∧
          (z d).2.1 = (d : ℤ) ∧
          flag (z (d+1)).1 = decide (d % m = 0) := by
  let q : Fin k := ⟨2*m, by omega⟩
  let r (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt t hm⟩
  let go (t : ℕ) : Fin k := ⟨(r t).val, by have := (r t).isLt; omega⟩
  let ans (i : Fin m) : Fin k := ⟨m+i.val, by omega⟩
  let M : Machine k := fun s =>
    if s = q then (none, some (true,true,go 1))
    else if hs : s.val < m then
      (some (false,true,go (s.val+1)),some (true,false,ans ⟨s.val,hs⟩))
    else (some (false,false,s),none)
  let flag := fun s : Fin k => decide (s.val = m)
  have ms (t : ℕ) : M (go t) =
      (some (false,true,go (t+1)),some (true,false,ans (r t))) := by
    have ht : (go t).val < m := (r t).isLt
    have hq : go t ≠ q := by intro e; rw [e] at ht; dsimp [q] at ht; omega
    have hgo : go ((go t).val+1) = go (t+1) := by
      apply Fin.ext
      change (t % m + 1) % m = (t+1) % m
      rw [Nat.mod_add_mod]
    simp only [M, if_neg hq, dif_pos ht, hgo]
    rfl
  have ma (i : Fin m) : M (ans i) = (some (false,false,ans i),none) := by
    have hq : ans i ≠ q := by
      intro e
      have := congrArg Fin.val e
      dsimp [ans,q] at this
      omega
    have hi : ¬(ans i).val < m := by dsimp [ans]; omega
    simp only [M,if_neg hq,dif_neg hi]
  refine ⟨M,q,ans,flag,?_,?_⟩
  · intro i j e
    exact Fin.ext (Nat.add_left_cancel (show m + i.val = m + j.val from congrArg Fin.val e))
  intro d hd f
  let z : ℕ → State k := fun t =>
    if t = 0 then (q,0,f) else if t ≤ d then (go t,(t : ℤ),f)
    else (ans (r d),2*(d : ℤ) - t,f)
  have z0 : z 0 = (q,0,f) := by simp [z]
  have zout (t : ℕ) (ht : 0 < t) (hle : t ≤ d) :
      z t = (go t,(t : ℤ),f) := by simp [z,ht.ne',hle]
  have zback (t : ℕ) (ht : d < t) : z t = (ans (r d),2*(d : ℤ)-t,f) := by
    simp [z,show t ≠ 0 by omega,not_le.mpr ht]
  have zlast : z (2*d) = (ans (r d),0,f) := by
    rw [zback _ (by omega)]
    simp
  have step (s u : Fin k) (x : ℤ) (b : Bool)
      (hs : (if f x then (M s).2 else (M s).1) = some (f x,b,u)) :
      stepAt M (s,x,f) = some (u,x+(if b then (1:ℤ) else -1),f) := by
    have ht : (fun j => if j = x then f x else f j) = f := by
      funext j
      split
      · subst j; rfl
      · rfl
    change (if f x then (M s).2 else (M s).1).map _ = _
    rw [hs]
    simp [ht]
  refine ⟨z,⟨?_,?_⟩,z0,zlast,?_,?_,?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      rw [z0,zout _ (by omega) (by omega)]
      exact step q (go 1) 0 true (by simp [f,M])
    by_cases htd : t < d
    · rw [zout t (by omega) (by omega),zout (t+1) (by omega) (by omega),Nat.cast_add,Nat.cast_one]
      apply step _ _ _ true
      have hx : f t = false := by simp [f,ht0,htd.ne]
      rw [hx,ms]; rfl
    by_cases hte : t = d
    · subst t
      rw [zout d hd le_rfl,zback _ (by omega),
        show 2*(d : ℤ)-↑(d+1 : ℕ) = d + (-1:ℤ) by omega]
      apply step _ _ _ false
      simp [ms,f]
    · rw [zback t (by omega),zback (t+1) (by omega),
        show 2*(d : ℤ)-↑(t+1 : ℕ) = 2*(d : ℤ)-t + (-1:ℤ) by omega]
      apply step _ _ _ false
      have hx : f (2*(d : ℤ)-t) = false := by simp [f]; omega
      rw [hx,ma]; rfl
  · rw [zlast]
    simp [stepAt,ma,f]
  · intro t _
    simp [z]
    split_ifs <;> rfl
  · rw [zout _ hd le_rfl]
  · rw [zback _ (by omega)]
    simp [flag,ans,r]

end Game44

namespace Game44

private lemma markerTrack {m k : ℕ} (hm : 1 ≤ m) (M : Machine k) (q : Fin k)
    (ans : Fin m → Fin k) (flag : Fin k → Bool) (d : ℕ) (hd : 1 ≤ d)
    (h : let f := fun x : ℤ => decide (x = 0 ∨ x = (d : ℤ))
         ∃ z : ℕ → State k, valid M z (2*d) ∧ z 0 = (q,0,f) ∧
            z (2*d) = (ans ⟨d % m, Nat.mod_lt d hm⟩,0,f) ∧
            (∀ t, t ≤ 2*d → (z t).2.2 = f) ∧
            (z d).2.1 = (d : ℤ) ∧
            flag (z (d+1)).1 = decide (d % m = 0)) :
    (M (ans ⟨d % m, Nat.mod_lt d hm⟩)).2 = none ∧
    ∃ u : ℕ → Fin k, (M q).2 = some (true,true,u 1) ∧
      (∀ i, 1 ≤ i → i < d → (M (u i)).1 = some (false,true,u (i+1))) ∧
      (M (u d)).2 = some (true,false,u (d+1)) ∧ flag (u (d+1)) = decide (d % m = 0) := by
  let f := fun x : ℤ => decide (x = 0 ∨ x = (d : ℤ))
  obtain ⟨z,hv,h0,hend,hro,hpos,hflag⟩ := h
  have move (t : ℕ) (ht : t < 2*d) :
      ∃ b : Bool, (if f (z t).2.1 then (M (z t).1).2 else (M (z t).1).1) =
          some (f (z t).2.1, b,(z (t+1)).1) ∧
        (z (t+1)).2.1 = (z t).2.1 + (if b then (1:ℤ) else -1) := by
    have he := hv.1 t ht
    unfold stepAt at he
    simp only [hro t (by omega)] at he
    obtain ⟨⟨w,b,p⟩,hh,hz⟩ := Option.map_eq_some_iff.mp he
    change (p, _, _) = z (t+1) at hz
    have hw := hro (t+1) ht
    rw [← hz] at hw
    have hew : w = f (z t).2.1 := by
      simpa [f] using congrFun hw (z t).2.1
    rw [← hz]
    exact ⟨b, by simpa only [hew] using hh, rfl⟩
  have speed (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2*d) :
      (z i).2.1 - (z j).2.1 ≤ (j:ℤ) - i ∧ (z j).2.1 - (z i).2.1 ≤ (j:ℤ) - i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      obtain ⟨_,_,he⟩ := move j hj
      obtain ⟨h1,h2⟩ := ih (by omega)
      split at he <;> omega
  have pos (i : ℕ) (hi : i ≤ d) : (z i).2.1 = i := by
    have h1 := (speed 0 i (by omega) (by omega)).2
    have h2 := (speed i d hi (by omega)).2
    have hz : (z 0).2.1 = 0 := by rw [h0]
    omega
  have right (i : ℕ) (hi : i < d) :
      (if f i then (M (z i).1).2 else (M (z i).1).1) =
        some (f i,true,(z (i+1)).1) := by
    obtain ⟨b,hb,he⟩ := move i (by omega)
    rw [pos i (by omega)] at he hb
    rw [pos (i+1) hi] at he
    cases b
    · simp only [Bool.false_eq_true, ite_false] at he
      omega
    · exact hb
  constructor
  · have hs := hv.2
    rw [hend] at hs
    simp [stepAt] at hs
    exact hs
  refine ⟨fun i => (z i).1,?_,?_,?_,hflag⟩
  · have hr := right 0 hd
    rw [h0] at hr
    simpa [f] using hr
  · intro i h1 hi
    have hf : f i = false := by simp [f]; omega
    simpa [hf] using right i hi
  · obtain ⟨b,hb,he⟩ := move d (by omega)
    have hh := (speed (d+1) (2*d) (by omega) le_rfl).1
    have hz : (z (2*d)).2.1 = 0 := by rw [hend]
    cases b
    · simpa [hpos,f] using hb
    · simp only [ite_true] at he
      omega

end Game44

namespace Game44

lemma markerLower (m k : ℕ) (hm : 1 ≤ m) (h :
      ∃ (M : Machine k) (q : Fin k) (ans : Fin m → Fin k) (flag : Fin k → Bool),
        Function.Injective ans ∧ ∀ d : ℕ, 1 ≤ d →
          let f := fun x : ℤ => decide (x = 0 ∨ x = (d : ℤ))
          ∃ z : ℕ → State k, valid M z (2*d) ∧ z 0 = (q,0,f) ∧
            z (2*d) = (ans ⟨d % m, Nat.mod_lt d hm⟩,0,f) ∧
            (∀ t, t ≤ 2*d → (z t).2.2 = f) ∧
            (z d).2.1 = (d : ℤ) ∧
            flag (z (d+1)).1 = decide (d % m = 0)) : 2*m+1 ≤ k := by
  classical
  obtain ⟨M,q,ans,flag,hin,h⟩ := h
  have track := fun d hd => markerTrack hm M q ans flag d hd (h d hd)
  obtain ⟨u,hq,hu,hend,hflag⟩ := (track m hm).2
  have hterm (i : Fin m) : (M (ans i)).2 = none := by
    by_cases hi : i.val = 0
    · have he : (⟨m % m, Nat.mod_lt m hm⟩ : Fin m) = i := Fin.ext (by simp [hi])
      rw [← he]; exact (track m hm).1
    · have hd : 1 ≤ i.val := by omega
      have he : (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact he ▸ (track i.val hd).1
  have turn (d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
      ∃ p, (M (u d)).2 = some (true,false,p) ∧ flag p = decide (d % m = 0) := by
    obtain ⟨v,hv0,hv,ht,hf⟩ := (track d hd).2
    have eq (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) : u i = v i := by
      induction i, hi using Nat.le_induction with
      | base => exact congrArg Prod.snd (congrArg Prod.snd (Option.some.inj (hq.symm.trans hv0)))
      | succ i hi ih =>
        have h1 := hu i hi (by omega)
        rw [ih (by omega),hv i hi hid] at h1
        exact congrArg Prod.snd (congrArg Prod.snd (Option.some.inj h1.symm))
    exact ⟨v (d+1),by rw [eq d hd le_rfl,ht],hf⟩
  have distinct (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) : u i ≠ u j := by
    intro he
    have advance (t : ℕ) (ht : j+t ≤ m) : u (i+t) = u (j+t) := by
      induction t with
      | zero => exact he
      | succ t ih =>
        have h1 := hu (i+t) (by omega) (by omega)
        rw [ih (by omega), hu (j+t) (by omega) (by omega)] at h1
        exact congrArg Prod.snd (congrArg Prod.snd (Option.some.inj h1.symm))
    have eq := advance (m-j) (by omega)
    rw [Nat.add_sub_of_le hj] at eq
    obtain ⟨p,hp,hf⟩ := turn (i+(m-j)) (by omega) (by omega)
    rw [eq,hend] at hp
    have hpeq : u (m+1) = p :=
      congrArg Prod.snd (congrArg Prod.snd (Option.some.inj hp))
    rw [← hpeq,hflag,Nat.mod_self,Nat.mod_eq_of_lt (by omega : i+(m-j) < m)] at hf
    simp at hf
    omega
  let s := fun i : Fin m => u (i.val+1)
  have inj : Function.Injective s := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (distinct (i.val+1) (j.val+1) (by omega) (by omega) (by omega) he).elim
    · exact Fin.ext heq
    · exact (distinct (j.val+1) (i.val+1) (by omega) (by omega) (by omega) he.symm).elim
  have hq1 (i : Fin m) : q ≠ s i := by
    obtain ⟨p,hp,_⟩ := turn (i.val+1) (by omega) (by omega)
    intro he
    change q = u _ at he
    rw [← he, hq] at hp
    simp at hp
  have hq2 (i : Fin m) : q ≠ ans i := by
    intro he
    have hv := hterm i
    rw [← he,hq] at hv
    contradiction
  have hsa (i j : Fin m) : s i ≠ ans j := by
    obtain ⟨p,hp,_⟩ := turn (i.val+1) (by omega) (by omega)
    intro he
    change u _ = ans j at he
    rw [he,hterm] at hp
    contradiction
  let g : Option (Fin m ⊕ Fin m) → Fin k
    | none => q
    | some (.inl i) => s i
    | some (.inr i) => ans i
  have hg : Function.Injective g := by
    rintro (_ | (i|i)) (_ | (j|j)) he
    · rfl
    · exact (hq1 j he).elim
    · exact (hq2 j he).elim
    · exact (hq1 i he.symm).elim
    · rw [inj (show s i = s j from he)]
    · exact (hsa i j he).elim
    · exact (hq2 i he.symm).elim
    · exact (hsa j i he.symm).elim
    · rw [hin (show ans i = ans j from he)]
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hcard
  omega

end Game44

theorem Conjectures.Goldbach.TmTwoMarkerResidueReader : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ m k : ℕ, ∀ hm : 1 ≤ m,
      ((∃ (M : Machine k) (q : Fin k) (ans : Fin m → Fin k) (flag : Fin k → Bool),
        Function.Injective ans ∧ ∀ d : ℕ, 1 ≤ d →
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
          let f := fun x : ℤ => decide (x = 0 ∨ x = (d : ℤ))
          ∃ z : ℕ → State, valid z (2*d) ∧ z 0 = (q,0,f) ∧
            z (2*d) = (ans ⟨d % m, Nat.mod_lt d hm⟩,0,f) ∧
            (∀ t, t ≤ 2*d → (z t).2.2 = f) ∧
            (z d).2.1 = (d : ℤ) ∧
            flag (z (d+1)).1 = decide (d % m = 0))
        ↔ 2*m + 1 ≤ k)) := by
  intro _ _ _ _ m k hm
  exact ⟨Game44.markerLower m k hm, Game44.markerUpper m k hm⟩
