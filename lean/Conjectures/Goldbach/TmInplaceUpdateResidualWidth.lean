import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

namespace IW46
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


abbrev Word (r : ℕ) := Fin r → Bool
def splice {r : ℕ} (i : ℕ) (u v : Word r) (j : Fin r) := if j.val < i then u j else v j
def init {r : ℕ} (u : Word r) (b : Bool) (x : ℤ) :=
  if x = (r : ℤ) then b else decide (∃ j : Fin r, x = (j.val : ℤ) ∧ u j = true)
def cost (r : ℕ) (w : ℕ → ℕ) := ((List.range (r+1)).map w).sum
def fits {r : ℕ} (F : Word r → Bool → Bool) (w : ℕ → ℕ) (budget : ℕ) :=
  ∃ (k : ℕ) (M : Machine k) (q : Fin k) (pool : Fin budget → Fin k),
    k ≤ cost r w+r ∧ ∀ (u : Word r) (b : Bool),
    ∃ z : ℕ → State k, valid M z (2*r) ∧ z 0 = (q,0,init u b) ∧
      (z (2*r)).2 = (0,init u (F u b)) ∧
      ∀ t : ℕ, t ≤ r → (z t).2.1 = (t : ℤ) ∧ ∃ j, pool j = (z t).1
def spec {r : ℕ} (F : Word r → Bool → Bool) (w : ℕ → ℕ) :=
  ∀ i, i ≤ r → ∃ c : Word r → Fin (w i), Function.Surjective c ∧
    ∀ u v, (c u = c v ↔ ∀ z b, F (splice i u z) b = F (splice i v z) b)
abbrev Node (r : ℕ) (w : ℕ → ℕ) := Σ i : Fin (r+1), Fin (w i.val)

lemma readInit {r : ℕ} (u : Word r) (b : Bool) (i : Fin r) : init u b i.val = u i := by
  unfold init
  rw [ite_eq_right (show (i.val:ℤ) ≠ r by omega)]
  cases hi : u i
  · apply decide_eq_false
    rintro ⟨j,h,hj⟩
    have e : i = j := Fin.ext (by omega)
    rw [← e,hi] at hj
    contradiction
  · exact decide_eq_true ⟨i,rfl,hi⟩

lemma cardNode (r : ℕ) (w : ℕ → ℕ) : Fintype.card (Node r w) = cost r w := by
  unfold Node cost
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  have eq (n : ℕ) : (∑ x ∈ Finset.range n, w x) = ((List.range n).map w).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  exact eq _

end IW46
namespace IW46

def action {k : ℕ} (M : Machine k) (a : Fin k) (b : Bool) := if b then (M a).2 else (M a).1

lemma lower (r : ℕ) (F : Word r → Bool → Bool) (w : ℕ → ℕ) (hr : 1 ≤ r)
    (hs : spec F w) (budget : ℕ) (h : fits F w budget) : cost r w ≤ budget := by
  classical
  obtain ⟨k,M,q,pool,_,h⟩ := h
  choose z hv h0 hf ho using h
  let A := fun u b t => (z u b t).1
  have start (u b) : A u b 0 = q := congrArg Prod.fst (h0 u b)
  have read0 (u b t) (ht : t ≤ r) (j : ℕ) (hj : t ≤ j) :
      (z u b t).2.2 j = init u b j := by
    induction t with
    | zero => rw [h0]
    | succ t ih =>
      obtain ⟨⟨w,d,p⟩,_,hm⟩ := Option.map_eq_some_iff.mp ((hv u b).1 t (by omega))
      have ne : (j:ℤ) ≠ (z u b t).2.1 := by rw [(ho u b t (by omega)).1];omega
      rw [← hm]
      simp only [ite_eq_right ne]
      exact ih (by omega) (by omega)
  have forward (u b) (t : ℕ) (ht : t < r) : ∃ a,
      action M (A u b t) (u ⟨t,ht⟩) = some (a,true,A u b (t+1)) := by
    obtain ⟨⟨v,d,p⟩,hh,hm⟩ := Option.map_eq_some_iff.mp ((hv u b).1 t (by omega))
    have he : (z u b (t+1)).2.1 = (z u b t).2.1 + (if d then (1:ℤ) else -1) :=
      congrArg (fun x : State k => x.2.1) hm.symm
    rw [(ho u b _ ht).1,(ho u b _ ht.le).1] at he
    have hd : d = true := by cases d <;> simp at he ⊢
    have rd : init u b t = u ⟨t,ht⟩ := readInit u b ⟨t,ht⟩
    rw [(ho u b t ht.le).1,read0 u b t ht.le t le_rfl,rd,hd] at hh
    refine ⟨v,?_⟩
    unfold A
    rw [← hm]
    exact hh
  have back (u b) (t : ℕ) (ht : r ≤ t) (hu : t ≤ 2*r) :
      (z u b t).2.1 ≤ 2*(r:ℤ)-t := by
    have aux (j : ℕ) (hj : t ≤ j) (hle : j ≤ 2*r) :
        (z u b t).2.1 ≤ (z u b j).2.1 + ((j:ℤ)-t) := by
      induction j,hj using Nat.le_induction with
      | base => simp
      | succ j _ ih =>
        obtain ⟨⟨_,d,_⟩,_,hm⟩ := Option.map_eq_some_iff.mp ((hv u b).1 j hle)
        have he : (z u b (j+1)).2.1 = (z u b j).2.1 + (if d then (1:ℤ) else -1) :=
          congrArg (fun x : State k => x.2.1) hm.symm
        have := ih (by omega)
        split at he <;> omega
    have haux := aux (2*r) hu le_rfl
    rw [hf] at haux
    dsimp only at haux
    omega
  have turn (u b) : ∃ p, action M (A u b r) b = some (F u b,false,p) := by
    obtain ⟨⟨v,d,p⟩,hh,hm⟩ := Option.map_eq_some_iff.mp ((hv u b).1 r (by omega))
    have he : (z u b (r+1)).2.1 = (z u b r).2.1 + (if d then (1:ℤ) else -1) :=
      congrArg (fun x : State k => x.2.1) hm.symm
    rw [(ho u b r le_rfl).1] at he
    have hd : d = false := by
      have := back u b (r+1) (by omega) (by omega)
      cases d <;> simp at he ⊢; omega
    have keep (j : ℕ) (hj : r+1 ≤ j) (hle : j ≤ 2*r) : (z u b j).2.2 r = v := by
      induction j,hj using Nat.le_induction with
      | base =>
        rw [← hm]
        simp [(ho u b r le_rfl).1]
      | succ j hj ih =>
        obtain ⟨⟨_,_,_⟩,_,hmj⟩ := Option.map_eq_some_iff.mp ((hv u b).1 j hle)
        have ne : (r:ℤ) ≠ (z u b j).2.1 := by have := back u b j (by omega) (by omega);omega
        rw [← hmj]
        simp only [ite_eq_right ne]
        exact ih (by omega)
    have hw := keep (2*r) (by omega) le_rfl
    rw [hf] at hw
    have hw' : F u b = v := by simpa [init] using hw
    have rd : init u b r = b := by simp [init]
    rw [(ho u b r le_rfl).1,read0 u b r le_rfl r le_rfl,rd,hd,← hw'] at hh
    exact ⟨p,hh⟩
  have same (u b v c i j) (e : A u b i = A v c j)
      (t : ℕ) (ti : i+t ≤ r) (tj : j+t ≤ r)
      (eq : ∀ d : ℕ, ∀ h : d < t, u ⟨i+d,by omega⟩ = v ⟨j+d,by omega⟩) :
      A u b (i+t) = A v c (j+t) := by
    induction t with
    | zero => exact e
    | succ t ih =>
      obtain ⟨x,hx⟩ := forward u b (i+t) (by omega)
      obtain ⟨y,hy⟩ := forward v c (j+t) (by omega)
      rw [ih (by omega) (by omega) (fun d hd => eq d (by omega)),eq t (by omega),hy] at hx
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hx)).2).2.symm
  have pref (u v b i) (hi : i ≤ r) :
      A u false i = A (splice i u v) b i := by
    have h := same u false (splice i u v) b 0 0
      ((start _ _).trans (start _ _).symm) i (by omega) (by omega)
      (fun d hd => by simp [splice,hd])
    simpa only [Nat.zero_add] using h
  have notLt (u v i j) (hi : i < j) (hj : j ≤ r)
      (e : A u false i = A v false j) : False := by
    let z0 : Word r := fun _ => false
    let a := splice i u z0
    let b := splice j v z0
    have he : A a false i = A b false j :=
      (pref u z0 false i (by omega)).symm.trans (e.trans (pref v z0 false j hj))
    have ee := same a false b false i j he (r-j) (by omega) (by omega)
      (fun d hd => by simp [a,b,splice,z0])
    rw [Nat.add_sub_of_le hj] at ee
    obtain ⟨_,h1⟩ := forward a false (i+(r-j)) (by omega)
    obtain ⟨_,h2⟩ := turn b false
    have hf : a ⟨i+(r-j),by omega⟩ = false := by simp [a,splice,z0]
    rw [hf,ee,h2] at h1
    simp at h1
  have residual (u v i) (hi : i ≤ r) (e : A u false i = A v false i)
      (t : Word r) (b : Bool) : F (splice i u t) b = F (splice i v t) b := by
    have he := (pref u t b i hi).symm.trans (e.trans (pref v t b i hi))
    have ee := same (splice i u t) b (splice i v t) b i i he (r-i) (by omega) (by omega)
      (fun d hd => by simp [splice])
    rw [Nat.add_sub_of_le hi] at ee
    obtain ⟨_,h1⟩ := turn (splice i u t) b
    obtain ⟨_,h2⟩ := turn (splice i v t) b
    rw [ee,h2] at h1
    exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  have codes (i : Fin (r+1)) := hs i.val (by omega)
  choose C surj heq using codes
  have lifts (i : Fin (r+1)) (a : Fin (w i.val)) : ∃ u, C i u = a := surj i a
  choose rep repEq using lifts
  have ind (x : Node r w) : ∃ j, pool j = A (rep x.1 x.2) false x.1.val :=
    (ho _ _ _ (by omega)).2
  choose g hg using ind
  have inj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eg
    have he := (hg ⟨i,a⟩).symm.trans ((congrArg pool eg).trans (hg ⟨j,b⟩))
    have e : i = j := Fin.ext (le_antisymm
      (le_of_not_gt (fun h => notLt _ _ _ _ h (by omega) he.symm))
      (le_of_not_gt (fun h => notLt _ _ _ _ h (by omega) he)))
    subst j
    have ee := (heq i (rep i a) (rep i b)).mpr (residual _ _ i.val (by omega) he)
    rw [repEq,repEq] at ee
    rw [ee]
  have card := Fintype.card_le_of_injective g inj
  rwa [cardNode,Fintype.card_fin] at card

end IW46
namespace IW46

lemma walk46 {r k budget : ℕ} (hr : 1 ≤ r) (F : Word r → Bool → Bool)
    (M : Machine k) (q : Fin k) (pool : Fin budget → Fin k)
    (go : (i : ℕ) → i ≤ r → Word r → Fin k) (back : ℕ → Fin k)
    (hzero : ∀ u, go 0 (Nat.zero_le _) u = q)
    (hpool : ∀ i hi u, ∃ j, pool j = go i hi u)
    (hout : ∀ i (hi : i < r) (u : Word r),
        let b := u (⟨i,hi⟩ : Fin r)
        let s := go i hi.le u
        (if b then (M s).2 else (M s).1) = some (b,true,go (i+1) hi u))
    (hturn : ∀ u (b : Bool), (if b then (M (go r le_rfl u)).2 else (M (go r le_rfl u)).1) =
      some (F u b,false,back (r-1)))
    (hrev : ∀ j, 0 < j → j < r → ∀ b : Bool,
      (if b then (M (back j)).2 else (M (back j)).1) = some (b,false,back (j-1)))
    (hstop : M (back 0) = (none,none))
    (u : Word r) (b : Bool) :
    ∃ z : ℕ → State k, valid M z (2*r) ∧ z 0 = (q,0,init u b) ∧
      (z (2*r)).2 = (0,init u (F u b)) ∧
      ∀ t : ℕ, t ≤ r → (z t).2.1 = (t : ℤ) ∧ ∃ j, pool j = (z t).1 := by
  have keep (p s : Fin k) (x : ℤ) (f : ℤ → Bool) (d : Bool)
      (ha : (if f x then (M p).2 else (M p).1) = some (f x,d,s)) :
      stepAt M (p,x,f) = some (s,x+(if d then (1:ℤ) else -1),f) := by
    have hw : (fun i : ℤ => if i = x then f x else f i) = f := by
      funext i; split; next h => rw [h]
      rfl
    change (if f x then (M p).2 else (M p).1).map _ = _
    rw [ha]
    simp only [Option.map_some,hw]
  let z : ℕ → State k := fun t =>
    if ht : t ≤ r then (go t ht u,(t:ℤ),init u b)
    else (back (2*r-t),↑(2*r-t : ℕ),init u (F u b))
  have zo (t : ℕ) (ht : t ≤ r) : z t = (go t ht u,(t:ℤ),init u b) := dite_eq_left ht
  have zr (t : ℕ) (ht : r < t) :
      z t = (back (2*r-t),↑(2*r-t : ℕ),init u (F u b)) := dite_eq_right (not_le.mpr ht)
  have zf : z (2*r) = (back 0,0,init u (F u b)) := by
    rw [zr _ (by omega),Nat.sub_self]; rfl
  refine ⟨z,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t ht
    by_cases ho : t < r
    · rw [zo _ ho.le,zo _ ho,Nat.cast_succ]
      apply keep _ _ _ _ true
      rw [show init u b t = u ⟨t,ho⟩ from readInit u b ⟨t,ho⟩]
      exact hout _ ho u
    by_cases he : t = r
    · subst t
      rw [zo _ le_rfl,zr _ (by omega),show 2*r-(r+1) = r-1 by omega,
        show (↑(r-1 : ℕ):ℤ) = r + (-1:ℤ) by omega]
      have hw : (fun j : ℤ => if j = (r:ℤ) then F u b else init u b j) = init u (F u b) := by
        funext j
        unfold init
        split <;> rfl
      simp only [stepAt,show init u b r = b by simp [init],hturn,Option.map_some,hw]
      rfl
    · rw [zr _ (by omega),zr _ (by omega),show 2*r-(t+1) = (2*r-t)-1 by omega,
        show (↑((2*r-t)-1 : ℕ):ℤ) = ↑(2*r-t : ℕ) + (-1:ℤ) by omega]
      exact keep _ _ _ _ false (hrev (2*r-t) (by omega) (by omega) _)
  · rw [zf]
    simp [stepAt,hstop]
  · rw [zo _ (by omega),hzero]; rfl
  · rw [zf]
  · intro t ht; rw [zo _ ht]; exact ⟨rfl,hpool _ _ _⟩

lemma upper (r : ℕ) (F : Word r → Bool → Bool) (w : ℕ → ℕ)
    (hr : 1 ≤ r) (hs : spec F w) (budget : ℕ) (hc : cost r w ≤ budget) : fits F w budget := by
  classical
  unfold spec at hs
  choose c sur he using hs
  let X := Node r w ⊕ Fin r
  let k := Fintype.card X
  let e : X ≃ Fin k := Fintype.equivFin X
  let rep (i : ℕ) (hi : i ≤ r) (z : Fin (w i)) := Classical.choose (sur i hi z)
  let go (i : ℕ) (hi : i ≤ r) (u : Word r) := e (.inl ⟨⟨i,Nat.lt_succ_of_le hi⟩,c i hi u⟩)
  let back (j : ℕ) := e (.inr ⟨j % r,Nat.mod_lt _ hr⟩)
  let upd (i : ℕ) (u : Word r) (b : Bool) : Word r := fun j => if j.val = i then b else u j
  let tr (x : X) (b : Bool) : Option (Move k) :=
    match x with
    | .inl ⟨i,z⟩ =>
      let u := rep i.val (Nat.le_of_lt_succ i.isLt) z
      if hi : i.val < r then some (b,true,go (i.val+1) hi (upd i.val u b))
      else some (F u b,false,back (r-1))
    | .inr j => if j.val = 0 then none else some (b,false,back (j.val-1))
  let M : Machine k := fun s => (tr (e.symm s) false,tr (e.symm s) true)
  have read (x : X) (b : Bool) : (if b then (M (e x)).2 else (M (e x)).1) = tr x b := by
    cases b <;> simp [M]
  have hrep (i : ℕ) (hi : i ≤ r) (u : Word r) (z : Word r) (b : Bool) :
      F (splice i (rep i hi (c i hi u)) z) b = F (splice i u z) b :=
    (he i hi _ _).mp (Classical.choose_spec (sur i hi (c i hi u))) z b
  have hpool : Fintype.card (Node r w) ≤ Fintype.card (Fin budget) := by
    rw [cardNode,Fintype.card_fin]; exact hc
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hpool
  let q := go 0 (Nat.zero_le _) (fun _ => false)
  let pool := Function.extend j (fun y => e (.inl y)) (fun _ => q)
  refine ⟨k,M,q,pool,?_,?_⟩
  · change Fintype.card (Node r w ⊕ Fin r) ≤ _
    rw [Fintype.card_sum,cardNode,Fintype.card_fin]
  apply walk46 hr F M q pool go back
  · intro u
    have h0 : c 0 (Nat.zero_le _) u = c 0 (Nat.zero_le _) (fun _ => false) := by
      apply (he _ _ _ _).mpr
      intro z b
      have hz (x : Word r) : splice 0 x z = z := by funext t; simp [splice]
      rw [hz,hz]
    unfold q go
    rw [h0]
  · intro i hi u
    exact ⟨j ⟨⟨i,Nat.lt_succ_of_le hi⟩,c i hi u⟩,j.injective.extend_apply _ _ _⟩
  · intro i hi u
    let x : Fin r := ⟨i,hi⟩
    let v := rep i hi.le (c i hi.le u)
    have eq : c (i+1) hi (upd i v (u x)) = c (i+1) hi u := by
      apply (he _ _ _ _).mpr
      intro z b
      let a : Word r := fun j => if j.val = i then u j else z j
      have left : splice (i+1) (upd i v (u x)) z = splice i v a := by
        funext t
        by_cases et : t.val = i
        · have htx : t = x := Fin.ext et
          simp [splice,upd,a,et,show u x = u t from congrArg u htx.symm]
        · simp only [splice,upd,a,ite_eq_right et]
          split_ifs <;> first | rfl | omega
      have right : splice (i+1) u z = splice i u a := by
        funext t
        simp only [splice,a]
        split_ifs <;> first | rfl | omega
      rw [left,right]
      exact hrep i hi.le u a b
    dsimp only
    unfold go
    rw [read]
    change (if h : i < r then some (u x,true,go (i+1) h (upd i v (u x)))
      else some (F v (u x),false,back (r-1))) = some (u x,true,go (i+1) hi u)
    rw [dite_eq_left hi]
    unfold go
    rw [eq]
  · intro u b
    have eq := hrep r le_rfl u u b
    have last (v : Word r) : splice r v u = v := by funext i; simp [splice,i.isLt]
    rw [last,last] at eq
    unfold go
    rw [read]
    simp only [tr,lt_self_iff_false,dite_false,eq]
  · intro i h0 hi b
    unfold back
    rw [read]
    simp [tr,back,Nat.mod_eq_of_lt hi,h0.ne']
  · simp [M,back,tr]

end IW46



theorem Conjectures.Goldbach.TmInplaceUpdateResidualWidth : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (r : ℕ) (F : (Fin r → Bool) → Bool → Bool) (w : ℕ → ℕ), 1 ≤ r →
      let Word := Fin r → Bool
      let splice := fun (i : ℕ) (u v : Word) (j : Fin r) => if j.val < i then u j else v j
      let init := fun (u : Word) (b : Bool) (x : ℤ) =>
        if x = (r : ℤ) then b else decide (∃ j : Fin r, x = (j.val : ℤ) ∧ u j = true)
      let cost := ((List.range (r+1)).map w).sum
      let fits := fun (budget : ℕ) =>
        ∃ (k : ℕ) (M : Machine k) (q : Fin k) (pool : Fin budget → Fin k),
          k ≤ cost+r ∧
          ∀ (u : Word) (b : Bool),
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
          ∃ z : ℕ → State, valid z (2*r) ∧ z 0 = (q,0,init u b) ∧
            (z (2*r)).2 = (0,init u (F u b)) ∧
            (∀ t : ℕ, t ≤ r → (z t).2.1 = (t : ℤ) ∧ ∃ j, pool j = (z t).1)
      (∀ i, i ≤ r → ∃ c : Word → Fin (w i), Function.Surjective c ∧
        ∀ u v, (c u = c v ↔ ∀ z b, F (splice i u z) b = F (splice i v z) b)) →
      ∀ budget : ℕ, (fits budget ↔ cost ≤ budget)) := by

  intro _ _ _ _ r F w hr _ _ _ _ _ hs budget
  exact ⟨IW46.lower r F w hr hs budget,IW46.upper r F w hr hs budget⟩
