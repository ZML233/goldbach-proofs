import Mathlib.Data.List.Induction
import Mathlib.Data.List.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/- Greedy extension on the binary tree. Distinct normalized costs are
   bounded by the lengths of shortest completions. Author 郎海成. -/
namespace Height173
open scoped Classical

variable {n : ℕ} {s p q : Fin n} {E : Fin n → Bool → Bool → Fin n → Prop}
  {T : Fin n → Prop} {x y : List Bool} {a b : ℕ}

def Walk (E : Fin n → Bool → Bool → Fin n → Prop)
    (u v : Fin n) (w : List Bool) (a : ℕ) : Prop :=
  ∃ (z : ℕ → Fin n) (b : ℕ → Bool), z 0 = u ∧ z w.length = v ∧
    ((List.range w.length).filter b).length = a ∧
    ∀ i, (h : i < w.length) → E (z i) w[i] (b i) (z (i+1))

theorem empty : Walk E p q [] a ↔ p=q ∧ a=0 := by
  constructor
  · rintro ⟨z,b,h,k,l,_⟩
    exact ⟨h.symm.trans k, by simpa using l.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => p,fun _ => false,rfl,rfl,rfl,fun _ h => by simp at h⟩

theorem count (b : ℕ → Bool) (m : ℕ) :
    ((List.range (m+1)).filter b).length =
    (if b 0 then 1 else 0) + ((List.range m).filter fun i => b (i+1)).length := by
  cases e : b 0 <;> simp [List.range_succ_eq_map,List.filter_map,Function.comp_def,e,Nat.add_comm]

theorem head {c : Bool} :
    Walk E p q (c::x) a ↔
      ∃ r d k, E p c d r ∧ Walk E r q x k ∧ a = (if d then 1 else 0) + k := by
  constructor
  · rintro ⟨z,b,rfl,hz,hb,h⟩
    refine ⟨z 1,b 0,_,h 0 (by simp),
      ⟨fun i => z (i+1),fun i => b (i+1),rfl,hz,rfl,?_⟩,
      hb.symm.trans (count b x.length)⟩
    intro i hi
    exact h (i+1) (Nat.succ_lt_succ hi)
  · rintro ⟨r,d,k,he,⟨z,b,hz,hv,hb,h⟩,rfl⟩
    let Z : ℕ → Fin n := fun i => Nat.casesOn (motive := fun _ => Fin n) i p z
    let B : ℕ → Bool := fun i => Nat.casesOn (motive := fun _ => Bool) i d b
    refine ⟨Z,B,rfl,hv,?_,?_⟩
    · rw [List.length_cons,count]
      exact congrArg ((if d then 1 else 0) + ·) hb
    · intro i hi
      cases i with
      | zero =>
        change E p c d (z 0)
        rw [hz]
        exact he
      | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

theorem splice {r : Fin n} (h : Walk E p q x a) (g : Walk E q r y b) :
    Walk E p r (x++y) (a+b) := by
  induction x generalizing p a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := empty.mp h
    simpa using g
  | cons c x ih =>
    obtain ⟨u,d,k,he,ht,rfl⟩ := head.mp h
    exact head.mpr ⟨u,d,k+b,he,ih ht,Nat.add_assoc _ _ _⟩

theorem cut (h : Walk E p q (x++y) a) :
    ∃ r i j, Walk E p r x i ∧ Walk E r q y j ∧ a=i+j := by
  induction x generalizing p a with
  | nil => exact ⟨p,0,a,empty.mpr ⟨rfl,rfl⟩,h,(Nat.zero_add _).symm⟩
  | cons c x ih =>
    obtain ⟨u,d,k,he,ht,rfl⟩ := head.mp h
    obtain ⟨v,i,j,hi,hj,rfl⟩ := ih ht
    exact ⟨v,(if d then 1 else 0)+i,j,head.mpr ⟨u,d,i,he,hi,rfl⟩,
      hj,(Nat.add_assoc _ _ _).symm⟩

theorem cheap (h : Walk E p q x a) : a ≤ x.length := by
  obtain ⟨z,b,_,_,rfl,_⟩ := h
  simpa using List.length_filter_le b (List.range x.length)

def Done (E : Fin n → Bool → Bool → Fin n → Prop) (T : Fin n → Prop)
    (p : Fin n) (m : ℕ) : Prop :=
  ∃ w a t, T t ∧ Walk E p t w a ∧ w.length = m

def Short (E : Fin n → Bool → Bool → Fin n → Prop) (T : Fin n → Prop)
    (p : Fin n) (m : ℕ) : Prop :=
  Done E T p m ∧ ∀ k, Done E T p k → m ≤ k

theorem shorter {m : ℕ} (h : Short E T p (m+1)) : ∃ r, Short E T r m := by
  obtain ⟨⟨w,a,t,ht,hw,hl⟩,hmin⟩ := h
  cases w with
  | nil => simp at hl
  | cons c w =>
    obtain ⟨r,d,k,he,hr,_⟩ := head.mp hw
    refine ⟨r,⟨w,k,t,ht,hr,Nat.succ.inj hl⟩,?_⟩
    rintro l ⟨v,b,u,hu,hv,rfl⟩
    exact Nat.le_of_succ_le_succ (hmin _ ⟨c::v, (if d then 1 else 0)+b,u,
      hu,head.mpr ⟨r,d,b,he,hv,rfl⟩,rfl⟩)

theorem lengths {m : ℕ} (h : Short E T p m) (k : ℕ) (hk : k ≤ m) :
    ∃ r, Short E T r k := by
  induction m generalizing p with
  | zero => exact ⟨p,by rwa [show k=0 by omega]⟩
  | succ m ih =>
    by_cases e : k=m+1
    · exact ⟨p,e.symm ▸ h⟩
    obtain ⟨r,hr⟩ := shorter h
    exact ih hr (by omega)

theorem finish (h : ∃ w a t, T t ∧ Walk E p t w a) :
    ∃ w a t, T t ∧ Walk E p t w a ∧ w.length < n := by
  have ex : ∃ m, Done E T p m := by
    obtain ⟨w,a,t,ht,hw⟩ := h
    exact ⟨_,w,a,t,ht,hw,rfl⟩
  let m := Nat.find ex
  have sh : Short E T p m := ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  have all : ∀ i : Fin (m+1), ∃ r, Short E T r i.val :=
    fun i => lengths sh i.val (Nat.le_of_lt_succ i.isLt)
  let g := fun i => Classical.choose (all i)
  have hg : ∀ i, Short E T (g i) i.val := fun i => Classical.choose_spec (all i)
  have inj : Function.Injective g := by
    intro i j e
    have a := hg i
    rw [e] at a
    exact Fin.ext (le_antisymm (a.2 _ (hg j).1) ((hg j).2 _ a.1))
  have hn := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_fin] at hn
  obtain ⟨w,a,t,ht,hw,hl⟩ := sh.1
  exact ⟨w,a,t,ht,hw,by omega⟩


def Hit (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) (w : List Bool) (a : ℕ) := ∃ v, T v ∧ Walk E s v w a

def Extends (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) (H : List Bool → ℕ) :=
  H [] = 0 ∧ (∀ w a, Hit s E T w a → H w = a) ∧
    ∀ w c, H w ≤ H (w ++ [c]) ∧ H (w ++ [c]) ≤ H w + 1

def Fits (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) :=
  ∀ u v w a b, Hit s E T (u ++ v) a → Hit s E T (u ++ w) b → a ≤ b + v.length

def Rise (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) (w : List Bool) (h : ℕ) :=
  ∃ z d, Hit s E T (w++z) d ∧ h+z.length < d

noncomputable def grow (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) : List Bool → ℕ :=
  List.reverseRec (motive := fun _ => ℕ) 0
    (fun w c h => if Rise s E T (w++[c]) h then h+1 else h)

theorem root : grow s E T [] = 0 := by simp [grow]

theorem step (c : Bool) : grow s E T (x++[c]) =
    if Rise s E T (x++[c]) (grow s E T x) then grow s E T x+1 else grow s E T x := by
  unfold grow
  rw [List.reverseRec_concat]

theorem window (hc : Fits s E T) (x : List Bool) :
    ∀ z d, Hit s E T (x++z) d → grow s E T x ≤ d ∧ d ≤ grow s E T x+z.length := by
  induction x using List.reverseRecOn with
  | nil =>
    rintro z d ⟨v,_,hv⟩
    rw [root,zero_add]
    exact ⟨Nat.zero_le _,cheap hv⟩
  | append_singleton w c ih =>
    intro z d hd
    have h := ih (c::z) d (by simpa only [List.append_assoc,List.singleton_append] using hd)
    rw [List.length_cons] at h
    rw [step]
    split
    · rename_i hr
      obtain ⟨t,b,hb,ht⟩ := hr
      have hv := hc _ _ _ _ _ hb hd
      omega
    · rename_i hr
      exact ⟨h.1, le_of_not_gt (fun hlt => hr ⟨z,d,hd,hlt⟩)⟩

theorem extend (hc : Fits s E T) : Extends s E T (grow s E T) := by
  refine ⟨root,?_,?_⟩
  · intro w a ha
    have h := window hc w [] a (by simpa using ha)
    exact le_antisymm h.1 (by simpa using h.2)
  · intro w c
    rw [step]
    split <;> omega

theorem path {H : List Bool → ℕ} (he : Extends s E T H) (x y : List Bool) :
    H x ≤ H (x++y) ∧ H (x++y) ≤ H x+y.length := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    rw [← List.append_assoc,List.length_append,List.length_singleton]
    have h := he.2.2 (x++w) c
    omega

theorem fits {H : List Bool → ℕ} (he : Extends s E T H) : Fits s E T := by
  intro u v w i j hi hj
  rw [← he.2.1 _ _ hi,← he.2.1 _ _ hj]
  exact (path he u v).2.trans (Nat.add_le_add_right (path he u w).1 _)

def Live (E : Fin n → Bool → Bool → Fin n → Prop) (T : Fin n → Prop) :=
  ∀ p, ∃ w a t, T t ∧ Walk E p t w a

def Code (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) (x : List Bool) (p : Fin n) (b : Fin (2*n)) :=
  (b.val=0 ↔ ¬ ∃ a, Walk E s p x a) ∧
    ∀ a, Walk E s p x a → b.val + grow s E T x = n+a

theorem digit (hl : Live E T) (hc : Fits s E T) (x : List Bool) (p : Fin n) :
    ∃ b, Code s E T x p b := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
  by_cases h : ∃ a, Walk E s p x a
  · obtain ⟨a,ha⟩ := h
    obtain ⟨w,d,t,ht,hd,hw⟩ := finish (hl p)
    have hdw := cheap hd
    have hs (i) (hi : Walk E s p x i) : grow s E T (x++w) = i+d :=
      (extend hc).2.1 _ _ ⟨t,ht,splice hi hd⟩
    have h1 := hs a ha
    have h2 := path (extend hc) x w
    refine ⟨⟨n+a-grow s E T x,by omega⟩,?_,?_⟩
    · constructor
      · intro e
        change n+a-grow s E T x=0 at e
        omega
      · intro h
        exact (h ⟨a,ha⟩).elim
    · intro j hj
      change n+a-grow s E T x+grow s E T x = n+j
      have := hs j hj
      omega
  · exact ⟨⟨0,by omega⟩,⟨fun _ => h,fun _ => rfl⟩,fun a ha => (h ⟨a,ha⟩).elim⟩


def Moves (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
    (T : Fin n → Prop) (x y : List Bool) :=
  ∀ p a, Walk E s p x a → ∃ b, Walk E s p y b ∧ a+grow s E T y = b+grow s E T x

theorem transfer (hm : Moves s E T x y) {w : List Bool} (ha : Walk E s p (x++w) a) :
    ∃ b, Walk E s p (y++w) b ∧ a+grow s E T y = b+grow s E T x := by
  obtain ⟨r,i,j,hi,hj,rfl⟩ := cut ha
  obtain ⟨k,hk,e⟩ := hm r i hi
  exact ⟨k+j,splice hk hj,by omega⟩

theorem follows (hm : Moves s E T x y) (c : Bool) :
    Rise s E T (x++[c]) (grow s E T x) → Rise s E T (y++[c]) (grow s E T y) := by
  rintro ⟨z,a,⟨p,hp,ha⟩,h⟩
  rw [List.append_assoc] at ha
  obtain ⟨b,hb,e⟩ := transfer hm ha
  rw [← List.append_assoc] at hb
  exact ⟨z,b,⟨p,hp,hb⟩,by omega⟩

theorem more (hm : Moves s E T x y) (c : Bool)
    (e : grow s E T (x++[c])+grow s E T y = grow s E T (y++[c])+grow s E T x) :
    Moves s E T (x++[c]) (y++[c]) := by
  intro p i hi
  obtain ⟨j,hj,h⟩ := transfer hm hi
  exact ⟨j,hj,by omega⟩

theorem decode {A B : Fin n → Fin (2*n)}
    (hA : ∀ p, Code s E T x p (A p)) (hB : ∀ p, Code s E T y p (B p)) (e : A=B) :
    Moves s E T x y := by
  subst B
  intro p i hi
  have h : ∃ j, Walk E s p y j := by
    by_contra hn
    exact (hA p).1.mp ((hB p).1.mpr hn) ⟨i,hi⟩
  obtain ⟨j,hj⟩ := h
  have u := (hA p).2 i hi
  have v := (hB p).2 j hj
  exact ⟨j,hj,by omega⟩

theorem encode {A B : Fin n → Fin (2*n)}
    (hA : ∀ p, Code s E T x p (A p)) (hB : ∀ p, Code s E T y p (B p))
    (h : Moves s E T x y) (k : Moves s E T y x) : A=B := by
  funext p
  apply Fin.ext
  by_cases u : ∃ a, Walk E s p x a
  · obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb,e⟩ := h p a ha
    have f := (hA p).2 a ha
    have g := (hB p).2 b hb
    omega
  · rw [(hA p).1.mpr u]
    apply Eq.symm
    apply (hB p).1.mpr
    rintro ⟨b,hb⟩
    obtain ⟨a,ha,_⟩ := k p b hb
    exact u ⟨a,ha⟩

def Reg (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop) (T : Fin n → Prop) :=
  ∃ (H : List Bool → ℕ) (C : List Bool → Fin ((2*n)^n)),
    Extends s E T H ∧ ∀ u v, C u = C v → ∀ c : Bool,
      C (u ++ [c]) = C (v ++ [c]) ∧ H (u ++ [c]) + H v = H (v ++ [c]) + H u

theorem regular (hl : Live E T) (hc : Fits s E T) : Reg s E T := by
  let A := fun x p => Classical.choose (digit hl hc x p)
  have hA : ∀ x p, Code s E T x p (A x p) := fun x p => Classical.choose_spec (digit hl hc x p)
  let e : (Fin n → Fin (2*n)) ≃ Fin ((2*n)^n) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  refine ⟨grow s E T,fun x => e (A x),extend hc,?_⟩
  intro x y he c
  have h := e.injective (show e (A x) = e (A y) from he)
  have f := decode (hA x) (hA y) h
  have g := decode (hA y) (hA x) h.symm
  have eq : grow s E T (x++[c])+grow s E T y = grow s E T (y++[c])+grow s E T x := by
    have iffR := Iff.intro (follows f c) (follows g c)
    rw [step,step]
    by_cases hr : Rise s E T (x++[c]) (grow s E T x)
    · rw [ite_eq_left hr,ite_eq_left (iffR.mp hr)]
      omega
    · rw [ite_eq_right hr,ite_eq_right (mt iffR.mpr hr)]
      omega
  exact ⟨congrArg e (encode (hA _) (hA _) (more f c eq) (more g c eq.symm)),eq⟩

end Height173

open Height173 in
theorem Conjectures.Goldbach.TmBinaryTreeHeightExtension : (by
  exact
    ∀ (n : ℕ) (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
        (T : Fin n → Prop),
      let walk := fun (u v : Fin n) (w : List Bool) (a : ℕ) =>
        ∃ (z : ℕ → Fin n) (b : ℕ → Bool), z 0 = u ∧ z w.length = v ∧
          ((List.range w.length).filter b).length = a ∧
          ∀ i, (h : i < w.length) → E (z i) w[i] (b i) (z (i+1))
      let mark := fun w a => ∃ v, T v ∧ walk s v w a
      let ext := fun H : List Bool → ℕ =>
        H [] = 0 ∧ (∀ w a, mark w a → H w = a) ∧
        ∀ w c, H w ≤ H (w ++ [c]) ∧ H (w ++ [c]) ≤ H w + 1
      let compat := ∀ u v w a b, mark (u ++ v) a → mark (u ++ w) b → a ≤ b + v.length
      let regular := ∃ (H : List Bool → ℕ) (C : List Bool → Fin ((2*n)^n)),
        ext H ∧ ∀ u v, C u = C v → ∀ c : Bool,
          C (u ++ [c]) = C (v ++ [c]) ∧ H (u ++ [c]) + H v = H (v ++ [c]) + H u
      (∀ v, (∃ w a, walk s v w a) ∧ (∃ w a t, T t ∧ walk v t w a)) →
        ((compat ↔ (∃ H, ext H)) ∧ ((∃ H, ext H) ↔ regular))) := by
  intro n s E T
  dsimp only
  intro h
  change (Fits s E T ↔ ∃ H, Extends s E T H) ∧ ((∃ H, Extends s E T H) ↔ Reg s E T)
  exact ⟨⟨fun hc => ⟨_,extend hc⟩,fun ⟨_,he⟩ => fits he⟩,
    ⟨fun ⟨_,he⟩ => regular (fun p => (h p).2) (fits he),fun ⟨H,_,he,_⟩ => ⟨H,he⟩⟩⟩
