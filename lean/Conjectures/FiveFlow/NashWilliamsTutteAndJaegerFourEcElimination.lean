import Mathlib

namespace TwoTrees19
open Finset Relation
variable {V E : Type} (t h : E → V)
abbrev K := ZMod 2

def grad (p : V → K) (e : E) := p (t e) - p (h e)

def Free (S : Finset E) : Prop :=
  ∀ f : E → K, ∃ p : V → K, ∀ e ∈ S, grad t h p e = f e

theorem changeGrad {p q : V → K} (c : K) (e : E) :
    grad t h (fun v => p v + c * q v) e =
      grad t h p e + c * grad t h q e := by
  simp only [grad]
  ring

variable [DecidableEq E]

theorem augment {S : Finset E} {e : E} (hs : Free t h S)
    {q : V → K} (hq : ∀ x ∈ S, grad t h q x = 0) (he : grad t h q e ≠ 0) :
    Free t h (insert e S) := by
  intro f
  obtain ⟨p,hp⟩ := hs f
  let c := (f e - grad t h p e) / grad t h q e
  refine ⟨fun v => p v + c * q v, fun x hx => ?_⟩
  rw [changeGrad]
  rcases mem_insert.mp hx with rfl | hx
  · dsimp [c]
    rw [div_mul_cancel₀ _ he]
    abel
  · rw [hq x hx, mul_zero, add_zero, hp x hx]

abbrev Pair (E : Type) := Finset E × Finset E
def Good (P : Pair E) : Prop :=
  Disjoint P.1 P.2 ∧ Free t h P.1 ∧ Free t h P.2

def size (P : Pair E) := P.1.card + P.2.card
def spare (P : Pair E) (e : E) := e ∉ P.1 ∧ e ∉ P.2

def next (P Q : Pair E) : Prop :=
  Good t h Q ∧ size P = size Q ∧
  (∀ e ∈ Q.1, e ∈ P.1 ∨ spare P e) ∧
  (∀ e ∈ Q.2, e ∈ P.2 ∨ spare P e)

def Best (P : Pair E) := Good t h P ∧ ∀ Q, Good t h Q → size Q ≤ size P

omit [DecidableEq E] in
theorem persist {P Q : Pair E} (hp : Best t h P)
    (r : ReflTransGen (next t h) P Q) : Best t h Q := by
  induction r with
  | refl => exact hp
  | tail _ u ih =>
    exact ⟨u.1, fun X hX => u.2.1 ▸ ih.2 X hX⟩

theorem freeEdge (S R : Finset E) (e : E) (hs : Free t h S) (_he : e ∉ S)
    (closed : ¬ Free t h (insert e S))
    (swap : ∀ x ∈ S, Free t h (insert e (S.erase x)) → x ∈ R)
    (p : V → K) (hp : ∀ x ∈ S ∩ R, grad t h p x = 0) : grad t h p e = 0 := by
  classical
  by_contra hne
  let support := fun q : V → K => S.filter fun x => grad t h q x ≠ 0
  have rm (q : V → K) (hq : ∀ x ∈ S ∩ R, grad t h q x = 0)
      (hn : grad t h q e ≠ 0) : False := by
    induction hw : (support q).card using Nat.strong_induction_on generalizing q with
    | ind n ih =>
      by_cases hz : ∀ x ∈ S, grad t h q x = 0
      · exact closed (augment t h hs hz hn)
      push Not at hz
      obtain ⟨x,hx,dx⟩ := hz
      have nx : x ∉ R := fun r => dx (hq x (mem_inter.mpr ⟨hx,r⟩))
      obtain ⟨a,ha⟩ := hs (fun y => if y = x then grad t h q x else 0)
      have az (y) (hy : y ∈ S.erase x) : grad t h a y = 0 := by
        rw [ha y (mem_erase.mp hy).2, ite_eq_right (mem_erase.mp hy).1]
      have ae : grad t h a e = 0 := by
        by_contra ne
        exact nx (swap x hx (augment t h (S := S.erase x) (fun f => by
          obtain ⟨b,hb⟩ := hs f
          exact ⟨b,fun y hy => hb y (mem_erase.mp hy).2⟩) az ne))
      let b := fun v => q v - a v
      have db (y) : grad t h b y = grad t h q y - grad t h a y := by
        simp only [grad,b]
        abel
      have bx : grad t h b x = 0 := by rw [db,ha x hx,ite_eq_left rfl,sub_self]
      have bq (y) (hy : y ∈ S) (ne : y ≠ x) : grad t h b y = grad t h q y := by
        rw [db,az y (mem_erase.mpr ⟨ne,hy⟩),sub_zero]
      have lt : (support b).card < n := by
        rw [← hw]
        apply card_lt_card
        constructor
        · intro y hy
          obtain ⟨ys,yb⟩ := mem_filter.mp hy
          have ne : y ≠ x := by rintro rfl; exact yb bx
          exact mem_filter.mpr ⟨ys,by rwa [bq y ys ne] at yb⟩
        · intro sub
          exact (mem_filter.mp (sub (mem_filter.mpr ⟨hx,dx⟩))).2 bx
      apply ih _ lt b
      · intro y hy
        obtain ⟨s,r⟩ := mem_inter.mp hy
        rw [bq y s (by rintro rfl; exact nx r), hq y hy]
      · rwa [db,ae,sub_zero]
      · rfl
  exact rm p hp hne


variable [Fintype E]
noncomputable def region (P : Pair E) : Finset E := by
  classical
  exact univ.filter fun e => ∃ Q, ReflTransGen (next t h) P Q ∧ spare Q e

omit [DecidableEq E] in
theorem regmem (P : Pair E) (e : E) :
    e ∈ region t h P ↔ ∃ Q, ReflTransGen (next t h) P Q ∧ spare Q e := by
  classical
  simp [region]

def ZeroOn (S : Finset E) (p : V → K) := ∀ e ∈ S, grad t h p e = 0

theorem spread {P : Pair E} (hp : Best t h P) (p q : V → K)
    (a : ZeroOn t h (P.1 ∩ region t h P) p)
    (b : ZeroOn t h (P.2 ∩ region t h P) q) :
    ZeroOn t h (region t h P) p ∧ ZeroOn t h (region t h P) q := by
  classical
  let R := region t h P
  have fr (Q) (r : ReflTransGen (next t h) P Q)
      (u : ZeroOn t h (Q.1 ∩ R) p) (v : ZeroOn t h (Q.2 ∩ R) q)
      (e) (s : spare Q e) : grad t h p e = 0 ∧ grad t h q e = 0 := by
    obtain ⟨⟨dis,fs,ft⟩,mx⟩ := persist t h hp r
    constructor
    · apply freeEdge t h Q.1 R e fs s.1 _ _ p u
      · intro w
        have g : Good t h (insert e Q.1,Q.2) :=
          ⟨disjoint_insert_left.mpr ⟨s.2,dis⟩, w, ft⟩
        have x := mx _ g
        simp only [size,card_insert_of_notMem s.1] at x
        omega
      · intro x hx w
        have g : Good t h (insert e (Q.1.erase x),Q.2) :=
          ⟨disjoint_insert_left.mpr ⟨s.2,dis.mono_left (erase_subset _ _)⟩,w,ft⟩
        have st : next t h Q (insert e (Q.1.erase x),Q.2) := by
          refine ⟨g, ?_, ?_, fun y hy => Or.inl hy⟩
          · have ne : e ∉ Q.1.erase x := fun hh => s.1 (mem_erase.mp hh).2
            simp only [size,card_insert_of_notMem ne,card_erase_add_one hx]
          · intro y hy
            rcases mem_insert.mp hy with rfl | hy
            · exact Or.inr s
            · exact Or.inl (mem_erase.mp hy).2
        refine (regmem t h P x).mpr ⟨_,.tail r st,?_,disjoint_left.mp dis hx⟩
        have ne : x ≠ e := by rintro rfl; exact s.1 hx
        simp [ne]
    · apply freeEdge t h Q.2 R e ft s.2 _ _ q v
      · intro w
        have g : Good t h (Q.1,insert e Q.2) :=
          ⟨disjoint_insert_right.mpr ⟨s.1,dis⟩, fs, w⟩
        have x := mx _ g
        simp only [size,card_insert_of_notMem s.2] at x
        omega
      · intro x hx w
        have g : Good t h (Q.1,insert e (Q.2.erase x)) :=
          ⟨disjoint_insert_right.mpr ⟨s.1,dis.mono_right (erase_subset _ _)⟩,fs,w⟩
        have st : next t h Q (Q.1,insert e (Q.2.erase x)) := by
          refine ⟨g, ?_, fun y hy => Or.inl hy, ?_⟩
          · have ne : e ∉ Q.2.erase x := fun hh => s.2 (mem_erase.mp hh).2
            simp only [size,card_insert_of_notMem ne,card_erase_add_one hx]
          · intro y hy
            rcases mem_insert.mp hy with rfl | hy
            · exact Or.inr s
            · exact Or.inl (mem_erase.mp hy).2
        refine (regmem t h P x).mpr ⟨_,.tail r st,disjoint_left.mp dis.symm hx,?_⟩
        have ne : x ≠ e := by rintro rfl; exact s.2 hx
        simp [ne]
  have tr (Q) (r : ReflTransGen (next t h) P Q) :
      ZeroOn t h (Q.1 ∩ R) p ∧ ZeroOn t h (Q.2 ∩ R) q := by
    induction r with
    | refl => exact ⟨a,b⟩
    | tail r st ih =>
      constructor
      · intro e he
        obtain ⟨hh,hr⟩ := mem_inter.mp he
        rcases st.2.2.1 e hh with h | s
        · exact ih.1 e (mem_inter.mpr ⟨h,hr⟩)
        · exact (fr _ r ih.1 ih.2 e s).1
      · intro e he
        obtain ⟨hh,hr⟩ := mem_inter.mp he
        rcases st.2.2.2 e hh with h | s
        · exact ih.2 e (mem_inter.mpr ⟨h,hr⟩)
        · exact (fr _ r ih.1 ih.2 e s).2
  have both (e) (he : e ∈ R) : grad t h p e = 0 ∧ grad t h q e = 0 := by
    obtain ⟨Q,r,s⟩ := (regmem t h P e).mp he
    exact fr Q r (tr Q r).1 (tr Q r).2 e s
  exact ⟨fun e he => (both e he).1,fun e he => (both e he).2⟩


variable [Fintype V] [DecidableEq V]

omit [Fintype E] in
theorem upper [Nonempty V] {S : Finset E} (s : Free t h S) :
    S.card + 1 ≤ Fintype.card V := by
  classical
  let v := Classical.arbitrary V
  let f : (V → K) → (S → K) × K := fun p => (fun e => grad t h p e, p v)
  have sur : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨p,hp⟩ := s (fun e => if he : e ∈ S then a ⟨e,he⟩ else 0)
    refine ⟨fun x => p x - p v + b,Prod.ext ?_ ?_⟩
    · funext x
      change grad t h (fun y => p y - p v + b) x.val = a x
      have w := hp x x.prop
      rw [dite_eq_left x.prop] at w
      rw [← w]
      simp only [grad]
      abel
    · simp [f]
  have w := Fintype.card_le_of_surjective f sur
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,K,ZMod.card] at w
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rwa [pow_succ]

omit [Fintype E] in
theorem lower {S : Finset E} {I : Type} [DecidableEq I] (b : V → I)
    (same : ∀ p, ZeroOn t h S p → ∀ u v, b u = b v → p u = p v) :
    Fintype.card V ≤ S.card + (univ.image b).card := by
  classical
  let D := univ.image b
  have ex (d : D) : ∃ v, b v = d.val := by
    obtain ⟨w,_,hw⟩ := mem_image.mp d.prop
    exact ⟨w,hw⟩
  choose r hr using ex
  let f : (V → K) → (S → K) × (D → K) := fun p => (fun e => grad t h p e, fun d => p (r d))
  have inj : Function.Injective f := by
    intro p q hq
    have z : ZeroOn t h S (fun v => p v - q v) := by
      intro e he
      have u : grad t h p e = grad t h q e :=
        congrFun (congrArg Prod.fst hq) (⟨e,he⟩ : S)
      change p (t e) - q (t e) - (p (h e) - q (h e)) = 0
      rw [sub_sub_sub_comm,← show p (t e) - p (h e) = q (t e) - q (h e) from u,sub_self]
    funext v
    let d : D := ⟨b v,mem_image_of_mem b (mem_univ v)⟩
    have hv : p (r d) = q (r d) := congrFun (congrArg Prod.snd hq) d
    exact sub_eq_zero.mp ((same _ z v (r d) (hr d).symm).trans (sub_eq_zero.mpr hv))
  have w := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,K,ZMod.card] at w
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rwa [pow_add]

def Four : Prop :=
  ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty →
    4 ≤ (univ.filter (fun e => ¬ (t e ∈ S ↔ h e ∈ S))).card

theorem cutCount {I : Type} [DecidableEq I] (b : V → I) (R : Finset E)
    (closed : ∀ e ∈ R, b (t e) = b (h e)) (four : Four t h)
    (diff : ∃ u v, b u ≠ b v) :
    4 * (univ.image b).card ≤ 2 * (univ.filter (fun e => e ∉ R)).card := by
  classical
  let D := univ.image b
  let w (i : I) (e : E) : ℕ := if ¬ (b (t e) = i ↔ b (h e) = i) then 1 else 0
  have lo (i) (hi : i ∈ D) : 4 ≤ ∑ e, w i e := by
    let S := univ.filter (fun x => b x = i)
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    have ne : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have co : (univ \ S).Nonempty := by
      obtain ⟨u,v,hv⟩ := diff
      by_cases hu : b u = i
      · exact ⟨v,by simp [S,show b v ≠ i by rw [← hu]; exact Ne.symm hv]⟩
      · exact ⟨u,by simp [S,hu]⟩
    simpa [S,w,card_filter] using four S ne co
  have hi (e : E) : (∑ i ∈ D, w i e) ≤ 2 * (if e ∉ R then 1 else 0) := by
    by_cases he : e ∈ R
    · simp [w,closed e he]
    have ub (i) (_ : i ∈ D) : w i e ≤
        (if b (t e) = i then 1 else 0) + (if b (h e) = i then 1 else 0) := by
      unfold w
      by_cases h1 : b (t e) = i <;> by_cases h2 : b (h e) = i <;> simp [h1,h2]
    have h1 : b (t e) ∈ D := mem_image_of_mem _ (mem_univ _)
    have h2 : b (h e) ∈ D := mem_image_of_mem _ (mem_univ _)
    refine (sum_le_sum ub).trans ?_
    simp [sum_add_distrib,he,h1,h2]
  calc
    4 * (univ.image b).card = ∑ _i ∈ D, 4 := by simp [D,mul_comm]
    _ ≤ ∑ i ∈ D, ∑ e, w i e := sum_le_sum lo
    _ = ∑ e, ∑ i ∈ D, w i e := sum_comm
    _ ≤ ∑ e : E, 2 * (if e ∉ R then 1 else 0) := sum_le_sum fun i _ => hi i
    _ = _ := by rw [card_filter,mul_sum]


def adj (S : Finset E) (x y : V) :=
  ∃ e ∈ S, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)
def Tree (S : Finset E) : Prop := S.card + 1 = Fintype.card V ∧
    ∀ u v, ReflTransGen (adj t h S) u v

omit [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] in
theorem reach {S : Finset E} (hu : ∀ p, ZeroOn t h S p → ∀ u v, p u = p v)
    (u v : V) : ReflTransGen (adj t h S) u v := by
  classical
  let r := ReflTransGen (adj t h S) u
  let p : V → K := fun x => if r x then 1 else 0
  have z : ZeroOn t h S p := by
    intro e he
    have eq : r (t e) ↔ r (h e) :=
      ⟨fun h => .tail h ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩,fun h => .tail h ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩⟩
    simp [grad,p,eq]
  by_contra hv
  have nu : r u := .refl
  have nv : ¬ r v := hv
  simpa [p,nu,nv] using hu p z u v

theorem pack [Nonempty V] (four : Four t h) :
    ∃ S T, Disjoint S T ∧ Tree t h S ∧ Tree t h T := by
  classical
  have empty : Free t h ∅ := fun _ => ⟨fun _ => 0,by simp⟩
  let Ω := univ.filter (Good t h)
  have base : Ω.Nonempty :=
    ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,disjoint_empty_left _,empty,empty⟩⟩
  obtain ⟨P,hP,mx⟩ := exists_max_image Ω size base
  have best : Best t h P :=
    ⟨(mem_filter.mp hP).2,fun Q g => mx Q (mem_filter.mpr ⟨mem_univ _,g⟩)⟩
  obtain ⟨dis,fs,ft⟩ := best.1
  let R := region t h P
  let B := {p : V → K // ZeroOn t h R p}
  let b : V → B → K := fun v p => p.val v
  let D := univ.image b
  have sz (p : V → K) (z : ZeroOn t h R p) (u v : V) (eq : b u = b v) : p u = p v :=
    congrFun eq (⟨p,z⟩ : B)
  have z0 (S : Finset E) : ZeroOn t h S (fun _ => 0) := by
    intro e he
    exact sub_self _
  have l (p) (hp : ZeroOn t h (P.1 ∩ R) p) : ZeroOn t h R p :=
    (spread t h best p _ hp (z0 _)).1
  have r (p) (hp : ZeroOn t h (P.2 ∩ R) p) : ZeroOn t h R p :=
    (spread t h best _ p (z0 _) hp).2
  have l1 : Fintype.card V ≤ (P.1 ∩ R).card + D.card := lower t h b (fun p hp => sz p (l p hp))
  have l2 : Fintype.card V ≤ (P.2 ∩ R).card + D.card := lower t h b (fun p hp => sz p (r p hp))
  have u1 := upper t h fs
  have u2 := upper t h ft
  have same (u v) : b u = b v := by
    by_contra ne
    have cl (e : E) (he : e ∈ R) : b (t e) = b (h e) := by
      funext p
      exact sub_eq_zero.mp (p.prop e he)
    have c : 4 * D.card ≤ 2 * (univ.filter (fun e => e ∉ R)).card :=
      cutCount t h b R cl four ⟨u,v,ne⟩
    have sub : (univ.filter (fun e => e ∉ R)) ⊆ (P.1 \ R) ∪ (P.2 \ R) := by
      intro e he
      have out := (mem_filter.mp he).2
      by_cases h1 : e ∈ P.1
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h1,out⟩))
      by_cases h2 : e ∈ P.2
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h2,out⟩))
      exact False.elim (out ((regmem t h P e).mpr ⟨P,.refl,h1,h2⟩))
    have tot := (card_le_card sub).trans (card_union_le _ _)
    have part (S : Finset E) : (S \ R).card + (S ∩ R).card = S.card := by
      have w := card_sdiff_add_card_eq_card (show S ∩ R ⊆ S from inter_subset_left)
      have d : S \ (S ∩ R) = S \ R := by ext; simp
      rwa [d] at w
    have x := part P.1
    have y := part P.2
    omega
  have small : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact same x y
  have a1 := card_le_card (show P.1 ∩ R ⊆ P.1 from inter_subset_left)
  have a2 := card_le_card (show P.2 ∩ R ⊆ P.2 from inter_subset_left)
  refine ⟨P.1,P.2,dis,⟨by omega,reach t h ?_⟩,⟨by omega,reach t h ?_⟩⟩
  · exact fun p hp u v => sz p (l p (fun e he => hp e (mem_inter.mp he).1)) u v (same u v)
  · exact fun p hp u v => sz p (r p (fun e he => hp e (mem_inter.mp he).1)) u v (same u v)


variable {A : Type} [AddCommGroup A]

def bd (f : E → A) (v : V) : A :=
  ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

def GroupFlow (A : Type) [AddCommGroup A] : Prop :=
  ∀ β : V → A, (∑ v, β v) = 0 →
    ∃ f : E → A, (∀ e, f e ≠ 0) ∧ ∀ v, bd t h f v = β v


-- The path and minimum-excess proof below specializes and adapts the
-- proof of Conjectures.FiveFlow.IntegerModularEquivalence to modulus two.
-- Zero edges are allowed here and their lifts must remain zero.
theorem orient (f : E → K) (hf : ∀ v, bd t h f v = 0) :
    ∃ r : E → ℤ, (∀ e, |r e| ≤ 1) ∧ (∀ e, (r e : K) = f e) ∧
      ∀ v, bd t h r v = 0 := by
  classical
  let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x =>
    ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
  let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x =>
    ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
  have red (r : E → ℤ) (v : V) :
      BI t h (fun e => (r e : K)) v = ((ZI t h r v : ℤ) : K) := by
    simp only [BI, ZI, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero]
  let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
  let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
  have push (w : E → ℤ) (d : E) (s : ℤ) (v : V) :
      ZI t h (fun e => w e + if e = d then s else 0) v =
      ZI t h w v + ((if t d = v then s else 0) - (if h d = v then s else 0)) := by
    let F (e : E) (u : ℤ) := (if t e = v then u else 0) - (if h e = v then u else 0)
    calc
      _ = ∑ e, (F e (w e) + if e = d then F e s else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases he : e = d
        · subst e
          by_cases ht : t d = v <;> by_cases hh : h d = v <;> simp [F, ht, hh]
          ring
        · simp [F, he]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have path (p q : E → Prop) (x y : V) (hr : Reach p q x y) :
      ∃ w, Path p q x y w ∧ ∀ e, w e ≠ 0 → t e ≠ h e := by
    let Good (S : Finset V) := ∀ v ∈ S, ∃ w, Path p q x v w ∧
      ∀ e, w e ≠ 0 → t e ∈ S ∧ h e ∈ S ∧ t e ≠ h e
    have grow (v : V) (hv : Reach p q x v) : ∃ S, Good S ∧ v ∈ S := by
      induction hv with
      | refl =>
        refine ⟨{x}, ?_, Finset.mem_singleton_self _⟩
        intro u hu
        have hux := Finset.mem_singleton.mp hu
        subst u
        refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, ?_⟩, ?_⟩
        · intro v
          simp [ZI]
        · simp
      | @tail u v _ huv ih =>
        obtain ⟨S, hg, hu⟩ := ih
        by_cases hv : v ∈ S
        · exact ⟨S, hg, hv⟩
        refine ⟨insert v S, ?_, Finset.mem_insert_self _ _⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · obtain ⟨w, ⟨hw, hc⟩, hs⟩ := hg u hu
          obtain ⟨d, hd⟩ := huv
          have hsp : ∃ s : ℤ, (s = 1 ∧ p d ∧ t d = u ∧ h d = a) ∨
              (s = -1 ∧ q d ∧ h d = u ∧ t d = a) := by
            rcases hd with hd | hd
            · exact ⟨1, Or.inl ⟨rfl, hd⟩⟩
            · exact ⟨-1, Or.inr ⟨rfl, hd⟩⟩
          obtain ⟨s, hs'⟩ := hsp
          have hwd : w d = 0 := by
            by_contra hn
            obtain ⟨hm, hn', _⟩ := hs d hn
            rcases hs' with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
            · exact hv (he ▸ hn')
            · exact hv (he ▸ hm)
          refine ⟨fun e => w e + if e = d then s else 0, ⟨?_, ?_⟩, ?_⟩
          · intro e
            by_cases he : e = d
            · subst e
              simp only [ite_true, hwd, zero_add]
              rcases hs' with ⟨hs1, h1, _, _⟩ | ⟨hs1, h1, _, _⟩
              · exact Or.inr (Or.inl ⟨hs1, h1⟩)
              · exact Or.inr (Or.inr ⟨hs1, h1⟩)
            · simpa [he] using hw e
          · intro j
            rw [push, hc]
            rcases hs' with ⟨rfl, _, h1, h2⟩ | ⟨rfl, _, h1, h2⟩
            · rw [h1, h2]
              ring
            · rw [h1, h2]
              split_ifs <;> ring
          · intro e he
            by_cases he' : e = d
            · subst e
              have hua : u ≠ a := fun eq => hv (eq ▸ hu)
              rcases hs' with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, hua⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hua.symm⟩
            · obtain ⟨ht, hh, hne⟩ := hs e (by simpa [he'] using he)
              exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
        · obtain ⟨w, hw, hs⟩ := hg a ha
          refine ⟨w, hw, ?_⟩
          intro e he
          obtain ⟨ht, hh, hne⟩ := hs e he
          exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
    obtain ⟨S, hg, hy⟩ := grow y hr
    obtain ⟨w, hw, hs⟩ := hg y hy
    exact ⟨w, hw, fun e he => (hs e he).2.2⟩
  have cut (r : E → ℤ) (S : Finset V) :
      (∑ v ∈ S, ZI t h r v) = ∑ e, ((if t e ∈ S then r e else 0)
        - (if h e ∈ S then r e else 0)) := by
    unfold ZI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have cutneg (r : E → ℤ) (p q : E → Prop) (x : V)
      (hp : ∀ e, 0 < r e → p e) (hq : ∀ e, r e < 0 → q e) :
      (∑ v ∈ Finset.univ.filter (Reach p q x), ZI t h r v) ≤ 0 := by
    let S := Finset.univ.filter (Reach p q x)
    rw [cut]
    apply Finset.sum_nonpos
    intro e _
    change (if t e ∈ S then r e else 0) - (if h e ∈ S then r e else 0) ≤ 0
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, sub_zero]
      by_contra! he
      have ht : Reach p q x (t e) := (Finset.mem_filter.mp h1).2
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hp e he, rfl, rfl⟩⟩⟩)
    · simp only [h1, h2, ite_true, ite_false, zero_sub, neg_nonpos]
      by_contra! he
      have hh : Reach p q x (h e) := (Finset.mem_filter.mp h2).2
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hq e he, rfl, rfl⟩⟩⟩)
    · simp [h1, h2]
  let Good (r : E → ℤ) := ∀ e, (0 ≤ |r e| ∧ |r e| ≤ 1) ∧ (r e : K) = f e
  let Cost (r : E → ℤ) := ∑ v, (ZI t h r v).toNat
  have exists_good : ∃ n : ℕ, ∃ r, Good r ∧ Cost r = n := by
    let r (e : E) : ℤ := ((f e).val : ℤ)
    refine ⟨Cost r, r, ?_, rfl⟩
    intro e
    have hu : (f e).val < 2 := (f e).val_lt
    refine ⟨?_, ?_⟩
    · unfold r
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑(f e).val)]
      omega
    · unfold r
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (f e)
  obtain ⟨r, hr, he⟩ := Nat.find_spec exists_good
  have hd (v : V) : (2 : ℤ) ∣ ZI t h r v := by
    have hred : (fun e => (r e : K)) = f := funext fun e => (hr e).2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [← red, hred]
    exact hf v
  have le (x : V) : ZI t h r x ≤ 0 := by
    by_contra! hx
    let p (e : E) := 0 < r e
    let q (e : E) := r e < 0
    let S := Finset.univ.filter (Reach p q x)
    have hs : (∑ v ∈ S, ZI t h r v) ≤ 0 :=
      cutneg r p q x (fun _ a => a) (fun _ a => a)
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hex : ∃ y ∈ S, ZI t h r y < 0 := by
      by_contra! h
      exact hs.not_gt (Finset.sum_pos' h ⟨x, hxs, hx⟩)
    obtain ⟨y, hy, hneg⟩ := hex
    have hxy : x ≠ y := fun e => hx.not_ge ((e.symm ▸ hneg).le)
    obtain ⟨w, ⟨hw, hwc⟩, _⟩ := path p q x y (Finset.mem_filter.mp hy).2
    let z (e : E) := r e - 2 * w e
    have hz : Good z := by
      intro e
      obtain ⟨⟨lo, hi⟩, hmod⟩ := hr e
      refine ⟨?_, ?_⟩
      · unfold z
        rcases hw e with he | ⟨he, hp⟩ | ⟨he, hq⟩
        · simpa [he] using And.intro lo hi
        · change 0 < r e at hp
          rw [abs_of_pos hp] at hi
          rw [abs_of_neg (by omega : r e - 2 * w e < 0)]
          omega
        · change r e < 0 at hq
          rw [abs_of_neg hq] at hi
          rw [abs_of_pos (by omega : 0 < r e - 2 * w e)]
          omega
      · have h5 : (2 : ZMod 2) = 0 := by decide
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, sub_zero, hmod]
    have hchg (v : V) : ZI t h z v = ZI t h r v - 2 * ZI t h w v := by
      unfold ZI
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [z, ht, hh]
      ring
    have hdec : Cost z < Cost r := by
      have hn5 := hd y
      have hp5 := hd x
      apply Finset.sum_lt_sum
      · intro v _
        rw [hchg, hwc]
        by_cases e1 : x = v
        · subst v
          simp only [ite_true, ite_eq_right (Ne.symm hxy)]
          omega
        by_cases e2 : y = v
        · subst v
          simp only [ite_true, ite_eq_right e1]
          omega
        simp [e1, e2]
      · refine ⟨x, Finset.mem_univ _, ?_⟩
        rw [hchg, hwc]
        simp only [ite_true, ite_eq_right (Ne.symm hxy)]
        omega
    exact hdec.not_ge (he.symm ▸ Nat.find_min' exists_good ⟨z, hz, rfl⟩)
  refine ⟨r, fun e => (hr e).1.2, fun e => (hr e).2, ?_⟩
  have ht : (∑ v, ZI t h r v) = 0 := by
    simpa using cut r Finset.univ
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun v _ => le v)).mp ht v (Finset.mem_univ _)



omit [Fintype V] [DecidableEq E] in
theorem bd_add (f g : E → A) (v : V) :
    bd t h (fun e => f e + g e) v = bd t h f v + bd t h g v := by
  unfold bd
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hv : h e = v <;> by_cases tv : t e = v <;> simp [hv,tv]
  abel

omit [DecidableEq E] in
theorem bd_sum (f : V → E → A) (v : V) :
    bd t h (fun e => ∑ y, f y e) v = ∑ y, bd t h (f y) v := by
  unfold bd
  rw [sum_comm (s := univ) (t := univ) (f := fun y e =>
      (if t e = v then f y e else 0) - (if h e = v then f y e else 0))]
  refine sum_congr rfl fun e _ => ?_
  by_cases hv : h e = v <;> by_cases tv : t e = v <;> simp [hv,tv]

omit [DecidableEq E] in
theorem total (f : E → A) : (∑ v, bd t h f v) = 0 := by
  unfold bd
  rw [sum_comm]
  simp [sum_sub_distrib]

omit [Fintype V] in
theorem single (d : E) (a : A) (v : V) :
    bd t h (fun e => if e = d then a else 0) v =
      (if t d = v then a else 0) - (if h d = v then a else 0) := by
  unfold bd
  rw [sum_eq_single d]
  · simp
  · intro e _ ne
    simp [ne]
  · simp

omit [Fintype V] in
theorem transport {S : Finset E} {x y : V} (r : ReflTransGen (adj t h S) x y) (a : A) :
    ∃ w : E → A, (∀ e, e ∉ S → w e = 0) ∧
      ∀ v, bd t h w v = (if x = v then a else 0) - (if y = v then a else 0) := by
  induction r with
  | refl => exact ⟨fun _ => 0,by simp,by simp [bd]⟩
  | @tail u y r st ih =>
    obtain ⟨w,hw,dw⟩ := ih
    obtain ⟨e,he,z⟩ := st
    have step : ∃ s : A, ∀ v,
        (if t e = v then s else 0) - (if h e = v then s else 0) =
        (if u = v then a else 0) - (if y = v then a else 0) := by
      rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨a, fun _ => rfl⟩
      · refine ⟨-a,fun v => ?_⟩
        by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht,hh]
    obtain ⟨s,hs⟩ := step
    refine ⟨fun d => w d + if d = e then s else 0,?_,fun v => ?_⟩
    · intro d hd
      have ne : d ≠ e := by rintro rfl; exact hd he
      simp [hw d hd,ne]
    · rw [bd_add, single, hs, dw]
      abel

theorem prescribe [Nonempty V] {S : Finset E} (ts : Tree t h S) (a : A)
    (β : V → A) (sz : ∑ v, β v = 0) :
    ∃ f : E → A, (∀ e, e ∉ S → f e = a) ∧ ∀ v, bd t h f v = β v := by
  classical
  let b : E → A := fun _ => a
  let r := Classical.arbitrary V
  let γ : V → A := fun v => β v - bd t h b v
  have sg : ∑ v, γ v = 0 := by simp [γ,sum_sub_distrib,sz,total]
  choose w hw dw using fun y => transport t h (ts.2 y r) (γ y)
  refine ⟨fun e => (∑ y, w y e) + b e,?_,fun v => ?_⟩
  · intro e he
    simp [fun y => hw y e he,b]
  rw [bd_add,bd_sum]
  simp_rw [dw]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ v)]
  by_cases hv : r = v <;> simp [hv,sg,γ]

theorem paired [Nonempty V] {S T : Finset E} (d : Disjoint S T)
    (s : Tree t h S) (u : Tree t h T) {B : Type} [AddCommGroup B]
    (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0) : GroupFlow t h (A × B) := by
  intro β sz
  have b1 : ∑ v, (β v).1 = 0 := by
    simpa using congrArg (AddMonoidHom.fst A B) sz
  have b2 : ∑ v, (β v).2 = 0 := by
    simpa using congrArg (AddMonoidHom.snd A B) sz
  obtain ⟨f,hf,df⟩ := prescribe t h s a _ b1
  obtain ⟨g,hg,dg⟩ := prescribe t h u b _ b2
  refine ⟨fun e => (f e,g e),?_,fun v => ?_⟩
  · intro e hn
    by_cases c : e ∈ S
    · exact hb ((hg e (disjoint_left.mp d c)).symm.trans (congrArg Prod.snd hn))
    · exact ha ((hf e c).symm.trans (congrArg Prod.fst hn))
  · apply Prod.ext
    · change (AddMonoidHom.fst A B) _ = _
      rw [bd,map_sum,← df]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : t e = v <;> by_cases h2 : h e = v <;> simp [h1,h2]
    · change (AddMonoidHom.snd A B) _ = _
      rw [bd,map_sum,← dg]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : t e = v <;> by_cases h2 : h e = v <;> simp [h1,h2]

omit [DecidableEq E] in
theorem six (u : GroupFlow t h (K × ZMod 3)) : GroupFlow t h (ZMod 6) := by
  intro β sz
  let c : ZMod 6 ≃+* K × ZMod 3 := ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)
  have z : ∑ v, c (β v) = 0 := by rw [← map_sum,sz,map_zero]
  obtain ⟨f,hf,df⟩ := u _ z
  refine ⟨fun e => c.symm (f e),fun e he => hf e (c.symm.injective (he.trans (map_zero _).symm)),fun v => ?_⟩
  apply c.injective
  rw [bd,map_sum,← df]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : t e = v <;> by_cases h2 : h e = v <;> simp [h1,h2]


theorem integral [Nonempty V] {S T : Finset E}
    (d : Disjoint S T) (s : Tree t h S) (u : Tree t h T) :
    ∃ r : E → ℤ, (∀ e, 1 ≤ |r e| ∧ |r e| ≤ 3) ∧ ∀ v, bd t h r v = 0 := by
  obtain ⟨f,hf,df⟩ := prescribe t h s (1 : K) (fun _ => 0) (by simp)
  obtain ⟨g,hg,dg⟩ := prescribe t h u (1 : K) (fun _ => 0) (by simp)
  obtain ⟨r,hr,cr,zr⟩ := orient t h f df
  obtain ⟨w,hw,cw,zw⟩ := orient t h g dg
  refine ⟨fun e => r e + (w e + w e),fun e => ?_,fun v => ?_⟩
  · have ne : r e ≠ 0 ∨ w e ≠ 0 := by
      by_cases h1 : e ∈ S
      · right
        intro h0
        have eq := (cw e).trans (hg e (disjoint_left.mp d h1))
        simp [h0] at eq
      · left
        intro h0
        have eq := (cr e).trans (hf e h1)
        simp [h0] at eq
    change 1 ≤ |r e + (w e + w e)| ∧ |r e + (w e + w e)| ≤ 3
    have h1 := abs_le.mp (hr e)
    have h2 := abs_le.mp (hw e)
    constructor
    · by_cases hz : 0 ≤ r e + (w e + w e)
      · rw [abs_of_nonneg hz]
        omega
      · rw [abs_of_neg (by omega)]
        omega
    · rw [abs_le]
      omega
  · rw [bd_add, bd_add, zr, zw,add_zero,add_zero]

end TwoTrees19

open TwoTrees19

theorem Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination : (by
  classical
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BIA (A : Type) [AddCommGroup A] (V E : Type) [Fintype E] [DecidableEq V]
      (t h : E → V) (f : E → A) (x : V) : A :=
    ∑ e : E, ((if t e = x then f e else (0 : A)) - (if h e = x then f e else (0 : A)))
  let GConn (A : Type) [AddCommGroup A] (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (t h : E → V) : Prop :=
    ∀ β : V → A, (∑ v : V, β v) = (0 : A) →
      ∃ f : E → A, (∀ e : E, f e ≠ (0 : A)) ∧ ∀ v : V, BIA A V E t h f v = β v
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let FourEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 4 ≤ (Cut V E t h S).card
  let IsSpanningTree (V E : Type) [Fintype V] (t h : E → V) (T : Finset E) : Prop :=
    T.card + 1 = Fintype.card V ∧
    ∀ u v : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)) u v
  exact
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
      (t h : E → V),
      (∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂) →
      GConn (ZMod 2 × ZMod 2) V E t h ∧
      GConn (ZMod 6) V E t h ∧
      ∃ r : E → ℤ, (∀ e : E, (1 : ℤ) ≤ |r e| ∧ |r e| ≤ (3 : ℤ)) ∧
        ∀ v : V, ZI V E t h r v = (0 : ℤ)) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
      (t h : E → V),
      FourEC V E t h →
      ∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      FourEC V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro V E _ _ _ _ _ t h ⟨S,T,d,s,u⟩
    refine ⟨paired t h d s u (1 : K) (1 : K) one_ne_zero one_ne_zero,?_,integral t h d s u⟩
    exact six t h (paired t h d s u (1 : K) (1 : ZMod 3) one_ne_zero one_ne_zero)
  · intro V E _ _ _ _ _ t h four
    exact pack t h four
  · intro V E _ _ _ _ t h four
    cases isEmpty_or_nonempty V with
    | inl z =>
      exact ⟨fun _ => 1, fun e => isEmptyElim (t e), fun v => isEmptyElim v⟩
    | inr z =>
      obtain ⟨S,T,d,s,u⟩ := pack t h four
      obtain ⟨r,hr,hz⟩ := integral t h d s u
      exact ⟨r,fun e => ⟨(hr e).1, (hr e).2.trans (by decide)⟩,hz⟩
