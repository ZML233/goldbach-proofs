import Mathlib

namespace TraceGlue
open Relation Set
variable {X : Type} {f g : X → Option X} {a b c : X}
abbrev E (f : X → Option X) (x y : X) := f x = some y
abbrev P (f : X → Option X) := ReflTransGen (E f)
abbrev J (f : X → Option X) := Join (P f)
lemma det (f : X → Option X) : Relator.RightUnique (E f) :=
  fun _ _ _ h k => Option.some.inj (h.symm.trans k)

lemma strip (h : E f a b) (p : P f a c) (ne : a ≠ c) : P f b c := by
  obtain ⟨d,h',k⟩ := p.cases_head.resolve_left ne
  rwa [det f h h']

lemma segment (h : X → ℕ) (up : ∀ a b, E f a b → h a < h b)
    (p : P f a c) : {b | P f a b ∧ P f b c}.Finite := by
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    apply (finite_singleton c).subset
    rintro y ⟨q,r⟩
    have mono {x z} (s : P f x z) : h x ≤ h z := by
      induction s with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (up _ _ e).le
    by_contra hn
    obtain ⟨d,e,k⟩ := r.cases_head.resolve_left hn
    exact (up _ _ e).not_ge ((mono k).trans (mono q))
  | @head x y e _ ih =>
    apply (ih.insert x).subset
    rintro u ⟨q,r⟩
    by_cases he : x = u
    · exact Or.inl he.symm
    · exact Or.inr ⟨strip e q he,r⟩

lemma jt (h : J f a b) (k : J f b c) : J f a c := by
  rcases h with ⟨x,u,v⟩
  rcases k with ⟨y,p,q⟩
  rcases ReflTransGen.total_of_right_unique (det f) v p with w|w
  · exact ⟨y,u.trans w,q⟩
  · exact ⟨x,u,q.trans w⟩

lemma along (sim : ∀ x y, E f x y → TransGen (E g) x y)
    (p : P f a b) : P g a b := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (sim _ _ e).to_reflTransGen

lemma jpath (sim : ∀ x y, E g x y → J f x y) (q : P g a b) : J f a b := by
  induction q with
  | refl => exact ⟨_,.refl,.refl⟩
  | tail _ e ih => exact jt ih (sim _ _ e)

lemma ac {h : X → ℕ} (up : ∀ a b, E f a b → h a < h b) (p : TransGen (E f) a b) :
    h a < h b := by
  induction p with
  | single e => exact up _ _ e
  | tail _ e ih => exact ih.trans (up _ _ e)
end TraceGlue

namespace TraceGlue
open Relation Set
variable {X : Type} {n : ℕ} {w : Fin (n+1) → X} {f g : X → Option X} {S : Set X} {z : X}

lemma rank (fs : S.Finite) (hw : Function.Injective w)
    (h : X → ℕ) : ∃ r : X → ℕ, InjOn r S ∧ (∀ i, r (w i) = i.val) ∧
      (∀ x ∈ S, x ∉ range w → n < r x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∉ range w → y ∉ range w → h x < h y → r x < r y := by
  classical
  letI := fs.fintype
  let e := Fintype.equivFin S
  let u (x : X) := if hs : x ∈ S then (e ⟨x,hs⟩).val else 0
  let c := Fintype.card S
  let b (x : X) := n+1+h x*c+u x
  have ub {x} (hx : x ∈ S) : u x < c := by
    simp only [u,dif_pos hx]
    exact (e _).isLt
  have lt {x y} (hx : x ∈ S) (hxy : h x < h y) : b x < b y := by
    have m := Nat.mul_le_mul_right c hxy
    rw [Nat.succ_mul] at m
    unfold b
    have := ub hx
    omega
  let r (x : X) := if x ∈ range w then (Function.invFun w x).val else b x
  have val (i) : r (w i) = i.val := by simp [r, Function.leftInverse_invFun hw i]
  have off (x) (hx : x ∉ range w) : r x = b x := if_neg hx
  refine ⟨r,?_,val,fun x _ hx => by rw [off x hx]; unfold b; omega,?_⟩
  · intro x hx y hy he
    by_cases a : x ∈ range w
    · obtain ⟨i,rfl⟩ := a
      rw [val] at he
      by_cases d : y ∈ range w
      · obtain ⟨j,rfl⟩ := d
        rw [val] at he
        rw [Fin.ext he]
      · rw [off y d] at he
        unfold b at he
        omega
    rw [off x a] at he
    by_cases d : y ∈ range w
    · obtain ⟨j,rfl⟩ := d
      rw [val] at he
      unfold b at he
      omega
    rw [off y d] at he
    have hq : h x = h y := le_antisymm (le_of_not_gt fun g => (lt hy g).ne he.symm)
      (le_of_not_gt fun g => (lt hx g).ne he)
    unfold b at he
    rw [hq] at he
    have uu : u x = u y := Nat.add_left_cancel he
    simp only [u,dif_pos hx,dif_pos hy] at uu
    exact congrArg Subtype.val (e.injective (Fin.ext uu))
  · intro x hx y hy a d hxy
    rw [off x a, off y d]
    exact lt hx hxy
end TraceGlue

namespace TraceGlue
open Relation Set
variable {X : Type} {f g : X → Option X} {S : Set X} {r : X → ℕ}
def Next (S : Set X) (r : X → ℕ) (g : X → Option X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, r x < r y → ∃ u ∈ S, E g x u ∧ r x < r u ∧ r u ≤ r y

lemma build (fs : S.Finite) (r : X → ℕ) (f : X → Option X) :
    ∃ g, Next S r g ∧ ∀ x, g x ≠ f x → x ∈ S ∧ ∃ y ∈ S, r x < r y := by
  classical
  have one (x : X) : ∃ o, (x ∈ S → ∀ y ∈ S, r x < r y →
      ∃ u ∈ S, o = some u ∧ r x < r u ∧ r u ≤ r y) ∧
      (o ≠ f x → x ∈ S ∧ ∃ y ∈ S, r x < r y) := by
    by_cases h : x ∈ S ∧ ∃ y ∈ S, r x < r y
    · obtain ⟨y,hy,hl⟩ := h.2
      let B := fs.toFinset.filter fun u => r x < r u
      have hb : B.Nonempty := ⟨y, by simp [B,hy,hl]⟩
      obtain ⟨u,hu,m⟩ := B.exists_min_image r hb
      simp only [B,Finset.mem_filter,Finite.mem_toFinset] at hu
      exact ⟨some u,fun _ y hy hl => ⟨u,hu.1,rfl,hu.2,m y (by simp [B,hy,hl])⟩,fun _ => h⟩
    · exact ⟨f x,fun hx y hy hl => (h ⟨hx,y,hy,hl⟩).elim,fun e => (e rfl).elim⟩
  choose g hg using one
  exact ⟨g,fun x => (hg x).1,fun x => (hg x).2⟩

lemma reaches (ig : InjOn r S) (nxt : Next S r g) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (lt : r x < r y) : TransGen (E g) x y := by
  suffices ∀ k, r y - r x ≤ k → TransGen (E g) x y from this _ le_rfl
  intro k
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    intro bound
    obtain ⟨u,hu,edge,a,b⟩ := nxt x hx y hy lt
    rcases b.eq_or_lt with e|l
    · rw [ig hu hy e] at edge
      exact .single edge
    · exact .head edge (ih hu l (by omega))

lemma end_rank (h : X → ℕ) (up : ∀ x y, E f x y → h x < h y)
    {x y : X} (p : P f x y) : x = y ∨ h x < h y := by
  rcases p.cases_head with e|⟨d,e,q⟩
  · exact Or.inl e
  · exact Or.inr (ac up (.head' e q))
end TraceGlue

namespace TraceGlue
open Relation Set
variable {X : Type} {f g : X → Option X} {S : Set X} {r h : X → ℕ} {z : X}
lemma glue (up : ∀ x y, E f x y → h x < h y)
    (fs : S.Finite) (hz : z ∈ S) (ends : ∀ x ∈ S, P f x z)
    (ig : InjOn r S) (fin : ∀ x ∈ S, x ≠ z → r x < r z)
    (closed : ∀ x ∈ S, x ≠ z → ∀ y, E f x y → y ∈ S ∧ r x < r y)
    (nxt : Next S r g)
    (diff : ∀ x, g x ≠ f x → x ∈ S ∧ ∃ y ∈ S, r x < r y) :
    (∀ x y, E f x y → TransGen (E g) x y) ∧
    (∀ x, ¬ TransGen (E g) x x) ∧
    (∀ x, g x = none ↔ f x = none) ∧
    (∀ x y, J g x y ↔ J f x y) ∧
    {x | g x ≠ f x}.Finite ∧ ∀ x, g x ≠ f x → x ≠ z ∧ x ∈ S := by
  classical
  have neq (x) (e : g x ≠ f x) : x ≠ z ∧ x ∈ S := by
    obtain ⟨hx,y,hy,l⟩ := diff x e
    refine ⟨?_,hx⟩
    rintro rfl
    by_cases q : y = x
    · exact l.ne (congrArg r q.symm)
    · exact (fin y hy q).not_ge l.le
  have sim (x y) (e : E f x y) : TransGen (E g) x y := by
    by_cases d : g x = f x
    · exact .single (d.trans e)
    obtain ⟨hn,hx⟩ := neq x d
    obtain ⟨hy,lt⟩ := closed x hx hn y e
    exact reaches ig nxt hx hy lt
  have internal (x) (hx : x ∈ S) (hn : x ≠ z) (y) (e : E g x y) : y ∈ S ∧ r x < r y := by
    obtain ⟨u,hu,eu,a,_⟩ := nxt x hx z hz (fin x hx hn)
    rw [det g e eu]
    exact ⟨hu,a⟩
  have cap (x) (hx : x ∈ S) : h x ≤ h z := by
    rcases end_rank h up (ends x hx) with e|l
    · rw [e]
    · exact l.le
  let H (x : X) := if x ∈ S then h z+1+r x else if h x ≤ h z then h x else h x+1+r z
  have mono (x y) (eg : E g x y) : H x < H y := by
    by_cases a : x ∈ S
    · by_cases b : x = z
      · subst x
        have d : g z = f z := by by_contra d; exact (neq z d).1 rfl
        have l := up z y (d.symm.trans eg)
        have ny : y ∉ S := fun hy => l.not_ge (cap _ hy)
        simp [H,hz,ny,l.not_ge,l]
      obtain ⟨hy,lt⟩ := internal x a b y eg
      simp [H,a,hy,lt]
    have d : g x = f x := by by_contra d; exact a (neq x d).2
    have l := up x y (d.symm.trans eg)
    by_cases b : y ∈ S
    · have c := cap y b
      simp only [H,if_neg a,if_pos b,if_pos (l.le.trans c)]
      omega
    simp only [H,if_neg a,if_neg b]
    split_ifs <;> omega
  have meet (x y) (e : E g x y) : J f x y := by
    by_cases d : g x = f x
    · exact ⟨y,.single (d.symm.trans e),.refl⟩
    obtain ⟨hn,hx⟩ := neq x d
    exact ⟨z,ends x hx,ends y (internal x hx hn y e).1⟩
  refine ⟨sim,fun x u => (ac mono u).false,?_,?_,fs.subset (fun x d => (neq x d).2),neq⟩
  · intro x
    by_cases d : g x = f x
    · rw [d]
    obtain ⟨hn,hx⟩ := neq x d
    obtain ⟨y,e,_⟩ := (ends x hx).cases_head.resolve_left hn
    obtain ⟨u,_,a,_,_⟩ := nxt x hx z hz (fin x hx hn)
    unfold E at e a
    rw [e,a]
    simp
  · intro x y
    constructor
    · rintro ⟨d,a,b⟩
      obtain ⟨u,m,n⟩ := jpath meet b
      exact jt (jpath meet a) ⟨u,n,m⟩
    · rintro ⟨d,a,b⟩
      exact ⟨d,along sim a,along sim b⟩
end TraceGlue

namespace TraceGlue
open Relation Set
variable {X : Type} {n : ℕ} {w : Fin (n+1) → X} {g : X → Option X}
lemma no_cycle (ng : ∀ x, ¬ TransGen (E g) x x) {x y} (p : P g x y) (q : P g y x) :
    x = y := by
  rcases p.cases_head with h|⟨d,e,v⟩
  · exact h
  · exact (ng x (.head' e (v.trans q))).elim

lemma trace (hw : Function.Injective w) (chain : ∀ i : Fin n, E g (w i.castSucc) (w i.succ))
    (ng : ∀ x, ¬ TransGen (E g) x x) (i j) (h : P g (w i) (w j)) :
    i ≤ j ∧ ∀ x, P g (w i) x → P g x (w j) → ∃ r, w r = x := by
  have line (a b : Fin (n+1)) (ab : a ≤ b) :
      P g (w a) (w b) ∧ ∀ x, P g (w a) x → P g x (w b) → ∃ r, w r = x := by
    suffices ∀ k, b.val-a.val ≤ k → P g (w a) (w b) ∧
        ∀ x, P g (w a) x → P g x (w b) → ∃ r, w r = x from this _ le_rfl
    intro k
    induction k generalizing a with
    | zero =>
      intro h
      have : a = b := by omega
      subst b
      exact ⟨.refl,fun x p q => ⟨a,no_cycle ng p q⟩⟩
    | succ k ih =>
      intro h
      by_cases e : a = b
      · subst b
        exact ⟨.refl,fun x p q => ⟨a,no_cycle ng p q⟩⟩
      let u : Fin n := ⟨a.val,by omega⟩
      have eq : u.castSucc = a := rfl
      have edge := chain u
      rw [eq] at edge
      have us : u.succ.val = a.val + 1 := rfl
      obtain ⟨p,v⟩ := ih u.succ (by omega) (by omega)
      refine ⟨.head edge p,?_⟩
      intro x m l
      by_cases ex : w a = x
      · exact ⟨a,ex⟩
      · exact v x (strip edge m ex) l
  have ij : i ≤ j := le_of_not_gt fun gt =>
    gt.ne' (hw (no_cycle ng h (line j i gt.le).1))
  exact ⟨ij,(line i j ij).2⟩
end TraceGlue

open TraceGlue Set Relation

theorem Conjectures.Goldbach.TmOrbitTraceCompletion : (by
  classical
  exact
    ∀ (X : Type) (f : X → Option X) (h : X → ℕ),
    let edge := fun (u : X → Option X) (x y : X) => u x = some y
    let path := fun u => Relation.ReflTransGen (edge u)
    let meet := fun u x y => ∃ z, path u x z ∧ path u y z
    (∀ x y, edge f x y → h x < h y) →
    ∀ (n : ℕ) (w : Fin (n+1) → X), Function.Injective w →
    ∀ z, (∀ i, path f (w i) z) →
    ((∀ i j, path f (w i) (w j) →
        i ≤ j ∧ ∀ x, path f (w i) x → path f x (w j) → ∃ r, w r = x) ↔
    (∃ g : X → Option X,
        (∀ i : Fin n, edge g (w i.castSucc) (w i.succ)) ∧
        (∀ x y, edge f x y → Relation.TransGen (edge g) x y) ∧
        (∀ x, ¬ Relation.TransGen (edge g) x x) ∧
        (∀ x, g x = none ↔ f x = none) ∧
        (∀ x y, meet g x y ↔ meet f x y) ∧
        {x | g x ≠ f x}.Finite ∧
        ∀ x, g x ≠ f x → x ≠ z ∧ path f x z ∧ ∃ i, path f (w i) x))) := by
  intro X f h edge path meet up n w hw z endz
  classical
  constructor
  · intro H
    let S := {x | P f x z ∧ ∃ i, P f (w i) x}
    have fs : S.Finite := by
      have finite := Set.finite_iUnion (fun i => segment h up (endz i))
      apply finite.subset
      rintro x ⟨p,i,q⟩
      exact mem_iUnion.mpr ⟨i,q,p⟩
    have mark (i) : w i ∈ S := ⟨endz i,i,.refl⟩
    have hz : z ∈ S := ⟨.refl,0,endz 0⟩
    obtain ⟨r,ig,atw,off,lt⟩ := rank fs hw h
    have rise {x y} (hx : x ∈ S) (hy : y ∈ S) (p : P f x y) (ne : x ≠ y) :
        r x < r y := by
      by_cases b : y ∈ range w
      · obtain ⟨j,rfl⟩ := b
        obtain ⟨i,q⟩ := hx.2
        obtain ⟨k,rfl⟩ := (H i j (q.trans p)).2 x q p
        rw [atw,atw]
        exact show k < j from (lt_of_le_of_ne (H k j p).1 (fun e => ne (congrArg w e)))
      by_cases a : x ∈ range w
      · obtain ⟨i,rfl⟩ := a
        rw [atw]
        exact lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (off y hy b)
      · exact lt x hx y hy a b ((end_rank h up p).resolve_left ne)
    have fin (x) (hx : x ∈ S) (hn : x ≠ z) := rise hx hz hx.1 hn
    have closed (x) (hx : x ∈ S) (hn : x ≠ z) (y) (e : E f x y) : y ∈ S ∧ r x < r y := by
      have hy : y ∈ S := by
        obtain ⟨i,q⟩ := hx.2
        exact ⟨strip e hx.1 hn,i,q.tail e⟩
      exact ⟨hy,rise hx hy (.single e) (fun a => (up _ _ e).ne (congrArg h a))⟩
    obtain ⟨g,nxt,diff⟩ := build fs r f
    obtain ⟨sim,ng,nul,m,finite,loc⟩ := glue up fs hz (fun x hx => hx.1) ig fin closed nxt diff
    refine ⟨g,?_,sim,ng,nul,m,finite,fun x d => ⟨(loc x d).1,(loc x d).2⟩⟩
    intro i
    obtain ⟨u,hu,eg,l,v⟩ := nxt _ (mark i.castSucc) _ (mark i.succ)
      (by rw [atw,atw]; exact Nat.lt_succ_self _)
    have eq : u = w i.succ := by
      apply ig hu (mark _)
      rw [atw] at l v ⊢
      exact le_antisymm v (Nat.succ_le_of_lt l)
    rwa [← eq]
  · rintro ⟨g,ch,sim,ng,_⟩ i j p
    obtain ⟨ij,cover⟩ := TraceGlue.trace hw ch ng i j (along sim p)
    exact ⟨ij,fun x q r => cover x (along sim q) (along sim r)⟩
