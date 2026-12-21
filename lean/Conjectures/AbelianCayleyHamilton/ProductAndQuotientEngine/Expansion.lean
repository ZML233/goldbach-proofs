import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section

namespace HamDecomp.Extend
open SimpleGraph Sum

variable {V : Type} {m : ℕ} [NeZero m]

abbrev Vertex (m : ℕ) (V : Type) := (Fin m × V) ⊕ (Bool × V)

def side (s : Bool) : Fin m := if s then 1 else 0

def pair (a b x y : V) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

lemma pair_symm (a b x y : V) : pair a b x y ↔ pair a b y x := by unfold pair; tauto

def seam (a b : Fin m × V) : Prop := pair 0 1 a.1 b.1 ∧ a.2 = b.2

def Adj (P : SimpleGraph (Fin m × V)) (E : V → V → Prop) (α β : V → Prop) :
    Vertex m V → Vertex m V → Prop
  | inl a, inl b => P.Adj a b ∧ ¬ seam a b
  | inl a, inr b => a.1 = side b.1 ∧ a.2 = b.2 ∧ α b.2
  | inr a, inl b => b.1 = side a.1 ∧ b.2 = a.2 ∧ α a.2
  | inr a, inr b => (a.1 = b.1 ∧ E a.2 b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ β a.2)

structure Good (E : V → V → Prop) : Prop where
  flip : ∀ x y, E x y → E y x
  nodiag : ∀ x, ¬ E x x

def graph (P : SimpleGraph (Fin m × V)) (E : V → V → Prop) (α β : V → Prop)
    (h : Good E) : SimpleGraph (Vertex m V) where
  Adj := Adj P E α β
  symm := by
    constructor
    rintro (a|a) (b|b) hab <;> simp only [Adj] at hab ⊢
    · refine ⟨hab.1.symm,?_⟩
      unfold seam
      rw [pair_symm,show (b.2 = a.2) ↔ (a.2 = b.2) from eq_comm]
      exact hab.2
    · exact hab
    · exact hab
    · rcases hab with ⟨hs,he⟩|⟨hs,hx,hβ⟩
      · exact Or.inl ⟨hs.symm,h.flip _ _ he⟩
      · exact Or.inr ⟨hs.symm,hx.symm,hx ▸ hβ⟩
  loopless := by
    constructor
    rintro (a|a) <;> simp [Adj,h.nodiag]

def omitEdges (R : SimpleGraph V) (a b c d : V) (x y : V) :=
  R.Adj x y ∧ ¬ pair a b x y ∧ ¬ pair c d x y

lemma omitGood (R : SimpleGraph V) (a b c d : V) : Good (omitEdges R a b c d) where
  flip _ _ h := ⟨h.1.symm,mt (pair_symm _ _ _ _).mp h.2.1,mt (pair_symm _ _ _ _).mp h.2.2⟩
  nodiag _ h := h.1.ne rfl

def path (t v x u w : V) (a b : V) :=
  pair t v a b ∨ pair v x a b ∨ pair x u a b ∨ pair u w a b

lemma pathGood {t v x u w : V} (h : [t,v,x,u,w].Nodup) : Good (path t v x u w) where
  flip a b h := by
    unfold path
    simp only [pair_symm _ _ b a]
    exact h
  nodiag a := by
    simp at h
    unfold path pair
    grind

lemma through_cycle [Fintype V] (σ : Equiv.Perm V) (hσ : σ.IsCycleOn Set.univ)
    (p : V → Prop) (base : ∃ x, p x) (next : ∀ x, p x → p (σ x)) : ∀ x, p x := by
  have hs : σ.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa
  obtain ⟨x,hx⟩ := base
  intro y
  obtain ⟨i,_,rfl⟩ := hs.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  clear * - x hx next i
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact next _ ih

lemma except_edge [Fintype V] {R : SimpleGraph V} (hc : R.Connected) (hr : Two R)
    (a b : V) (p : V → Prop) (base : ∃ x, p x)
    (next : ∀ x y, R.Adj x y → ¬ pair a b x y → p x → p y) : ∀ x, p x := by
  obtain ⟨σ,hs,he⟩ := hr.orient hc
  by_cases hf : ∀ x, p x → p (σ x)
  · exact through_cycle σ hs p base hf
  push Not at hf
  obtain ⟨x,hx,hxn⟩ := hf
  have hxx : pair a b x (σ x) := by
    by_contra hh
    exact hxn (next _ _ ((he x _).mpr (Or.inl rfl)) hh hx)
  apply through_cycle σ⁻¹ hs.inv p base
  intro y hy
  by_contra hny
  have hyy : pair a b y (σ⁻¹ y) := by
    by_contra hh
    exact hny (next _ _ ((he y _).mpr (Or.inr rfl)) hh hy)
  have xy : x = y ∧ σ x = σ⁻¹ y := by unfold pair at *; grind
  obtain ⟨u,v,ne,h⟩ := hr x
  have hu := (he x u).mp ((h _).mpr (Or.inl rfl))
  have hv := (he x v).mp ((h _).mpr (Or.inr rfl))
  grind

end HamDecomp.Extend

end

section

namespace HamDecomp.Extend
open SimpleGraph Sum
variable {V : Type} {m : ℕ} [NeZero m]

def Join (E : V → V → Prop) (α β : V → Prop) : Prop :=
  ∀ f : Bool → V → Prop,
    (∀ s x y, E x y → (f s x ↔ f s y)) →
    (∀ x, β x → (f false x ↔ f true x)) →
    (∀ x, α x → (f false x ↔ f true x)) ∧
      ((∀ s x, α x → f s x) → ∀ s x, f s x)

lemma omitJoin [Fintype V] {R : SimpleGraph V} (hc : R.Connected) (hr : Two R)
    (a b c d : V) :
    Join (omitEdges R a b c d) (fun x => x = a ∨ x = b) (fun x => x = c ∨ x = d) := by
  intro f h cross
  constructor
  · have all : ∀ x, f false x ↔ f true x := by
      refine except_edge hc hr a b (fun x => f false x ↔ f true x) ⟨c,cross c (Or.inl rfl)⟩ ?_
      intro x y xy ab hx
      by_cases cd : pair c d x y
      · exact cross _ (by unfold pair at cd; tauto)
      have e : omitEdges R a b c d x y := ⟨xy,ab,cd⟩
      exact (h false _ _ e).symm.trans (hx.trans (h true _ _ e))
    exact fun x _ => all x
  · intro base s
    refine except_edge hc hr c d (f s) ⟨a,base s a (Or.inl rfl)⟩ ?_
    intro x y xy cd hx
    by_cases ab : pair a b x y
    · exact base _ _ (by unfold pair at ab; tauto)
    exact (h s _ _ ⟨xy,ab,cd⟩).mp hx

def outer (t v x u y : V) := ¬(y=t ∨ y=v ∨ y=x ∨ y=u)
def middle (u w x v y : V) := ¬(y=u ∨ y=w ∨ y=x ∨ y=v)

lemma pathJoin {t v x u w : V} (hp : [t,v,x,u,w].Nodup) :
    Join (path t v x u w) (outer t v x u) (middle u w x v) := by
  simp at hp
  intro f h cross
  have tv (s) := h s t v (Or.inl (Or.inl ⟨rfl,rfl⟩))
  have vx (s) := h s v x (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)))
  have xu (s) := h s x u (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))))
  have uw (s) := h s u w (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  have tw (s) := (tv s).trans ((vx s).trans ((xu s).trans (uw s)))
  constructor
  · intro y hy
    by_cases e : y = w
    · subst y
      exact (tw false).symm.trans ((cross t (by unfold middle; grind)).trans (tw true))
    exact cross y (by unfold outer at hy; unfold middle; grind)
  · intro base s y
    have hw := base s w (by unfold outer; grind)
    have hu := (uw s).mpr hw
    have hx := (xu s).mpr hu
    have hv := (vx s).mpr hx
    have ht := (tv s).mpr hv
    by_cases he : outer t v x u y
    · exact base s y he
    unfold outer at he
    grind

lemma graph_connected {P : SimpleGraph (Fin m × V)} {E : V → V → Prop} {α β : V → Prop}
    (he : Good E) (hc : P.Connected) (hα : ∀ x, P.Adj (0,x) (1,x) ↔ α x)
    (hj : Join E α β) :
    (graph P E α β he).Connected := by
  let R := graph P E α β he
  obtain ⟨z⟩ := hc.nonempty
  let f (a) := R.Reachable (inl z) a
  have transfer (a b : Vertex m V) (h : R.Adj a b) : f a ↔ f b :=
    ⟨fun ha => ha.trans h.reachable,fun hb => hb.trans h.symm.reachable⟩
  have attach (s : Bool) (x : V) (hx : α x) :
      f (inl (side s,x)) ↔ f (inr (s,x)) :=
    transfer _ _ ⟨rfl,rfl,hx⟩
  obtain ⟨both,full⟩ := hj (fun s x => f (inr (s,x)))
    (fun s x y h => transfer _ _ (Or.inl ⟨rfl,h⟩))
    (fun x hx => transfer _ _ (Or.inr ⟨Bool.false_ne_true,rfl,hx⟩))
  have seam_eq (x : V) (h : P.Adj (0,x) (1,x)) :
      f (inl (0,x)) ↔ f (inl (1,x)) := by
    have a := (hα x).mp h
    exact (attach false x a).trans ((both x a).trans (attach true x a).symm)
  have old : ∀ a, f (inl a) := by
    refine closedCover hc _ ⟨z,Reachable.refl _⟩ ?_
    rintro ⟨i,x⟩ ha ⟨j,y⟩ hij
    by_cases hs : seam (i,x) (j,y)
    · change pair 0 1 i j ∧ x = y at hs
      obtain ⟨hij',rfl⟩ := hs
      rcases hij' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (seam_eq _ hij).mp ha
      · exact (seam_eq _ hij.symm).mpr ha
    exact (transfer (inl (i,x)) (inl (j,y)) ⟨hij,hs⟩).mp ha
  have new := full (fun s x h => (attach s x h).mp (old _))
  have all (a : Vertex m V) : f a := by
    rcases a with a|⟨s,x⟩
    · exact old _
    · exact new _ _
  let : Nonempty (Vertex m V) := ⟨inl z⟩
  exact ⟨fun a b => (all a).symm.trans (all b)⟩
end HamDecomp.Extend

end

section

namespace HamDecomp.Extend
open SimpleGraph Sum
variable {V : Type} {m : ℕ} [NeZero m]

def TwoAt {W : Type} (p : W → Prop) := ∃ a b, a ≠ b ∧ ∀ y, p y ↔ y = a ∨ y = b

lemma transfer_two {I W : Type} (p : I → Prop) (q : W → Prop) (f : I → W)
    (h : TwoAt p) (inj : Function.Injective f) (equiv : ∀ y, q y ↔ ∃ i, p i ∧ y = f i) :
    TwoAt q := by
  obtain ⟨a,b,hab,he⟩ := h
  refine ⟨f a,f b,fun e => hab (inj e),?_⟩
  intro y
  rw [equiv]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (he i).mp hi with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨a,(he a).mpr (Or.inl rfl),rfl⟩
    · exact ⟨b,(he b).mpr (Or.inr rfl),rfl⟩

def sockets (E : V → V → Prop) (α β : V → Prop) (x : V) : V ⊕ Bool → Prop
  | inl y => E x y
  | inr false => α x
  | inr true => β x

lemma omit_two {R : SimpleGraph V} (hr : Two R) {a b c d : V}
    (ab : R.Adj a b) (cd : R.Adj c d) (diff : ¬ pair a b c d) (x : V) :
    TwoAt (sockets (omitEdges R a b c d) (fun x => x=a ∨ x=b) (fun x => x=c ∨ x=d) x) := by
  classical
  let f (y : V) : V ⊕ Bool :=
    if pair a b x y then inr false else if pair c d x y then inr true else inl y
  refine transfer_two (R.Adj x) _ f (hr x) ?_ ?_
  · intro y z h
    simp only [f,pair] at h
    split_ifs at h <;> grind
  rintro (y|(_|_))
  · simp only [sockets,omitEdges]
    constructor
    · rintro ⟨h,hn,hm⟩
      exact ⟨y,h,by simp [f,hn,hm]⟩
    · rintro ⟨i,h,hi⟩
      dsimp only [f] at hi
      split_ifs at hi <;> grind
  · simp only [sockets]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨b,ab,by simp [f,pair]⟩
      · exact ⟨a,ab.symm,by simp [f,pair]⟩
    · rintro ⟨i,h,hi⟩
      simp only [f,pair] at hi
      split_ifs at hi <;> grind
  · simp only [sockets]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨d,cd,by simp [f,diff,show pair x d x d from Or.inl ⟨rfl,rfl⟩]⟩
      · have hh := mt (pair_symm a b x c).mp diff
        exact ⟨c,cd.symm,by simp [f,hh,show pair c x x c from Or.inr ⟨rfl,rfl⟩]⟩
    · rintro ⟨i,h,hi⟩
      simp only [f,pair] at hi
      split_ifs at hi <;> grind

lemma path_two {t v x u w : V} (hp : [t,v,x,u,w].Nodup) (y : V) :
    TwoAt (sockets (path t v x u w) (outer t v x u) (middle u w x v) y) := by
  simp at hp
  by_cases ht : y = t
  · refine ⟨inl v,inr true,by simp,?_⟩
    rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind
  by_cases hv : y = v
  · refine ⟨inl t,inl x,by grind,?_⟩
    rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind
  by_cases hx : y = x
  · refine ⟨inl v,inl u,by grind,?_⟩
    rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind
  by_cases hu : y = u
  · refine ⟨inl x,inl w,by grind,?_⟩
    rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind
  by_cases hw : y = w
  · refine ⟨inl u,inr false,by simp,?_⟩
    rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind
  refine ⟨inr false,inr true,by simp,?_⟩
  rintro (z|(_|_)) <;> simp only [sockets,path,pair,outer,middle] <;> grind

variable {P : SimpleGraph (Fin m × V)} {E : V → V → Prop} {α β : V → Prop}

lemma new_two (he : Good E) (ht : ∀ y, TwoAt (sockets E α β y))
    (s : Bool) (x : V) :
    TwoAt ((graph P E α β he).Adj (inr (s,x))) := by
  let f : V ⊕ Bool → Vertex m V
    | inl y => inr (s,y)
    | inr false => inl (side s,x)
    | inr true => inr (!s,x)
  refine transfer_two _ _ f (ht x) ?_ ?_
  · rintro (a|(_|_)) (b|(_|_)) <;> cases s <;> simp [f]
  rintro (⟨i,y⟩|⟨j,y⟩)
  · change (i = side s ∧ y = x ∧ α x) ↔ _
    constructor
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨inr false,h,rfl⟩
    · rintro ⟨(a|(_|_)),h,hh⟩ <;> simp [f,sockets] at * <;> grind
  · change ((s = j ∧ E x y) ∨ (s ≠ j ∧ x = y ∧ β x)) ↔ _
    constructor
    · rintro (⟨rfl,h⟩|⟨ne,rfl,h⟩)
      · exact ⟨inl y,h,rfl⟩
      · exact ⟨inr true,h,by cases s <;> cases j <;> simp_all [f]⟩
    · rintro ⟨(a|(_|_)),h,hh⟩ <;> cases s <;> simp [f,sockets] at * <;> grind

lemma old_two (hn : (0 : Fin m) ≠ 1) (he : Good E) (hp : Two P)
    (hα : ∀ x, P.Adj (0,x) (1,x) ↔ α x) (i : Fin m) (x : V) :
    TwoAt ((graph P E α β he).Adj (inl (i,x))) := by
  classical
  let f (j : Fin m × V) : Vertex m V :=
    if seam (i,x) j then inr (decide (i=1),x) else inl j
  refine transfer_two _ _ f (hp (i,x)) ?_ ?_
  · rintro ⟨j,y⟩ ⟨k,z⟩ h
    simp only [f,seam,pair] at h
    split_ifs at h <;> grind
  rintro (b|⟨s,y⟩)
  · change (P.Adj (i,x) b ∧ ¬seam (i,x) b) ↔ _
    constructor
    · rintro ⟨h,hs⟩
      exact ⟨b,h,by simp [f,hs]⟩
    · rintro ⟨j,h,hh⟩
      dsimp only [f] at hh
      split_ifs at hh <;> grind
  · change (i = side s ∧ x = y ∧ α y) ↔ _
    constructor
    · rintro ⟨rfl,rfl,h⟩
      cases s
      · exact ⟨(1,x),(hα x).mpr h,by simp [f,seam,side,pair,hn]⟩
      · exact ⟨(0,x),((hα x).mpr h).symm,by simp [f,seam,side,pair]⟩
    · rintro ⟨⟨j,z⟩,h,hh⟩
      by_cases hseam : seam (i,x) (j,z)
      · simp only [f,hseam,ite_true,inr.injEq,Prod.mk.injEq] at hh
        change pair 0 1 i j ∧ x = z at hseam
        obtain ⟨hij,rfl⟩ := hseam
        obtain ⟨rfl,rfl⟩ := hh
        rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simpa [side,hn] using (hα _).mp h
        · simpa [side] using (hα _).mp h.symm
      · simp [f,hseam] at hh

lemma graph_two (hn : (0 : Fin m) ≠ 1) (he : Good E) (hp : Two P)
    (hα : ∀ x, P.Adj (0,x) (1,x) ↔ α x) (ht : ∀ y, TwoAt (sockets E α β y)) :
    Two (graph P E α β he) := by
  rintro (⟨i,x⟩|⟨s,x⟩)
  · exact old_two hn he hp hα i x
  · exact new_two he ht s x

end HamDecomp.Extend

end

section

namespace HamDecomp.Extend
open SimpleGraph Sum
variable {V : Type} {m : ℕ} [NeZero m]

def index (i : Fin m) : Fin (m+2) := ⟨if i.val = 0 then 0 else i.val + 2,by split <;> omega⟩
def extra (b : Bool) : Fin (m+2) := ⟨if b then 2 else 1,by have := NeZero.ne m; split <;> omega⟩
def pack : Vertex m V → Fin (m+2) × V
  | inl (i,x) => (index i,x)
  | inr (s,x) => (extra s,x)

lemma pack_injective : Function.Injective (pack (m:=m) (V:=V)) := by
  rintro (⟨i,x⟩|⟨s,x⟩) (⟨j,y⟩|⟨t,y⟩) <;>
    simp only [pack,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,index,extra,Fin.mk.injEq]
  · rintro ⟨h,rfl⟩
    exact ⟨Fin.ext (by split_ifs at h <;> omega),rfl⟩
  · rintro ⟨h,_⟩
    split_ifs at h <;> omega
  · rintro ⟨h,_⟩
    split_ifs at h <;> omega
  · cases s <;> cases t <;> simp

noncomputable def layers [Fintype V] : Vertex m V ≃ Fin (m+2) × V :=
  Equiv.ofBijective pack ((Fintype.bijective_iff_injective_and_card _).mpr ⟨pack_injective,by
    simp [Vertex,Fintype.card_sum,Fintype.card_prod,add_mul]⟩)

lemma one_val (hm : 3 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)

lemma zero_ne_one (hm : 3 ≤ m) : (0 : Fin m) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero,one_val hm] at this
  omega

omit [NeZero m] in
lemma cycle_iff (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = m) ∨ (j.val = 0 ∧ i.val + 1 = m) := by
  match m with
  | n+2 =>
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',Fin.ext_iff, Fin.ext_iff (a := j)]
    simp only [Fin.val_add_one,Fin.ext_iff,Fin.val_last]
    split_ifs <;> first | omega | grind
  | 0 | 1 => omega

lemma cycle_old (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph (m+2)).Adj (index i) (index j) ↔
      (cycleGraph m).Adj i j ∧ ¬pair 0 1 i j := by
  rw [cycle_iff (by omega),cycle_iff hm]
  simp only [pair,index,Fin.ext_iff,Fin.val_zero,one_val hm]
  split_ifs <;> first | omega | grind

lemma cycle_cross (hm : 3 ≤ m) (i : Fin m) (s : Bool) :
    (cycleGraph (m+2)).Adj (index i) (extra s) ↔ i = side s := by
  rw [cycle_iff (by omega)]
  cases s <;> simp only [side,index,extra,Bool.false_eq_true,ite_true,ite_false,Fin.ext_iff,
    Fin.val_zero,one_val hm] <;> split_ifs <;> first | omega | grind

lemma cycle_new (hm : 3 ≤ m) (s r : Bool) :
    (cycleGraph (m+2)).Adj (extra (m:=m) s) (extra r) ↔ s ≠ r := by
  rw [cycle_iff (by omega)]
  cases s <;> cases r <;> simp [extra]

def sliced (G : SimpleGraph V) : Vertex m V → Vertex m V → Prop
  | inl a, inl b => (boxProd (cycleGraph m) G).Adj a b ∧ ¬seam a b
  | inl a, inr b => a.1 = side b.1 ∧ a.2 = b.2
  | inr a, inl b => b.1 = side a.1 ∧ b.2 = a.2
  | inr a, inr b => (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)

lemma pack_adj (hm : 3 ≤ m) (G : SimpleGraph V) (a b : Vertex m V) :
    (boxProd (cycleGraph (m+2)) G).Adj (pack a) (pack b) ↔ sliced G a b := by
  have oldeq (i j : Fin m) : index i = index j ↔ i = j := by
    simp only [index,Fin.ext_iff]; split_ifs <;> first | omega | grind
  have crosseq (i : Fin m) (s : Bool) : index i ≠ extra s := by
    simp only [index,extra,Ne,Fin.ext_iff]; split_ifs <;> first | omega | grind
  have neweq (s r : Bool) : extra (m:=m) s = extra r ↔ s = r := by
    cases s <;> cases r <;> simp [extra]
  rcases a with ⟨i,x⟩|⟨s,x⟩ <;> rcases b with ⟨j,y⟩|⟨r,y⟩ <;>
    simp only [pack,sliced,boxProd_adj,cycle_old hm,cycle_cross hm,cycle_new hm,
      oldeq,crosseq,neweq]
  · have := zero_ne_one hm
    unfold seam pair
    dsimp
    grind
  · tauto
  · have e := (crosseq j s).symm
    rw [adj_comm,cycle_cross hm]
    grind
  · tauto
end HamDecomp.Extend

end

section

namespace HamDecomp
open SimpleGraph Sum
namespace Extend

variable {V : Type} {m : ℕ} [NeZero m] {G R B : SimpleGraph V} {t v x u w : V}

def split (g p q r : Prop) :=
  (g ↔ p ∨ q ∨ r) ∧ (p → ¬q) ∧ (p → ¬r) ∧ (q → ¬r)

lemma point_split (h : Setup G R B t v x u w) (a b : V) :
    split (G.Adj a b) (omitEdges R t v u w a b) (omitEdges B x u x v a b)
      (path t v x u w a b) := by
  have htv : pair t v a b → R.Adj a b := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.tv
    · exact h.tv.symm
  have huw : pair u w a b → R.Adj a b := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.uw
    · exact h.uw.symm
  have hxu : pair x u a b → B.Adj a b := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.xu
    · exact h.xu.symm
  have hxv : pair x v a b → B.Adj a b := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.vx.symm
    · exact h.vx
  have hvx : pair v x a b ↔ pair x v a b := by unfold pair; tauto
  have hd := h.dis a b
  rw [h.cover]
  unfold split omitEdges path
  rw [hvx]
  tauto

lemma lift_split {P Q T : SimpleGraph (Fin m × V)} (h : Setup G R B t v x u w)
    (old : ∀ a b, split ((boxProd (cycleGraph m) G).Adj a b) (P.Adj a b) (Q.Adj a b) (T.Adj a b))
    (a b : Vertex m V) :
    split (sliced G a b)
      (Adj P (omitEdges R t v u w) (fun y => y=t ∨ y=v) (fun y => y=u ∨ y=w) a b)
      (Adj Q (omitEdges B x u x v) (fun y => y=x ∨ y=u) (fun y => y=x ∨ y=v) a b)
      (Adj T (path t v x u w) (outer t v x u) (middle u w x v) a b) := by
  have hp := h.pos
  simp at hp
  rcases a with a|⟨s,y⟩ <;> rcases b with b|⟨r,z⟩ <;>
    simp only [sliced,Adj,split,outer,middle]
  · have ho := old a b
    unfold split at ho
    tauto
  · grind
  · grind
  · have localSplit := point_split h y z
    unfold split at localSplit
    grind

lemma transported {I J : Type} (e : I ≃ J) {F : SimpleGraph J} (h : Two F) :
    Two (SimpleGraph.comap e F) := by
  intro i
  obtain ⟨a,b,hne,hn⟩ := h (e i)
  refine ⟨e.symm a,e.symm b,e.symm.injective.ne hne,?_⟩
  intro j
  rw [comap_adj,hn,e.eq_symm_apply,e.eq_symm_apply]

end Extend
open Extend

theorem expand_step {V : Type} [Fintype V] [DecidableEq V]
    {G R B : SimpleGraph V} {t v x u w : V} {m : ℕ} [NeZero m]
    (setup : Setup G R B t v x u w) (hm : 3 ≤ m) (h : Expandable G t v x u m) :
    Expandable G t v x u (m+2) := by
  obtain ⟨P,Q,T,pc,qc,tc,pr,qr,tr,cov,pq,pt,qt,pa,qa⟩ := h
  have hn := zero_ne_one hm
  have ta (y : V) : T.Adj (0,y) (1,y) ↔ outer t v x u y := by
    have h01 : (cycleGraph m).Adj 0 1 := by
      rw [cycle_iff hm,Fin.val_zero,one_val hm]
      exact Or.inl rfl
    have hbox : (boxProd (cycleGraph m) G).Adj (0,y) (1,y) :=
      boxProd_adj.mpr (Or.inl ⟨h01,rfl⟩)
    have a := (cov _ _).mp hbox
    have bp := pt (0,y) (1,y)
    have bq := qt (0,y) (1,y)
    have py := pa y
    have qy := qa y
    unfold outer
    tauto
  let P' := graph P (omitEdges R t v u w) (fun y => y=t ∨ y=v) (fun y => y=u ∨ y=w)
    (omitGood _ _ _ _ _)
  let Q' := graph Q (omitEdges B x u x v) (fun y => y=x ∨ y=u) (fun y => y=x ∨ y=v)
    (omitGood _ _ _ _ _)
  let T' := graph T (path t v x u w) (outer t v x u) (middle u w x v) (pathGood setup.pos)
  let e := (layers (m:=m) (V:=V)).symm
  have all (a b : Fin (m+2) × V) :
      Extend.split ((boxProd (cycleGraph (m+2)) G).Adj a b)
        (P'.Adj (e a) (e b)) (Q'.Adj (e a) (e b)) (T'.Adj (e a) (e b)) := by
    have he (a : Fin (m+2) × V) : pack (e a) = a := layers.apply_symm_apply _
    have hnew := lift_split (P:=P) (Q:=Q) (T:=T) setup
      (fun a b => ⟨cov a b,pq a b,pt a b,qt a b⟩) (e a) (e b)
    rw [← pack_adj hm,he a,he b] at hnew
    exact hnew
  have at0 (y : V) : e (0,y) = inl (0,y) := by
    apply (layers (m:=m) (V:=V)).symm_apply_eq.mpr
    change (0,y) = pack (inl (0,y))
    simp [pack,index,Fin.ext_iff]
  have at1 (y : V) : e (1,y) = inr (false,y) := by
    apply (layers (m:=m) (V:=V)).symm_apply_eq.mpr
    change (1,y) = pack (m:=m) (inr (false,y))
    simp [pack,extra,Fin.ext_iff]
  have hp := setup.pos
  simp at hp
  have hp' : ¬ pair t v u w := by unfold pair; grind
  have hq' : ¬ pair x u x v := by unfold pair; grind
  refine ⟨SimpleGraph.comap e P',SimpleGraph.comap e Q',SimpleGraph.comap e T',
     (SimpleGraph.Iso.comap e P').connected_iff.mpr ?_,
     (SimpleGraph.Iso.comap e Q').connected_iff.mpr ?_,
     (SimpleGraph.Iso.comap e T').connected_iff.mpr ?_,
     transported e ?_,transported e ?_,transported e ?_,
     fun a b => (all a b).1,fun a b => (all a b).2.1,fun a b => (all a b).2.2.1,
     fun a b => (all a b).2.2.2,?_,?_⟩
  · exact graph_connected _ pc pa (omitJoin setup.cr setup.tr _ _ _ _)
  · exact graph_connected _ qc qa (omitJoin setup.cb setup.tb _ _ _ _)
  · exact graph_connected _ tc ta (pathJoin setup.pos)
  · exact graph_two hn _ pr pa (omit_two setup.tr setup.tv setup.uw hp')
  · exact graph_two hn _ qr qa (omit_two setup.tb setup.xu setup.vx.symm hq')
  · exact graph_two hn _ tr ta (path_two setup.pos)
  · intro y
    rw [comap_adj,at0,at1]
    exact ⟨fun k => k.2.2,fun k => ⟨rfl,rfl,k⟩⟩
  · intro y
    rw [comap_adj,at0,at1]
    exact ⟨fun k => k.2.2,fun k => ⟨rfl,rfl,k⟩⟩
end HamDecomp

end

section


namespace HamDecomp
namespace Start
open SimpleGraph Equiv

variable {V : Type} {G : SimpleGraph V}

def ringGraph (p : Perm V) (ha : ∀ x, G.Adj x (p x)) : SimpleGraph V where
  Adj x y := y = p x ∨ x = p y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (ha x).ne (h.elim id id)⟩

variable [Fintype V]

lemma anti {p : Perm V} (hp : p.IsCycleOn Set.univ) (hn : 3 ≤ Fintype.card V) (x : V) :
    x ≠ p (p x) := by
  have h : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa
  intro he
  have d := (h.pow_apply_eq (Finset.mem_univ x) (n:=2)).mp (by simpa [sq] using he.symm)
  rw [Finset.card_univ] at d
  have := Nat.le_of_dvd (by decide) d
  omega

lemma ringTwo (p : Perm V) (ha : ∀ x, G.Adj x (p x))
    (hp : p.IsCycleOn Set.univ) (hn : 3 ≤ Fintype.card V) :
    Two (ringGraph p ha) := by
  intro x
  refine ⟨p x,p.symm x,?_,?_⟩
  · intro h
    exact anti hp hn x (p.eq_symm_apply.mp h).symm
  · intro y
    change (y = p x ∨ x = p y) ↔ _
    rw [p.eq_symm_apply,eq_comm (a:=x)]

lemma ringConnected (p : Perm V) (ha : ∀ x, G.Adj x (p x))
    (hp : p.IsCycleOn Set.univ) (hn : 3 ≤ Fintype.card V) :
    (ringGraph p ha).Connected := by
  have hs : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_⟩
  intro x y
  obtain ⟨i,_,rfl⟩ := hs.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  clear * - x i p ha
  induction i with
  | zero => exact Reachable.refl x
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (Adj.reachable (Or.inl rfl))

omit [Fintype V] in
lemma rings {π : Fin 2 → Perm V}
    (ha : ∀ i x, G.Adj x (π i x))
    (hd : ∀ i j, i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x)
    (he : ∀ e ∈ G.edgeSet, ∃ i x, e = s(x,π i x)) :
    (∀ x y, G.Adj x y ↔ (ringGraph (π 0) (ha 0)).Adj x y ∨ (ringGraph (π 1) (ha 1)).Adj x y) ∧
    (∀ x y, (ringGraph (π 0) (ha 0)).Adj x y → ¬ (ringGraph (π 1) (ha 1)).Adj x y) := by
  constructor
  · intro x y
    change G.Adj x y ↔ (y=π 0 x ∨ x=π 0 y) ∨ (y=π 1 x ∨ x=π 1 y)
    constructor
    · intro h
      obtain ⟨i,z,eq⟩ := he _ (G.mem_edgeSet.mpr h)
      fin_cases i <;> simp only [Sym2.eq_iff,Fin.zero_eta,Fin.mk_one] at eq <;> grind
    · rintro ((rfl|rfl)|(rfl|rfl))
      · exact ha _ _
      · exact (ha _ _).symm
      · exact ha _ _
      · exact (ha _ _).symm
  · intro x y h1 h2
    have no (x y : V) (h : y = π 0 x) : ¬ (ringGraph (π 1) (ha 1)).Adj x y := by
      subst y
      rintro (e|e)
      · exact (hd 1 0 (by decide) x).1 e
      · exact (hd 1 0 (by decide) x).2 ((π 1).eq_symm_apply.mpr e.symm)
    rcases h1 with h|h
    · exact no x y h h2
    · exact no y x h h2.symm

lemma label_at (a b c i : ℕ) (hi : i < (layout a b c).length) :
    (layout a b c)[i] =
      if i=0 then 1 else if i=1 then 2 else if i=2+a then 3 else if i=3+a+b then 4 else 0 := by
  unfold layout at hi ⊢
  simp only [List.getElem_append,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,List.getElem_replicate,List.getElem_cons]
  split_ifs <;> first | rfl | omega | grind

omit [Fintype V] in
lemma labels [DecidableEq V] (f : ℕ → V) (n r s : ℕ)
    (hr : 2 ≤ r) (hs : r + 2 ≤ s) (hn : s < n)
    (hi : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    ((List.range n).map f).map (tags (f 1) (f 0) (f r) (f s)) =
      layout (r-2) (s-r-1) (n-s-1) := by
  refine List.ext_getElem (by simp [layout]; omega) ?_
  intro i h₁ h₂
  simp only [List.length_map,List.length_range] at h₁
  have eq (j : ℕ) (hj : j < n) : f i = f j ↔ i = j := ⟨hi i h₁ j hj,by rintro rfl; rfl⟩
  rw [label_at,List.getElem_map,List.getElem_map,List.getElem_range]
  simp only [tags,eq 0 (by omega),eq 1 (by omega),eq r (by omega),eq s hn]
  rw [show 2+(r-2)=r by omega,show 3+(r-2)+(s-r-1)=s by omega]

lemma prepare [DecidableEq V] {R B : SimpleGraph V} (ρ : Perm V)
    (hr : ρ.IsCycleOn Set.univ)
    (ha : ∀ y z, R.Adj y z ↔ z = ρ y ∨ y = ρ z)
    (hc : ∀ y, y ≠ ρ (ρ y))
    (cr : R.Connected) (cb : B.Connected) (tr : Two R) (tb : Two B)
    (cov : ∀ y z, G.Adj y z ↔ R.Adj y z ∨ B.Adj y z)
    (dis : ∀ y z, R.Adj y z → ¬B.Adj y z)
    (x : V) (i j : ℕ) (hi : i < j) (hj : j < Fintype.card V)
    (bi : B.Adj x ((ρ ^ i) x)) (bj : B.Adj x ((ρ ^ j) x)) :
    ∃ t v x u w xs a b c, Cylinder G R B t v x u w ρ xs a b c := by
  let n := Fintype.card V
  let r := n-j
  let s := r+i
  let v := (ρ ^ j) x
  let f (k : ℕ) := (ρ ^ k) v
  have hs : ρ.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa
  have endAt (z : V) : (ρ ^ n) z = z := by simpa [n] using hs.pow_card_apply (Finset.mem_univ z)
  have hn : j < n := hj
  have hlow : 2 ≤ i := by
    by_contra! h
    interval_cases i
    · exact bi.ne (by simp)
    · exact dis x _ ((ha x _).mpr (Or.inl (by simp))) bi
  have hhigh : j+1 < n := by
    by_contra! h
    have he : ρ ((ρ ^ j) x) = x := by
      rw [← Perm.mul_apply,← pow_succ',show j+1=n by omega,endAt]
    exact dis x _ ((ha x _).mpr (Or.inr he.symm)) bj
  have hr2 : 2 ≤ r := by unfold r; omega
  have hrs : r+2 ≤ s := by unfold s; omega
  have hsn : s < n := by unfold s r; omega
  have inj (k : ℕ) (hk : k < n) (l : ℕ) (hl : l < n) (eq : f k = f l) : k = l := by
    apply hs.injOn_pow_apply (Finset.mem_univ v) _ _ eq
    · rwa [Set.mem_Iio,Finset.card_univ]
    · rwa [Set.mem_Iio,Finset.card_univ]
  have hx : f r = x := by
    unfold f v
    rw [← Perm.mul_apply,← pow_add,show r+j=n by unfold r; omega,endAt]
  have hu : f s = (ρ ^ i) x := by
    rw [show s=i+r by unfold s; omega]
    unfold f
    rw [pow_add,Perm.mul_apply]
    exact congrArg (ρ ^ i) hx
  have hv : f 0 = v := by simp [f]
  have step (k : ℕ) : ρ (f k) = f (k+1) := by simp [f,pow_succ']
  have nod : [f 1,f 0,f r,f s,f (s-1)].Nodup := by
    have h : [1,0,r,s,s-1].Nodup := by simp; omega
    exact List.Nodup.map_on (f:=f) (fun k hk l hl => inj k
      (by simp at hk; omega) l (by simp at hl; omega)) h
  refine ⟨f 1,f 0,f r,f s,f (s-1),(List.range n).map f,r-2,s-r-1,n-s-1,?_⟩
  refine ⟨⟨cr,cb,tr,tb,cov,dis,nod,?_,?_,?_,?_⟩,ha,hc,?_,?_,?_,?_,labels f n r s hr2 hrs hsn inj,by omega⟩
  · exact (ha _ _).mpr (Or.inr (step 0).symm)
  · rw [hx,hv]
    exact bj.symm
  · rw [hx,hu]
    exact bi
  · apply (ha _ _).mpr
    right
    rw [step,show s-1+1=s by omega]
  · exact List.Nodup.map_on (fun k hk l hl => inj k (List.mem_range.mp hk) l
      (List.mem_range.mp hl)) List.nodup_range
  · intro z
    obtain ⟨k,hk,he⟩ := hs.exists_pow_eq (Finset.mem_univ v) (Finset.mem_univ z)
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by simpa [n] using hk),he⟩
  · have closed : f n = f 0 := (endAt v).trans hv.symm
    have e : (List.range n).map f ++ [f 0] = (List.range (n+1)).map f := by
      simp [List.range_succ,closed]
    rw [e,List.isChain_iff_getElem]
    intro k hk
    simp only [List.getElem_map,List.getElem_range]
    exact step k
  · simp [List.head?_map,List.head?_range,show n ≠ 0 by omega]
end Start
open Start

theorem cylinder_of_decomp {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hd : HasHamiltonDecomp G 2) : ∃ R B t v x u w ρ xs a b c,
      Cylinder G R B t v x u w ρ xs a b c := by
  have hn : 3 ≤ Fintype.card V := by
    obtain ⟨_,_,hc,_⟩ := hd
    rw [← Nat.card_eq_fintype_card]
    exact (SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mp (hc 0)).2
  obtain ⟨π,hp,ha,hno,hed⟩ := (perm_iff G 2 hn).mp hd
  let R := ringGraph (π 0) (ha 0)
  let B := ringGraph (π 1) (ha 1)
  have cr := ringConnected (π 0) (ha 0) (hp 0) hn
  have cb := ringConnected (π 1) (ha 1) (hp 1) hn
  have tr := ringTwo (π 0) (ha 0) (hp 0) hn
  have tb := ringTwo (π 1) (ha 1) (hp 1) hn
  obtain ⟨cov,dis⟩ := rings ha hno hed
  obtain ⟨x⟩ := cr.nonempty
  obtain ⟨a,b,ne,nb⟩ := tb x
  have hs : (π 0).IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hp 0
  obtain ⟨i,hi,hix⟩ := hs.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ a)
  obtain ⟨j,hj,hjx⟩ := hs.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ b)
  rw [Finset.card_univ] at hi hj
  have bi := (nb _).mpr (Or.inl hix)
  have bj := (nb _).mpr (Or.inr hjx)
  have nij : i ≠ j := by rintro rfl; exact ne (hix.symm.trans hjx)
  have aux := prepare (π 0) (hp 0) (fun _ _ => Iff.rfl) (anti (hp 0) hn) cr cb tr tb cov dis x
  have ex := (lt_or_gt_of_ne nij).elim (fun h => aux i j h hj bi bj) (fun h => aux j i h hi bj bi)
  obtain ⟨t,v,x,u,w,xs,a,b,c,h⟩ := ex
  exact ⟨R,B,t,v,x,u,w,π 0,xs,a,b,c,h⟩
end HamDecomp


end

section

namespace HamDecomp.Strip
open SimpleGraph Equiv
namespace PairAux
variable {V : Type} {m : ℕ} [NeZero m]

lemma fin_prop_3 :
    (∀ i : Fin 3, i ≠ i+1) ∧ (∀ i : Fin 3, i+1 ≠ i-1) ∧
    (∀ i j : Fin 3, (cycleGraph 3).Adj i j ↔ j = i+1 ∨ i = j+1) := by decide

lemma fin_prop_4 :
    (∀ i : Fin 4, i ≠ i+1) ∧ (∀ i : Fin 4, i+1 ≠ i-1) ∧
    (∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔ j = i+1 ∨ i = j+1) := by decide
lemma fin_prop (hm : m = 3 ∨ m = 4) :
    (∀ i : Fin m, i ≠ i+1) ∧ (∀ i : Fin m, i+1 ≠ i-1) ∧
    (∀ i j : Fin m, (cycleGraph m).Adj i j ↔ j = i+1 ∨ i = j+1) := by
  rcases hm with rfl|rfl
  · exact fin_prop_3
  · exact fin_prop_4

lemma fin_rev (hm : m = 3 ∨ m = 4) (i j : Fin m) (e : j=i+1) : i ≠ j+1 := by
  intro h
  exact (fin_prop hm).2.1 i (e.symm.trans ((eq_sub_iff_add_eq).mpr h.symm))

lemma deg_two_iff [Fintype V] (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)] :
    Two G ↔ ∀ x, G.degree x = 2 := by
  classical
  constructor
  · intro h x
    obtain ⟨y,z,yz,he⟩ := h x
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_eq_two.mpr ⟨y,z,yz,?_⟩
    ext w
    simp [he]
  · intro h x
    have e := h x
    rw [← card_neighborFinset_eq_degree] at e
    obtain ⟨y,z,yz,he⟩ := Finset.card_eq_two.mp e
    refine ⟨y,z,yz,fun w => ?_⟩
    rw [← G.mem_neighborFinset,he]
    simp

lemma deg_add [Fintype V] (G R B : SimpleGraph V)
    [∀ x, Fintype (G.neighborSet x)] [∀ x, Fintype (R.neighborSet x)] [∀ x, Fintype (B.neighborSet x)]
    (hc : ∀ x y, G.Adj x y ↔ R.Adj x y ∨ B.Adj x y)
    (hd : ∀ x y, R.Adj x y → ¬ B.Adj x y) (x : V) :
    G.degree x = R.degree x + B.degree x := by
  classical
  have e : G.neighborFinset x = R.neighborFinset x ∪ B.neighborFinset x := by
    ext y
    simp [hc]
  have d : Disjoint (R.neighborFinset x) (B.neighborFinset x) := by
    rw [Finset.disjoint_left]
    simp only [mem_neighborFinset]
    exact hd x
  rw [← card_neighborFinset_eq_degree,e,Finset.card_union_of_disjoint d,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]

def Part (g p q t : Prop) :=
  (g ↔ p ∨ q ∨ t) ∧ (p → ¬ q) ∧ (p → ¬ t) ∧ (q → ¬ t)

lemma rem_two [Fintype V] {G R B : SimpleGraph V}
    (hm : m = 3 ∨ m = 4) (tr : Two R) (tb : Two B)
    (cover : ∀ x y, G.Adj x y ↔ R.Adj x y ∨ B.Adj x y)
    (dis : ∀ x y, R.Adj x y → ¬ B.Adj x y)
    {P Q T : SimpleGraph (Fin m × V)} (tp : Two P) (tq : Two Q)
    (h : ∀ x y, Part ((boxProd (cycleGraph m) G).Adj x y) (P.Adj x y) (Q.Adj x y) (T.Adj x y)) :
    Two T := by
  classical
  have tc : Two (cycleGraph m) := by
    intro i
    refine ⟨i+1,i-1,(fin_prop hm).2.1 i,?_⟩
    intro j
    rw [(fin_prop hm).2.2,eq_sub_iff_add_eq,eq_comm (a:=i)]
  let L := boxProd (cycleGraph m) G
  apply (deg_two_iff T).mpr
  intro x
  have ha := deg_add G R B cover dis x.2
  have hb := deg_add L P (Q ⊔ T) (fun a b => (h a b).1) (fun a b hp e =>
    e.elim ((h a b).2.1 hp) ((h a b).2.2.1 hp)) x
  have hz := deg_add (Q ⊔ T) Q T (fun _ _ => Iff.rfl) (fun a b => (h a b).2.2.2) x
  have hl : L.degree x = 6 := by
    unfold L
    rw [degree_boxProd,ha,(deg_two_iff R).mp tr,
      (deg_two_iff B).mp tb,(deg_two_iff _).mp tc]
  rw [hl,(deg_two_iff P).mp tp,hz,(deg_two_iff Q).mp tq] at hb
  omega

lemma flags {I : Type} (p : I → Prop) (a b c d : I) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (l r z w : Bool)
    (balance : z.toNat + w.toNat = l.toNat + r.toNat)
    (h : ∀ y, p y ↔ ((y=a ∧ l=false) ∨ (y=b ∧ r=false)) ∨ ((y=c ∧ z=true) ∨ (y=d ∧ w=true))) :
    ∃ i j, i ≠ j ∧ ∀ y, p y ↔ y = i ∨ y = j := by
  cases l <;> cases r <;> cases z <;> cases w <;> simp_all
  all_goals first
  | exact ⟨a,b,ab,fun _ => Iff.rfl⟩
  | exact ⟨a,c,ac,fun _ => Iff.rfl⟩
  | exact ⟨a,d,ad,fun _ => Iff.rfl⟩
  | exact ⟨b,c,bc,fun _ => Iff.rfl⟩
  | exact ⟨b,d,bd,fun _ => Iff.rfl⟩
  | exact ⟨c,d,cd,fun _ => Iff.rfl⟩

def edge (ρ : Perm V) (g : V → Tile) (v x u : V) (white : Bool)
    (a b : Fin m × V) :=
  (a.1 = b.1 ∧ ((b.2 = ρ a.2 ∧ (g a.2).r.testBit a.1.val = white) ∨
      (a.2 = ρ b.2 ∧ (g b.2).r.testBit a.1.val = white) ∨
      (white = true ∧ BVLink m v x u a.1.val a.2 b.2))) ∨
    (a.2 = b.2 ∧ ((b.1 = a.1+1 ∧ (g a.2).vert m white a.1.val = true) ∨
      (a.1 = b.1+1 ∧ (g a.2).vert m white b.1.val = true)))

def graph (ρ : Perm V) (g : V → Tile) (v x u : V) (white : Bool)
    (hm : m = 3 ∨ m = 4) (hρ : ∀ y, y ≠ ρ (ρ y)) (vx : v ≠ x) (xu : x ≠ u) :
    SimpleGraph (Fin m × V) where
  Adj := edge ρ g v x u white
  symm := by
    constructor
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [edge,BVLink]
    rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · left
      refine ⟨rfl,?_⟩
      rcases h with h|h|⟨hw,h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hw,by grind only⟩)
    · right
      exact ⟨rfl,h.symm⟩
  loopless := by
    constructor
    rintro ⟨i,a⟩
    have ne : a ≠ ρ a := by intro e; exact hρ a (e.trans (congrArg ρ e))
    have ni := (fin_prop hm).1 i
    simp only [edge,BVLink]
    grind only

variable [DecidableEq V] {G R B : SimpleGraph V} {t v x u w : V}
  {ρ : Perm V} {xs : List V} {a b c : ℕ} {g : V → Tile} {P Q T : SimpleGraph (Fin m × V)}

lemma two_false (hc : Cylinder G R B t v x u w ρ xs a b c)
    (hm : m = 3 ∨ m = 4) (h : Assign t v x u ρ m g) (rule : Rule ρ g v x u false P) :
    Two P := by
  rintro ⟨i,y⟩
  let z := ρ.symm y
  have hl : (g z).r=(g y).l := by simpa [z] using h.link (ρ.symm y)
  have nz : y ≠ z := by
    intro e
    have n : ρ y=y := ρ.eq_symm_apply.mp e
    exact hc.anti y (by rw [n,n])
  have nz' : z ≠ ρ y := fun e => hc.anti y (ρ.symm_apply_eq.mp e)
  have ni := (fin_prop hm).1 i
  have np : i ≠ i-1 := fun e => ni ((eq_sub_iff_add_eq.mp e).symm)
  have nm := (fin_prop hm).2.1 i
  refine flags _ (i,z) (i,ρ y) (i+1,y) (i-1,y) (by simp [nz']) (by simp [ni])
    (by simp [np]) (by simp [ni]) (by simp [np]) (by simp [nm])
    ((g y).l.testBit i.val) ((g y).r.testBit i.val) ((g y).z.testBit i.val)
    ((g y).z.testBit (i-1).val) (((h.legal y).2 i).2) ?_
  rintro ⟨j,r⟩
  rw [rule i j y r]
  have e : y=ρ r ↔ r=z := by rw [eq_comm]; exact ρ.eq_symm_apply.symm
  have e2 : i=j+1 ↔ j=i-1 := by rw [eq_sub_iff_add_eq,eq_comm (a:=i)]
  simp only [Tile.vert,Bool.false_eq_true,ite_false,Prod.mk.injEq]
  grind only

lemma vertical (h : Assign t v x u ρ m g) (y : V) (i : Fin m) :
    Part True ((g y).vert m false i.val=true) (BV m (tags t v x u y) i.val)
      ((g y).vert m true i.val=true) := by
  have ho := ((h.legal y).2 i).1
  rw [← h.tag y, ← bv_true]
  simp only [Tile.vert,Part]
  grind only

lemma horizontal_aux (ga ra ba d e f : Prop) (l r : Bool) (h : ga ↔ ra ∨ ba)
    (h₁ : ra → ¬ ba) (h₂ : ra ↔ d ∨ e) (h₃ : d → ¬ e) (h₄ : f → ba) :
    Part ga ((d ∧ l = false) ∨ (e ∧ r = false)) (ba ∧ ¬ f)
      ((d ∧ l = true) ∨ (e ∧ r = true) ∨ f) := by
  unfold Part
  cases l <;> cases r <;> grind only

omit [NeZero m] in
lemma horizontal (hc : Cylinder G R B t v x u w ρ xs a b c)
    (g : V → Tile) (i : Fin m) (y z : V) :
    Part (G.Adj y z)
      ((z = ρ y ∧ (g y).r.testBit i.val = false) ∨ (y = ρ z ∧ (g z).r.testBit i.val = false))
      (B.Adj y z ∧ ¬ BVLink m v x u i.val y z)
      ((z = ρ y ∧ (g y).r.testBit i.val = true) ∨
        (y = ρ z ∧ (g z).r.testBit i.val = true) ∨ BVLink m v x u i.val y z) := by
  refine horizontal_aux _ _ _ _ _ _ _ _ (hc.cover y z) (hc.dis y z) (hc.adj y z) ?_ ?_
  · rintro rfl
    exact hc.anti y
  · have hx := hc.vx
    have hy := hc.xu
    have hz := hx.symm
    have hw := hy.symm
    unfold BVLink
    grind only

lemma part (hc : Cylinder G R B t v x u w ρ xs a b c)
    (hm : m = 3 ∨ m = 4) (h : Assign t v x u ρ m g) (hb : Blue B v t x u Q)
    (hp : Rule ρ g v x u false P) (ht : Rule ρ g v x u true T) :
    ∀ y z, Part ((boxProd (cycleGraph m) G).Adj y z) (P.Adj y z) (Q.Adj y z) (T.Adj y z) := by
  rintro ⟨i,y⟩ ⟨j,z⟩
  rw [boxProd_adj,hp,hb.rule,ht]
  simp only [(fin_prop hm).2.2]
  by_cases ij : i = j
  · subst j
    have ni := (fin_prop hm).1 i
    simpa only [ni,and_true,Bool.false_eq_true,false_and,true_and,and_false,or_false,false_or] using
      horizontal hc g i y z
  by_cases yz : y = z
  · subst z
    by_cases ij' : j = i+1
    · have hn := fin_rev hm i j ij'
      simpa only [ij,eq_true ij',hn,false_and,true_and,and_false,or_false,false_or,or_true,true_or] using
        vertical h y i
    by_cases ji' : i = j+1
    · simpa only [ij,ij',eq_true ji',false_and,true_and,and_false,or_false,false_or,or_true,true_or] using
        vertical h y j
    simp [ij,ij',ji',Part]
  simp [ij,yz,Part]

end PairAux

open PairAux

theorem pair_exists {V : Type} [Fintype V] [DecidableEq V] {G R B : SimpleGraph V} {t v x u w : V}
    {ρ : Equiv.Perm V} {xs : List V} {a b c : ℕ} {m : ℕ} [NeZero m]
    {g : V → Tile} {Q : SimpleGraph (Fin m × V)}
    (hc : Cylinder G R B t v x u w ρ xs a b c) (hm : m = 3 ∨ m = 4)
    (h : Assign t v x u ρ m g) (hb : Blue B v t x u Q) : Pair G ρ g t v x u Q := by
  let P := graph ρ g v x u false hm hc.anti hc.vx.ne hc.xu.ne
  let T := graph ρ g v x u true hm hc.anti hc.vx.ne hc.xu.ne
  have hp : Rule ρ g v x u false P := fun _ _ _ _ => Iff.rfl
  have ht : Rule ρ g v x u true T := fun _ _ _ _ => Iff.rfl
  have parts := part hc hm h hb hp ht
  have tp := two_false hc hm h hp
  have tt := rem_two hm hc.tr hc.tb hc.cover hc.dis tp hb.two parts
  refine ⟨P,T,hp,ht,tp,tt,fun y z => (parts y z).1,fun y z => (parts y z).2.1,
    fun y z => (parts y z).2.2.1,fun y z => (parts y z).2.2.2,?_⟩
  have h10 : (0:Fin m) ≠ 1+1 := fin_rev hm 0 1 (zero_add _).symm
  have hn := (fin_prop hm).1 0
  rw [zero_add] at hn
  have he := hc.pos
  simp at he
  constructor
  · intro y
    rw [hp]
    have hz := (h.legal y).1
    simp only [hn,h10,zero_add,Fin.val_zero,Tile.vert,Bool.false_eq_true,ite_false,
      false_and,true_and,or_false,false_or,hz,h.tag,tags]
    split_ifs <;> grind only
  · intro y
    rw [hb.rule]
    have hl : 0 + 1 < m := by omega
    simp only [hn,h10,zero_add,Fin.val_zero,BV,hl,false_and,true_and,or_false,false_or,tags]
    split_ifs <;> grind only
end HamDecomp.Strip

end
