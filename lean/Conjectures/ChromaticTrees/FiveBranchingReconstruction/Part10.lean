import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part09

/- Plot -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Plot

variable {S : Type} [AddCommGroup S] (f : ℕ → ℕ → S)

def alter (p : Point) := f (p.1-1) (p.2-1)

def read (n m : ℕ) (u : Cut) : S :=
  alter f (up u) + alter f (up (Grid.rev n m u)) -
    (alter f (dn u) + alter f (dn (Grid.rev n m u)))

lemma collect (n m : ℕ) (T : Multiset Cut) :
    (T.map (read f n m)).sum =
    ((both up n m T).map (alter f)).sum - ((both dn n m T).map (alter f)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp [both]
  | cons e T ih =>
    unfold both at ih ⊢
    simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [ih,read]
    abel

theorem scatter {n m : ℕ} {T U : Multiset Cut}
    (h : ∀ d r, Grid.tally n m d r T = Grid.tally n m d r U) :
    (T.map (read f n m)).sum = (U.map (read f n m)).sum := by
  have r := congrArg (fun Z : Multiset Point => (Z.map (alter f)).sum) (ledger h)
  simp only [Multiset.map_add,Multiset.sum_add] at r
  rw [collect,collect,sub_eq_sub_iff_add_eq_add]
  exact r

def axis (N W d j : ℕ) := f d j - f (N-d) (W+1-j)

def bar (N W : ℕ) (u : Prong) : S :=
  axis f N W u.base u.w - axis f N W (u.base+u.g) (u.w+1)

def trace (N W : ℕ) (t : Multiset Prong) : S := (t.map (bar f N W)).sum

lemma bar_eq {u : Prong} (h : u.Sound x) :
    read f (x.body+x.span+1) (x.total+2) u.cut = bar f (x.body+x.span) x.total u := by
  have a : u.L.sum ≤ x.arms.sum := by
    obtain ⟨M,g⟩ := Multiset.le_iff_exists_add.mp h.inc
    rw [g,Multiset.sum_add]
    omega
  rw [Plan.arm_size] at a
  have b := h.within
  have c := h.live
  have d := h.few
  have m := h.leaves
  have w : u.base ≤ x.body + u.u := Nat.add_le_add_right a _
  unfold read bar axis alter up dn Grid.rev
  simp only [Prong.cut,m]
  rw [show x.body+x.span+1-(u.base+1+(u.g-1))+(u.g-1+1)-1 = x.body+x.span-u.base by omega,
      show x.body+x.span+1-(u.base+1+(u.g-1))-1 = x.body+x.span-(u.base+u.g) by omega,
      show u.base+1+(u.g-1+1)-1 = u.base+u.g by omega,
      show x.total+2-(u.w+1)+1-1 = x.total+1-u.w by omega,
      show x.total+2-(u.w+1)-1 = x.total+1-(u.w+1) by omega]
  simp only [Nat.add_sub_cancel]
  abel

lemma trace_eq {x : Plan} (h : x.Fits k) :
    ((cutList (x.pack k).tree).map (read f (x.body+x.span+1) (x.total+2))).sum =
    trace f (x.body+x.span) x.total (x.limbs k) := by
  rw [Plan.cutList,Multiset.map_map,trace]
  congr 1
  apply Multiset.map_congr rfl
  exact fun u g => bar_eq f (h.limbs_sound u g)

theorem invariant (t : Contest G H k l x y) :
    trace f (x.body+x.span) x.total (x.limbs k) =
    trace f (x.body+x.span) x.total (y.limbs l) := by
  obtain ⟨_,a⟩ := t.seen.left.1
  obtain ⟨_,b⟩ := t.seen.right.1
  have c := framed a
  have d := framed b
  rw [t.seen.read.2.1] at c
  have z := scatter f (tables t.seen.tree t.seen.tree' t.seen.same c d
    t.seen.left.2 t.seen.right.2)
  rw [Plan.pack_arms,Plan.arm_card t.col,← t.total,order t.seen.left,trace_eq f t.row] at z
  rw [z,t.body,t.span,t.total,trace_eq f t.col]
end Plot

end Atlas
end LeafSplit
end

/- Contacts -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


structure Knot where
  site : Site
  roads : Block

def Knot.all (u : Knot) : Block := u.site.L + u.roads
def Knot.pins (u : Knot) := u.all.map (Prod.mk u.site.w)

namespace Plan

def contacts (x : Plan) (k : Lens.Topology) : Multiset Knot :=
  match k with
  | .path =>
    ⟨x.A,x.p ::ₘ 0⟩ ::ₘ
    ⟨x.B,x.p ::ₘ x.q ::ₘ 0⟩ ::ₘ
    ⟨x.C,x.q ::ₘ x.r ::ₘ 0⟩ ::ₘ
    ⟨x.D,x.r ::ₘ x.s ::ₘ 0⟩ ::ₘ
    ⟨x.E,x.s ::ₘ 0⟩ ::ₘ 0
  | .fork =>
    ⟨x.A,x.p ::ₘ 0⟩ ::ₘ
    ⟨x.B,x.q ::ₘ 0⟩ ::ₘ
    ⟨x.C,x.p ::ₘ x.q ::ₘ x.r ::ₘ 0⟩ ::ₘ
    ⟨x.D,x.r ::ₘ x.s ::ₘ 0⟩ ::ₘ
    ⟨x.E,x.s ::ₘ 0⟩ ::ₘ 0
  | .star =>
    ⟨x.A,x.p ::ₘ 0⟩ ::ₘ
    ⟨x.B,x.q ::ₘ 0⟩ ::ₘ
    ⟨x.C,x.p ::ₘ x.q ::ₘ x.r ::ₘ x.s ::ₘ 0⟩ ::ₘ
    ⟨x.D,x.r ::ₘ 0⟩ ::ₘ
    ⟨x.E,x.s ::ₘ 0⟩ ::ₘ 0

set_option maxHeartbeats 800000 in
lemma Fits.pins (h : x.Fits k) :
    Spin.pins (x.pack k).tree 0 = ((x.contacts k).map Knot.pins).sum := by
  have a := h.fst
  have b := h.last
  have m := h.mid
  have p := Nat.sub_add_cancel x.hp
  have q := Nat.sub_add_cancel x.hq
  have r := Nat.sub_add_cancel x.hr
  have s := Nat.sub_add_cancel x.hs
  cases k with
  | path =>
    simp only [Site.m] at a b m
    have eA : x.A.L.card + 1 - 2 = x.A.w := by omega
    have eB : x.B.L.card + 2 - 2 = x.B.w := by omega
    have eC : x.C.L.card + 2 - 2 = x.C.w := by omega
    have eD : x.D.L.card + 2 - 2 = x.D.w := by omega
    have eE : x.E.L.card + 1 - 2 = x.E.w := by omega
    simp only [pack,Five.tree,Spin.pins,Spin.deg,Shape.width,contacts,Knot.pins,
      Knot.all,Multiset.map_cons, Multiset.map_zero,Multiset.map_add,Multiset.sum_cons,
      Multiset.sum_zero,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,p,q,r,s,eA,eB,eC,eD,eE,
      Multiset.cons_add,Multiset.add_cons,Multiset.zero_add,Multiset.add_zero,
      Multiset.cons_swap,Multiset.add_comm,Multiset.add_assoc,add_left_comm]
  | fork =>
    simp only [Site.m] at a b m
    have eA : x.A.L.card + 1 - 2 = x.A.w := by omega
    have eB : x.B.L.card + 1 - 2 = x.B.w := by omega
    have eC : x.C.L.card + 3 - 2 = x.C.w := by omega
    have eD : x.D.L.card + 2 - 2 = x.D.w := by omega
    have eE : x.E.L.card + 1 - 2 = x.E.w := by omega
    simp only [pack,Five.tree,Spin.pins,Spin.deg,Shape.width,contacts,Knot.pins,
      Knot.all,Multiset.map_cons, Multiset.map_zero,Multiset.map_add,Multiset.sum_cons,
      Multiset.sum_zero,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,p,q,r,s,eA,eB,eC,eD,eE,
      Multiset.cons_add,Multiset.add_cons,Multiset.zero_add,Multiset.add_zero,
      Multiset.cons_swap,Multiset.add_comm,Multiset.add_assoc,add_left_comm]
  | star =>
    simp only [Site.m] at a b m
    have eA : x.A.L.card + 1 - 2 = x.A.w := by omega
    have eB : x.B.L.card + 1 - 2 = x.B.w := by omega
    have eC : x.C.L.card + 4 - 2 = x.C.w := by omega
    have eD : x.D.L.card + 1 - 2 = x.D.w := by omega
    have eE : x.E.L.card + 1 - 2 = x.E.w := by omega
    simp only [pack,Five.tree,Spin.pins,Spin.deg,Shape.width,contacts,Knot.pins,
      Knot.all,Multiset.map_cons, Multiset.map_zero,Multiset.map_add,Multiset.sum_cons,
      Multiset.sum_zero,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,p,q,r,s,eA,eB,eC,eD,eE,
      Multiset.cons_add,Multiset.add_cons,Multiset.zero_add,Multiset.add_zero,
      Multiset.cons_swap,Multiset.add_comm,Multiset.add_assoc,add_left_comm]

end Plan

lemma Contest.pins (t : Contest G H k l x y) :
    ((x.contacts k).map Knot.pins).sum = ((y.contacts l).map Knot.pins).sum := by
  rw [← t.row.pins,← t.col.pins]
  exact t.seen.read.2.2.2

end Atlas
end LeafSplit
end

/- Rows -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


def row (w : ℕ) (L : Multiset (ℕ × ℕ)) : Block :=
  (L.filter (fun p => p.1 = w)).map Prod.snd

lemma row_plus (w : ℕ) (L M : Multiset (ℕ × ℕ)) :
    row w (L+M) = row w L + row w M := by simp [row]

lemma row_single (w i : ℕ) (T : Block) :
    row w (T.map (Prod.mk i)) = if i = w then T else 0 := by
  induction T using Multiset.induction_on with
  | empty => simp [row]
  | cons a T ih =>
    by_cases q : i = w
    · simp [row] at ih
      simp [row,q] at ih ⊢
      exact ih
    · simp [row,q] at ih ⊢

def assign {T : Type} [Zero T] (w i : ℕ) (t : T) : T := if i = w then t else 0
def selectAt (w : ℕ) (u : Knot) := assign w u.site.w u.all
def rowBag (w : ℕ) (K : Multiset Knot) := (K.map (selectAt w)).sum

lemma row_take (w : ℕ) (K : Multiset Knot) : row w (K.map Knot.pins).sum = rowBag w K := by
  induction K using Multiset.induction_on with
  | empty => simp [row,rowBag]
  | cons u K ih =>
    unfold rowBag at ih ⊢
    rw [Multiset.map_cons,Multiset.sum_cons,row_plus,ih,Multiset.map_cons,Multiset.sum_cons]
    rw [Knot.pins,row_single]; rfl

lemma Contest.rows (t : Contest G H k l x y) (w : ℕ) :
    rowBag w (x.contacts k) = rowBag w (y.contacts l) := by
  rw [← row_take,← row_take,t.pins]

lemma assigned_add {T : Type} [AddZeroClass T] (w i : ℕ) (r s : T) :
    assign w i (r+s) = assign w i r + assign w i s := by
  by_cases h : i = w <;> simp [assign,h]

lemma assign_eq {T : Type} [Zero T] (w : ℕ) (r : T) :
    assign w w r = r := ite_eq_left rfl

lemma assign_ne {T : Type} [Zero T] {w i : ℕ} (h : i ≠ w) (r : T) :
    assign w i r = 0 := ite_eq_right h

section Linear
variable {S : Type} [AddCommMonoid S]

def gather (f : ℕ → ℕ → S) (p : ℕ × ℕ) := f p.1 p.2
def atSite (f : ℕ → ℕ → S) (u : Knot) := (u.all.map (f u.site.w)).sum

lemma bySite (f : ℕ → ℕ → S) (T : Multiset Knot) :
    ((T.map Knot.pins).sum.map (gather f)).sum = (T.map (atSite f)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons u T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,ih,
      Multiset.map_cons,Multiset.sum_cons,Knot.pins,Multiset.map_map,atSite]
    rfl

lemma Contest.across (h : Contest G H k l x y) (f : ℕ → ℕ → S) :
    ((x.contacts k).map (atSite f)).sum = ((y.contacts l).map (atSite f)).sum := by
  rw [← bySite,← bySite,h.pins]

end Linear

def moment (f : ℕ → ℤ) (u : Knot) := f u.site.w * (u.all.sum : ℤ)
lemma moment_eq (f : ℕ → ℤ) (u : Knot) :
    atSite (fun w d => f w * (d:ℤ)) u = moment f u := by
  unfold atSite moment
  generalize u.all = L
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,Nat.cast_add,mul_add]

lemma Contest.moment_eq (h : Contest G H k l x y) (f : ℕ → ℤ) :
    ((x.contacts k).map (moment f)).sum = ((y.contacts l).map (moment f)).sum := by
  have g : atSite (fun w d => f w * (d:ℤ)) = moment f :=
    funext fun u => Atlas.moment_eq f u
  rw [← g,h.across]

end Atlas
end LeafSplit
end

/- Paint -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


/-- Color ratios along the arms, across the boundary of an active region,
and within a region. The second coordinate stores the nonconstant part only. -/
structure Paint (R : Type) where
  r : R
  t : R
  ray : ℕ → R
  boundary : ℕ → R
  localEdge : ℕ → R

namespace Paint

variable (p : Paint R)

def dye (L : Block) := (L.map p.ray).prod
def solo (w : ℕ) (L : Block) : R × R := (-p.t^w * p.dye L, 0)
def ink (v : Site) := p.solo v.w v.L

def combine (i : ℕ) (a b : R × R) : R × R :=
  (a.1 * (p.localEdge i * b.1 + p.boundary i * (1+p.r*b.2)),
    a.2 + (1+p.r*a.2) * (p.boundary i * b.1 + b.2))

def mix : Shape → ℕ → R × R
  | .fan L, k => p.solo (L.card+k-2) L
  | .link a b j, k => p.combine (j+1) (mix a (k+1)) (mix b 1)

def out (a : R × R) := a.1+a.2

def frame (x : Plan) (k : Lens.Topology) : R × R :=
  match k with
  | .path => p.combine x.r (p.combine x.q (p.ink x.C)
      (p.combine x.p (p.ink x.B) (p.ink x.A))) (p.combine x.s (p.ink x.D) (p.ink x.E))
  | .fork => p.combine x.q (p.combine x.p (p.combine x.r (p.ink x.C)
      (p.combine x.s (p.ink x.D) (p.ink x.E))) (p.ink x.A)) (p.ink x.B)
  | .star => p.combine x.s (p.combine x.r (p.combine x.q
      (p.combine x.p (p.ink x.C) (p.ink x.A)) (p.ink x.B)) (p.ink x.D)) (p.ink x.E)

def eval (x : Plan) (k : Lens.Topology) := out (p.frame x k)

lemma raw (h : x.Fits k) : p.mix (x.pack k).tree 0 = p.frame x k := by
  have u := Nat.sub_add_cancel x.hp
  have v := Nat.sub_add_cancel x.hq
  have w := Nat.sub_add_cancel x.hr
  have z := Nat.sub_add_cancel x.hs
  have f := h.fst
  have g := h.last
  have m := h.mid
  unfold Site.m at f g
  have a : x.A.L.card+1-2 = x.A.w := by omega
  have e : x.E.L.card+1-2 = x.E.w := by omega
  cases k with
  | path =>
    simp only [Site.m] at m
    have b : x.B.L.card+2-2 = x.B.w := by omega
    have c : x.C.L.card+2-2 = x.C.w := by omega
    have d : x.D.L.card+2-2 = x.D.w := by omega
    simp only [Plan.pack,Five.tree,mix,frame,ink,Nat.reduceAdd,a,b,c,d,e,u,v,w,z]
  | fork =>
    simp only [Site.m] at m
    have b : x.B.L.card+1-2 = x.B.w := by omega
    have c : x.C.L.card+3-2 = x.C.w := by omega
    have d : x.D.L.card+2-2 = x.D.w := by omega
    simp only [Plan.pack,Five.tree,mix,frame,ink,Nat.reduceAdd,a,b,c,d,e,u,v,w,z]
  | star =>
    simp only [Site.m] at m
    have b : x.B.L.card+1-2 = x.B.w := by omega
    have c : x.C.L.card+4-2 = x.C.w := by omega
    have d : x.D.L.card+1-2 = x.D.w := by omega
    simp only [Plan.pack,Five.tree,mix,frame,ink,Nat.reduceAdd,a,b,c,d,e,u,v,w,z]

variable {T : Type} [CommRing T] (f : R →+* T)

def map : Paint T :=
  ⟨f p.r,f p.t,fun i => f (p.ray i),fun i => f (p.boundary i),fun i => f (p.localEdge i)⟩

lemma map_ink (x : Site) : Spin.twice f (p.ink x) = (p.map f).ink x := by
  rw [ink,solo,Spin.twice_pair,ink,solo,dye,dye,map_mul,map_neg,map_pow,
    map_multiset_prod,Multiset.map_map,map_zero]
  rfl

lemma map_combine (i : ℕ) (a b : R × R) :
    Spin.twice f (p.combine i a b) =
      (p.map f).combine i (Spin.twice f a) (Spin.twice f b) := by
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  simp only [combine,Spin.twice_pair,map,map_mul,map_one,map_add]

lemma map_frame (x : Plan) (k : Lens.Topology) :
    Spin.twice f (p.frame x k) = (p.map f).frame x k := by
  cases k <;> simp only [frame,map_combine,map_ink]

lemma map_eval (x : Plan) (k : Lens.Topology) :
    f (p.eval x k) = (p.map f).eval x k := by
  rw [eval,eval,← map_frame,out,out,map_add]
  rfl

end Paint

end Atlas
end LeafSplit
end

/- Coat -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Paint

structure Law (p : Paint R) (c u : R) : Prop where
  hr : p.r ≠ 0
  ht : p.t ≠ 0
  hn : p.r ≠ p.t
  hi : p.r ≠ 1
  hc : c*(p.r-p.t) = 1-p.t
  hu : u ≠ 1
  ha : u ≠ p.r*c
  hb : u ≠ c
  ray_ne : ∀ i : ℕ, 0 < i → 1-p.r*c*u^i ≠ 0
  gap_ne : ∀ i : ℕ, 0 < i → 1-p.r*u^i ≠ 0
  leaf : ∀ i : ℕ, 0 < i → (1-p.r*c*u^i)*p.ray i = 1-c*u^i
  edge : ∀ i : ℕ, 0 < i → (1-p.r*u^i)*p.boundary i = 1-u^i
  core : ∀ i : ℕ, 0 < i → (1-p.r*u^i)*p.localEdge i = p.r-u^i

variable {p : Paint R} {c u : R}

/-- Store the common scalar for the term with no selected vertices. -/
def base (p : Paint R) (c u : R) (a : Shape) :=
  Spin.cuts (p.r*c) u (Spin.tips a) * Spin.cuts p.r u (Spin.gaps a)

def realize (p : Paint R) (a : R × R) : R × R := (p.r*a.1,1+p.r*a.2)

lemma base_link (a b : Shape) (j : ℕ) :
    p.base c u (.link a b j) =
      p.base c u a * p.base c u b * (1-p.r*u^(j+1)) := by
  simp only [base,Spin.tips,Spin.gaps,Spin.cuts,Multiset.map_add,Multiset.map_cons,
    Multiset.prod_cons,Multiset.prod_add]
  ac_rfl

lemma Law.base_ne [IsDomain R] (h : p.Law c u) {a : Shape} (f : Draw G A v a) :
    p.base c u a ≠ 0 := by
  have q := Spin.valid f
  have z {b : R} (w : ∀ i : ℕ, 0 < i → 1-b*u^i ≠ 0)
      {L : Block} (d : TwigTree.good L) : Spin.cuts b u L ≠ 0 := by
    induction L using Multiset.induction_on with
    | empty => simp [Spin.cuts]
    | cons i L ih =>
      have y := ih (fun k s => d k (Multiset.mem_cons_of_mem s))
      rw [Spin.cuts,Multiset.map_cons,Multiset.prod_cons]
      exact mul_ne_zero (w i (d i (by simp))) y
  exact mul_ne_zero (z h.ray_ne q.1) (z h.gap_ne q.2)

lemma Law.spray (h : p.Law c u) {L : Block} (s : TwigTree.good L) :
    (L.map (Spin.ray p.r c u)).prod =
      Spin.diag (Spin.cuts (p.r*c) u L) * (p.dye L,1) := by
  induction L using Multiset.induction_on with
  | empty => simp [Spin.cuts,dye,Spin.diag]; rfl
  | cons i L ih =>
    have a := ih (fun k y => s k (Multiset.mem_cons_of_mem y))
    have b := h.leaf i (s i (by simp))
    rw [Multiset.map_cons,Multiset.prod_cons,a]
    ext <;> simp only [Spin.diag,Spin.cuts,dye,Prod.fst_mul,Prod.snd_mul,
      Multiset.map_cons,Multiset.prod_cons,Spin.ray]
    · rw [← b]; ring
    · ring

variable {K : Type} [Field K] {z : Paint K} {d q : K}

lemma Law.merge (h : z.Law d q) (a b : K × K) (j : ℕ) (hj : 0 < j) :
    z.realize a * Spin.gate z.r z.r⁻¹ (q^j) (z.realize b) =
      Spin.diag (1-z.r*q^j) * z.realize (z.combine j a b) := by
  have e := h.edge j hj
  have y := h.core j hj
  have i := inv_mul_cancel₀ h.hr
  ext <;> simp only [Spin.gate,Spin.diag,realize,combine,Prod.fst_mul,Prod.snd_mul]
  · linear_combination -z.r * a.1 * b.1 * q^j * i -
      z.r*a.1*(1+z.r*b.2) * e - z.r*a.1*b.1 * y
  · linear_combination -z.r*(1+z.r*a.2)*b.1 * e

lemma Law.bridge (h : z.Law d q) {a : Shape} (f : Draw G A v a) (m : ℕ) :
    Spin.norm z.r z.r⁻¹ z.t d q a m =
      Spin.diag (z.base d q a) * z.realize (z.mix a m) := by
  induction f generalizing m with
  | fan s =>
    rw [Spin.norm,h.spray s.pos]
    ext <;> simp only [base,Spin.tips,Spin.gaps,Spin.cuts,Spin.diag,realize,mix,solo,
      Prod.fst_mul,Prod.snd_mul,Multiset.map_zero,Multiset.prod_zero] <;> ring
  | link _ _ _ _ ih ig =>
    rw [Spin.norm,ih,ig,Spin.gate_diag,mul_mul_mul_comm,h.merge _ _ _ (Nat.succ_pos _),
      mix,base_link,Spin.diag_mul,Spin.diag_mul]
    simp only [mul_assoc,Nat.succ_eq_add_one]

lemma Law.scale (h : z.Law d q) {a : Shape} (f : Draw G A v a) :
    Spin.sum z.r z.r⁻¹ z.t d q a =
      z.base d q a * (1+z.r*out (z.mix a 0)) := by
  rw [Spin.sum,h.bridge f]
  simp only [Spin.diag,realize,Prod.fst_mul,Prod.snd_mul,out]
  ring

end Paint


end Atlas
end LeafSplit
end

/- Pigment -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Paint
variable {p : Paint R} {c u : R}

lemma Law.resize {T : Type} [CommRing T] (h : p.Law c u) (f : R →+* T)
    (i : Function.Injective f) : (p.map f).Law (f c) (f u) := by
  have f0 {x : R} (a : x ≠ 0) : f x ≠ 0 := by rw [← map_zero f]; exact i.ne a
  have f1 {x : R} (a : x ≠ 1) : f x ≠ 1 := by rw [← map_one f]; exact i.ne a
  refine ⟨f0 h.hr,f0 h.ht,i.ne h.hn,f1 h.hi,?_,f1 h.hu,?_,i.ne h.hb,?_,?_,?_,?_,?_⟩
  · simpa only [map,map_sub,map_mul,map_one] using congrArg f h.hc
  · simpa only [map,map_mul] using i.ne h.ha
  · intro j hj
    simpa only [map,map_sub,map_mul,map_one,map_pow] using f0 (h.ray_ne j hj)
  · intro j hj
    simpa only [map,map_sub,map_mul,map_one,map_pow] using f0 (h.gap_ne j hj)
  · intro j hj
    simpa only [map,map_sub,map_mul,map_one,map_pow] using congrArg f (h.leaf j hj)
  · intro j hj
    simpa only [map,map_sub,map_mul,map_one,map_pow] using congrArg f (h.edge j hj)
  · intro j hj
    simpa only [map,map_sub,map_mul,map_one,map_pow] using congrArg f (h.core j hj)

lemma field_eval {K : Type} [Field K] {z : Paint K} {d q : K}
    (t : Contest G H k l x y) (h : z.Law d q) : z.eval x k = z.eval y l := by
  have g := t.seen.read
  obtain ⟨_,f⟩ := t.seen.left.1
  obtain ⟨_,f'⟩ := t.seen.right.1
  have a := g.1.2 K _ _ _ _ h.hr h.ht h.hn h.hi
    ((eq_div_iff (sub_ne_zero.mpr h.hn)).mpr h.hc) h.hu h.ha h.hb
  have b : z.base d q (x.pack k).tree = z.base d q (y.pack l).tree := by
    rw [base,base,g.2.1,g.2.2.1]
  rw [h.scale f,h.scale f',← b,z.raw t.row,z.raw t.col] at a
  exact mul_left_cancel₀ h.hr (add_left_cancel (mul_left_cancel₀ (h.base_ne f) a))

end Paint

theorem Contest.paint [IsDomain R] {p : Paint R} {c u : R}
    (t : Contest G H k l x y) (h : p.Law c u) : p.eval x k = p.eval y l := by
  let f := algebraMap R (FractionRing R)
  have i : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply i
  rw [Paint.map_eval,Paint.map_eval]
  exact Paint.field_eval t (h.resize f i)


end Atlas
end LeafSplit
end

/- Bath -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]


namespace Paint

def bath [Inv R] (r t c u : R) : Paint R :=
  ⟨r,t,fun i => (1-r*c*u^i)⁻¹ * (1-c*u^i),fun i => (1-r*u^i)⁻¹ * (1-u^i),
    fun i => (1-r*u^i)⁻¹ * (r-u^i)⟩

lemma constant (r t c u : K⟦X⟧) :
    (bath r t c u).map constantCoeff =
      bath (constantCoeff r) (constantCoeff t) (constantCoeff c) (constantCoeff u) := by
  simp only [map,bath,map_mul,map_sub,map_pow,map_one,constantCoeff_inv]

lemma pool (r t c u : K⟦X⟧) (hr : r ≠ 0) (ht : t ≠ 0) (hn : r ≠ t)
    (hi : r ≠ 1) (hc : c*(r-t) = 1-t)
    (hu : constantCoeff u ≠ 1) (ha : constantCoeff u ≠ constantCoeff r * constantCoeff c)
    (hb : constantCoeff u ≠ constantCoeff c)
    (hy : ∀ j : ℕ, 0 < j → 1-constantCoeff r*constantCoeff c*constantCoeff u^j ≠ 0)
    (hf : ∀ j : ℕ, 0 < j → 1-constantCoeff r*constantCoeff u^j ≠ 0) :
    (bath r t c u).Law c u := by
  have y (j : ℕ) (hj : 0 < j) : (1-r*c*u^j)*(1-r*c*u^j)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simpa only [map_sub,map_one,map_mul,map_pow] using hy j hj)
  have f (j : ℕ) (hj : 0 < j) : (1-r*u^j)*(1-r*u^j)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simpa only [map_sub,map_one,map_mul,map_pow] using hf j hj)
  refine ⟨hr,ht,hn,hi,hc,?_,?_,?_,fun j hj => left_ne_zero_of_mul_eq_one (y j hj),
    fun j hj => left_ne_zero_of_mul_eq_one (f j hj),?_,?_,?_⟩
  · intro e
    exact hu (by rw [e,map_one])
  · intro e
    exact ha (by rw [e,map_mul]; rfl)
  · intro e
    exact hb (by rw [e])
  · intro j hj
    simp only [bath,← mul_assoc (1-r*c*u^j),y j hj,one_mul]
  · intro j hj
    simp only [bath,← mul_assoc (1-r*u^j),f j hj,one_mul]
  · intro j hj
    simp only [bath,← mul_assoc (1-r*u^j),f j hj,one_mul]

variable {c u : K}

def connected (c u : K) : Paint K :=
  ⟨0,(1-c)⁻¹,fun i => 1-c*u^i,fun i => 1-u^i,fun i => -u^i⟩

lemma atBlack (g : Contest G H k l x y) (hc : c ≠ 1) (hu : u ≠ 1)
    (hz : u ≠ 0) (hb : u ≠ c) :
    (connected c u).eval x k = (connected c u).eval y l := by
  let t : K⟦X⟧ := C (1-c)⁻¹ * (1-X*C c)
  have tt : constantCoeff t = (1-c)⁻¹ := by simp [t]
  have d := sub_ne_zero.mpr (Ne.symm hc)
  have e : (1-c)⁻¹ ≠ 0 := inv_ne_zero d
  have ht : t ≠ 0 := fun a => e (by rw [← tt,a,map_zero])
  have hx : (X : K⟦X⟧) ≠ 1 := by
    intro a
    have b := congrArg constantCoeff a
    simp at b
  have hn : X ≠ t := fun a => e (by rw [← tt,← a,constantCoeff_X])
  have hq : C c * (X-t) = 1-t := by
    have b : (1-C c)*C (1-c)⁻¹ = (1 : K⟦X⟧) := by
      rw [← map_one C,← map_sub,← map_mul,mul_inv_cancel₀ d]
    unfold t
    linear_combination (1-X*C c) * b
  have s := g.paint (pool X t (C c) (C u) X_ne_zero ht hn hx hq
    (by simpa only [constantCoeff_C] using hu)
    (by simpa only [constantCoeff_C,constantCoeff_X,zero_mul] using hz)
    (by simpa only [constantCoeff_C] using hb) (by simp) (by simp))
  have h := congrArg constantCoeff s
  rw [map_eval,map_eval,constant,tt,constantCoeff_X,constantCoeff_C,constantCoeff_C] at h
  simpa only [bath,zero_mul,sub_zero,inv_one,one_mul,zero_sub,connected] using h

end Paint


end Atlas
end LeafSplit
end

/- Omit -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]


/-- A connected set at a node is incident to the root or lies below it.
The third coordinate records omission of the whole subtree. -/
structure Patch (R : Type) where
  top : R
  low : R
  skip : R

namespace Patch
variable (a b : Patch R) (d : R)

def unit (r : R) : Patch R := ⟨1,0,r⟩

def bind : Patch R :=
  ⟨a.top * (b.top + (d-1)*b.skip),
    a.low*d*b.skip + a.skip*((d-1)*b.top + d*b.low),a.skip*b.skip*d⟩

def total := a.top+a.low

variable (v : Site → R) (w : ℕ → R)
def recipe (x : Plan) (k : Lens.Topology) : Patch R :=
  let A := unit (v x.A)
  let B := unit (v x.B)
  let C := unit (v x.C)
  let D := unit (v x.D)
  let E := unit (v x.E)
  match k with
  | .path => (C.bind (B.bind A (w x.p)) (w x.q)).bind (D.bind E (w x.s)) (w x.r)
  | .fork => ((C.bind (D.bind E (w x.s)) (w x.r)).bind A (w x.p)).bind B (w x.q)
  | .star => (((C.bind A (w x.p)).bind B (w x.q)).bind D (w x.r)).bind E (w x.s)

lemma omit_all (x : Plan) (k : Lens.Topology) :
    (recipe v w x k).skip =
      (v x.A*v x.B*v x.C*v x.D*v x.E) * (w x.p*w x.q*w x.r*w x.s) := by
  cases k <;> simp only [recipe,bind,unit] <;> ac_rfl

variable {a b d} {c u : K}
def Matches (a : Patch K) (z : K × K) : Prop :=
  a.top = -z.1*a.skip ∧ a.low = -z.2*a.skip

lemma join {a b : Patch K} {z s : K × K} {j : ℕ} {d : K}
    (h : Matches a z) (g : Matches b s) (e : d*u^j = 1) :
    Matches (a.bind b d) ((Paint.connected c u).combine j z s) := by
  simp only [Matches,bind,Paint.combine,Paint.connected,zero_mul,add_zero,h.1,h.2,g.1,g.2]
  constructor
  · linear_combination -z.1 * a.skip * b.skip * (1+s.1) * e
  · linear_combination -s.1 * b.skip * a.skip * e

lemma singleton (s : Site) {b : K}
    (e : (1-c)⁻¹ ^ s.w * Spin.cuts c u s.L * b = 1) :
    Matches (unit b) ((Paint.connected c u).ink s) := by
  simp only [Matches,unit,Paint.ink,Paint.solo,Paint.dye,Paint.connected,neg_mul,neg_neg,
    neg_zero,zero_mul,and_true]
  exact e.symm

lemma link (x : Plan) (k : Lens.Topology) {v : Site → K} {w : ℕ → K}
    (h : ∀ s : Site, (1-c)⁻¹ ^ s.w * Spin.cuts c u s.L * v s = 1)
    (e : ∀ j : ℕ, w j*u^j = 1) :
    Matches (recipe v w x k) ((Paint.connected c u).frame x k) := by
  cases k <;> simp only [recipe,Paint.frame]
  all_goals
    repeat' first | exact singleton _ (h _) | refine join ?_ ?_ (e _)

lemma cuts_add (c u : R) (L M : Block) :
    Spin.cuts c u (L+M) = Spin.cuts c u L * Spin.cuts c u M := by
  simp only [Spin.cuts,Multiset.map_add,Multiset.prod_add]

lemma uniform (x : Plan) (k : Lens.Topology) {v : Site → K} {w : ℕ → K}
    (h : ∀ s : Site, (1-c)⁻¹ ^ s.w * Spin.cuts c u s.L * v s = 1)
    (e : ∀ j : ℕ, w j*u^j = 1) :
    (recipe v w x k).skip * ((1-c)⁻¹ ^ x.total * Spin.cuts c u x.arms * u^x.span) = 1 := by
  simp only [omit_all,Plan.total,Plan.arms,Plan.span,cuts_add,pow_add]
  calc
    _ = _ := show _ = (v x.A*((1-c)⁻¹^x.A.w * Spin.cuts c u x.A.L)) *
        (v x.B*((1-c)⁻¹^x.B.w * Spin.cuts c u x.B.L)) *
        (v x.C*((1-c)⁻¹^x.C.w * Spin.cuts c u x.C.L)) *
        (v x.D*((1-c)⁻¹^x.D.w * Spin.cuts c u x.D.L)) *
        (v x.E*((1-c)⁻¹^x.E.w * Spin.cuts c u x.E.L)) *
        ((w x.p*u^x.p)*(w x.q*u^x.q)*(w x.r*u^x.r)*(w x.s*u^x.s)) by ac_rfl
    _ = 1 := by
      have f (s : Site) : v s*((1-c)⁻¹ ^ s.w * Spin.cuts c u s.L) = 1 :=
        (mul_comm _ _).trans (h _)
      simp only [f,e,mul_one]

end Patch


end Atlas
end LeafSplit
end

/- Peel -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]


namespace Patch

variable {u c : K}

theorem identity (t : Contest G H k l x y)
    {v : Site → K} {w : ℕ → K}
    (h : ∀ s : Site, (1-c)⁻¹ ^ s.w * Spin.cuts c u s.L * v s = 1)
    (e : ∀ j : ℕ, w j*u^j = 1)
    (hc : c ≠ 1) (hu : u ≠ 1) (hz : u ≠ 0) (hb : u ≠ c) :
    (recipe v w x k).total = (recipe v w y l).total := by
  have a := uniform x k h e
  have b := uniform y l h e
  rw [t.arms,t.total,t.span] at a
  have g := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one b) (a.trans b.symm)
  have f (p : Plan) (i : Lens.Topology) :
      (recipe v w p i).total = -(Paint.connected c u).eval p i * (recipe v w p i).skip := by
    have d := link p i h e
    rw [total,d.1,d.2,Paint.eval,Paint.out,neg_add,add_mul]
  rw [f,f,g,Paint.atBlack t hc hu hz hb]

lemma map_total {S : Type} [CommRing S] (f : R →+* S)
    (v : Site → R) (w : ℕ → R) (x : Plan) (k : Lens.Topology) :
    f (recipe v w x k).total = (recipe (f ∘ v) (f ∘ w) x k).total := by
  cases k <;> simp only [total,recipe,unit,bind,map_add,map_mul,map_zero,map_one,map_sub,
    Function.comp_apply]

def disc (u : K) (L : Block) : K⟦X⟧ := Spin.cuts (1-X) (C u) L
def take (u : K) (s : Site) : K⟦X⟧ := X^s.w * (disc u s.L)⁻¹
def dist (u : K) (j : ℕ) : K⟦X⟧ := C ((u^j)⁻¹)

lemma disc_at (u : K) (L : Block) :
    constantCoeff (disc u L) = Spin.level u L := by
  rw [disc,Spin.map_cuts,map_sub,map_one,constantCoeff_X,constantCoeff_C,sub_zero]
  simp only [Spin.cuts,Spin.level,one_mul]

lemma take_eq (f : Spin.Free u) (s : Site) :
    disc u s.L * take u s = X^s.w := by
  have g : constantCoeff (disc u s.L) ≠ 0 := by
    rw [disc_at]
    exact Spin.level_ne f s.good
  rw [take,mul_left_comm,PowerSeries.mul_inv_cancel _ g,mul_one]

lemma dist_eq (z : u ≠ 0) (j : ℕ) : dist u j * (C u)^j = 1 := by
  rw [dist,← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero j z),map_one]

/-- Ordinary generating series in the total weight of the omitted vertices. -/
def drop (u : K) (x : Plan) (k : Lens.Topology) :=
  (recipe (take u) (dist u) x k).total

theorem series (t : Contest G H k l x y) (f : Spin.Free u) (z : u ≠ 0) :
    drop u x k = drop u y l := by
  let j := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  have i : Function.Injective j := IsFractionRing.injective _ _
  have xr : j X ≠ 0 := by rw [← map_zero j]; exact i.ne X_ne_zero
  have ur : j (C u) ≠ 0 := by
    rw [← map_zero j]
    exact i.ne (fun e => z (by simpa using congrArg constantCoeff e))
  have hc : j (1-X) ≠ 1 := by rw [map_sub,map_one]; intro e; exact xr (by linear_combination -e)
  have hu : j (C u) ≠ 1 := by
    rw [← map_one j]
    exact i.ne (fun e => f.one (by rw [show u = 1 by simpa using congrArg constantCoeff e,sub_self]))
  have hb : j (C u) ≠ j (1-X) := by
    intro e
    have g := congrArg constantCoeff (i e)
    simp only [constantCoeff_C,map_sub,map_one,constantCoeff_X,sub_zero] at g
    exact f.one (sub_eq_zero.mpr g.symm)
  apply i
  rw [drop,drop,map_total,map_total]
  refine identity t ?_ ?_ hc hu ur hb
  · intro s
    have a := congrArg j (take_eq f s)
    rw [disc,map_mul,Spin.map_cuts,map_pow] at a
    rw [Function.comp_apply,mul_assoc,a,map_sub,map_one,sub_sub_cancel,← mul_pow,
      inv_mul_cancel₀ xr,one_pow]
  · intro m
    simpa only [Function.comp_apply,map_mul,map_pow,map_one] using congrArg j (dist_eq z m)

end Patch


end Atlas
end LeafSplit
end

/- Fringe -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

namespace Patch
variable (u : K)


def strike (s : Site) (g : ℕ) :=
  X^s.w * ((disc u s.L)⁻¹*(dist u g-1))

def follow (s b : Site) (g h : ℕ) :=
  X^(s.w+b.w) * ((disc u s.L)⁻¹*(disc u b.L)⁻¹*dist u g*(dist u h-1))

def lead (s : Site) (g : ℕ) :=
  (Spin.level u s.L)⁻¹*((u^g)⁻¹-1)

def chase (s b : Site) (g h : ℕ) :=
  (Spin.level u s.L)⁻¹*(Spin.level u b.L)⁻¹*(u^g)⁻¹*((u^h)⁻¹-1)

lemma above {w d : ℕ} (h : w < d) (P : K⟦X⟧) :
    coeff w (X^d*P) = 0 := by rw [coeff_X_pow_mul',if_neg (not_le.mpr h)]

lemma next {w d : ℕ} (h : w ≤ d) (P : K⟦X⟧) :
    coeff w (X^d*P) = assign w d (constantCoeff P) := by
  rcases eq_or_lt_of_le h with rfl|h
  · rw [coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_constantCoeff,assign_eq]
  rw [above h,assign_ne (Ne.symm h.ne)]

lemma strike_at {w : ℕ} {s : Site} (h : w ≤ s.w) (g : ℕ) :
    coeff w (strike u s g) = assign w s.w (lead u s g) := by
  rw [strike,next h,map_mul,constantCoeff_inv,disc_at,map_sub,map_one,dist,constantCoeff_C,lead]

lemma follow_at {w : ℕ} {s b : Site} (h : w ≤ s.w+b.w) (g i : ℕ) :
    coeff w (follow u s b g i) = assign w (s.w+b.w) (chase u s b g i) := by
  rw [follow,next h]
  simp only [map_mul,constantCoeff_inv,disc_at,map_sub,map_one,dist,constantCoeff_C,chase]

end Patch


end Atlas
end LeafSplit
end

/- Trail -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

namespace Patch
variable (u : K)


set_option maxHeartbeats 1500000 in
theorem path_drop (x : Plan) :
    drop u x .path = 1 +
      strike u x.A x.p +
      strike u x.E x.s +
      follow u x.A x.B x.p x.q +
      follow u x.E x.D x.s x.r +
      X^(x.A.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*dist u x.p*dist u x.q*(dist u x.r-1)) +
      X^(x.A.w+x.B.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*(dist u x.q-1)*(dist u x.s-1)) +
      X^(x.A.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.s*(dist u x.p-1)*(dist u x.r-1)) +
      X^(x.C.w+x.D.w+x.E.w) * ((disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.r*dist u x.s*(dist u x.q-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.D.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*dist u x.p*dist u x.q*dist u x.r*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.q*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.s*(dist u x.q-1)*(dist u x.r-1)) +
      X^(x.A.w+x.C.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.r*dist u x.s*(dist u x.p-1)*(dist u x.q-1)) +
      X^(x.B.w+x.C.w+x.D.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.q*dist u x.r*dist u x.s*(dist u x.p-1)) := by
  simp only [drop,total,recipe,unit,bind,take,strike,follow,pow_add]
  ring

end Patch


end Atlas
end LeafSplit
end

/- Trident -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

namespace Patch
variable (u : K)


set_option maxHeartbeats 1500000 in
theorem fork_drop (x : Plan) :
    drop u x .fork = 1 +
      strike u x.A x.p +
      strike u x.B x.q +
      strike u x.E x.s +
      follow u x.E x.D x.s x.r +
      X^(x.A.w+x.B.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)) +
      X^(x.A.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.s-1)) +
      X^(x.B.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.q-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*dist u x.p*dist u x.q*(dist u x.r-1)) +
      X^(x.A.w+x.B.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)*(dist u x.s-1)) +
      X^(x.A.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.s*(dist u x.p-1)*(dist u x.r-1)) +
      X^(x.B.w+x.D.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.s*(dist u x.q-1)*(dist u x.r-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.D.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*dist u x.p*dist u x.q*dist u x.r*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.q*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.s*(dist u x.p-1)*(dist u x.q-1)*(dist u x.r-1)) +
      X^(x.A.w+x.C.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.r*dist u x.s*(dist u x.q-1)) +
      X^(x.B.w+x.C.w+x.D.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.q*dist u x.r*dist u x.s*(dist u x.p-1)) := by
  simp only [drop,total,recipe,unit,bind,take,strike,follow,pow_add]
  ring

end Patch


end Atlas
end LeafSplit
end

/- Spokes -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

namespace Patch
variable (u : K)


set_option maxHeartbeats 1500000 in
theorem star_drop (x : Plan) :
    drop u x .star = 1 +
      strike u x.A x.p +
      strike u x.B x.q +
      strike u x.D x.r +
      strike u x.E x.s +
      X^(x.A.w+x.B.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)) +
      X^(x.A.w+x.D.w) * ((disc u x.A.L)⁻¹*(disc u x.D.L)⁻¹*(dist u x.p-1)*(dist u x.r-1)) +
      X^(x.B.w+x.D.w) * ((disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(dist u x.q-1)*(dist u x.r-1)) +
      X^(x.A.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.s-1)) +
      X^(x.B.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.q-1)*(dist u x.s-1)) +
      X^(x.D.w+x.E.w) * ((disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.D.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)*(dist u x.r-1)) +
      X^(x.A.w+x.B.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)*(dist u x.s-1)) +
      X^(x.A.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.B.w+x.D.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.q-1)*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.D.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*dist u x.p*dist u x.q*dist u x.r*(dist u x.s-1)) +
      X^(x.A.w+x.B.w+x.C.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.q*dist u x.s*(dist u x.r-1)) +
      X^(x.A.w+x.B.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.B.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*(dist u x.p-1)*(dist u x.q-1)*(dist u x.r-1)*(dist u x.s-1)) +
      X^(x.A.w+x.C.w+x.D.w+x.E.w) * ((disc u x.A.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.p*dist u x.r*dist u x.s*(dist u x.q-1)) +
      X^(x.B.w+x.C.w+x.D.w+x.E.w) * ((disc u x.B.L)⁻¹*(disc u x.C.L)⁻¹*(disc u x.D.L)⁻¹*(disc u x.E.L)⁻¹*dist u x.q*dist u x.r*dist u x.s*(dist u x.p-1)) := by
  simp only [drop,total,recipe,unit,bind,take,strike,follow,pow_add]
  ring

end Patch


end Atlas
end LeafSplit
end
