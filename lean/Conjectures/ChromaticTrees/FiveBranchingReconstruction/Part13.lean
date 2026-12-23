import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part12

/- GleamTable -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

open TrivSqZeroExt DualNumber

/-- The two signed entries allow subtraction between matching mass patterns. -/
structure Cell where
  m : ℕ
  a : ℤ
  j : ℤ

def Cell.mix (u v : Cell) : Cell := ⟨u.m+v.m,u.a+v.a,u.j+v.j⟩
def seed (k : ℤ) : Cell := ⟨0,0,k⟩

def Piece.toCell (u : Piece) : Cell := ⟨u.m,u.a,u.j⟩
lemma Piece.toFuse (u v : Piece) :
    (u.fuse v).toCell = u.toCell.mix v.toCell := by
  simp [fuse,toCell,Cell.mix]
lemma Piece.toBlank (k : ℕ) : (blank k).toCell = seed k := by
  simp [blank,toCell,seed]

def jet (μ : ℕ → R) (u : Cell) : DualNumber R :=
  (μ u.m,(u.j:R)*μ (u.m+1)-(u.a:R)*μ 2*μ (u.m-1))

def constant (μ : ℕ → R) (j : ℕ) : DualNumber R := (μ j,0)

lemma zero_const {μ : ℕ → R} (h : μ 0 = 1) : constant μ 0 = 1 := by
  unfold constant
  rw [h]
  rfl

lemma one_const {μ : ℕ → R} (h : μ 1 = 0) : constant μ 1 = 0 := by
  unfold constant
  rw [h]
  rfl

lemma jet_value (μ : ℕ → R) (u : Piece) :
    jet μ u.toCell = Piece.value (constant μ) ε u := by
  apply TrivSqZeroExt.ext <;>
    simp only [Piece.value,fst_add,snd_add,fst_sub,snd_sub,fst_mul,DualNumber.snd_mul,
      fst_natCast,snd_natCast,fst_eps,snd_eps] <;>
    simp only [jet,Piece.toCell,constant,fst_mk,snd_mk,Int.cast_natCast] <;> ring

/-- A term in a cut expansion. The second argument to run describes
the rest of the open component at the root. -/
inductive Form where
  | tip (u : Cell)
  | join (a b : Form) (k : ℤ)

def Form.run (μ : ℕ → R) : Form → (Cell → DualNumber R) → Cell → DualNumber R
  | .tip v, f, u => f (u.mix v)
  | .join a b k, f, u =>
      a.run μ (b.run μ f) (u.mix (seed k)) -
        a.run μ f (u.mix (seed k)) * b.run μ (jet μ) (seed k)

def Form.read (μ : ℕ → R) (a : Form) : DualNumber R :=
  a.run μ (jet μ) (seed 0)

def encode : Shape → Form
  | .fan L => .tip (Piece.pack L).toCell
  | .link a b k => .join (encode a) (encode b) k

theorem calc_fold {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (x : Shape) (u : Piece) (l : List Shape) (f : Cell → DualNumber R)
    (hf : ∀ v : Piece, f v.toCell = fold (constant μ) ε v l) :
    (encode x).run μ f u.toCell = fold (constant μ) ε u (x :: l) := by
  have z := zero_const h0
  have o := one_const h1
  have h : (ε : DualNumber R)^2 = 0 := DualNumber.eps_pow_two
  induction x generalizing u l f with
  | fan L =>
    rw [encode,Form.run,← Piece.toFuse,hf,fold_fan z o h]
  | link a b k ia ib =>
    rw [encode,Form.run,fold_link z o h,← Piece.toBlank,← Piece.toFuse]
    rw [ia (u.fuse (Piece.blank k)) (b :: l) _ (fun v => ib v l f hf),
      ia _ l f hf,ib _ [] (jet μ) (fun v => by rw [jet_value,fold_nil])]

lemma calc_read {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (x : Shape) :
    (encode x).read μ = mom (constant μ) (probe (constant μ) ε x) := by
  have e := calc_fold h0 h1 x (Piece.blank 0) [] (jet μ)
    (fun v => by rw [jet_value,fold_nil])
  rw [Piece.toBlank,Nat.cast_zero,fold_single] at e
  exact e

theorem compare {n : ℕ} {G H : SimpleGraph (Fin n)}
    {x y : Five} (t : Five.Pairing G H x y)
    {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    (encode x.tree).read μ = (encode y.tree).read μ := by
  rw [calc_read h0 h1,calc_read h0 h1]
  exact measure ε (zero_const h0) (one_const h1) t

/-- The full first variation of the centered forest polynomial. -/
theorem variation {n : ℕ} {G H : SimpleGraph (Fin n)}
    {k l : Lens.Topology} {x y : Plan} (t : Contest G H k l x y)
    {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    ((encode (x.pack k).tree).read μ).snd = ((encode (y.pack l).tree).read μ).snd :=
  congrArg TrivSqZeroExt.snd (compare t.seen h0 h1)

structure Parallel (u v d : DualNumber R) : Prop where
  left : u.fst = d.fst
  right : v.fst = d.fst
  delta : u.snd - v.snd = d.snd

lemma Parallel.sub {u v d x y z : DualNumber R}
    (a : Parallel u v d) (b : Parallel x y z) :
    Parallel (u-x) (v-y) (d-z) := by
  constructor <;>
    simp only [fst_sub,snd_sub,a.left,b.left,a.right,b.right,← a.delta,← b.delta]
  ring

lemma Parallel.mul {u v d x y z : DualNumber R}
    (a : Parallel u v d) (b : Parallel x y z) :
    Parallel (u*x) (v*y) (d*z) := by
  constructor <;>
    simp only [fst_mul,DualNumber.snd_mul,a.left,b.left,a.right,b.right,← a.delta,← b.delta]
  ring

structure Overlay (u v d : Cell) : Prop where
  left : u.m = d.m
  right : v.m = d.m
  arm : u.a - v.a = d.a
  inc : u.j - v.j = d.j

lemma Overlay.mix {u v d x y z : Cell} (a : Overlay u v d) (b : Overlay x y z) :
    Overlay (u.mix x) (v.mix y) (d.mix z) := by
  constructor <;>
    simp only [Cell.mix,a.left,b.left,a.right,b.right,← a.arm,← b.arm,← a.inc,← b.inc] <;>
    ring

lemma Overlay.seed {k l m : ℤ} (h : k-l=m) :
    Overlay (Gleam.seed k) (Gleam.seed l) (Gleam.seed m) :=
  ⟨rfl,rfl,sub_zero _,h⟩

lemma Overlay.eval {u v d : Cell} (h : Overlay u v d) (μ : ℕ → R) :
    Parallel (jet μ u) (jet μ v) (jet μ d) := by
  constructor <;>
    simp only [jet,fst_mk,snd_mk,h.left,h.right,← h.arm,← h.inc,Int.cast_sub]
  ring

inductive Matched : Form → Form → Form → Prop where
  | tip {u v d : Cell} (h : Overlay u v d) : Matched (.tip u) (.tip v) (.tip d)
  | join {a b c x y z : Form} {k l m : ℤ}
      (p : Matched a b c) (q : Matched x y z) (e : k-l=m) :
      Matched (.join a x k) (.join b y l) (.join c z m)

def Aligned (f g h : Cell → DualNumber R) : Prop :=
  ∀ {u v d : Cell}, Overlay u v d → Parallel (f u) (g v) (h d)

lemma jet_aligned (μ : ℕ → R) : Aligned (jet μ) (jet μ) (jet μ) :=
  fun t => t.eval μ

lemma Matched.run {a b c : Form} (e : Matched a b c) (μ : ℕ → R)
    {f g h : Cell → DualNumber R} (p : Aligned f g h) :
    Aligned (a.run μ f) (b.run μ g) (c.run μ h) := by
  induction e generalizing f g h with
  | tip t =>
    intro u v d q
    exact p (q.mix t)
  | join _ _ j ia ib =>
    intro u v d q
    have w := Overlay.seed j
    exact (ia (ib p) (q.mix w)).sub ((ia p (q.mix w)).mul (ib (jet_aligned μ) w))

theorem Matched.zero {a b c : Form} (e : Matched a b c)
    {μ : ℕ → R} (p : a.read μ = b.read μ) : (c.read μ).snd = 0 := by
  have j : Parallel (a.read μ) (b.read μ) (c.read μ) :=
    e.run μ (jet_aligned μ) (Overlay.seed (sub_zero 0))
  rw [← j.delta,p,sub_self]

end LeafSplit.Atlas.Gleam
end

/- GleamPlan -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {k : Lens.Topology}

/-- Signed changes of the five ordinary arm sums and of the four gaps. -/
structure Flux where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

def change (x y : Plan) : Flux :=
  ⟨(x.A.size:ℤ)-y.A.size,(x.B.size:ℤ)-y.B.size,(x.C.size:ℤ)-y.C.size,
    (x.D.size:ℤ)-y.D.size,(x.E.size:ℤ)-y.E.size,
    (x.p:ℤ)-y.p,(x.q:ℤ)-y.q,(x.r:ℤ)-y.r,(x.s:ℤ)-y.s⟩

def delta (m : ℕ) (a : ℤ) : Form := .tip ⟨m,a,a⟩

def diagram (k : Lens.Topology) (a b c d e : ℕ) (v : Flux) : Form :=
  let A := delta a v.a
  let B := delta b v.b
  let C := delta c v.c
  let D := delta d v.d
  let E := delta e v.e
  match k with
  | .path => (C.join (B.join A v.p) v.q).join (D.join E v.s) v.r
  | .fork => ((C.join (D.join E v.s) v.r).join A v.p).join B v.q
  | .star => (((C.join A v.p).join B v.q).join D v.r).join E v.s

def test (μ : ℕ → R) (k : Lens.Topology) (a b c d e : ℕ) (v : Flux) :=
  ((diagram k a b c d e v).read μ).snd

theorem arm_sum (L : Block) (h : TwigTree.good L) :
    (L.map (fun i => i-1)).sum + L.card = L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Multiset.sum_cons]
    omega

theorem alignedSite (u v : Site) (h : u.m = v.m) :
    Matched (encode (.fan u.L)) (encode (.fan v.L))
      (delta u.m ((u.size:ℤ)-v.size)) := by
  apply Matched.tip
  have a := arm_sum u.L u.good
  have b := arm_sum v.L v.good
  unfold Site.m at h
  constructor <;> simp only [Piece.toCell,Piece.pack,Site.m,Site.size] <;> omega

theorem alignedPlan (t : Contest G H k k x y) (w : Weights x y) :
    Matched (encode (x.pack k).tree) (encode (y.pack k).tree)
      (diagram k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y)) := by
  have a := alignedSite x.A y.A (by rw [t.row.fst,w.a,t.col.fst])
  have e := alignedSite x.E y.E (by rw [t.row.last,w.e,t.col.last])
  have p : ((x.p-1:ℕ):ℤ) - (y.p-1:ℕ) = (x.p:ℤ) - y.p := by
    have := x.hp
    have := y.hp
    omega
  have q : ((x.q-1:ℕ):ℤ) - (y.q-1:ℕ) = (x.q:ℤ) - y.q := by
    have := x.hq
    have := y.hq
    omega
  have r : ((x.r-1:ℕ):ℤ) - (y.r-1:ℕ) = (x.r:ℤ) - y.r := by
    have := x.hr
    have := y.hr
    omega
  have s : ((x.s-1:ℕ):ℤ) - (y.s-1:ℕ) = (x.s:ℤ) - y.s := by
    have := x.hs
    have := y.hs
    omega
  have h := t.row.mid
  have i := t.col.mid
  have g : x.B.m = y.B.m ∧ x.C.m = y.C.m ∧ x.D.m = y.D.m := by
    obtain ⟨_,b,c,d,_⟩ := w
    cases k <;> simp only at h i <;> omega
  have b := alignedSite x.B y.B g.1
  have c := alignedSite x.C y.C g.2.1
  have d := alignedSite x.D y.D g.2.2
  cases k with
  | path => exact (c.join (b.join a p) q).join (d.join e s) r
  | fork => exact ((c.join (d.join e s) r).join a p).join b q
  | star => exact (((c.join a p).join b q).join d r).join e s

theorem test_eq (t : Contest G H k k x y) (w : Weights x y)
    {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    test μ k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 :=
  (alignedPlan t w).zero (compare t.seen h0 h1)

def parabola (i : ℕ) : ℚ := ((i:ℚ)-1)*((i:ℚ)-2)/2

def linearGrade (z : R) (i : ℕ) : R :=
  if i = 0 then 1 else z*((i:R)-1)

def quadGrade (z : ℚ) (i : ℕ) : ℚ :=
  if i = 0 then 1 else z*parabola i

theorem quadratic (t : Contest G H k k x y) (w : Weights x y) :
    test parabola k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 :=
  test_eq t w (by norm_num [parabola]) (by norm_num [parabola])

theorem linear (t : Contest G H k k x y) (w : Weights x y) (z : R) :
    test (linearGrade z) k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 :=
  test_eq t w (by simp [linearGrade]) (by simp [linearGrade])

theorem gradedQuad (t : Contest G H k k x y) (w : Weights x y) (z : ℚ) :
    test (quadGrade z) k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 :=
  test_eq t w (by simp [quadGrade]) (by norm_num [quadGrade,parabola])

theorem sparse (t : Contest G H k k x y) (w : Weights x y) (entry : Block) :
    (test mark k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y)).coeff entry = 0 := by
  rw [test_eq t w mark_zero mark_one]
  rfl

theorem gradeThree (t : Contest G H k k x y) (w : Weights x y) :
    (test (linearGrade (X : ℤ[X])) k x.A.m x.B.m x.C.m x.D.m x.E.m
      (change x y)).coeff 3 = 0 := by
  rw [linear t w,Polynomial.coeff_zero]

end LeafSplit.Atlas.Gleam
end

/- GleamSigned -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {k : Lens.Topology}

/-- A row test and its partner from the opposite orientation. -/
def sym (W : ℕ) (f : ℕ → ℤ) (w : ℕ) : ℤ := f w + f (W+1-w)

def entry (N W : ℕ) (f : ℕ → ℤ) (a g w : ℕ) : ℤ :=
  (a:ℤ) * sym W f w - ((a:ℤ)+g)*sym W f (w+1)
    + (N:ℤ)*(f (W+1-(w+1)) - f (W+1-w))

def weightBar (N W : ℕ) (f : ℕ → ℤ) (u : Prong) := entry N W f u.base u.g u.w

lemma plot_entry (f : ℕ → ℤ) {N W : ℕ} (u : Prong) (h : u.base+u.g ≤ N) :
    Plot.bar (fun d w => (d:ℤ)*f w) N W u = weightBar N W f u := by
  simp only [Plot.bar,Plot.axis,weightBar,entry,sym]
  rw [Int.natCast_sub (by omega : u.base ≤ N),Int.natCast_sub h,Nat.cast_add]
  ring

lemma limb_bound {x : Plan} {u : Prong} (h : u.Sound x) :
    u.base + u.g ≤ x.body + x.span := by
  have a : u.L.sum ≤ x.arms.sum := by
    obtain ⟨M,g⟩ := Multiset.le_iff_exists_add.mp h.inc
    rw [g,Multiset.sum_add]
    omega
  rw [Plan.arm_size] at a
  have b := h.within
  unfold Prong.base
  omega

lemma startrace (f : ℕ → ℤ) (h : x.Fits k) :
    Plot.trace (fun d w => (d:ℤ)*f w) (x.body+x.span) x.total (x.limbs k) =
      ((x.limbs k).map (weightBar (x.body+x.span) x.total f)).sum := by
  unfold Plot.trace
  congr 1
  exact Multiset.map_congr rfl fun u h' => plot_entry f u (limb_bound (h.limbs_sound u h'))

theorem drive (t : Contest G H k k x y) (f : ℕ → ℤ) :
    ((x.limbs k).map (weightBar (x.body+x.span) x.total f)).sum =
    ((y.limbs k).map (weightBar (x.body+x.span) x.total f)).sum := by
  rw [← startrace f t.row,Plot.invariant _ t,t.body,t.span,t.total,startrace f t.col]

lemma balance (t : Contest G H k k x y) :
    (change x y).a + (change x y).b + (change x y).c + (change x y).d + (change x y).e = 0 ∧
    (change x y).p + (change x y).q + (change x y).r + (change x y).s = 0 := by
  have b := t.body
  have s := t.span
  unfold Plan.body at b
  unfold Plan.span at s
  simp only [change]
  omega

def Flux.outer (v : Flux) (x : Plan) (f : ℕ → ℤ) : ℤ :=
  v.a*f x.A.w + v.b*f x.B.w + v.d*f x.D.w + v.e*f x.E.w

def Flux.roads (v : Flux) (x : Plan) (f : ℕ → ℤ) : ℤ :=
  v.p*f x.A.w + v.q*f x.B.w + v.r*f x.D.w + v.s*f x.E.w

namespace Star

theorem incidence (t : Contest G H .star .star x y) (w : Weights x y) (f : ℕ → ℤ) :
    (change x y).outer x f + (change x y).roads x f + (change x y).c*f x.C.w = 0 := by
  have h := t.moment_eq f
  simp only [Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,moment,Knot.all,Multiset.sum_add,Nat.cast_add,add_zero,
    ← w.a,← w.b,← w.c,← w.d,← w.e] at h
  have b := (balance t).2
  simp only [Flux.outer,Flux.roads,change,Site.size] at b ⊢
  linear_combination h - f x.C.w*b

lemma signed (t : Contest G H .star .star x y) (w : Weights x y) (f : ℕ → ℤ) :
    (change x y).outer x (sym x.total f) +
      (change x y).c*sym x.total f (x.C.w+1) = 0 := by
  have h := drive t f
  have b := incidence t w (fun i => sym x.total f (i+1))
  simp only [Plan.limbs,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,weightBar,twig,Prong.base,Nat.add_zero,entry,
    ← w.a,← w.b,← w.d,← w.e] at h
  simp only [Flux.outer,Flux.roads,change,Site.size] at b ⊢
  linear_combination h + b

def support (x : Plan) (i : ℕ) : Prop :=
  i = x.A.w ∨ i = x.B.w ∨ i = x.D.w ∨ i = x.E.w ∨ i = x.C.w+1

def lift (x : Plan) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  if support x i then (if i+i = x.total+1 then f i else 2*f i) else 0

lemma no_pair {i j : ℕ} (a : support x i) (b : support x j) (h : i+j=x.total+1) :
    i = j := by
  have := x.A.pos
  have := x.B.pos
  have := x.C.pos
  have := x.D.pos
  have := x.E.pos
  unfold Plan.total at h
  unfold support at a b
  omega

lemma lifted (f : ℕ → ℤ) {i : ℕ} (a : support x i) :
    sym x.total (lift x f) i = 2*f i := by
  have h : i ≤ x.total+1 := by unfold support at a; unfold Plan.total; omega
  rw [sym]
  by_cases b : i+i = x.total+1
  · rw [show x.total+1-i=i by omega,lift,ite_eq_left a,ite_eq_left b]
    ring
  have d : ¬support x (x.total+1-i) :=
    fun j => b (by have := no_pair a j (by omega); omega)
  rw [lift,ite_eq_left a,ite_eq_right b,lift,ite_eq_right d,add_zero]

theorem arms (t : Contest G H .star .star x y) (w : Weights x y) (f : ℕ → ℤ) :
    (change x y).outer x f + (change x y).c * f (x.C.w+1) = 0 := by
  have h := signed t w (lift x f)
  unfold Flux.outer at h ⊢
  rw [lifted f (show support x x.A.w by simp [support]),
    lifted f (show support x x.B.w by simp [support]),
    lifted f (show support x x.D.w by simp [support]),
    lifted f (show support x x.E.w by simp [support]),
    lifted f (show support x (x.C.w+1) by simp [support])] at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination h

theorem roads (t : Contest G H .star .star x y) (w : Weights x y) (f : ℕ → ℤ) :
    (change x y).roads x f =
      (change x y).c * (f (x.C.w+1) - f x.C.w) := by
  linear_combination incidence t w f - arms t w f

end Star

namespace Fork

def Hc (v : Flux) := v.c-v.s
def Kd (v : Flux) := v.d+v.r+v.s
def elbow (v : Flux) := v.d+v.e+v.s
def centerSide (v : Flux) := -v.d-v.e-v.s-v.r

def incid (v : Flux) (x : Plan) (f : ℕ → ℤ) : ℤ :=
  (v.a+v.p)*f x.A.w + (v.b+v.q)*f x.B.w + (v.e+v.s)*f x.E.w +
    Hc v*f x.C.w + Kd v*f x.D.w

def signedRow (v : Flux) (x : Plan) (f : ℕ → ℤ) : ℤ :=
  v.a*f x.A.w + v.b*f x.B.w + v.e*f x.E.w +
    Hc v*f (x.C.w+1) + Kd v*f (x.D.w+1) +
    elbow v*f (x.D.w+x.E.w) + centerSide v*f (x.A.w+x.B.w+x.C.w)

theorem incidence (t : Contest G H .fork .fork x y) (w : Weights x y) (f : ℕ → ℤ) :
    incid (change x y) x f = 0 := by
  have h := t.moment_eq f
  simp only [Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,moment,Knot.all,Multiset.sum_add,Nat.cast_add,add_zero,
    ← w.a,← w.b,← w.c,← w.d,← w.e] at h
  have b := (balance t).2
  simp only [incid,Hc,Kd,change,Site.size] at b ⊢
  linear_combination h - f x.C.w*b

lemma reverse_middle (x : Plan) (f : ℕ → ℤ) :
    sym x.total f (x.E.w+x.D.w+1) = sym x.total f (x.A.w+x.B.w+x.C.w) := by
  unfold sym Plan.total
  rw [show x.A.w+x.B.w+x.C.w+x.D.w+x.E.w+1-(x.E.w+x.D.w+1)=x.A.w+x.B.w+x.C.w by omega,
    show x.A.w+x.B.w+x.C.w+x.D.w+x.E.w+1-(x.A.w+x.B.w+x.C.w)=x.E.w+x.D.w+1 by omega]
  exact add_comm _ _

theorem signed (t : Contest G H .fork .fork x y) (w : Weights x y) (f : ℕ → ℤ) :
    signedRow (change x y) x (sym x.total f) = 0 := by
  have h := drive t f
  have b := incidence t w (fun i => sym x.total f (i+1))
  simp only [Plan.limbs,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,weightBar,twig,joint,Multiset.sum_add,Prong.base,Nat.add_zero,entry,
    ← w.a,← w.b,← w.d,← w.e,reverse_middle x f,Nat.cast_add] at h
  rw [Nat.add_comm x.E.w x.D.w] at h
  simp only [signedRow,incid,Hc,Kd,elbow,centerSide,change,Site.size] at b ⊢
  linear_combination h + b

end Fork

namespace Path

def payment (f : ℕ → ℤ) (a g : ℤ) (v : ℕ) := a*f v - (a+g)*f (v+1)

def signedRow (v : Flux) (x : Plan) (f : ℕ → ℤ) : ℤ :=
  payment f v.a v.p x.A.w + payment f v.e v.s x.E.w +
    payment f (v.a+v.b+v.p) v.q (x.A.w+x.B.w) +
    payment f (v.e+v.d+v.s) v.r (x.E.w+x.D.w)

theorem signed (t : Contest G H .path .path x y) (w : Weights x y) (f : ℕ → ℤ) :
    signedRow (change x y) x (sym x.total f) = 0 := by
  have h := drive t f
  simp only [Plan.limbs,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,weightBar,twig,joint,Multiset.sum_add,Prong.base,Nat.add_zero,entry,
    ← w.a,← w.b,← w.d,← w.e,Nat.cast_add] at h
  simp only [signedRow,payment,change,Site.size]
  linear_combination h

end Path

end LeafSplit.Atlas.Gleam
end

/- GleamBand -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

open TrivSqZeroExt DualNumber

/-- A product of positive-mass blocks has its ordinary coefficient at
one degree, and its first variation at that degree and one degree higher. -/
structure Band (R : Type) where
  base : R
  plain : R
  high : R

def Band.combine (u v : Band R) : Band R :=
  ⟨u.base*v.base, u.plain*v.base+u.base*v.plain, u.high*v.base+u.base*v.high⟩

def line (k : ℕ) (s : Band R) : DualNumber R[X] :=
  (C s.base * X^k, C s.plain * X^k + C s.high * X^(k+1))

lemma line_mul (i j : ℕ) (a b : Band R) :
    line i a * line j b = line (i+j) (a.combine b) := by
  apply TrivSqZeroExt.ext <;>
    simp only [fst_mul,DualNumber.snd_mul] <;>
    simp only [line,fst_mk,snd_mk,Band.combine,map_add,map_mul,pow_add,pow_one] <;> ring

lemma line_pick (k d : ℕ) (s : Band R) :
    (line k s).snd.coeff d =
    (if k=d then s.plain else 0) + (if k+1=d then s.high else 0) := by
  simp [line,coeff_X_pow,eq_comm]

def window (f : ℕ → R) (i : ℕ) : R[X] :=
  if i = 0 then 1 else C (f i)*X

lemma window_zero (f : ℕ → R) : window f 0 = 1 := by simp [window]
lemma window_one {f : ℕ → R} (h : f 1 = 0) : window f 1 = 0 := by simp [window,h]

def face (f : ℕ → R) (m : ℕ) (a j : ℤ) : Band R :=
  ⟨f m, (j:R)*f (m+1) - (if m=1 then (a:R)*f 2 else 0),
    if m=1 then 0 else -(a:R)*f 2*f (m-1)⟩

lemma jet_open (f : ℕ → R) (m : ℕ) (a j : ℤ) (h : 0 < m) :
    jet (window f) ⟨m,a,j⟩ = line 1 (face f m a j) := by
  by_cases y : m = 1
  · subst m
    apply TrivSqZeroExt.ext <;>
      simp [jet,line,face,window]
    ring
  have z : m-1 ≠ 0 := by omega
  apply TrivSqZeroExt.ext <;>
    simp [jet,line,face,window,y,z,show m≠0 by omega]
  ring

lemma jet_empty (f : ℕ → R) (h : f 1 = 0) (j : ℤ) :
    jet (window f) ⟨0,0,j⟩ = line 0 ⟨1,0,0⟩ := by
  apply TrivSqZeroExt.ext <;> simp [jet,line,window,h]

def grade (f : ℕ → R) (d : ℕ) (k : Lens.Topology) (a b c m e : ℕ) (v : Flux) :=
  (test (window f) k a b c m e v).coeff d

lemma graded {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {k : Lens.Topology}
    (t : Contest G H k k x y) (w : Weights x y) {f : ℕ → R} (h : f 1 = 0) (d : ℕ) :
    grade f d k x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 := by
  rw [grade,test_eq t w (window_zero f) (window_one h),coeff_zero]



lemma face_high (f : ℕ → R) {m : ℕ} (a j : ℤ) (h : 2 ≤ m) :
    (face f m a j).high = -(a:R)*f 2*f (m-1) := by
  simp [face,show m≠1 by omega]

lemma face_plain (f : ℕ → R) {m : ℕ} (a j : ℤ) (h : 2 ≤ m) :
    (face f m a j).plain = (j:R)*f (m+1) := by
  simp [face,show m≠1 by omega]

lemma face_base (f : ℕ → R) (m : ℕ) (a j : ℤ) :
    (face f m a j).base = f m := rfl

namespace Fork

/-- The six-factor coefficient comes only from removing all four links. -/
def maximal (f : ℕ → R) (a b c d e : ℕ) (v : Flux) :=
  ((((face f c v.c 0).combine (face f d v.d 0)).combine (face f e v.e 0)).combine
    ((face f a v.a 0).combine (face f b v.b 0))).high

set_option maxHeartbeats 1000000 in
lemma sixth (f : ℕ → R) (a b c d e : ℕ) (v : Flux)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (he : 2≤e) :
    grade f 6 .fork a b c d e v = maximal f a b c d e v := by
  simp only [grade,test,diagram,delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,snd_sub,coeff_sub,
    line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠6 by decide,show (2:ℕ)≠6 by decide,
    show (3:ℕ)≠6 by decide,show (4:ℕ)≠6 by decide,show (5:ℕ)≠6 by decide,
    ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp only [maximal,Band.combine,face_base,face_high f _ _ ha,face_high f _ _ hb,
    face_high f _ _ hc,face_high f _ _ hd,face_high f _ _ he]
  ring

/-- A single jump in the ratio of neighboring moments singles out one mass. -/
def notch (j m : ℕ) : ℤ := if m=1 then 0 else if m<j then 2 else 1
def rate (j m : ℕ) : ℤ := if m=2 then 0 else if m=j then 2 else 1

lemma drop (j m : ℕ) (hm : 2 ≤ m) : notch j (m-1) = notch j m * rate j m := by
  unfold notch rate
  split_ifs <;> omega

lemma live (j m : ℕ) (hm : 2 ≤ m) : notch j m ≠ 0 := by
  unfold notch
  split_ifs <;> omega

def massSum (a b c d e : ℕ) (v : Flux) (j : ℕ) : ℤ :=
  v.a*rate j a + v.b*rate j b + v.c*rate j c + v.d*rate j d + v.e*rate j e

def rowMass (a b c d e : ℕ) (v : Flux) (j : ℕ) : ℤ :=
  (if a=j then v.a else 0) + (if b=j then v.b else 0) + (if c=j then v.c else 0) +
    (if d=j then v.d else 0) + (if e=j then v.e else 0)

lemma factor (a b c d e : ℕ) (v : Flux) (j : ℕ)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (he : 2≤e) :
    maximal (notch j) a b c d e v =
    -(notch j 2 * notch j a * notch j b * notch j c * notch j d * notch j e) *
      massSum a b c d e v j := by
  simp only [maximal,Band.combine,face_base,face_high _ _ _ ha,face_high _ _ _ hb,
    face_high _ _ _ hc,face_high _ _ _ hd,face_high _ _ _ he,massSum,
    drop j _ ha,drop j _ hb,drop j _ hc,drop j _ hd,drop j _ he,Int.cast_id]
  ring

lemma one_cell (m j : ℕ) (r : ℤ) (hm : 2 ≤ m) :
    (if m=j then r else 0) =
    (if j=2 then r else r*rate j m) - r*rate 0 m := by
  unfold rate
  split_ifs <;> omega

theorem all_rows (a b c d e : ℕ) (v : Flux)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (he : 2≤e)
    (tot : v.a+v.b+v.c+v.d+v.e=0)
    (g : ∀ j, grade (notch j) 6 .fork a b c d e v = 0) (j : ℕ) :
    rowMass a b c d e v j = 0 := by
  have h (i : ℕ) : massSum a b c d e v i = 0 := by
    have eq := g i
    rw [sixth _ _ _ _ _ _ _ ha hb hc hd he,factor _ _ _ _ _ _ _ ha hb hc hd he] at eq
    have p := live i 2 le_rfl
    have q := live i a ha
    have r := live i b hb
    have s := live i c hc
    have u := live i d hd
    have w := live i e he
    exact (mul_eq_zero.mp eq).resolve_left (by simp [p,q,r,s,u,w])
  unfold rowMass
  rw [one_cell _ _ _ ha,one_cell _ _ _ hb,one_cell _ _ _ hc,
    one_cell _ _ _ hd,one_cell _ _ _ he]
  have p := h j
  have q := h 0
  unfold massSum at p q
  by_cases e : j=2
  · simp only [ite_eq_left e]
    omega
  simp only [ite_eq_right e]
  omega

theorem arm_rows {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (hc : 2 ≤ x.C.m) (hd : 2 ≤ x.D.m) (j : ℕ) :
    rowMass x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) j = 0 := by
  have a : 2 ≤ x.A.m := by rw [t.row.fst]; have := x.A.pos; omega
  have b : 2 ≤ x.B.m := by rw [t.row.mid.1]; have := x.B.pos; omega
  have e : 2 ≤ x.E.m := by rw [t.row.last]; have := x.E.pos; omega
  exact all_rows _ _ _ _ _ _ a b hc hd e (balance t).1
    (fun i => graded t w (f := notch i) (by simp [notch]) 6) j

end Fork

end LeafSplit.Atlas.Gleam
end

/- Flash -/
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

open Beacon Jet Layers

namespace Avenue
open Patch


open Gleam TrivSqZeroExt DualNumber

def flash (j : ℕ) := (j:ℤ)-1
def moved (p : ℤ) : Flux := ⟨-p,p,-p,0,p,p,-p,0,0⟩

set_option maxHeartbeats 2100000 in
theorem flash_three (d : ℕ) (h : 1 < d) (p : ℤ) :
    Gleam.grade flash 3 .path 2 1 1 d 2 (moved p) = (4*(d:ℤ)-6)*p := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠3 by decide,
    show (2:ℕ)≠3 by decide,show (4:ℕ)≠3 by decide,show (5:ℕ)≠3 by decide,
    show (6:ℕ)≠3 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  simp (disch := omega) only [Gleam.face,ite_true,flash,moved,Nat.cast_add,Nat.cast_sub,
    Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring

namespace Cusp
variable {Q : Block} (h : Cusp x y Q) (t : Contest G H .path .path x y)
include h t

lemma at_one :
    (if x.A.w = 1 then (x.p:ℤ) - 1 else 0) + ((x.p:ℤ)-1) +
    (if x.C.w = 1 then (x.C.size:ℤ)-y.C.size-(x.p-1:ℤ) else 0) +
    (if x.D.w = 1 then (x.D.size:ℤ)-y.D.size else 0) = 0 := by
  have g := t.moment_eq (fun j => if j = 1 then 1 else 0)
  simp only [Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,moment,Knot.all,Multiset.sum_add,Multiset.sum_cons,
    h.ax,h.ay,h.ex,h.ey,h.bx,h.by',h.ya,h.ye,← h.ae,h.bp,h.yp,← h.w.c,← h.w.d,
    h.p',h.q,h.q',h.r,h.shift.far,ite_true,one_mul] at g
  unfold Site.size
  split_ifs at g ⊢ <;> omega

lemma no_four (a : x.A.w = 1) (c : x.C.w = 1) (d : 1 < x.D.w) : False := by
  have q := h.at_one t
  rw [ite_eq_left a,ite_eq_left c,ite_eq_right d.ne.symm] at q
  have r := h.interior t
  have v : change x y = moved ((x.p:ℤ)-1) := by
    simp only [change,moved,Flux.mk.injEq,h.p',h.q,h.q',h.r,h.shift.far]
    simp only [Site.size,h.ax,h.ay,h.ex,h.ey,h.bx,h.by',Multiset.sum_cons,
      Multiset.sum_zero] at q r ⊢
    omega
  have l := graded t h.w (f:=flash) (by simp [flash]) 3
  rw [v,t.row.fst,t.row.last,t.row.mid.1,t.row.mid.2.1,t.row.mid.2.2,h.bp,
    ← h.ae,a,c,flash_three _ d] at l
  have w := h.p
  exact mul_ne_zero (by omega) (by omega) l

end Cusp

end Avenue


end Atlas
end LeafSplit
end

/- Trim -/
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

open Beacon Jet Layers

namespace Avenue
open Patch

namespace Cusp
variable {Q : Block} (h : Cusp x y Q) (t : Contest G H .path .path x y)
include h t


lemma end_weights (d : x.D.w = 1) : x.A.w = 1 ↔ x.C.w = 1 := by
  have p := h.at_d t d
  have q := h.interior t
  have r := h.p
  have g := h.at_one t
  rw [ite_eq_left d] at g
  split_ifs at g <;> omega

lemma center_weight (d : x.D.w ≠ 1) : x.A.w ≠ 1 ∧ x.C.w = 1 := by
  have g := h.at_one t
  have r := h.p
  have b := x.D.pos
  have i : x.C.w = 1 := by
    rw [ite_eq_right d] at g
    split_ifs at g <;> omega
  exact ⟨fun a => h.no_four t a i (by omega),i⟩

lemma center (c : x.C.w = 1) :
    x.C.L = x.C.size ::ₘ 0 ∧ y.C.L = x.C.size ::ₘ 0 := by
  have p := t.row.mid.2.1.trans c
  have q := t.col.mid.2.1.trans (h.w.c.symm.trans c)
  have r : x.C.size = y.C.size := by
    by_cases d : x.D.w = 1
    · have m := h.interior t
      have v := h.at_d t d
      omega
    · have y := h.at_one t
      rw [ite_eq_left c,ite_eq_right d,ite_eq_right (h.center_weight t d).1] at y
      omega
  exact ⟨solo x.C p,by rw [r]; exact solo y.C q⟩

lemma d_switch (d : x.D.w = 1) :
    x.p ::ₘ x.D.L = 1 ::ₘ y.D.L := by
  by_cases c : x.C.w = 1
  · obtain ⟨p,q⟩ := h.center t c
    have r := t.arms
    rw [Plan.arms,Plan.arms,h.ax,h.ay,h.bx,h.by',p,q,h.ex,h.ey] at r
    apply Multiset.ext.mpr
    intro i
    have f := congrArg (Multiset.count i) r
    simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_zero] at f ⊢
    omega
  have a := not_congr (h.end_weights t d)
  have j := a.mpr c
  have m := t.rows 1
  simp only [Plan.contacts,rowBag,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,selectAt,Knot.all,h.ya,h.ye,← h.ae,h.bp,h.yp,← h.w.c,← h.w.d,
    d,assign_ne j,assign_ne c,assign_eq,h.bx,h.by',h.p',h.q,h.q',h.r,h.shift.far] at m
  apply Multiset.ext.mpr
  intro i
  have w := congrArg (Multiset.count i) m
  simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_zero] at w ⊢
  omega

lemma d_packets (d : x.D.w = 1) :
    x.D.L = 1 ::ₘ 0 ∧ y.D.L = x.p ::ₘ 0 := by
  have u := h.d_switch t d
  have e := solo x.D (t.row.mid.2.2.trans d)
  have p := h.p
  rw [e] at u
  have q : 1 ∈ x.p ::ₘ x.D.size ::ₘ (0 : Block) := by rw [u]; simp
  have r : x.D.size = 1 := ((Multiset.mem_cons.mp
    ((Multiset.mem_cons.mp q).resolve_left p.ne)).resolve_right (by simp)).symm
  rw [e,r]
  rw [r,Multiset.cons_swap] at u
  exact ⟨rfl,((Multiset.cons_inj_right _).mp u).symm⟩

end Cusp

end Avenue


end Atlas
end LeafSplit
end

/- Coin -/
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

open Beacon Jet Layers

namespace Coin


structure FiveAt (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R

structure FourAt (R : Type) where
  p : R
  q : R
  r : R
  s : R

def wing (a b p : R) := 1+a + b*(1+p*a)

def mix (k : Lens.Topology) (h : FiveAt R) (g : FourAt R) : R :=
  match k with
  | .path =>
    wing h.a h.b g.p * wing h.e h.d g.s +
    h.c * wing h.a (g.q*h.b) g.p * wing h.e (g.r*h.d) g.s
  | .fork =>
    (1+h.a)*(1+h.b)*wing h.e h.d g.s +
    h.c*(1+g.p*h.a)*(1+g.q*h.b)*wing h.e (g.r*h.d) g.s
  | .star =>
    (1+h.a)*(1+h.b)*(1+h.d)*(1+h.e) +
    h.c*(1+g.p*h.a)*(1+g.q*h.b)*(1+g.r*h.d)*(1+g.s*h.e)

def weights (x : Plan) : FiveAt ℕ := ⟨x.A.w,x.B.w,x.C.w,x.D.w,x.E.w⟩
def road (b : ℕ → R) (I : Block) : R := (I.map b).prod

def seats (k : Lens.Topology) (x : Plan) (f : Site → Block → R) : FiveAt R :=
  match k with
  | .path =>
    ⟨f x.A (x.p ::ₘ 0),
     f x.B (x.p ::ₘ x.q ::ₘ 0),
     f x.C (x.q ::ₘ x.r ::ₘ 0),
     f x.D (x.r ::ₘ x.s ::ₘ 0),
     f x.E (x.s ::ₘ 0)⟩
  | .fork =>
    ⟨f x.A (x.p ::ₘ 0),
     f x.B (x.q ::ₘ 0),
     f x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0),
     f x.D (x.r ::ₘ x.s ::ₘ 0),
     f x.E (x.s ::ₘ 0)⟩
  | .star =>
    ⟨f x.A (x.p ::ₘ 0),
     f x.B (x.q ::ₘ 0),
     f x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ x.s ::ₘ 0),
     f x.D (x.r ::ₘ 0),
     f x.E (x.s ::ₘ 0)⟩

def links (x : Plan) (f : ℕ → R) : FourAt R := ⟨f x.p,f x.q,f x.r,f x.s⟩

def activity (p : Paint R) (s : Site) (I : Block) :=
  -p.r*p.t^s.w*p.dye s.L*road p.boundary I

def tie (p : Paint K) (g : ℕ) := p.localEdge g / (p.r * p.boundary g ^ 2)

def score (p : Paint K) (x : Plan) (k : Lens.Topology) :=
  mix k (seats k x (activity p)) (links x (tie p))

variable {p : Paint K} {c u : K}

lemma boundary_ne (h : p.Law c u) (f : Spin.Free u) (i : ℕ) (g : 0 < i) :
    p.boundary i ≠ 0 := right_ne_zero_of_mul (by rw [h.edge i g]; exact f i g)

lemma bond (h : p.Law c u) (f : Spin.Free u) (i : ℕ) (g : 0 < i) :
    p.localEdge i = tie p i * (p.r * p.boundary i ^ 2) := by
  exact (div_mul_cancel₀ _ (mul_ne_zero h.hr (pow_ne_zero _ (boundary_ne h f _ g)))).symm

set_option maxHeartbeats 1900000 in
lemma full (x : Plan) (k : Lens.Topology) (h : p.Law c u) (f : Spin.Free u) :
    score p x k = 1+p.r*p.eval x k := by
  have a := bond h f x.p x.hp
  have b := bond h f x.q x.hq
  have d := bond h f x.r x.hr
  have e := bond h f x.s x.hs
  cases k <;>
    simp only [score,mix,wing,seats,links,activity,road,Multiset.map_cons,Multiset.map_zero,
      Multiset.prod_cons,Multiset.prod_zero,Paint.eval,Paint.out,Paint.frame,Paint.combine,
      Paint.ink,Paint.solo,a,b,d,e,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero] <;>
    ring

lemma register (t : Contest G H k l x y) (h : p.Law c u) (f : Spin.Free u) :
    score p x k = score p y l := by
  rw [full x k h f,full y l h f,t.paint h]

end Coin


end Atlas
end LeafSplit
end

/- Plate -/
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

open Beacon Jet Layers

namespace Coin


structure OpenAt (u c : K) : Prop where
  free : Spin.Free u
  cz : c ≠ 0
  co : c ≠ 1
  uc : u ≠ c
  live : ∀ d : ℕ, 0 < d → 1-c⁻¹*u^d ≠ 0

def axes (r t c u : K) : Prop :=
  r ≠ 0 ∧ t ≠ 0 ∧ r ≠ t ∧ r ≠ 1 ∧ c*(r-t) = 1-t ∧ u ≠ 1 ∧ u ≠ r*c ∧ u ≠ c

variable {u c t r : K}

lemma lamp (a : axes r t c u)
    (b : ∀ d : ℕ, 0 < d → 1-r*c*u^d ≠ 0) (g : ∀ d : ℕ, 0 < d → 1-r*u^d ≠ 0) :
    (Paint.bath r t c u).Law c u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := a
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,b,g,?_,?_,?_⟩
  · intro d m
    simp only [Paint.bath,← mul_assoc,mul_inv_cancel₀ (b d m),one_mul]
  · intro d m
    simp only [Paint.bath,← mul_assoc,mul_inv_cancel₀ (g d m),one_mul]
  · intro d m
    simp only [Paint.bath,← mul_assoc,mul_inv_cancel₀ (g d m),one_mul]

lemma dot_free (f : Spin.Free u) : Spin.Free (dot u) := by
  intro d h
  rw [← map_pow,← map_one dot,← map_sub,← map_zero dot]
  exact dot_injective.ne (f d h)

lemma Tip_equal {a b : K} {p q : Tube K} (h : Tip p 0 a) (m : Tip q 0 b) (g : a ≠ b) :
    p ≠ q := by
  rintro rfl
  exact g (h.unique m)

def alpha (c : K) : Tube K := 1-pin K*dot (1-c)
def rel (c : K) : Tube K := alpha c * (dot c)⁻¹
def onset (u c : K) := Paint.bath (rel c) (pin K) (dot c) (dot u)

lemma alpha_tip (c : K) : Tip (alpha c) 0 1 := by
  simpa only [alpha,pow_one,mul_comm] using (Tip.along (1-c)).difference 1 (by decide)

lemma rel_tip (g : c ≠ 0) : Tip (rel c) 0 c⁻¹ := by
  simpa only [rel,neg_zero,one_mul,add_zero] using (alpha_tip c).times ((Tip.along c).inv g)

lemma rel_c (g : c ≠ 0) : rel c * dot c = alpha c := by
  rw [rel,mul_assoc,inv_mul_cancel₀ (by rw [← map_zero dot]; exact dot_injective.ne g),mul_one]

lemma OpenAt.spec (h : OpenAt u c) :
    axes (rel c) (pin K) (dot c) (dot u) := by
  have p : Tip (pin K) 0 0 := by simpa only [pow_one] using Tip.raised (K:=K) (Nat.zero_lt_one)
  have z := rel_tip h.cz
  have g := (sub_ne_zero.mp h.free.one).symm
  refine ⟨z.ne (inv_ne_zero h.cz),pin_ne,Tip_equal z p (inv_ne_zero h.cz),
    Tip_equal z Tip.one (by simpa using h.co),?_,Tip_equal (Tip.along u) Tip.one g,
    ?_,dot_injective.ne h.uc⟩
  · rw [mul_sub,mul_comm (dot c),rel_c h.cz,alpha,map_sub,map_one]
    ring
  · rw [rel_c h.cz]
    exact Tip_equal (Tip.along u) (alpha_tip c) g

lemma OpenAt.law (h : OpenAt u c) :
    (onset u c).Law (dot c) (dot u) := by
  apply lamp h.spec
  · intro d m
    rw [rel_c h.cz]
    exact (Tip.one.minus ((alpha_tip c).mul ((Tip.along u).pow d))).ne
      (by simpa using h.free d m)
  · intro d m
    exact (Tip.one.minus ((rel_tip h.cz).mul ((Tip.along u).pow d))).ne (h.live d m)

end Coin


end Atlas
end LeafSplit
end

/- Faint -/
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

open Beacon Jet Layers

namespace Coin


def arm (u c : K) (j : ℕ) := (1-c*u^j)/(1-u^j)

def intens (u c : K) (s : Site) (I : Block) :=
  road (arm u c) s.L * road (fun j => (arm u c⁻¹ j)⁻¹) I

lemma inv_arm (u c : K) (j : ℕ) : (arm u c⁻¹ j)⁻¹ = (1-u^j)/(1-c⁻¹*u^j) :=
  inv_div _ _

lemma dyer {f : ℕ → Tube K} {g : ℕ → K} (e : ∀ j, 0 < j → Tip (f j) 0 (g j))
    {L : Block} (m : TwigTree.good L) : Tip (road f L) 0 (road g L) := by
  induction L using Multiset.induction_on with
  | empty => simpa only [road,Multiset.map_zero,Multiset.prod_zero] using (Tip.one (K:=K))
  | cons i L ih =>
    have a := ih (fun j z => m j (Multiset.mem_cons_of_mem z))
    simp only [road,Multiset.map_cons,Multiset.prod_cons]
    exact (e i (m i (by simp))).mul a

variable {u c : K} {j : ℕ}

namespace OpenAt
variable (h : OpenAt u c)
include h

lemma back (m : 0 < j) :
    Tip (1-rel c*dot u^j) 0 (1-c⁻¹*u^j) :=
  Tip.one.minus ((rel_tip h.cz).mul ((Tip.along u).pow j))

lemma boundary (m : 0 < j) :
    Tip ((onset u c).boundary j) 0 (arm u c⁻¹ j)⁻¹ := by
  have b := (h.back m).inv (h.live _ m)
  have a := Tip.one.minus ((Tip.along u).pow j)
  rw [inv_arm,div_eq_mul_inv,mul_comm]
  simpa only [onset,Paint.bath,neg_zero] using b.mul a

lemma ray (m : 0 < j) : Tip ((onset u c).ray j) 0 (arm u c j) := by
  have e := Tip.one.minus ((alpha_tip c).mul ((Tip.along u).pow j))
  rw [one_mul] at e
  have b := e.inv (h.free _ m)
  have a := Tip.one.minus ((Tip.along c).mul ((Tip.along u).pow j))
  simp only [onset,Paint.bath,rel_c h.cz,arm,div_eq_mul_inv]
  rw [mul_comm (1-c*u^j)]
  simpa only [neg_zero] using b.mul a

lemma edge (m : 0 < j) :
    Tip ((onset u c).localEdge j) 0 ((1-c⁻¹*u^j)⁻¹ * (c⁻¹-u^j)) := by
  have e := (h.back m).inv (h.live _ m)
  simpa only [onset,Paint.bath,neg_zero] using
    e.mul ((rel_tip h.cz).minus ((Tip.along u).pow j))

lemma joins (m : 0 < j) :
    ∃ z : K, Tip (tie (onset u c) j) 0 z := by
  have e := (rel_tip h.cz).mul ((h.boundary m).pow 2)
  have ne : (arm u c⁻¹ j)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero (h.live _ m) (h.free _ m))
  have g := (h.edge m).div e (mul_ne_zero (inv_ne_zero h.cz) (pow_ne_zero _ ne))
  rw [sub_zero] at g
  exact ⟨_,g⟩

lemma vertex (s : Site) {I : Block} (i : TwigTree.good I) :
    Tip (activity (onset u c) s I) s.w (-c⁻¹ * intens u c s I) := by
  have z := (Tip.empty 0).minus (rel_tip h.cz)
  rw [zero_sub,zero_sub] at z
  have f := dyer (fun _ j => h.ray j) s.good
  have e := dyer (fun _ j => h.boundary j) i
  simpa only [activity,intens,Paint.dye,road,mul_one,mul_assoc,onset,Paint.bath] using
    ((z.twist (Tip.degree s.w)).mul f).mul e

end OpenAt

end Coin


end Atlas
end LeafSplit
end
