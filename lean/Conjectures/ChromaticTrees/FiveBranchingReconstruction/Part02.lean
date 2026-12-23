import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part01

/- Percolation -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

namespace Percolation

def geo (z : R) : ℕ → R
  | 0 => 1
  | i+1 => 1 + z * geo z i

def keep (z : K) (i : ℕ) := (geo z i)⁻¹
def color (z r : K) := 1+z-r*z
def focus (z r : K) := center (r*color z r - 1) (-(r^2*z))

variable (z r : K)

lemma step (i : ℕ) :
    (focus z r).base i = r^i * geo z i ∧
    (focus z r).fixTerm i = r^i * (geo z i - r*(geo z i-1)) := by
  induction i with
  | zero =>
    rw [fixTerm,pen_zero]
    simp [base,row,focus,center,geo]
  | succ i ih =>
    have e (p : Lens K) :
        p.fixTerm (i+1) = p.fixTerm i+p.x*p.base i ∧
        p.base (i+1) = p.fixTerm (i+1)-p.h*p.base i := by
      constructor
      · exact p.pen_next _
      · simp only [base,fixTerm,row,pen,nextRow]
        ring
    rw [(e (focus z r)).2,(e (focus z r)).1,ih.1,ih.2,pow_succ,geo]
    simp only [focus,center,color]
    constructor <;> ring

def Safe (z : K) := z ≠ 0 ∧ ∀ i, geo z i ≠ 0

variable {z r}

lemma stable (h : Safe z) (g : r ≠ 0) :
    Center.Stable (r*color z r-1) (-(r^2*z)) := by
  intro i
  change (focus z r).base i ≠ 0
  rw [(step _ _ _).1]
  exact mul_ne_zero (pow_ne_zero _ g) (h.2 i)


lemma ratio_fix (h : Safe z) (g : r ≠ 0) (i : ℕ) :
    (focus z r).fixTerm i / (focus z r).base i = 1-r*(1-keep z i) := by
  rw [(step _ _ _).1,(step _ _ _).2,keep]
  have a := h.2 i
  field_simp
  <;> ring

lemma scaled (h : Safe z) (g : r ≠ 0) (i k : ℕ) (x : K) :
    r^(i+k)*x / (focus z r).base i = r^k * keep z i * x := by
  rw [(step _ _ _).1,pow_add,keep]
  have a := h.2 i
  field_simp

end Percolation
end Lens
end LeafSplit
end

/- DrawTree -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {z x : Fin n} {k : ℕ}

/-- Move the last endpoint of a path along unary vertices until the next fork. -/
lemma traceStem (ht : G.IsTree) (h : Span G A v B w D k)
    (hb : full G B) (hw : w ∈ B) (hz : z ∈ B)
    (hd : 3 ≤ (near G B z).card + if z = w then 1 else 0) :
    ∃ C x l, C ⊆ B ∧ x ∈ C ∧ full G C ∧ 2 ≤ (near G C x).card ∧ Span G A v C x D l := by
  induction B using Finset.strongInductionOn generalizing w k with
  | _ B ih =>
    by_cases t : 2 ≤ (near G B w).card
    · exact ⟨B,w,k,Subset.rfl,hw,hb,t,h⟩
    have n : z ≠ w := by
      intro a
      subst z
      simp at hd
      omega
    have ns : B ≠ {w} := fun e => n (mem_singleton.mp (e ▸ hz))
    obtain ⟨C,x,j,rfl⟩ := pop ht hb hw ns (by omega)
    have hz' : z ∈ C :=
      (mem_union.mp hz).resolve_left (fun e => n (mem_singleton.mp e))
    rw [j.degreeR ht hz',if_neg n,add_zero] at hd
    obtain ⟨E,y,l,he,hy,hg,hc,s⟩ :=
      ih C j.smallerR (.step j h) j.right j.snd hz' hd
    exact ⟨E,y,l,he.trans subset_union_right,hy,hg,hc,s⟩

/-- A compressed drawing exists with any prescribed root, with the exact
number of incidences at the root, even for a subtree. -/
theorem exists_draw (ht : G.IsTree) (ha : full G A) (hv : v ∈ A) :
    ∃ a, Draw G A v a ∧ a.width = (near G A v).card := by
  induction A using Finset.strongInductionOn generalizing v with
  | _ A ih =>
    by_cases h : ∀ z ∈ A, z ≠ v → (near G A z).card ≤ 2
    · obtain ⟨L,s,e⟩ := spider_of ht ha hv h
      exact ⟨.fan L,.fan s,e⟩
    push Not at h
    obtain ⟨z,hz,hne,hd⟩ := h
    obtain ⟨P,Q,w,j,hz',rfl⟩ := toward ht ha hv hz hne.symm
    rw [j.degreeR ht hz'] at hd
    obtain ⟨C,x,l,he,hx,hf,hc,s⟩ := traceStem ht (.direct j) j.right j.snd hz' hd
    obtain ⟨a,f,fa⟩ := ih P j.smaller j.left j.fst
    obtain ⟨b,g,gb⟩ := ih C (lt_of_le_of_lt he j.smallerR) hf hx
    refine ⟨.link a b l,.link f g (by omega) s,?_⟩
    rw [Shape.width,fa,j.degree ht j.fst,if_pos rfl]

end Lens
end LeafSplit
end

/- DrawDegree -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {k : ℕ}

def countAway (p : ℕ → ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :=
  ∑ w ∈ A, if w = v then 0 else p (near G A w).card

lemma newDegree (ht : G.IsTree) (j : Join G A B v w) (p : ℕ → ℕ) :
    countAway p G (A ∪ B) v = countAway p G A v + (countAway p G B w +
      p ((near G B w).card + 1)) := by
  rw [countAway,sum_union j.dj]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [j.degree ht hx]
    split <;> simp
  rw [countAway,← sum_ite_eq_of_mem B w (fun _ => p ((near G B w).card+1)) j.snd,
    ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [ite_eq_right (show x ≠ v from fun e => j.nright (e ▸ hx)),j.degreeR ht hx]
  by_cases hj : x = w
  · subst x; simp
  · simp [hj,Ne.symm hj]

lemma stemDegree (ht : G.IsTree) (s : Span G A v B w D k)
    (p : ℕ → ℕ) (h₂ : p 2 = 0) :
    (near G D v).card = (near G A v).card + 1 ∧
    countAway p G D v = countAway p G A v + (countAway p G B w +
      p ((near G B w).card + 1)) := by
  induction s with
  | direct j =>
    exact ⟨by rw [j.degree ht j.fst,ite_eq_left rfl],newDegree ht j p⟩
  | step j _ ih =>
    rw [ih.1,ih.2,newDegree ht j,j.degree ht j.fst,ite_eq_left rfl,near_self]
    simp [countAway,h₂]

lemma drawDegree (ht : G.IsTree) {a : Shape} (f : Draw G A v a)
    (p : ℕ → ℕ) (h : ∀ i ≤ 2, p i = 0) :
    (near G A v).card = a.width ∧
    countAway p G A v = (a.inner.map (fun j => p (j+2))).sum := by
  induction f with
  | fan s =>
    obtain ⟨j,k⟩ := spider_degrees ht s
    refine ⟨j,?_⟩
    rw [Shape.inner,Multiset.map_zero,Multiset.sum_zero,countAway]
    refine Finset.sum_eq_zero fun x hx => ?_
    split
    · rfl
    · next h' => exact h _ (k x hx h')
  | @link A B D v w a b k _ _ r s ih ig =>
    obtain ⟨d,c⟩ := stemDegree ht s p (h 2 le_rfl)
    rw [d,ih.1,Shape.width,c,ih.2,ig.1,ig.2,Shape.inner,Multiset.map_cons,
      Multiset.map_add,Multiset.sum_cons,Multiset.sum_add,show b.width-1+2=b.width+1 by omega]
    exact ⟨rfl,by omega⟩

end Lens
end LeafSplit
end

/- Duo -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- Two possible colors and one interaction for each unordered pair.
The entries are allowed to have either sign. -/
structure Duo (K : Type) where
  x : K
  y : K
  a : K
  e : K
  b : K

namespace Duo

variable {K : Type} [Field K] (p : Duo K)

def Good := p.e ≠ 0 ∧ p.a ≠ p.e ∧ p.b ≠ p.e
def leftVal := (p.a - p.e) * p.x / p.e
def rightVal := (p.b - p.e) * p.y / p.e
def cost (i : ℕ) := p.e / (p.a-p.e) * p.leftVal^i + p.e / (p.b-p.e) * p.rightVal^i

def read (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) : K × K :=
  (p.e^A.card / (p.a-p.e) * root p.leftVal p.cost G A v,
   p.e^A.card / (p.b-p.e) * root p.rightVal p.cost G A v)

def act (g : K × K) : K × K :=
  (p.a*g.1+p.e*g.2,p.e*g.1+p.b*g.2)

def tip : K × K := (p.x,p.y)
def fold (g h : K × K) := g * p.act h

lemma resolve (ht : G.IsTree) (hv : v ∈ A) :
    total p.cost G A = p.e / (p.a-p.e) * root p.leftVal p.cost G A v +
      p.e / (p.b-p.e) * root p.rightVal p.cost G A v := by
  rw [total, root, root, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  obtain ⟨C,hc,hv⟩ := covers ht hs hv
  rw [expose _ _ ht hs hc hv,expose _ _ ht hs hc hv,blockWt,← mul_prod_erase _ _ hc]
  rw [← mul_assoc,← mul_assoc,← add_mul]
  rfl

variable {p}

lemma single (h : p.Good) (G : SimpleGraph (Fin n)) (v : Fin n) :
    p.read G {v} v = p.tip := by
  obtain ⟨e,a,b⟩ := h
  have ha := sub_ne_zero.mpr a
  have hb := sub_ne_zero.mpr b
  simp only [read,card_singleton,pow_one,root_tip,leftVal,rightVal,tip,Prod.mk.injEq]
  constructor <;> field_simp

lemma step (h : p.Good) (ht : G.IsTree) (j : Join G A B v w) :
    p.read G (A ∪ B) v = p.fold (p.read G A v) (p.read G B w) := by
  obtain ⟨e,a,b⟩ := h
  have ha := sub_ne_zero.mpr a
  have hb := sub_ne_zero.mpr b
  simp only [read,root_join _ _ ht j,resolve p ht j.snd,card_union_of_disjoint j.dj,
    pow_add,fold,act,Prod.mk_mul_mk,Prod.mk.injEq]
  constructor <;> field_simp <;> ring

lemma close (ht : G.IsTree) (hv : v ∈ A) :
    (p.read G A v).1 + (p.read G A v).2 = p.e^A.card / p.e * total p.cost G A := by
  by_cases e : p.e = 0
  · have hc := Finset.card_ne_zero.mpr ⟨_,hv⟩
    simp [read,e,zero_pow hc]
  rw [resolve p ht hv, read]
  simp only [div_eq_mul_inv]
  field_simp
  <;> ring

theorem invariant (p : Duo K) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) (v w : Fin n) :
    (p.read G univ v).1 + (p.read G univ v).2 =
    (p.read H univ w).1 + (p.read H univ w).2 := by
  rw [close ht (mem_univ v),close hu (mem_univ w),from_csf p.cost ht hu hs]

end Duo
end LeafSplit
end

/- DuoTree -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Duo
open Lens

variable {K : Type} [Field K] (p : Duo K)
variable {i k : ℕ} {L : Multiset ℕ}

def chain (x : K × K) : ℕ → K × K
  | 0 => x
  | j+1 => p.fold p.tip (chain x j)

def arm (i : ℕ) := p.act (p.chain p.tip (i-1))

def process : Shape → K × K
  | .fan L => p.tip * (L.map p.arm).prod
  | .link a b k => p.fold (process a) (p.chain (process b) k)

lemma chain_step (s : K × K) (k : ℕ) :
    p.chain (p.fold p.tip s) k = p.chain s (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chain,ih]; rfl

variable {p}

lemma across (hp : p.Good) (ht : G.IsTree) (h : Span G A v B w D k) :
    p.read G D v = p.fold (p.read G A v) (p.chain (p.read G B w) k) := by
  induction h with
  | direct h => exact step hp ht h
  | step h _ ih =>
    rw [ih,step hp ht h,single hp,chain_step]

lemma along (hp : p.Good) (ht : G.IsTree) (h : Stick G B w k) :
    p.read G B w = p.chain p.tip (k-1) := by
  induction h with
  | one => exact single hp _ _
  | @step B x y k h j ih =>
    have := h.pos
    rw [step hp ht j,single hp,ih,show k+1-1=k-1+1 by omega,chain]

lemma bunch (hp : p.Good) (ht : G.IsTree) (s : Spider G v A L) :
    p.read G A v = p.tip * (L.map p.arm).prod := by
  induction s with
  | one => simp [single hp]
  | add _ t j ih =>
    rw [step hp ht j,ih,along hp ht t,fold,Multiset.map_cons,Multiset.prod_cons,arm]
    ac_rfl

lemma extract {a : Shape} (hp : p.Good) (ht : G.IsTree) (h : Draw G A v a) :
    p.read G A v = p.process a := by
  induction h with
  | fan t => exact bunch hp ht t
  | link _ _ _ h ih ig =>
    rw [across hp ht h,ih,ig,process]

theorem same {a b : Shape} (hp : p.Good) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b) :
    (p.process a).1 + (p.process a).2 = (p.process b).1 + (p.process b).2 := by
  rw [← extract hp ht f,← extract hp hu g,p.invariant ht hu hs v w]

end Duo
end LeafSplit
end

/- Spin -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin

variable {K : Type} [Field K] (r t u : K)

def model : Duo K :=
  ⟨-r/t^2,1,t^2*(1-u/r),t*(1-u),1-r*u⟩

def diag (a : K) : K × K := (a,a)

lemma diag_mul (x y : K) : diag (x*y) = diag x * diag y := rfl
lemma diag_one : diag (1:K) = 1 := rfl
lemma pull (v : K) (s : K × K) :
    (model r t u).act (diag v * s) = diag v * (model r t u).act s := by
  ext <;> simp [model, Duo.act, diag] <;> ring

/-- Passing through a degree-two vertex multiplies the two length parameters. -/
lemma transmit (hr : r ≠ 0) (ht : t ≠ 0) (v : K) (s : K × K) :
    (model r t u).act ((model r t v).fold (model r t v).tip s) =
      diag (1-r) * (model r t (u*v)).act s := by
  ext <;> simp only [model, Duo.fold, Duo.act, Duo.tip,
    diag,Prod.fst_mul,Prod.snd_mul] <;> field_simp <;> ring

lemma through (hr : r ≠ 0) (ht : t ≠ 0) (s : K × K) (k : ℕ) :
    (model r t u).act ((model r t u).chain s k) =
      diag ((1-r)^k) * (model r t (u^(k+1))).act s := by
  induction k generalizing s with
  | zero => rw [Duo.chain,pow_zero,diag_one,one_mul,pow_one]
  | succ k ih =>
    rw [← (model r t u).chain_step,ih,transmit r t _ hr ht,pow_succ (1-r),
      pow_succ u (k+1),diag_mul,mul_assoc]

def leaf (r t c z : K) : K × K :=
  ((t-r)*(1-c*z),(t-r)/t*(1-r*c*z))

lemma endLeg (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) :
    (model r t u).act (model r t u).tip = leaf r t ((1-t)/(r-t)) u := by
  have hn := sub_ne_zero.mpr h
  ext <;> simp [model,Duo.act,Duo.tip,leaf] <;> field_simp <;> ring

lemma length (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) {k : ℕ} (hk : 0 < k) :
    (model r t u).arm k =
      diag ((1-r)^(k-1)) * leaf r t ((1-t)/(r-t)) (u^k) := by
  rw [Duo.arm,through r t u hr ht,Nat.sub_add_cancel hk]
  exact congrArg (_ * ·) (endLeg r t (u^k) hr ht h)

end Spin
end LeafSplit
end

/- Values -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- Two independent markers. The unmarked value for a component of
order i is −(−z)^i. Its sum on a nontrivial tree is zero. -/
structure Values (R : Type) [CommRing R] where
  x : R
  y : R
  z : R

abbrev Series (R : Type) [CommRing R] := R[X][X]

def fix (r : R) : Series R := C (C r)
def α : Series R := X
def β : Series R := C X

namespace Values
variable (c : Values R)

def costs (k : ℕ) : Series R :=
  α * fix c.x ^ k + β * fix c.y ^ k - (-fix c.z)^k

structure State (R : Type) [CommRing R] where
  l : Series R
  r : Series R
  h : Series R

namespace State
variable (a b : State R)

def marked : Series R := α * a.l + β * a.r
def closed : Series R := a.marked + a.h
def join : State R :=
  ⟨a.l * (b.l + b.closed), a.r * (b.r + b.closed), a.h * b.marked⟩
end State

def initial : State R := ⟨fix c.x, fix c.y,fix c.z⟩

def measure (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) : State R :=
  ⟨root (fix c.x) c.costs G A v, root (fix c.y) c.costs G A v,
   -root (-fix c.z) c.costs G A v⟩

theorem atTip (G : SimpleGraph (Fin n)) (v : Fin n) :
    c.measure G {v} v = c.initial := by
  simp [measure,initial,root_tip]

theorem close_eq (ht : G.IsTree) (hv : v ∈ A) :
    (c.measure G A v).closed = total c.costs G A := by
  unfold measure State.closed State.marked
  dsimp only
  rw [total,root,root,root,mul_sum,mul_sum,← sum_neg_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨D,hD,hd⟩ := covers ht (mem_powerset.mp hs) hv
  rw [expose _ _ ht (mem_powerset.mp hs) hD hd,expose _ _ ht (mem_powerset.mp hs) hD hd,
    expose _ _ ht (mem_powerset.mp hs) hD hd,blockWt,← mul_prod_erase _ _ hD]
  unfold costs
  ring

theorem combine_eq (ht : G.IsTree) (h : Join G A B v w) :
    c.measure G (A ∪ B) v = (c.measure G A v).join (c.measure G B w) := by
  have a := c.close_eq ht h.snd
  simp only [measure,State.join,State.closed,State.marked] at a ⊢
  rw [root_join _ _ ht h,root_join _ _ ht h,root_join _ _ ht h,← a]
  congr 1
  ring

theorem fromShape (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ m, countS G m = countS H m)
    (v w : Fin n) :
    (c.measure G univ v).closed = (c.measure H univ w).closed := by
  rw [c.close_eq ht (mem_univ _),c.close_eq hu (mem_univ _)]
  exact from_csf _ ht hu hs
end Values
end LeafSplit

noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

def zz (p : Series R) := (p.coeff 0).coeff 0
def az (p : Series R) := (p.coeff 1).coeff 0
def zb (p : Series R) := (p.coeff 0).coeff 1
def ab (p : Series R) := (p.coeff 1).coeff 1

variable (P Q : Series R) (r : R)

theorem zz_add : zz (P+Q) = zz P+zz Q := by simp [zz]
theorem az_add : az (P+Q) = az P+az Q := by simp [az]
theorem zb_add : zb (P+Q) = zb P+zb Q := by simp [zb]
theorem ab_add : ab (P+Q) = ab P+ab Q := by simp [ab]

private theorem prod0 {S : Type} [CommRing S] (p q : S[X]) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul,show (antidiagonal (0:ℕ)) = {(0,0)} by decide]
  simp

private theorem prod1 {S : Type} [CommRing S] (p q : S[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul,show (antidiagonal (1:ℕ)) = {(0,1),(1,0)} by decide]
  simp

theorem zz_mul : zz (P*Q) = zz P * zz Q := by simp only [zz,prod0]
theorem az_mul : az (P*Q) = zz P * az Q + az P * zz Q := by
  simp only [az,zz,prod1,prod0,coeff_add]
theorem zb_mul : zb (P*Q) = zz P * zb Q + zb P * zz Q := by
  simp only [zb,zz,prod1,prod0]
theorem ab_mul :
    ab (P*Q) = zz P*ab Q + zb P*az Q + (az P*zb Q + ab P*zz Q) := by
  simp only [ab,az,zb,zz,prod1,coeff_add]

namespace Values.State
variable (s : Values.State R)

theorem zmark : zz s.marked = 0 := by
  simp only [marked,zz_add,zz_mul]
  simp [α,β,zz]
theorem amark : az s.marked = zz s.l := by
  simp only [marked,az_add,az_mul]
  simp [α,β,zz,az]
theorem bmark : zb s.marked = zz s.r := by
  simp only [marked,zb_add,zb_mul]
  simp [α,β,zz,zb]
theorem abmark : ab s.marked = zb s.l + az s.r := by
  simp only [marked,ab_add,ab_mul]
  simp [α,β,ab,zz,az,zb,coeff_one]
theorem zclose : zz s.closed = zz s.h := by rw [closed,zz_add,zmark,zero_add]
theorem aclose : az s.closed = zz s.l + az s.h := by rw [closed,az_add,amark]
theorem bclose : zb s.closed = zz s.r + zb s.h := by rw [closed,zb_add,bmark]
theorem abclose : ab s.closed = zb s.l + az s.r + ab s.h := by rw [closed,ab_add,abmark]
end Values.State
end LeafSplit
end
end

/- Bridge -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- Values at the two markers, followed by the two directional derivatives
multiplied by the difference of the marker variables. -/
structure Pair (R : Type) where
  u : R
  v : R
  p : R
  q : R

namespace Values

variable (c : Values R) {s t : State R} {f g : Pair R}

def base (c : Values R) : Pair R := ⟨c.x,c.y,0,0⟩

def mul (f g : Pair R) : Pair R :=
  ⟨f.u*g.u,f.v*g.v,f.u*g.p+f.p*g.u,f.v*g.q+f.q*g.v⟩

def reads (s : State R) : Pair R :=
  ⟨zz s.l, zz s.r,(c.x-c.y)*zb s.l,(c.x-c.y)*az s.r⟩

def sends (s : State R) : Pair R :=
  ⟨zz (s.l+s.closed),zz (s.r+s.closed),
    (c.x-c.y)*zb (s.l+s.closed),(c.x-c.y)*az (s.r+s.closed)⟩

theorem reads_join (s t : State R) :
    c.reads (s.join t) = mul (c.reads s) (c.sends t) := by
  simp only [reads,mul,State.join,sends,zz_mul,az_mul,zb_mul]
  congr 1 <;> ring

theorem reads_init : c.reads c.initial = c.base := by
  simp [reads,initial,base,fix,zz,az,zb,coeff_C]

def Quiet (s : State R) := zz s.h = 0 ∧ az s.h = 0 ∧ zb s.h = 0

theorem passive (s t : State R) : zz (s.join t).h = 0 := by
  simp [State.join,zz_mul,State.zmark]

theorem quiet (h : zz s.h = 0) (t : State R) : Quiet (s.join t) := by
  refine ⟨passive _ _,?_,?_⟩
  · simp [State.join,az_mul,h,State.zmark]
  · simp [State.join,zb_mul,h,State.zmark]

theorem fork (h : Quiet s) (t : State R) : ab (s.join t).h = 0 := by
  simp only [State.join,ab_mul,h.1,h.2.1,h.2.2,State.zmark]
  ring

theorem read_closed (hh : ab s.h = 0) (h : c.reads s = f) :
    (c.x-c.y)*ab s.closed = f.p+f.q := by
  subst f
  rw [State.abclose,hh,add_zero,mul_add]
  rfl

/-- Connecting the fork to the parent through k interior vertices. -/
def bridge (f : Pair R) (k : ℕ) : Pair R :=
  let D := c.x^k * (c.x+c.z) - c.y^k * (c.y+c.z)
  ⟨c.x^k*f.u, c.y^k*f.v, c.x^k*f.p+f.v*D, c.y^k*f.q+f.u*D⟩

theorem sends_zero (h : Quiet s) : c.sends s = c.bridge (c.reads s) 0 := by
  simp only [sends,zz_add,State.zclose,h.1,add_zero,zb_add,az_add,State.aclose,
    State.bclose,h.2.1,h.2.2,bridge,reads,pow_zero,one_mul]
  congr 1 <;> ring

theorem sends_step (hs : zz s.h = 0) (j : ℕ)
    (h₀ : zz s.l = c.x^j*f.u) (h₁ : zz s.r = c.y^j*f.v)
    (h : c.sends s = c.bridge f j) :
    c.sends (c.initial.join s) = c.bridge f (j+1) := by
  have hl := congrArg Pair.p h
  have hr := congrArg Pair.q h
  simp only [sends,bridge] at hl hr
  simp only [sends,zz_add,State.zclose,passive,add_zero,zb_add,az_add,
    State.aclose,State.bclose,State.join,zz_mul,zb_mul,az_mul,initial,State.zmark,
    State.amark,State.bmark,zero_mul,State.zclose,hs,bridge,pow_succ]
  have zf (r : R) : zz (fix r) = r := by simp [zz,fix]
  have af (r : R) : az (fix r) = 0 := by simp [az,fix,coeff_C]
  have bf (r : R) : zb (fix r) = 0 := by simp [zb,fix,coeff_C]
  simp only [zf,af,bf,h₀,h₁,add_zero,zero_add,zero_mul,mul_zero]
  rw [zb_add,State.bclose,h₁] at hl
  rw [az_add,State.aclose,h₀] at hr
  congr 1
  · ring
  · ring
  · linear_combination c.x*hl
  · linear_combination c.y*hr

def stem (s : State R) : ℕ → State R
  | 0 => s
  | j+1 => c.initial.join (stem s j)

theorem pass_stem (h : Quiet s) (j : ℕ) :
    zz (c.stem s j).h = 0 ∧
    zz (c.stem s j).l = c.x^j*(c.reads s).u ∧
    zz (c.stem s j).r = c.y^j*(c.reads s).v ∧
    c.sends (c.stem s j) = c.bridge (c.reads s) j := by
  induction j with
  | zero => exact ⟨h.1, by simp [reads,stem], by simp [reads,stem],c.sends_zero h⟩
  | succ k ih =>
    rw [stem]
    refine ⟨passive _ _,?_,?_,c.sends_step ih.1 k ih.2.1 ih.2.2.1 ih.2.2.2⟩
    · simp only [State.join,initial,zz_mul,zz_add,State.zclose,ih.1,ih.2.1,
        show zz (fix c.x) = c.x by simp [zz,fix],add_zero,pow_succ]
      ring
    · simp only [State.join,initial,zz_mul,zz_add,State.zclose,ih.1,ih.2.2.1,
        show zz (fix c.y) = c.y by simp [zz,fix],add_zero,pow_succ]
      ring

end Values
end LeafSplit
end

/- Frame -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- A cut starts at order a on the child side, with l leaves.
The path from this child to its parent has k interior points. -/
structure Cut where
  a : ℕ
  l : ℕ
  k : ℕ
  deriving DecidableEq

/-- Rooted decompositions of any size. Only the root can still acquire more
neighbours. All other branching sites have at least two children. -/
inductive Frame (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Fin n → ℕ → Multiset ℕ → Multiset Cut → Prop
  | bud {A v L} (p : Spider G v A L) : Frame G A v L.card L 0
  | grow {A v B w D i j L M E F k}
      (parent : Frame G A v i L E) (child : Frame G B w j M F) (hj : 2 ≤ j)
      (s : Span G A v B w D k) :
      Frame G D v (i+1) (L+M) (⟨B.card,M.card,k⟩ ::ₘ (E+F))

variable {i j k : ℕ} {L M : Multiset ℕ} {E F : Multiset Cut}

theorem span_order (h : Span G A v B w D k) :
    D.card = A.card + B.card + k := by
  induction h with
  | direct h => rw [card_union_of_disjoint h.dj,Nat.add_zero]
  | step j _ ih => rw [ih,card_union_of_disjoint j.dj,card_singleton]; omega

theorem Frame.holds (h : Frame G A v i L E) :
    v ∈ A ∧ ∀ e ∈ E, e.a+e.k < A.card ∧ e.l ≤ L.card := by
  induction h with
  | bud p =>
    refine ⟨?_,by simp⟩
    induction p with
    | one => simp
    | add _ _ h _ => exact mem_union_left _ h.fst
  | @grow A v B w D i j L M E F k p q hj s hp hq =>
    have ha := card_pos.mpr (show A.Nonempty from ⟨v,hp.1⟩)
    refine ⟨?_,?_⟩
    · clear p q hp hq ha
      induction s with
      | direct h => exact mem_union_left _ h.fst
      | step _ _ ih => exact ih
    intro e he
    rw [span_order s, Multiset.card_add]
    rcases Multiset.mem_cons.mp he with rfl|h
    · simp only
      omega
    rcases Multiset.mem_add.mp h with h|h
    · have := hp.2 e h
      omega
    have := hq.2 e h
    omega

namespace Values
variable (c : Values R)

theorem stem_step (s : State R) (k : ℕ) :
    c.stem (c.initial.join s) k = c.stem s (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stem,ih]
    rfl

theorem across (ht : G.IsTree) (h : Span G A v B w D k) :
    c.measure G D v = (c.measure G A v).join (c.stem (c.measure G B w) k) := by
  induction h with
  | direct h => exact c.combine_eq ht h
  | step h _ ih =>
    rw [ih,c.combine_eq ht h,c.atTip,c.stem_step]

theorem onStick (ht : G.IsTree) (h : Stick G B w k) :
    c.measure G B w = c.stem c.initial (k-1) := by
  induction h with
  | one => exact c.atTip _ _
  | @step B x y k h j ih =>
    have := h.pos
    rw [c.combine_eq ht j, c.atTip, ih,show k+1-1=k-1+1 by omega,stem]

def Ready (s : State R) (i : ℕ) : Prop :=
  (1 ≤ i → zz s.h = 0) ∧ (2 ≤ i → Quiet s) ∧ (3 ≤ i → ab s.h = 0)

theorem ready_join {s : State R} (h : Ready s i) (t : State R) :
    Ready (s.join t) (i+1) := by
  exact ⟨fun _ => passive _ _,fun a => quiet (h.1 (by omega)) t,
    fun a => fork (h.2.1 (by omega)) t⟩

theorem ready (ht : G.IsTree) (h : Frame G A v i L E) : Ready (c.measure G A v) i := by
  induction h with
  | bud p =>
    induction p with
    | one => simp [Ready]
    | add _ _ h ih =>
      rw [c.combine_eq ht h, Multiset.card_cons]
      exact ready_join ih _
  | grow _ _ _ h ih _ =>
    rw [c.across ht h]
    exact ready_join ih _

def leg (k : ℕ) := c.sends (c.stem c.initial (k-1))

theorem leg_base (s : State R) :
    (c.sends s).u = zz s.l + zz s.h ∧ (c.sends s).v = zz s.r + zz s.h := by
  simp [sends,zz_add,State.zclose]

theorem leg_vals (h : 0 < k) :
    (c.leg k).u = c.x^(k-1)*(c.x+c.z) ∧
    (c.leg k).v = c.y^(k-1)*(c.y+c.z) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [leg, Nat.add_sub_cancel]
    clear h
    induction k with
    | zero => simp [stem,sends,initial,zz,fix,State.closed,
        State.marked,α,β]
    | succ k ih =>
      have H := c.leg_base (c.initial.join (c.stem c.initial k))
      have Z := c.leg_base (c.stem c.initial k)
      rw [Z.1,Z.2] at ih
      rw [stem,H.1,H.2,passive,add_zero,add_zero]
      simp only [State.join,zz_mul,zz_add,State.zclose,ih.1,ih.2]
      simp only [initial,
        show zz (fix c.x) = c.x by simp [zz,fix],
        show zz (fix c.y) = c.y by simp [zz,fix],pow_succ]
      constructor <;> ring

end Values
end LeafSplit
end

/- Reduced -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K] (r t u : K)

def skipped : Shape → ℕ
  | .fan L => (L.map (fun i => i-1)).sum
  | .link a b k => skipped a + skipped b + k

def leaves : Shape → ℕ
  | .fan L => L.card
  | .link a b _ => leaves a + leaves b

def edge (k : ℕ) : Duo K := model r t (u^(k+1))
def endpoint (k : ℕ) := leaf r t ((1-t)/(r-t)) (u^k)

def reduced : Shape → K × K
  | .fan L => (model r t u).tip * (L.map (endpoint r t u)).prod
  | .link a b k => reduced a * (edge r t u k).act (reduced b)

lemma arms (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) {L : Multiset ℕ}
    (s : Spider G v A L) :
    (L.map (model r t u).arm).prod =
      diag ((1-r)^(skipped (.fan L))) * (L.map (endpoint r t u)).prod := by
  induction s with
  | one => simp [skipped,diag_one]
  | add _ g _ ih =>
    simp only [skipped,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      pow_add,diag_mul,length r t u hr ht h g.pos,endpoint]
    simp only [skipped,endpoint] at ih
    rw [ih]
    ac_rfl

lemma evaluate (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) {a : Shape} (f : Draw G A v a) :
    (model r t u).process a =
      diag ((1-r)^skipped a) * reduced r t u a := by
  induction f with
  | fan s =>
    rw [Duo.process,arms r t u hr ht h s,reduced]
    ac_rfl
  | link _ _ _ _ ih ig =>
    rw [Duo.process,Duo.fold,through r t u hr ht,ih,ig,pull,reduced,edge,skipped,
      pow_add (1-r),pow_add (1-r),diag_mul,diag_mul]
    ac_rfl

lemma count {a : Shape} (f : Draw G A v a) :
    skipped a + leaves a + a.inner.card + 1 = A.card := by
  induction f with
  | fan s =>
    induction s with
    | one => simp [skipped,leaves,Shape.inner]
    | add _ g j ih =>
      have hk := g.pos
      have hs := g.size
      simp only [skipped,leaves,Shape.inner,Multiset.map_cons,Multiset.sum_cons,
        Multiset.card_cons,card_union_of_disjoint j.dj] at ih ⊢
      omega
  | link _ _ _ j ih ig =>
    simp only [skipped,leaves,Shape.inner,Multiset.card_cons,Multiset.card_add,span_order j]
    omega

def value (a : Shape) := (reduced r t u a).1 + (reduced r t u a).2

theorem invariant (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) (hr1 : r ≠ 1)
    (hg : (model r t u).Good)
    {a b : Shape} (hg₁ : G.IsTree) (hg₂ : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (hl : leaves a = leaves b) (hi : a.inner.card = b.inner.card) :
    value r t u a = value r t u b := by
  have hc := count f
  have hd := count g
  have he : skipped a = skipped b := by omega
  have hy := Duo.same hg hg₁ hg₂ hs f g
  rw [evaluate r t u hr ht h f,evaluate r t u hr ht h g,he] at hy
  simp only [diag,Prod.fst_mul,Prod.snd_mul,← mul_add] at hy
  exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hr1.symm)) hy

end Spin
end LeafSplit
end

/- Norm -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

/-- A binary interaction on the compressed tree. Here x is u to the
power given by the number of edges of the uncompressed path. -/
def gate (r i x : R) (v : R × R) : R × R :=
  ((1-x*i)*v.1+(1-x)*v.2, (1-x)*v.1+(1-r*x)*v.2)

def ray (r c u : R) (j : ℕ) : R × R := (1-c*u^j,1-r*c*u^j)

/-- The extra index counts yet unpaired incidences at the root. -/
def norm (r i t c u : R) : Shape → ℕ → R × R
  | .fan L, k => (-r*t^(L.card+k-2),1) * (L.map (ray r c u)).prod
  | .link a b j, k => norm r i t c u a (k+1) *
      gate r i (u^(j+1)) (norm r i t c u b 1)

variable {K : Type} [Field K] (r t u : K)

lemma gate_diag (i z a : K) (v : K × K) :
    gate r i z (diag a * v) = diag a * gate r i z v := by
  ext <;> simp [gate,diag] <;> ring

lemma turn (v : K × K) (j : ℕ) :
    (edge r t u j).act v =
      (t,1) * gate r r⁻¹ (u^(j+1)) ((t,1)*v) := by
  ext <;> simp [Duo.act,edge,model,gate,div_eq_mul_inv] <;> ring

lemma pack (ht : t ≠ 0) (L : Multiset ℕ) :
    (L.map (endpoint r t u)).prod =
      diag (((t-r)/t)^L.card) * (t^L.card,1) *
        (L.map (ray r ((1-t)/(r-t)) u)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp [diag_one]; rfl
  | cons k L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
        Multiset.card_cons,pow_succ,pow_succ,diag_mul]
    ext <;> simp [diag,endpoint,leaf,ray] <;> field_simp

lemma baseTurn (ht : t ≠ 0) (m k : ℕ) (h : 2 ≤ m+k) :
    (t^k,1) * (model r t u).tip * (t^m,1) =
      (-r*t^(m+k-2),1) := by
  ext
  · simp only [Prod.fst_mul,model,Duo.tip]
    field_simp
    rw [mul_assoc r,← pow_add, show 2+(m+k-2)=m+k by omega, pow_add]
    ring
  · simp [model,Duo.tip]

lemma liftNorm (ht : t ≠ 0) {a : Shape} (f : Draw G A v a) (k : ℕ)
    (h : 2 ≤ a.width+k) :
    (t^k,1) * reduced r t u a = diag (((t-r)/t)^leaves a) *
      norm r r⁻¹ t ((1-t)/(r-t)) u a k := by
  induction f generalizing k with
  | @fan A v L s =>
    unfold Shape.width at h
    rw [norm,leaves,reduced,pack r t u ht,← baseTurn r t u ht _ k h]
    ac_rfl
  | @link A B D v w a b j _ _ hb _ ia ib =>
    have ha : 2 ≤ a.width+(k+1) := by simp only [Shape.width] at h; omega
    have y := ib 1 (by omega)
    rw [pow_one] at y
    rw [norm,leaves,reduced,turn,y,gate_diag,pow_add ((t-r)/t),diag_mul]
    have f₁ := ia (k+1) ha
    rw [pow_succ] at f₁
    have e : (t^k*t,(1:K)) = (t^k,1)*(t,1) := by simp
    rw [e] at f₁
    conv_rhs => rw [mul_mul_mul_comm,← f₁]
    ac_rfl

end Spin
end LeafSplit
end

/- Readout -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

def sum (r i t c u : R) (a : Shape) :=
  (norm r i t c u a 0).1 + (norm r i t c u a 0).2

variable {K : Type} [Field K] (r t u : K) {c : K}

lemma allowed (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t)
    (hc : c = (1-t)/(r-t)) (hu : u ≠ 1) (hf : u ≠ r*c) (hg : u ≠ c) :
    (model r t u).Good := by
  have hj := sub_ne_zero.mpr h
  change t*(1-u) ≠ 0 ∧ t^2*(1-u/r) ≠ t*(1-u) ∧ 1-r*u ≠ t*(1-u)
  refine ⟨mul_ne_zero ht (sub_ne_zero.mpr hu.symm),?_,?_⟩
  · intro e
    apply hf
    rw [hc,← mul_div_assoc,eq_div_iff hj]
    rw [sq,mul_assoc] at e
    have q := mul_left_cancel₀ ht e
    have k := congrArg (fun x => x*r) q
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hr] at k
    linear_combination k
  · intro e
    apply hg
    rw [hc,eq_div_iff hj]
    linear_combination -e

lemma total {a : Shape} (ht : t ≠ 0) (f : Draw G A v a) (ha : 2 ≤ a.width) :
    value r t u a = ((t-r)/t)^leaves a * sum r r⁻¹ t ((1-t)/(r-t)) u a := by
  have q := liftNorm r t u ht f 0 (by omega)
  rw [pow_zero,show ((1,1) : K × K) = 1 by rfl,one_mul] at q
  rw [value,q,sum,mul_add]
  rfl

theorem readout (hr : r ≠ 0) (ht : t ≠ 0) (h : r ≠ t) (hr1 : r ≠ 1)
    (hc : c = (1-t)/(r-t)) (hu : u ≠ 1) (hf : u ≠ r*c) (hg : u ≠ c)
    {a b : Shape} (hg₁ : G.IsTree) (hg₂ : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (hl : leaves a = leaves b) (hi : a.inner.card = b.inner.card)
    (ha : 2 ≤ a.width) (hb : 2 ≤ b.width) :
    sum r r⁻¹ t c u a = sum r r⁻¹ t c u b := by
  have j := invariant r t u hr ht h hr1 (allowed r t u hr ht h hc hu hf hg)
    hg₁ hg₂ hs f g hl hi
  rw [total _ _ _ ht f ha,total _ _ _ ht g hb,hl] at j
  rw [hc]
  exact mul_left_cancel₀ (pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr h.symm) ht)) j

end Spin
end LeafSplit
end

/- WeightList -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

variable {a b : Shape}
lemma balance (f : Draw G A v a) :
    Spin.leaves a = a.width + a.inner.sum := by
  induction f with
  | fan s => simp [Spin.leaves,Shape.width,Shape.inner]
  | link _ _ _ _ ih ig =>
    rw [Spin.leaves,ih,ig,Shape.width,Shape.inner,Multiset.sum_cons,Multiset.sum_add]
    omega

lemma total_leaves (f : Draw G A v a) (ha : 2 ≤ a.width) :
    a.weights.sum + 2 = Spin.leaves a := by
  rw [balance f,Shape.weights,Multiset.sum_cons]
  omega

lemma treeDegree (ht : G.IsTree) (f : Draw G univ v a) (ha : 2 ≤ a.width)
    (p : ℕ → ℕ) (h : ∀ i ≤ 2, p i = 0) :
    (a.weights.map (fun j => p (j+2))).sum = ∑ w, p (G.degree w) := by
  have hd := drawDegree ht f p h
  rw [Shape.weights,Multiset.map_cons,Multiset.sum_cons,← hd.2,Nat.sub_add_cancel ha,
    ← hd.1,countAway,← sum_ite_eq_of_mem univ v (fun z => p (near G univ z).card) (mem_univ v),
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hj : y = v
  · subst y; simp [near_all]
  · simp [hj,Ne.symm hj,near_all]

lemma inner_pos (f : Draw G A v a) : ∀ i ∈ a.inner, 0 < i := by
  induction f with
  | fan s => simp [Shape.inner]
  | link _ _ _ _ ih ig =>
    intro i hi
    rw [Shape.inner,Multiset.mem_cons,Multiset.mem_add] at hi
    rcases hi with h|h|h
    · omega
    · exact ih i h
    · exact ig i h

lemma positive_weights (f : Draw G A v a) (ha : 3 ≤ a.width) : ∀ i ∈ a.weights, 0 < i := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with h|h
  · omega
  · exact inner_pos f _ h

lemma measure_degree (ht : G.IsTree) (f : Draw G univ v a) (ha : 3 ≤ a.width)
    (j : ℕ) :
    a.weights.count j =
      (univ.filter (fun y => j+2 = G.degree y ∧ 0 < j)).card := by
  by_cases hj : 0 < j
  · have q := treeDegree ht f (by omega)
      (fun i => if j+2 = i then 1 else 0) (by intro i hi; simp [show j+2 ≠ i by omega])
    simp only [hj,and_true]
    simp only [sum_boole, Nat.cast_id] at q
    rw [← q]
    clear q
    generalize a.weights = L
    induction L using Multiset.induction_on with
    | empty => simp
    | cons i L ih =>
      by_cases h : j = i
      · subst i; simp [ih,Nat.add_comm]
      · simp [ih,h,Ne.symm h,Multiset.count_cons]
  simp [hj,Multiset.count_eq_zero.mpr (show j ∉ a.weights from fun h =>
    hj (positive_weights f ha _ h))]

theorem degree_lists (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) :
    a.weights = b.weights := by
  apply Multiset.ext.mpr
  intro j
  rw [measure_degree ht f ha,measure_degree hu g hb]
  exact (stats ht hu hs).degrees (fun i => j+2 = i ∧ 0 < j)

end Lens
end LeafSplit
end

/- Reduction -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {a b : Shape} {m : ℕ} {J : SimpleGraph (Fin m)} {P : Finset (Fin m)} {x : Fin m}

lemma matchDrawing (ht : G.IsTree) (hu : J.IsTree)
    (f : Draw G A v a) (g : Draw J P x a) : Fits G J A P v x := by
  induction f generalizing P x with
  | fan s =>
    cases g with
    | fan t => exact spider_fits ht hu s t
  | link _ _ _ j ih ig =>
    cases g with
    | link q r _ k => exact span_fits ht hu j k (ih q) (ig r)

lemma drawHubs (ht : G.IsTree) (f : Draw G univ v a) (ha : 3 ≤ a.width) :
    a.weights.card = (hubs G).card := by
  have q := treeDegree ht f (by omega)
    (fun i => if 3 ≤ i then 1 else 0) (by intro i hi; simp [show ¬3 ≤ i by omega])
  simp only [sum_boole,Nat.cast_id] at q
  rw [hubs,← q]
  clear q
  have h := positive_weights f ha
  generalize a.weights = L at *
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    have hi := h i (by simp)
    have hl := ih (fun k e => h k (Multiset.mem_cons_of_mem e))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,
      ite_eq_left (show 3 ≤ i+2 by omega)]
    omega

def indist (a b : Shape) : Prop :=
  a.weights = b.weights ∧
  ∀ (K : Type) [Field K] (r t u c : K), r ≠ 0 → t ≠ 0 → r ≠ t → r ≠ 1 →
    c = (1-t)/(r-t) → u ≠ 1 → u ≠ r*c → u ≠ c →
      Spin.sum r r⁻¹ t c u a = Spin.sum r r⁻¹ t c u b

theorem sameDrawings (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) : indist a b := by
  have e := degree_lists ht hu hs f g ha hb
  refine ⟨e,?_⟩
  intro K inst r t u c hr hj h hr1 ec he ht₁ ht₂
  have hi : a.inner.card = b.inner.card := by
    have s := congrArg Multiset.card e
    simpa [Shape.weights] using s
  have hl : Spin.leaves a = Spin.leaves b := by
    rw [← total_leaves f (by omega),← total_leaves g (by omega),e]
  exact Spin.readout r t u hr hj h hr1 ec he ht₁ ht₂ ht hu hs f g hl hi (by omega) (by omega)

theorem reduction (ht : G.IsTree) (hu : J.IsTree)
    (hc : UniformPendant.same G J) (hv : v ∈ hubs G) (hx : x ∈ hubs J) :
    ∃ a b, Draw G univ v a ∧ Draw J univ x b ∧
      3 ≤ a.width ∧ 3 ≤ b.width ∧ a.weights.card = (hubs G).card ∧ indist a b := by
  have hn := same_order hc
  subst m
  have hs := ForestSignature.recover ht hu hc
  obtain ⟨a,f,fa⟩ := exists_draw ht (full_all ht) (mem_univ v)
  obtain ⟨b,g,gb⟩ := exists_draw hu (full_all hu) (mem_univ x)
  have ha : 3 ≤ a.width := by
    simpa [fa,near_all] using (mem_filter.mp hv).2
  have hb : 3 ≤ b.width := by
    simpa [gb,near_all] using (mem_filter.mp hx).2
  exact ⟨a,b,f,g,ha,hb,drawHubs ht f ha,sameDrawings ht hu hs f g ha hb⟩

end Lens
end LeafSplit
end
