import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part02
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part01

/- Transport -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {S : Type} [CommRing S] (f : R →+* S)

def twice : (R × R) →+* (S × S) :=
  (f.comp (RingHom.fst R R)).prod (f.comp (RingHom.snd R R))

lemma twice_pair (a b : R) : twice f (a,b) = (f a, f b) := rfl

lemma mapGate (r i z : R) (s : R × R) :
    twice f (gate r i z s) = gate (f r) (f i) (f z) (twice f s) := by
  rcases s with ⟨a,b⟩
  simp [gate,twice_pair]

lemma mapRay (r c u : R) (j : ℕ) :
    twice f (ray r c u j) = ray (f r) (f c) (f u) j := by
  simp [ray,twice_pair]

lemma mapNorm (r i t c u : R) (a : Shape) (k : ℕ) :
    twice f (norm r i t c u a k) =
      norm (f r) (f i) (f t) (f c) (f u) a k := by
  induction a generalizing k with
  | fan L =>
    rw [norm,norm,map_mul,twice_pair,map_mul,map_neg,map_pow,map_one,
      map_multiset_prod,Multiset.map_map]
    exact congrArg (_ * ·) (congrArg Multiset.prod
      (congrArg (fun g => L.map g) (funext (mapRay f r c u))))
  | link a b j ih ig => rw [norm,norm,map_mul,mapGate,map_pow,ih,ig]

lemma mapSum (r i t c u : R) (a : Shape) :
    f (sum r i t c u a) = sum (f r) (f i) (f t) (f c) (f u) a := by
  rw [sum,map_add]
  change (twice f (norm r i t c u a 0)).1 + (twice f (norm r i t c u a 0)).2 = _
  rw [mapNorm,sum]

variable {a b : Shape}

/-- Use the invariant with indeterminates, before taking special values. -/
theorem liftDomain [IsDomain R] (h : indist a b) (r i t c u : R)
    (hi : i*r = 1) (ht : t ≠ 0) (hn : r ≠ t) (hr : r ≠ 1)
    (hc : c*(r-t) = 1-t) (hu : u ≠ 1) (hf : u ≠ r*c) (hg : u ≠ c) :
    sum r i t c u a = sum r i t c u b := by
  let g := algebraMap R (FractionRing R)
  have gj : Function.Injective g := IsFractionRing.injective R (FractionRing R)
  have gm : g i * g r = 1 := by rw [← map_mul,hi,map_one]
  have gr : g r ≠ 0 := right_ne_zero_of_mul_eq_one gm
  have gs : g i = (g r)⁻¹ := by rw [← one_div,eq_div_iff gr,gm]
  have gt : g t ≠ 0 := by rw [← map_zero g]; exact gj.ne ht
  have g1 {x : R} (e : x ≠ 1) : g x ≠ 1 := by rw [← map_one g]; exact gj.ne e
  have gc : g c = (1-g t)/(g r-g t) := by
    rw [eq_div_iff (sub_ne_zero.mpr (gj.ne hn)),← map_sub,← map_mul,hc,map_sub,map_one]
  apply gj
  rw [mapSum,mapSum,gs]
  exact h.2 _ _ _ _ _ gr gt (gj.ne hn) (g1 hr) gc (g1 hu)
    (by rw [← map_mul]; exact gj.ne hf) (gj.ne hg)

end Spin
end LeafSplit
end

/- Formal -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K] {a b : Shape}

def parameter (r : K) : K⟦X⟧ := (1-X) * (C r - X)⁻¹

theorem at_zero (r : K) : constantCoeff (parameter r) = r⁻¹ := by
  simp [parameter,constantCoeff_inv]

theorem formal (h : indist a b) (r u : K) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hu : u ≠ 1) (hu' : u ≠ r⁻¹) :
    sum (C r) (C r⁻¹) X (parameter r) (C u) a =
      sum (C r) (C r⁻¹) X (parameter r) (C u) b := by
  have hq : constantCoeff (C r - X) ≠ (0:K) := by simpa using hr
  have he : C r ≠ (X : K⟦X⟧) := sub_ne_zero.mp (fun h => hq (by rw [h,map_zero]))
  have one' (x : K) (h : x ≠ 1) : C x ≠ (1 : K⟦X⟧) := by
    intro j
    exact h (by simpa using congrArg constantCoeff j)
  apply liftDomain h
  · rw [← map_mul,inv_mul_cancel₀ hr,map_one]
  · exact X_ne_zero
  · exact he
  · exact one' _ hr1
  · rw [parameter,mul_assoc,mul_comm _ (C r - X),PowerSeries.mul_inv_cancel _ hq,mul_one]
  · exact one' _ hu
  · intro j
    have e := congrArg constantCoeff j
    simp only [constantCoeff_C,map_mul,at_zero,mul_inv_cancel₀ hr] at e
    exact hu e
  · intro j
    exact hu' (by simpa only [constantCoeff_C,at_zero] using congrArg constantCoeff j)

theorem limit (h : indist a b) (r u : K) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hu : u ≠ 1) (hu' : u ≠ r⁻¹) :
    sum r r⁻¹ 0 r⁻¹ u a = sum r r⁻¹ 0 r⁻¹ u b := by
  have e := congrArg constantCoeff (formal h r u hr hr1 hu hu')
  simpa only [mapSum,constantCoeff_C,constantCoeff_X,at_zero] using e

end Spin
end LeafSplit
end

/- Constant -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

def tips : Shape → Multiset ℕ
  | .fan L => L
  | .link a b _ => tips a + tips b

def gaps : Shape → Multiset ℕ
  | .fan _ => 0
  | .link a b k => (k+1) ::ₘ (gaps a + gaps b)

def cuts (r u : R) (L : Multiset ℕ) := (L.map (fun j => 1-r*u^j)).prod

variable {a b : Shape}
lemma sizes (a : Shape) : (tips a).card = leaves a ∧ (gaps a).card = a.inner.card := by
  induction a with
  | fan L => simp [leaves,gaps,tips,Shape.inner]
  | link _ _ _ i j => simp [leaves,gaps,tips,Shape.inner,i.1,i.2,j.1,j.2]

lemma valid (f : Draw G A v a) : TwigTree.good (tips a) ∧ TwigTree.good (gaps a) := by
  induction f with
  | fan s =>
    refine ⟨s.pos,?_⟩
    simp [TwigTree.good,gaps]
  | link _ _ _ _ ih ig =>
    constructor
    · intro k h
      rcases Multiset.mem_add.mp h with y|y
      · exact ih.1 k y
      · exact ig.1 k y
    intro k h
    rcases Multiset.mem_cons.mp h with t|y
    · omega
    rcases Multiset.mem_add.mp y with z|z
    · exact ih.2 k z
    · exact ig.2 k z

variable {K : Type} [Field K] (r u : K)

lemma zeroFan (hr : r ≠ 0) (L : Multiset ℕ) :
    (L.map (ray r r⁻¹ u)).prod.snd = cuts 1 u L := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]
  | cons i L ih =>
    unfold cuts at *
    simp only [Multiset.map_cons,Multiset.prod_cons,Prod.snd_mul,ih,ray,mul_inv_cancel₀ hr]

lemma constant (hr : r ≠ 0) (f : Draw G A v a) (k : ℕ) (ha : 3 ≤ a.width+k) :
    norm r r⁻¹ 0 r⁻¹ u a k = (0,cuts 1 u (tips a) * cuts r u (gaps a)) := by
  induction f generalizing k with
  | @fan _ _ L _ =>
    unfold Shape.width at ha
    ext <;> simp [norm,zero_pow (by omega : L.card+k-2 ≠ 0),tips,gaps,
      zeroFan _ _ hr,show cuts r u 0 = 1 by simp [cuts]]
  | @link A B D v w a b j _ _ hb _ ia ib =>
    rw [norm,ia (k+1) (by unfold Shape.width at ha; omega),ib 1 (by omega)]
    ext <;> simp [gate,tips,gaps,cuts] <;> ring

theorem lengths (hr : r ≠ 0) (hr1 : r ≠ 1) (hu : u ≠ 1) (hu' : u ≠ r⁻¹)
    (h : indist a b) (f : Draw G A v a) (g : Draw H B w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) :
    cuts 1 u (tips a) * cuts r u (gaps a) = cuts 1 u (tips b) * cuts r u (gaps b) := by
  have z := limit h r u hr hr1 hu hu'
  simpa only [sum,constant r u hr f 0 ha,constant r u hr g 0 hb,zero_add] using z

end Spin
end LeafSplit
end

/- Binary -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- Counts of degree-two vertices immediately above a tip or a fork. -/
inductive Limb where
  | tip (k : ℕ)
  | fork (k : ℕ) (a b : Limb)
  deriving DecidableEq

namespace Limb

def delay : Limb → Limb
  | tip k => tip (k+1)
  | fork k a b => fork (k+1) a b

def hubs : Limb → ℕ
  | tip _ => 0
  | fork _ a b => a.hubs+b.hubs+1

def live : Limb → Prop
  | tip _ => False
  | fork _ _ _ => True

/-- A piece rooted at the point where a future parent edge will enter. -/
inductive Draw (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Fin n → Limb → Prop
  | leaf (v : Fin n) : Draw G {v} v (.tip 0)
  | up {v w : Fin n} {D : Finset (Fin n)} {b : Limb} (d : Draw G D w b) (e : Join G {v} D v w) :
      Draw G ({v} ∪ D) v b.delay
  | branch {v w l : Fin n} {A B : Finset (Fin n)} {a b : Limb} (d : Draw G A w a) (f : Draw G B l b)
      (g : Join G {v} A v w) (h : Join G ({v} ∪ A) B v l) :
      Draw G ({v} ∪ A ∪ B) v (.fork 0 a b)

variable (x y z q : R)

def first (u t : R × R) := x*u.1*t.1 + u.1*t.2 + u.2*t.1 - q*u.2*t.2
def second (u t : R × R) := u.1*t.1 - q*(u.1*t.2+u.2*t.1) + y*u.2*t.2

def signal : Limb → R × R
  | tip k => (1,q^k)
  | fork k a b =>
    let u := signal a
    let t := signal b
    (first x q u t,q^k*z*second y q u t)

def tail : Limb → R
  | tip _ => 0
  | fork k a b => q^k*second y q (signal x y z q a) (signal x y z q b)

def reading (a b : Limb) : R :=
  (signal x y z q a).1 * (signal x y z q b).1 +
  z * tail x y z q a * tail x y z q b

variable {x y z q} {a b : Limb}

lemma signal_tail (h : a.live) : (signal x y z q a).2 = z * tail x y z q a := by
  cases a with
  | tip => contradiction
  | fork k a b => simp only [signal,tail]; ring

lemma signal_delay (a : Limb) :
    (signal x y z q a.delay).1 = (signal x y z q a).1 ∧
    (signal x y z q a.delay).2 = q*(signal x y z q a).2 := by
  cases a <;> simp only [delay,signal,pow_succ] <;> exact ⟨trivial,by ring⟩

lemma hubs_delay (a : Limb) : a.delay.hubs = a.hubs := by cases a <;> rfl

theorem transmit {s : Medium R} (h : s.Matches x y z) (ht : G.IsTree)
    (f : Draw G D v a) :
    s.A (s.relay G D v) = s.t^a.hubs * (signal x y z s.q a).1 ∧
    s.B (s.relay G D v) = s.t^a.hubs * (signal x y z s.q a).2 := by
  induction f with
  | leaf v => simpa [signal,hubs] using s.start G v
  | @up v w D b d e ih =>
    have r := s.push ht e
    rw [r.1,r.2,ih.1,ih.2,hubs_delay,(signal_delay _).1,(signal_delay _).2]
    exact ⟨rfl, by ring⟩
  | @branch v w l D F a b d f g j ih ig =>
    have e := Medium.merge h (s.zeroM G D w) (s.zeroM G F l)
    rw [ih.1,ih.2,ig.1,ig.2] at e
    have o := s.tip_add ht j
    rw [s.tip_add ht g,s.root_start] at o
    change s.A (center s.μ _) = _ ∧ s.B (center s.μ _) = _
    rw [(s.projection _).2.1,(s.projection _).2.2,o,e.1,e.2]
    simp only [signal,first,second,hubs,pow_succ,pow_add,pow_zero]
    constructor <;> ring

/-- The two halves are separated by one edge on the spine. -/
structure CutAt (G : SimpleGraph (Fin n)) (a b : Limb) (v : Fin n) : Prop where
  left : a.live
  right : b.live
  build : ∃ A B w, univ = A ∪ B ∧ Draw G A v a ∧ Draw G B w b ∧ Join G A B v w

theorem transform {s : Medium R} (h : s.Matches x y z) (ht : G.IsTree)
    (f : CutAt G a b v) :
    s.M (s.rootP G univ v) = s.k * s.t^(a.hubs + b.hubs) * reading x y z s.q a b := by
  obtain ⟨A,B,w,d,j,i,e⟩ := f.build
  have u := transmit h ht j
  have t := transmit h ht i
  have kk : s.k = z*s.p := by rw [Medium.k,Medium.p,h.kr]; ring
  rw [d,Medium.pairing ht e,u.1,t.1,u.2,t.2,signal_tail f.left,signal_tail f.right,reading,
    pow_add,kk]
  ring

end Limb
end LeafSplit
end

/- Universal -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Limb
variable {a b c d : Limb}

structure Comparison (a b c d : Limb) : Prop where
  counts : a.hubs + b.hubs = c.hubs + d.hubs
  tree : ∃ (n : ℕ) (G H : SimpleGraph (Fin n)) (v w : Fin n),
    G.IsTree ∧ H.IsTree ∧ (∀ i, countS G i = countS H i) ∧ CutAt G a b v ∧ CutAt H c d w

theorem Comparison.regular {K : Type} [Field K] (h : Comparison a b c d)
    (x y z q : K) (hq : q ≠ 0) (hu : 1 - q ≠ 0) (hz : z ≠ 0)
    (he : 1+q*x+z*(q^2-y) ≠ 0) :
    reading x y z q a b = reading x y z q c d := by
  let t := q*(1-q)/(1+q*x+z*(q^2-y))
  let s : Medium K := ⟨q,1+(q-1)*(-z*t)-t*(1+x),t,-z*t⟩
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero hq hu) he
  have hk : s.k ≠ 0 := by
    have e : q-1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hu
    exact mul_ne_zero e (mul_ne_zero (neg_ne_zero.mpr hz) ht)
  have h1 : t*(1+q*x+z*(q^2-y)) = q*(1-q) := div_mul_cancel₀ _ he
  have m : s.Matches x y z := by
    constructor
    · rfl
    · simp only [s,Medium.k]; ring
    · simp only [s,Medium.p]
      linear_combination h1
  obtain ⟨n,G,H,v,w,g,u,j,i,l⟩ := h.tree
  have e := Medium.agrees g u j s v w
  rw [transform m g i,transform m u l,h.counts] at e
  exact mul_left_cancel₀ (mul_ne_zero hk (pow_ne_zero _ ht)) e

variable {S : Type} [CommRing S] (f : R →+* S) (x y z q : R)

theorem map_signal (a : Limb) :
    f (signal x y z q a).1 = (signal (f x) (f y) (f z) (f q) a).1 ∧
    f (signal x y z q a).2 = (signal (f x) (f y) (f z) (f q) a).2 := by
  induction a with
  | tip k => simp [signal]
  | fork k a b ih ig =>
    simp only [signal,first,second,map_sub,map_mul,map_add,map_pow,ih.1,ih.2,ig.1,ig.2,
      and_self]

theorem map_tail (a : Limb) :
    f (tail x y z q a) = tail (f x) (f y) (f z) (f q) a := by
  cases a with
  | tip k => simp [tail]
  | fork k a b =>
    simp only [tail,second,map_sub,map_mul,map_add,map_pow,
      (map_signal f x y z q a).1,(map_signal f x y z q a).2,
      (map_signal f x y z q b).1,(map_signal f x y z q b).2]

theorem map_reading (a b : Limb) :
    f (reading x y z q a b) = reading (f x) (f y) (f z) (f q) a b := by
  simp only [reading,map_mul,map_add,map_tail,(map_signal f x y z q _).1]

variable [IsDomain R]

theorem Comparison.specialize (h : Comparison a b c d)
    (hq : q ≠ 0) (hu : 1 - q ≠ 0) (hx : 1+q*x ≠ 0) :
    reading x y z q a b = reading x y z q c d := by
  let F : R[X] →+* FractionRing R[X] := algebraMap R[X] (FractionRing R[X])
  have inj : Function.Injective F := IsFractionRing.injective _ _
  have nz {u : R[X]} (e : u ≠ 0) : F u ≠ 0 :=
    fun r => e (inj (by simpa using r))
  have nd : 1 + C q * C x + X * (C q ^ 2 - C y) ≠ 0 := by
    intro he
    have u := congrArg (eval 0) he
    apply hx
    simpa using u
  have e : reading (C x) (C y) X (C q) a b = reading (C x) (C y) X (C q) c d := by
    apply inj
    rw [map_reading,map_reading]
    apply h.regular _ _ _ _ (nz (C_ne_zero.mpr hq)) _ (nz X_ne_zero)
    · simpa only [map_add,map_one,map_mul,map_pow,map_sub] using nz nd
    · simpa using nz (C_ne_zero.mpr hu)
  have r := congrArg (evalRingHom z) e
  simpa only [map_reading,coe_evalRingHom,eval_C,eval_X] using r

end Limb
end LeafSplit
end

/- Spectrum -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Limb

/-- Index k stands for a leg containing k internal vertices of degree two. -/
def direct : Limb → Multiset ℕ
  | tip k => {k}
  | fork _ _ _ => 0

def packets : Limb → Multiset (Multiset ℕ)
  | tip _ => 0
  | fork _ a b => (a.direct + b.direct) ::ₘ (a.packets + b.packets)

def mask (L : Multiset ℕ) := (L.map fun i => 1 - u^(i+1)).prod
def label (L : Multiset ℕ) := (mask L - 1).divX
def spectrum (M : Multiset (Multiset ℕ)) : Bi :=
  ((M.map label).map fun a => X - C a).prod

lemma positive (L : Multiset ℕ) : TwigTree.good (L.map Nat.succ) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
  exact Nat.succ_pos _

lemma mask_factors (L : Multiset ℕ) :
    mask L = (1-u)^L.card * factors (L.map Nat.succ) := by
  induction L using Multiset.induction_on with
  | empty => simp [mask,factors]
  | cons i L ih =>
    have r : 1-u^(i+1) = (1-u)*row u (i+1) := by
      have h := geom_sum_mul u (i+1)
      unfold row
      linear_combination h
    have e : mask (i ::ₘ L) = (1-u^(i+1))*mask L := by simp [mask]
    rw [e,r,ih,Multiset.card_cons,pow_succ,Multiset.map_cons,factors_cons]
    ring

lemma mask_le {L M : Multiset ℕ} (e : mask L = mask M) : L.card ≤ M.card := by
  by_contra! h
  obtain ⟨i,t⟩ := Nat.exists_eq_add_of_le (show M.card+1 ≤ L.card from h)
  rw [mask_factors,mask_factors,t,pow_add,pow_succ,mul_assoc,mul_assoc] at e
  have g : 1-u ≠ 0 := by
    intro f
    have a := congrArg (eval 0) f
    simp [u] at a
  have d := congrArg (eval 1) (mul_left_cancel₀ (pow_ne_zero _ g) e)
  obtain ⟨j,hj,r⟩ := factors_pos (positive M)
  have v : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [u,r,Ne.symm v] at d

theorem mask_injective : Function.Injective mask := by
  intro L M e
  have hc := le_antisymm (mask_le e) (mask_le e.symm)
  have g : 1-u ≠ 0 := by
    intro f
    have a := congrArg (eval 0) f
    simp [u] at a
  rw [mask_factors,mask_factors,hc] at e
  exact Multiset.map_injective Nat.succ_injective
    (factors_inj (positive L) (positive M) (by simpa using hc)
      (mul_left_cancel₀ (pow_ne_zero _ g) e))

lemma link (L : Multiset ℕ) : u*label L = mask L - 1 := by
  have e : eval 0 (mask L) = 1 := by
    induction L using Multiset.induction_on with
    | empty => simp [mask]
    | cons i L ih =>
      have f : mask (i ::ₘ L) = (1-u^(i+1))*mask L := by simp [mask]
      rw [f,eval_mul,ih]
      simp [u]
  have c := X_mul_divX_add (mask L - 1)
  rw [coeff_zero_eq_eval_zero,eval_sub,e,eval_one,sub_self,map_zero,add_zero] at c
  exact c

theorem spectrum_injective : Function.Injective spectrum := by
  have h : Function.Injective label := by
    intro a b r
    have e := congrArg (u * ·) r
    rw [link,link] at e
    exact mask_injective (sub_left_inj.mp e)
  intro M N e
  have r := congrArg roots e
  rw [spectrum,spectrum,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at r
  exact Multiset.map_injective h r

end Limb
end LeafSplit
end

/- Lengths -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {a b : Shape} {L M : Multiset ℕ}

lemma decay_factors (L : Multiset ℕ) :
    cuts 1 u L = (1-u)^L.card * factors L := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts,factors]
  | cons i L ih =>
    have h : 1-u^i = (1-u) * TwigTree.row u i := by
      have e := geom_sum_mul u i
      unfold TwigTree.row
      linear_combination e
    have q : cuts 1 u (i ::ₘ L) = (1-u^i) * cuts 1 u L := by simp [cuts]
    rw [q,h,ih,Multiset.card_cons,pow_succ,factors_cons]
    ring

lemma u1 : u ≠ 1 := by
  intro e
  have q := congrArg (eval (0:ℂ)) e
  simp [u] at q

lemma decay_ne (h : TwigTree.good L) : cuts 1 u L ≠ 0 := by
  rw [decay_factors]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr u1.symm)) (factors_ne h)

def chainPoly (L : Multiset ℕ) : Bi :=
  ((L.map (fun i => u^i)).map fun z => X - C z).prod

lemma chain_monic (L : Multiset ℕ) : Monic (chainPoly L) :=
  monic_multisetProd_X_sub_C (L.map (fun i => u^i))

lemma chain_inj (e : chainPoly L = chainPoly M) : L = M := by
  have h := congrArg roots e
  rw [chainPoly,chainPoly,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at h
  have j : Function.Injective (fun i : ℕ => u^i) := by
    intro i l q
    simpa [u] using congrArg natDegree (show u^i = u^l from q)
  exact Multiset.map_injective j h

abbrev F := FractionRing Bi
abbrev liftB : Bi →+* F := algebraMap Bi F
lemma injB : Function.Injective liftB := IsFractionRing.injective Bi F
lemma Ypos : liftB Yv ≠ 0 := by
  rw [← map_zero liftB]
  exact injB.ne X_ne_zero

lemma lifted (L : Multiset ℕ) :
    liftB (C (cuts 1 u L)) = cuts 1 (liftB Xv) L := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]
  | cons i L ih =>
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
      map_mul,map_mul,ih]
    simp [Xv]

lemma chain_lifted (L : Multiset ℕ) :
    liftB (chainPoly L) = (liftB Yv)^L.card * cuts (liftB Yv)⁻¹ (liftB Xv) L := by
  induction L using Multiset.induction_on with
  | empty => simp [chainPoly,cuts]
  | cons i L ih =>
    have h : chainPoly (i ::ₘ L) = (Yv-C (u^i)) * chainPoly L := by simp [chainPoly,Yv]
    rw [h,map_mul,map_sub,ih,map_pow,map_pow,Multiset.card_cons,pow_succ]
    rw [show cuts (liftB Yv)⁻¹ (liftB Xv) (i ::ₘ L) =
      (1-(liftB Yv)⁻¹*(liftB Xv)^i) * cuts (liftB Yv)⁻¹ (liftB Xv) L by simp [cuts]]
    unfold Xv
    have hy := Ypos
    field_simp

end Spin
end LeafSplit
end

/- Identify -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {a b : Shape} {m : ℕ} {J : SimpleGraph (Fin m)}
variable {P : Finset (Fin m)} {x : Fin m}

lemma Yone : liftB Yv ≠ 1 := by
  rw [← map_one liftB]
  apply injB.ne
  intro e
  have y := congrArg (eval (0 : Uni)) e
  simp [Yv] at y

lemma Xone : liftB Xv ≠ 1 := by
  rw [← map_one liftB]
  apply injB.ne
  rw [Xv,← map_one (C : Uni →+* Bi)]
  exact C_injective.ne u1

lemma XY : liftB Xv ≠ liftB Yv := by
  apply injB.ne
  intro e
  have y := congrArg (eval (0 : Uni)) e
  simp [Yv,Xv,u] at y

theorem identify (h : indist a b) (f : Draw G A v a) (g : Draw H B w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) :
    tips a = tips b ∧ gaps a = gaps b := by
  have hi : (gaps a).card = (gaps b).card := by
    rw [(sizes _).2,(sizes _).2]
    simpa [Shape.weights] using congrArg Multiset.card h.1
  have hl : (tips a).card = (tips b).card := by
    rw [(sizes _).1,(sizes _).1,← total_leaves f (by omega),← total_leaves g (by omega),h.1]
  have e := lengths (liftB Yv)⁻¹ (liftB Xv) (inv_ne_zero Ypos)
    (by rw [Ne,inv_eq_one]; exact Yone) Xone (by rw [inv_inv]; exact XY) h f g ha hb
  have y : C (cuts 1 u (tips a)) * chainPoly (gaps a) =
      C (cuts 1 u (tips b)) * chainPoly (gaps b) := by
    apply injB
    rw [map_mul,map_mul,lifted,lifted,chain_lifted,chain_lifted,hi,mul_left_comm, e,
      mul_left_comm]
  have q := congrArg leadingCoeff y
  rw [leadingCoeff_mul,leadingCoeff_mul,(chain_monic _).leadingCoeff,
    (chain_monic _).leadingCoeff,leadingCoeff_C,leadingCoeff_C,mul_one,mul_one] at q
  rw [q] at y
  have neq : (C (cuts 1 u (tips b)) : Bi) ≠ 0 := C_ne_zero.mpr (decay_ne (valid g).1)
  refine ⟨factors_inj (valid f).1 (valid g).1 hl ?_, chain_inj (mul_left_cancel₀ neq y)⟩
  rw [decay_factors,decay_factors,hl] at q
  exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr u1.symm)) q

end Spin
end LeafSplit
end

/- Connect -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

/-- For any two trees with at least one branching vertex, the symmetric
chromatic data determine the pendant lengths and the internal lengths
as separate multisets. Roots may be chosen independently. -/
theorem separateLengths {m : ℕ} {J : SimpleGraph (Fin m)} {x : Fin m}
    (ht : G.IsTree) (hu : J.IsTree) (hc : UniformPendant.same G J)
    (hv : v ∈ hubs G) (hx : x ∈ hubs J) :
    ∃ a b, Draw G univ v a ∧ Draw J univ x b ∧
      3 ≤ a.width ∧ 3 ≤ b.width ∧ a.weights.card = (hubs G).card ∧
      indist a b ∧ Spin.tips a = Spin.tips b ∧ Spin.gaps a = Spin.gaps b := by
  have hn := same_order hc
  subst m
  obtain ⟨a,b,f,g,ha,hb,hn,h⟩ := reduction ht hu hc hv hx
  exact ⟨a,b,f,g,ha,hb,hn,h,Spin.identify h f g ha hb⟩

end Lens
end LeafSplit
end

/- Rate -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

/-- Constant and first coefficient, using a relative first coefficient. -/
def Rate (P : K⟦X⟧) (a b : K) := constantCoeff P = a ∧ coeff 1 P = a*b

namespace Rate

variable {P Q : K⟦X⟧} {a b s t : K}

lemma one : Rate (1 : K⟦X⟧) 1 0 := by simp [Rate]

lemma scalar (x : K) : Rate (C x) x 0 := by simp [Rate]

lemma times (h : Rate P a s) (g : Rate Q b t) :
    Rate (P * Q) (a*b) (s+t) := by
  constructor
  · rw [map_mul,h.1,g.1]
  rw [coeff_one_mul,h.1,h.2,g.1,g.2]
  ring

lemma inv (h : Rate P 1 s) : Rate P⁻¹ 1 (-s) := by
  have hz : constantCoeff P ≠ 0 := by rw [h.1]; exact one_ne_zero
  have h₀ : constantCoeff P⁻¹ = 1 := by rw [constantCoeff_inv,h.1,inv_one]
  refine ⟨h₀,?_⟩
  have r := congrArg (coeff 1) (PowerSeries.mul_inv_cancel P hz)
  rw [coeff_one_mul,h.1,h.2,h₀,one.2] at r
  linear_combination r

lemma linear (x : K) : Rate (1+C x * X) 1 x := by
  constructor
  · simp
  rw [map_add,coeff_one_mul,one.2,(scalar _).2,constantCoeff_C,coeff_one_X]
  ring

lemma diff (h : Rate P 1 s) (x : K) (hx : 1-x ≠ 0) :
    Rate (1-P * C x) (1-x) (-s * (x / (1-x))) := by
  constructor
  · rw [map_sub,map_mul,map_one,h.1,constantCoeff_C,one_mul]
  rw [map_sub,coeff_one_mul,one.2,h.2,(scalar _).2,constantCoeff_C]
  field_simp
  <;> ring

lemma merge {x : K} (h : Rate P a s) (g : Rate Q (-x*a) t) (hx : 1-x ≠ 0) :
    Rate (Q+P) (a*(1-x)) (s - x/(1-x) * (t-s)) := by
  constructor
  · rw [map_add,h.1,g.1]; ring
  rw [map_add,h.2,g.2]
  field_simp
  <;> ring

lemma unique (h : Rate P a s) (g : Rate P a t) (hp : a ≠ 0) : s = t :=
  mul_left_cancel₀ hp (h.2.symm.trans g.2)

end Rate

def moveR : K⟦X⟧ := 1+X
def moveC (t : K) : K⟦X⟧ := (1+C (1-t)⁻¹ * X)⁻¹

lemma moving : Rate (moveR : K⟦X⟧) 1 1 := by
  simpa [moveR] using Rate.linear (1:K)

lemma changing (t : K) : Rate (moveC t) 1 (-(1-t)⁻¹) := (Rate.linear _).inv

end Spin
end LeafSplit
end

/- Vary -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

variable {a b : Shape} {t u : K}

theorem vary (h : indist a b) (ht : t ≠ 0) (ht' : 1-t ≠ 0)
    (hu : 1-u ≠ 0) :
    sum moveR moveR⁻¹ (C t) (moveC t) (C u) a =
      sum moveR moveR⁻¹ (C t) (moveC t) (C u) b := by
  have hr := (moving (K := K)).1
  apply liftDomain h
  · rw [PowerSeries.inv_mul_cancel _ (by rw [hr]; exact one_ne_zero)]
  · intro h
    exact ht (by simpa using congrArg constantCoeff h)
  · intro h
    have e := congrArg constantCoeff h
    rw [hr,constantCoeff_C] at e
    exact ht' (sub_eq_zero.mpr e)
  · intro e
    have r := congrArg (coeff 1) e
    rw [moving.2,Rate.one.2,one_mul,one_mul] at r
    exact one_ne_zero r
  · have m : moveR-C t = (1+C (1-t)⁻¹*X)*C (1-t) := by
      rw [add_mul,mul_right_comm (C _),← map_mul,inv_mul_cancel₀ ht',map_one,
        map_sub,map_one,moveR]
      ring
    rw [m,moveC,← mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),one_mul,map_sub,map_one]
  · intro h
    exact hu (sub_eq_zero.mpr (by simpa using (congrArg constantCoeff h).symm))
  · intro h
    have e := congrArg constantCoeff h
    rw [constantCoeff_C,map_mul,hr,(changing t).1,one_mul] at e
    exact hu (sub_eq_zero.mpr e.symm)
  · intro h
    have e := congrArg constantCoeff h
    rw [constantCoeff_C,(changing t).1] at e
    exact hu (sub_eq_zero.mpr e.symm)

def rho (t : K) (i : ℕ) := t^i/(1-t^i)

def Free (t : K) := ∀ d : ℕ, 0 < d → 1-t^d ≠ 0

lemma Free.one (h : Free t) : 1-t ≠ 0 := by simpa using h 1 (by decide)

end Spin
end LeafSplit
end

/- View -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

variable {P : K⟦X⟧ × K⟦X⟧} {t u x A₁ E U : K}

def View (P : K⟦X⟧ × K⟦X⟧) (x A₁ E U : K) :=
  Rate P.1 (-x*A₁) (E+1+U) ∧ Rate P.2 A₁ E

lemma View.close (h : View P x A₁ E U) (hx : 1-x ≠ 0) :
    Rate (P.1 + P.2) (A₁ * (1-x)) (E - x/(1-x) * (1+U)) := by
  have g := h.2.merge h.1 hx
  rwa [show E+1+U-E=1+U by ring] at g

lemma View.join {z : K} (h : View P x A₁ E U) (hx : 1-x ≠ 0) (hz : 1-z ≠ 0) :
    let g := gate moveR moveR⁻¹ (C z) P
    let d := z / (1-z)
    let W := (A₁ * (1-z)) * (1-x)
    let f := E - x/(1-x) * (1+U+d) - d
    Rate g.1 W (f+d) ∧ Rate g.2 W f := by
  dsimp only [gate]
  rw [mul_comm (C z) moveR⁻¹]
  have e : Rate (1-C z) (1-z) 0 := by
    simpa only [map_sub,map_one] using Rate.scalar (1-z)
  have qa := (moving.inv.diff z hz).times h.1
  have pa := e.times h.2
  have qb := e.times h.1
  have pb := (moving.diff z hz).times h.2
  rw [show (1-z)*(-x*A₁) = -x*((1-z)*A₁) by ring] at qa qb
  have r := pa.merge qa hx
  have s := pb.merge qb hx
  constructor
  · convert r using 1 <;> ring
  · convert s using 1 <;> ring

def rises (u : K) (L : Multiset ℕ) := (L.map (rho u)).sum
def level (u : K) (L : Multiset ℕ) := (L.map fun i => 1-u^i).prod

lemma rays (t : K) (hu : Free u) {L : Multiset ℕ} (g : TwigTree.good L) :
    let s := (L.map (ray moveR (moveC t) (C u))).prod
    Rate s.1 (level u L) ((1-t)⁻¹ * rises u L) ∧
    Rate s.2 (level u L) (((1-t)⁻¹-1) * rises u L) := by
  induction L using Multiset.induction_on with
  | empty => simp [level,rises,Rate.one]
  | cons i L ih =>
    have h := hu i (g i (by simp))
    have q := ih (fun k e => g k (Multiset.mem_cons_of_mem e))
    simp only [Multiset.map_cons,Multiset.prod_cons,Prod.fst_mul,Prod.snd_mul,ray,
      ← map_pow,level,rises,Multiset.sum_cons]
    have r := moving.times (changing t)
    rw [one_mul] at r
    constructor
    · convert ((changing t).diff _ h).times q.1 using 1
      · rfl
      · unfold rises rho; ring
    · convert (r.diff _ h).times q.2 using 1
      · rfl
      · unfold rises rho; ring

end Spin
end LeafSplit
end

/- Pins -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

def deg (a : Shape) (k : ℕ) := a.width+k-2

/-- Degree minus two and length, one pair per incidence at a hub. -/
def pins : Shape → ℕ → Multiset (ℕ × ℕ)
  | .fan L, k => L.map (fun d => (L.card+k-2,d))
  | .link a b j, k => (deg a (k+1),j+1) ::ₘ (deg b 1,j+1) ::ₘ
      (pins a (k+1) + pins b 1)

def nearby (u : K) : Shape → K
  | .fan L => rises u L
  | .link a _ j => nearby u a + rho u (j+1)

def mixed (t u : K) (L : Multiset (ℕ × ℕ)) :=
  (L.map fun p => rho t p.1 * rho u p.2).sum

def baseSize (t u : K) (a : Shape) :=
  level t a.inner * level u (tips a) * level u (gaps a)

def slope (t u : K) (a : Shape) (k : ℕ) :=
  ((1-t)⁻¹-1)*rises u (tips a) - rises u (gaps a) -
    rises t a.inner - mixed t u (pins a k)

variable {a b : Shape} {t u : K} {k : ℕ}

lemma size_joint (j : ℕ) :
    baseSize t u (.link a b j) = baseSize t u a *
      (baseSize t u b * (1-u^(j+1)) * (1-t^(deg b 1))) := by
  have e : deg b 1 = b.width - 1 := by unfold deg; omega
  simp [baseSize,Shape.inner,level,tips,gaps,e]
  ring

def pending (t u : K) (a : Shape) (k : ℕ) :=
  slope t u a k + rho t (deg a k) * nearby u a

lemma slope_joint (j : ℕ) :
    pending t u (.link a b j) k = pending t u a (k+1) +
      (pending t u b 1 - rho t (deg b 1)*(1+nearby u b+rho u (j+1)) - rho u (j+1)) := by
  have e : deg b 1 = b.width - 1 := by unfold deg; omega
  have f : deg (.link a b j) k = deg a (k+1) := by simp only [deg,Shape.width]; omega
  simp [pending,slope,Shape.inner,rises,tips,gaps,pins,mixed,e,f,nearby]
  ring

lemma mixed_const (i : ℕ) (L : Multiset ℕ) :
    mixed t u (L.map fun d => (i,d)) = rho t i * rises u L := by
  induction L using Multiset.induction_on with
  | empty => simp [mixed,rises]
  | cons j L ih =>
    unfold mixed rises at *
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,mul_add]

lemma slope_fan (L : Multiset ℕ) :
    pending t u (.fan L) k = ((1-t)⁻¹-1)*rises u L := by
  simp only [pending,slope,Shape.inner,tips,gaps,pins,mixed_const,nearby,deg,Shape.width]
  simp [rises]

end Spin
end LeafSplit
end

/- Tangency -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

variable {a b : Shape} {t u : K}

lemma starting (i : ℕ) (t : K) :
    Rate (-moveR * C t^i) (-(t^i)) 1 := by
  have r := moving.times (Rate.scalar (-(t^i)))
  rwa [one_mul,add_zero,map_neg,map_pow,mul_neg,← neg_mul] at r

lemma fan_view (t : K) (hu : Free u) {L : Multiset ℕ} (g : TwigTree.good L) (k : ℕ) :
    View (norm moveR moveR⁻¹ (C t) (moveC t) (C u) (.fan L) k)
      (t^(deg (.fan L) k)) (baseSize t u (.fan L)) (pending t u (.fan L) k)
      (nearby u (.fan L)) := by
  have r := rays t hu g
  have e : baseSize t u (.fan L) = level u L := by
    simp [baseSize,level,tips,gaps,Shape.inner]
  rw [norm,slope_fan,e,nearby]
  simp only [View,Prod.fst_mul,Prod.snd_mul,one_mul,deg,Shape.width]
  refine ⟨?_,r.2⟩
  have h := (starting (L.card+k-2) t).times r.1
  convert h using 1
  ring

theorem tangent (ht : Free t) (hu : Free u) (f : Draw G A v a) (k : ℕ) :
    View (norm moveR moveR⁻¹ (C t) (moveC t) (C u) a k)
      (t^(deg a k)) (baseSize t u a) (pending t u a k) (nearby u a) := by
  induction f generalizing k with
  | fan s => exact fan_view _ hu s.pos k
  | @link A B D v w a b j _ _ hb _ ia ib =>
    have f : deg (.link a b j) k = deg a (k+1) := by simp only [deg,Shape.width]; omega
    have z := (ib 1).join (ht _ (by unfold deg; omega)) (hu (j+1) (by omega))
    have p := ia (k+1)
    rw [norm,f,size_joint,slope_joint,nearby]
    simp only [View,Prod.fst_mul,Prod.snd_mul,← map_pow]
    constructor
    · convert p.1.times z.1 using 1 <;> first | ring1 | (unfold rho; ring)
    · exact p.2.times z.2

lemma total_rate (ht : Free t) (hu : Free u) (f : Draw G A v a) (ha : 3 ≤ a.width) :
    Rate (sum moveR moveR⁻¹ (C t) (moveC t) (C u) a)
      (level t a.weights * level u (tips a) * level u (gaps a))
      (((1-t)⁻¹-1)*rises u (tips a) - rises u (gaps a) - rises t a.weights -
        mixed t u (pins a 0)) := by
  have g := (tangent ht hu f 0).close (ht _ (by unfold deg; omega))
  unfold sum
  convert g using 1
  · simp [baseSize,Shape.weights,level,deg]
    ring
  · simp [pending,slope,Shape.weights,rises,rho,deg]
    ring

end Spin
end LeafSplit
end

/- Series -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

namespace Series
open Filter Topology

variable {ι : Type} (f : ι → ℕ) (c : ι → ℝ)

def tail (L : Multiset ι) (k : ℕ) (x : ℝ) :=
  (L.map fun i => if k ≤ f i then x^(f i - k) / (1-x^(f i)) * c i else 0).sum

def bucket (L : Multiset ι) (k : ℕ) :=
  (L.map fun i => if k = f i then c i else 0).sum

lemma free {t : ℝ} (e : 0 < t) (h : t < 1) : Free t :=
  fun _ hi => (sub_pos.mpr (pow_lt_one₀ e.le h hi.ne')).ne'

lemma shift (L : Multiset ι) (k : ℕ) (x : ℝ) :
    tail f c L k x = bucket f c L k / (1-x^k) + x * tail f c L (k+1) x := by
  induction L using Multiset.induction_on with
  | empty => simp [tail,bucket]
  | cons i L ih =>
    unfold tail bucket at *
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [ih]
    rcases lt_trichotomy k (f i) with h|h|h
    · simp only [ite_eq_left h.le,ite_eq_right h.ne,ite_eq_left (show k+1 ≤ f i by omega),
        show f i - k = f i - (k+1) + 1 by omega,pow_succ]
      ring
    · subst k
      simp only [ite_eq_left le_rfl,ite_true,ite_eq_right (show ¬f i+1 ≤ f i by omega),
        Nat.sub_self,pow_zero]
      ring
    · simp [h.ne',h.not_ge,show ¬k+1 ≤ f i by omega]

variable {f} {L M : Multiset ι}

lemma tend (h : ∀ i ∈ L, 0 < f i) (k : ℕ) :
    Tendsto (tail f c L k) (𝓝[>] (0:ℝ)) (𝓝 (bucket f c L k)) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  induction L using Multiset.induction_on with
  | empty => unfold tail bucket; simp
  | cons i L ih =>
    have hi := h i (by simp)
    have u := ih (fun j m => h j (Multiset.mem_cons_of_mem m))
    have y : Tendsto (fun x : ℝ =>
        if k ≤ f i then x^(f i-k) / (1-x^(f i)) * c i else 0)
        (𝓝 0) (𝓝 (if k = f i then c i else 0)) := by
      split_ifs with hk he
      · subst k
        simp only [Nat.sub_self,pow_zero]
        have v : ContinuousAt (fun x : ℝ => 1 / (1-x^(f i)) * c i) 0 := by
          have j : (1:ℝ)-0^(f i) ≠ 0 := by simp [hi.ne']
          fun_prop
        simpa [hi.ne'] using v.tendsto
      · have v : ContinuousAt (fun x : ℝ => x^(f i-k) / (1-x^(f i)) * c i) 0 := by
          have j : (1:ℝ)-0^(f i) ≠ 0 := by simp [hi.ne']
          fun_prop
        simpa [zero_pow (by omega : f i-k ≠ 0)] using v.tendsto
      · omega
      · exact tendsto_const_nhds
    unfold tail at *
    simpa only [bucket,Multiset.map_cons,Multiset.sum_cons] using y.add u

end Series
end Spin
end LeafSplit
end

/- Extract -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

namespace Series
open Filter Topology

variable {ι : Type} {L M : Multiset ι} {f : ι → ℕ} {c : ι → ℝ}

theorem extract (hl : ∀ i ∈ L, 0 < f i) (hm : ∀ i ∈ M, 0 < f i)
    (h : ∀ x : ℝ, 0 < x → x < 1 →
      (L.map fun i => rho x (f i) * c i).sum =
        (M.map fun i => rho x (f i) * c i).sum) (k : ℕ) :
    bucket f c L k = bucket f c M k := by
  have r (m : ℕ) (e : ∀ x : ℝ, 0 < x → x < 1 → tail f c L m x = tail f c M m x) :
      bucket f c L m = bucket f c M m := by
    have u : tail f c L m =ᶠ[𝓝[>] (0:ℝ)] tail f c M m := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx hy
      exact e x hx hy
    exact tendsto_nhds_unique ((tend c hl m).congr' u) (tend c hm m)
  apply r k
  induction k with
  | zero =>
    intro x hx hy
    simpa only [tail,Nat.zero_le,if_true,Nat.sub_zero,rho] using h x hx hy
  | succ k ih =>
    intro x hx hy
    have q := ih x hx hy
    rw [shift,shift f c M,r k ih] at q
    exact mul_left_cancel₀ hx.ne' (add_left_cancel q)

end Series
end Spin
end LeafSplit
end

/- Mixed -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens
variable {a b : Shape} {K : Type} [Field K] {t u : K}

lemma positive_pins (f : Draw G A v a) (k : ℕ) (h : 3 ≤ a.width+k) :
    ∀ j ∈ pins a k, 0 < j.1 ∧ 0 < j.2 := by
  induction f generalizing k with
  | fan s =>
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
    simp only [Shape.width] at h
    exact ⟨by dsimp; omega,s.pos i hi⟩
  | @link A B D v w a b i _ _ hb _ ia ib =>
    intro j hj
    simp only [Shape.width] at h
    simp only [pins,Multiset.mem_cons,Multiset.mem_add] at hj
    rcases hj with rfl|rfl|hj|hj
    · simp [deg]; omega
    · simp [deg]; omega
    · exact ia (k+1) (by omega) j hj
    · exact ib 1 (by omega) j hj

lemma level_ne (ht : Free t) {L : Multiset ℕ} (g : TwigTree.good L) :
    level t L ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [level]
  | cons j L ih =>
    have h := ht _ (g j (by simp))
    have z := ih (fun i e => g i (Multiset.mem_cons_of_mem e))
    simpa [level] using mul_ne_zero h z

theorem moments (h : indist a b) (f : Draw G A v a) (g : Draw H B w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) (ht : Free t) (ht' : t ≠ 0) (hu : Free u) :
    mixed t u (pins a 0) = mixed t u (pins b 0) := by
  have q := total_rate ht hu f ha
  have p := total_rate ht hu g hb
  obtain ⟨e,r⟩ := identify h f g ha hb
  rw [vary h ht' ht.one hu.one,h.1,e,r] at q
  have s := q.unique p (mul_ne_zero (mul_ne_zero
    (level_ne ht (positive_weights g hb)) (level_ne hu (valid g).1)) (level_ne hu (valid g).2))
  exact sub_right_injective s

end Spin
end LeafSplit
end

/- Incidence -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens Series

variable {L M : Multiset (ℕ × ℕ)}

def flag (m : ℕ) (p : ℕ × ℕ) : ℝ := if m = p.1 then 1 else 0

lemma row_read (u : ℝ) (m : ℕ) (L : Multiset (ℕ × ℕ)) :
    bucket Prod.fst (fun i => rho u i.2) L m =
     (L.map fun i => rho u i.2 * flag m i).sum := by
  unfold bucket flag
  simp [mul_ite]

lemma box_read (m k : ℕ) (L : Multiset (ℕ × ℕ)) :
    bucket Prod.snd (flag m) L k = (L.count (m,k) : ℝ) := by
  induction L using Multiset.induction_on with
  | empty => simp [bucket]
  | cons p L ih =>
    unfold bucket at *
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons,Nat.cast_add]
    rcases p with ⟨i,j⟩
    by_cases a : i=m <;> by_cases b : j=k <;> simp [a,b,flag,add_comm] <;> grind

lemma mixed_injective (hl : ∀ i ∈ L, 0 < i.1 ∧ 0 < i.2)
    (hm : ∀ i ∈ M, 0 < i.1 ∧ 0 < i.2)
    (h : ∀ t u : ℝ, Free t → t ≠ 0 → Free u → mixed t u L = mixed t u M) :
    L = M := by
  ext ⟨m,k⟩
  have e (u : ℝ) (h₀ : 0 < u) (h₁ : u < 1) :=
    extract (f := Prod.fst) (c := fun i : ℕ × ℕ => rho u i.2)
      (fun i p => (hl i p).1) (fun i p => (hm i p).1)
      (fun t a b => h t u (free a b) a.ne' (free h₀ h₁)) m
  have z := extract (f := Prod.snd) (c := flag m)
    (fun i p => (hl i p).2) (fun i p => (hm i p).2)
    (fun u a b => by rw [← row_read,← row_read]; exact e u a b) k
  rw [box_read,box_read] at z
  exact_mod_cast z

theorem incidence {a b : Shape} (h : indist a b) (f : Draw G A v a) (g : Draw H B w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) : pins a 0 = pins b 0 :=
  mixed_injective (positive_pins f 0 ha) (positive_pins g 0 hb)
    (fun _ _ => moments h f g ha hb)

end Spin
end LeafSplit
end
