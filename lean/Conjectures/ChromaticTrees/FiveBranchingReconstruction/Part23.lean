import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part22
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part20
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part19

/- Octet -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}

variable [CharZero K] {N : ℕ}

namespace Channel


lemma total_dues (h : Channel K N) (t : K) (V : Multiset Knot) (W : Finset ℕ)
    (e : ∀ a ∈ V, a.site.w ∈ W) :
    (V.map (h.dues t)).sum = ∑ i ∈ W, (h.result i V : K)*spanQ t i := by
  induction V using Multiset.induction_on with
  | empty => simp [result,chosen]
  | cons a V ih =>
    have m := e a (by simp)
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun b r => e b (Multiset.mem_cons_of_mem r))]
    simp only [result_cons,Rat.cast_add,add_mul,Finset.sum_add_distrib]
    apply congrArg (· + _)
    rw [Finset.sum_eq_single_of_mem _ m]
    · rw [ite_eq_left rfl,dues,mul_comm]
    intro b _ r
    rw [ite_eq_right r,Rat.cast_zero,zero_mul]

lemma vertex_dues (h : Channel K N) (t : K) (x : Plan) (k : Lens.Topology) :
    vertex x k (h.dues t) =
      ∑ i ∈ (weightsBag x).toFinset, (h.result i (x.contacts k) : K)*spanQ t i := by
  apply total_dues h t (x.contacts k)
  intro a v
  rw [← weight_contacts x k,Multiset.mem_toFinset]
  exact Multiset.mem_map.mpr ⟨a,v,rfl⟩

lemma delta (h : Channel K N) (m : Contest G H k l x y) (g : x.span ≤ N)
    (v : Spin.Free t) (z : t ≠ 0) :
    edge x k t - edge y l t =
      ∑ i ∈ (weightsBag x).toFinset,
        (((h.result i (y.contacts l)-h.result i (x.contacts k))/2:ℚ):K)*spanQ t i := by
  have e := h.distinct m g v z
  rw [cost,cost,vertex_dues,vertex_dues,← bags m] at e
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,div_mul_eq_mul_div,sub_mul,
    ← Finset.sum_div,Finset.sum_sub_distrib]
  linear_combination e / 2

lemma result_eq (h : Channel K N) (m : Contest G H k l x y)
    (v : (weightsBag x).count i < 2) :
    h.result i (x.contacts k) = h.result i (y.contacts l) := by
  rw [result,result,no_repeat m v]

end Channel

def Mixed (W : Block) (v : Tube ℚ) : Prop :=
  ∃ S : Finset ℕ, ∃ f : ℕ → ℚ,
    v = ∑ i ∈ S, (f i : Tube ℚ)*spanQ (pin ℚ) i ∧ ∀ i ∈ S, 2 ≤ W.count i ∧ 0 < i ∧ f i ≠ 0

lemma positive_weights (x : Plan) (i : ℕ) (g : i ∈ weightsBag x) : 0 < i := by
  have a := x.A.pos
  have b := x.B.pos
  have c := x.C.pos
  have d := x.D.pos
  have e := x.E.pos
  simp only [weightsBag,Counts.pent,Multiset.mem_cons,Multiset.notMem_zero,or_false] at g
  omega

theorem observation (m : Contest G H k l x y) :
    Mixed (weightsBag x) (Channel.edge x k (pin ℚ) - Channel.edge y l (pin ℚ)) := by
  letI : CharZero (Tube ℚ) := by
    constructor
    intro i j e
    have z : dot (i:ℚ) = (dot (j:ℚ) : Tube ℚ) := by rw [map_natCast,map_natCast]; exact e
    exact_mod_cast dot_injective z
  obtain ⟨h⟩ := channel (K:=Tube ℚ) x.span
  let f (i : ℕ) := (h.result i (y.contacts l)-h.result i (x.contacts k))/2
  refine ⟨(weightsBag x).toFinset.filter (fun i => f i ≠ 0),f,?_,?_⟩
  · rw [h.delta m le_rfl pin_free pin_ne]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i b z
    have v : f i = 0 := by
      by_contra q
      exact z (Finset.mem_filter.mpr ⟨b,q⟩)
    change (f i:Tube ℚ)*_ = _
    rw [v,Rat.cast_zero,zero_mul]
  intro i g
  obtain ⟨p,q⟩ := Finset.mem_filter.mp g
  refine ⟨?_,positive_weights x i (Multiset.mem_toFinset.mp p),q⟩
  by_contra! j
  apply q
  unfold f
  rw [h.result_eq m j,sub_self,zero_div]

end Chime

end Atlas
end LeafSplit
end

/- Drums -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

variable {p q : F} {a b c : ℚ} {i j d e : ℕ} {W : Block}


lemma tail_sum (f : ℕ → ℚ) (S : Finset ℕ) (h : ∀ j ∈ S, i < j) :
    Tip (∑ j ∈ S, (f j:F)*Q j) (i:ℤ) 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Tip.empty _
  | @insert j S r ih =>
    have t := h j (Finset.mem_insert_self _ _)
    have v := (term (by omega : 0 < j) (f j)).down (by omega : (i:ℤ)<(j:ℤ))
    rw [Finset.sum_insert r]
    simpa only [zero_add] using v.plus (ih (fun k g => h _ (Finset.mem_insert_of_mem g)))

lemma knock (m : Mixed W p) (v : Tip p (i:ℤ) a) (ha : a ≠ 0) :
    2 ≤ W.count i ∧ Mixed W (p-(a:F)*Q i) ∧
      ((∀ j, 2 ≤ W.count j → j ≤ i) → p = (a:F)*Q i) := by
  obtain ⟨S,f,e,r⟩ := m
  change p = ∑ j ∈ S, (f j:F)*Q j at e
  have b : S.Nonempty := by
    by_contra z
    rw [Finset.not_nonempty_iff_eq_empty] at z
    exact v.ne ha (by rw [e,z,Finset.sum_empty])
  let k := S.min' b
  have y : k ∈ S := Finset.min'_mem S b
  obtain ⟨l,u,o⟩ := r _ y
  have t (j : ℕ) (g : j ∈ S.erase k) : k < j := by
    obtain ⟨z,d⟩ := Finset.mem_erase.mp g
    exact lt_of_le_of_ne (Finset.min'_le S j d) (Ne.symm z)
  have z := (term u (f k)).plus (tail_sum f (S.erase k) t)
  rw [add_zero,Finset.add_sum_erase S (fun j => (f j:F)*Q j) y,← e] at z
  have j : i = k := by exact_mod_cast v.index z ha o
  subst i
  have h := v.unique z
  subst a
  rw [← Finset.add_sum_erase S (fun j => (f j:F)*Q j) y] at e
  refine ⟨l,⟨S.erase k,f,?_,fun i m => r _ (Finset.mem_of_mem_erase m)⟩,?_⟩
  · rw [e,add_sub_cancel_left]
    rfl
  intro H
  have h : S.erase k = ∅ := by
    ext j
    simp only [Finset.notMem_empty,iff_false]
    intro m
    exact (t j m).not_ge (H j (r j (Finset.mem_of_mem_erase m)).1)
  rwa [h,Finset.sum_empty,add_zero] at e

lemma prior (m : Mixed W p) (v : Tip p (i:ℤ) a) (ha : a ≠ 0) : 2 ≤ W.count i :=
  (knock m v ha).1

lemma surplus (m : Mixed W p) (v : Tip p (i:ℤ) 1) : Mixed W (p-Q i) :=
  by simpa only [Rat.cast_one,one_mul] using (knock m v one_ne_zero).2.1

lemma only (m : Mixed W p) (v : Tip p (i:ℤ) 1)
    (z : ∀ j, 2 ≤ W.count j → j ≤ i) : p = Q i :=
  by simpa only [Rat.cast_one,one_mul] using (knock m v one_ne_zero).2.2 z

lemma opposite (m : Mixed W p) : Mixed W (-p) := by
  obtain ⟨S,f,r,h⟩ := m
  refine ⟨S,fun i => -(f i),?_,fun i v => ⟨(h _ v).1,(h _ v).2.1,neg_ne_zero.mpr (h _ v).2.2⟩⟩
  simp only [r,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

end Band

end Chime

end Atlas
end LeafSplit
end

/- ChordDiff -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


lemma Unequal (r : 1 < i) : U (i-1)*U (i+1) ≠ U i ^ 2 := by
  rw [pulses r,ne_eq,sub_eq_self]
  exact mul_ne_zero (pow_ne_zero _ pin_ne) (pow_ne_zero _ clear)

lemma no_unit (u : 1 < i) (v : 1 < j) (g : 0 < d) :
    U i * U j ≠ (1-T)*U d := by
  intro e
  have a : TwigTree.good (pair i j) := by
    simp only [TwigTree.good,pair,Multiset.mem_cons,Multiset.notMem_zero,or_false]
    intro k z; omega
  have b : TwigTree.good (pair 1 d) := by
    simp only [TwigTree.good,pair,Multiset.mem_cons,Multiset.notMem_zero,or_false]
    intro k z; omega
  have h := level_injective (K:=ℚ) a b (by
    simpa only [Spin.level,pair,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
      Multiset.prod_zero,mul_one,pow_one,U] using e)
  have z : 1 ∈ pair i j := by rw [h]; simp [pair]
  simp only [pair,Multiset.mem_cons,Multiset.notMem_zero,or_false] at z
  omega

lemma first (h : 1 < i) : B 1-B i = T * (U (i-1) / U i) := by
  rw [gap (by decide) h,pow_one,show U 1 = 1-T by rw [U,pow_one]]
  have a := nz (by omega : 0 < i)
  have b := clear
  field_simp

def response (d i : ℕ) := B d*(B 1 - B i)

lemma onset (g : 0 < d) (h : 1 < i) :
    Tip (response d i) ((1:ℕ):ℤ) 1 := by
  simpa only [response,one_mul] using (face g).twist (gap_tip (by decide) h)

lemma excess (g : 0 < d) (h : 1 < i) :
    response d i-Q 1 = T * ((1-T)*(T^d-T^(i-1))/(U d*U i)) := by
  rw [response,first h,Qone,core g]
  have a := nz (by omega : 0 < i)
  have b := nz g
  field_simp
  unfold U
  rw [pow_succ,show T^i = T^(i-1)*T by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)]]
  ring

def signal (j d i e : ℕ) := T^j*((1-T)*U e/(U d*U i))

lemma rise (g : 0 < d) (h : 1 < i) (r : d < i-1) :
    response d i-Q 1 = signal (d+1) d i (i-1-d) := by
  rw [excess g h,signal,pow_succ,show T^(i-1)=T^d*T^(i-1-d) by
    rw [← pow_add,Nat.add_sub_of_le r.le]]
  rw [show U (i-1-d)=1-T^(i-1-d) from rfl]
  ring

lemma fall (g : 0 < d) (h : 1 < i) (r : i-1 < d) :
    Q 1-response d i = signal i d i (d-(i-1)) := by
  rw [← neg_sub,excess g h,signal,show T^d=T^(i-1)*T^(d-(i-1)) by
    rw [← pow_add,Nat.add_sub_of_le r.le],show U (d-(i-1))=1-T^(d-(i-1)) from rfl,
    show T^i = T^(i-1)*T by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)]]
  ring

lemma note (u : 0 < d) (v : 0 < i) (w : 0 < e) (j : ℕ) :
    Tip (signal j d i e) (j:ℤ) 1 := by
  have z := (dry.mul (solid w)).div ((solid u).mul (solid v)) (by simp)
  simp only [one_mul,sub_zero,div_one] at z
  simpa only [signal,one_mul] using (Tip.degree j).mul z

lemma short (g : 0 < d) (h : 1 < i) (r : d < i-1) :
    Tip (response d i-Q 1) ((d+1:ℕ):ℤ) 1 := by
  rw [rise g h r]
  exact note g (by omega) (by omega) _

lemma long (g : 0 < d) (h : 1 < i) (r : i-1 < d) :
    Tip (Q 1-response d i) (i:ℤ) 1 := by
  rw [fall g h r]
  exact note g (by omega) (by omega) _

end Band

end Chime

end Atlas
end LeafSplit
end

/- Pitch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


def row (i d j : ℕ) := pent (i-1) 1 i d j

lemma one_twice (h : 1 < i) (v : 2 ≤ (row i d j).count 1) :
    i = 2 ∨ d = 1 ∨ j = 1 := by
  simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at v
  split_ifs at v <;> omega

lemma signal_eq (h : 0 < i) (g : 0 < d) (m : 0 < j) (v : signal j d i e = Q j) :
    U e*U j^2 = (1-T)*(U d*U i) := by
  rw [signal,depth m] at v
  have a := mul_left_cancel₀ (pow_ne_zero _ (pin_ne (K:=ℚ))) v
  rw [div_eq_div_iff (mul_ne_zero (nz g) (nz h)) (pow_ne_zero _ (nz m))] at a
  apply mul_left_cancel₀ clear
  linear_combination a

lemma short_unique (g : 0 < d) (r : d < i-1) (w : 2 ≤ (row i d j).count 1)
    (v : 2 ≤ (row i d j).count (d+1)) : d=1 ∧ i=3 ∧ j=2 := by
  have z := one_twice (by omega) w
  simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at v
  split_ifs at v <;> omega

lemma long_unique (g : 1 < i) (r : i < d)
    (v : 2 ≤ (row i d j).count i) : j=i := by
  simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at v
  split_ifs at v <;> omega

lemma too_short (g : 0 < d) (h : 1 < i) (r : d < i-1)
    (m : Mixed (row i d j) (response d i)) : False := by
  have a := onset g h
  have b := surplus m a
  have c := short g h r
  obtain ⟨rfl,rfl,rfl⟩ := short_unique g r (prior m a one_ne_zero) (prior b c one_ne_zero)
  have z := only b c (by
    intro u v
    simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at v
    split_ifs at v <;> omega)
  rw [rise g h r] at z
  have y := signal_eq (by decide) g (by decide) z
  change U 1 * U 2 ^ 2 = (1-T)*(U 1*U 3) at y
  rw [← show U 1 = 1-T by rw [U,pow_one]] at y
  exact Unequal (i:=2) (by decide) (mul_left_cancel₀ (nz (by decide : 0 < 1)) y).symm

lemma too_long (g : 0 < d) (h : 1 < i) (r : i < d)
    (m : Mixed (row i d j) (response d i)) : False := by
  have b := opposite (surplus m (onset g h))
  rw [neg_sub] at b
  have c := long g h (by omega)
  have u := long_unique h r (prior b c one_ne_zero)
  subst j
  have z := only b c (by
    intro u v
    simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at v
    split_ifs at v <;> omega)
  rw [fall g h (by omega)] at z
  have y := signal_eq (by omega) g (by omega) z
  apply no_unit (by omega : 1 < d-(i-1)) h g
  apply mul_right_cancel₀ (nz (by omega : 0 < i))
  linear_combination y

lemma window (g : 0 < d) (h : 1 < i)
    (m : Mixed (row i d j) (response d i)) :
    (d=i-1 ∨ d=i) ∧ (i=2 ∨ d=1 ∨ j=1) := by
  refine ⟨?_,one_twice h (prior m (onset g h) one_ne_zero)⟩
  have s : ¬d < i-1 := fun r => too_short g h r m
  have t : ¬i < d := fun r => too_long g h r m
  omega

end Band

end Chime

end Atlas
end LeafSplit
end

/- Tallies -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band




open Counts

structure Labels (x : Plan) (a b c d e : ℕ) : Prop where
  a_eq : x.A.w = a
  b_eq : x.B.w = b
  c_eq : x.C.w = c
  d_eq : x.D.w = d
  e_eq : x.E.w = e

def chain (a b c d e : ℕ) := B a*B b+B b*B c+B c*B d+B d*B e
def bent (a b c d e : ℕ) := B a*B c+B b*B c+B c*B d+B d*B e

variable {a b c d e f : ℕ}

lemma Labels.bag (h : Labels x a b c d e) : weightsBag x = pent a b c d e := by
  rw [weightsBag,h.a_eq,h.b_eq,h.c_eq,h.d_eq,h.e_eq]

lemma Labels.path (h : Labels x a b c d e) : Channel.edge x .path T = chain a b c d e := by
  simp only [Channel.edge,route,links,arrange,h.a_eq,h.b_eq,h.c_eq,h.d_eq,h.e_eq,one_mul]
  rfl

lemma Labels.fork (h : Labels x a b c d e) : Channel.edge x .fork T = bent a b c d e := by
  simp only [Channel.edge,route,links,arrange,h.a_eq,h.b_eq,h.c_eq,h.d_eq,h.e_eq,one_mul]
  rfl

lemma Labels.swap (h : Labels x a b c d e) : Labels x.swap b a c d e :=
  ⟨h.b_eq,h.a_eq,h.c_eq,h.d_eq,h.e_eq⟩

lemma Labels.positive (h : Labels x a b c d e) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  rw [← h.a_eq,← h.b_eq,← h.c_eq,← h.d_eq,← h.e_eq]
  exact ⟨x.A.pos,x.B.pos,x.C.pos,x.D.pos,x.E.pos⟩

lemma Labels.aligned (h : Labels x a b c d e) (m : Labels y a b c d e) : Weights x y :=
  ⟨h.a_eq.trans m.a_eq.symm,h.b_eq.trans m.b_eq.symm,h.c_eq.trans m.c_eq.symm,
    h.d_eq.trans m.d_eq.symm,h.e_eq.trans m.e_eq.symm⟩

lemma path_labels (h : x.Fits .path) (u : load (x.pack .path) = rowP a b c d e) :
    Labels x (a-1) b c d (e-1) := by
  obtain ⟨r,s,z⟩ := h
  simp only [load,Plan.pack,rowP,Counts.mk.injEq,Site.m] at r s z u
  constructor <;> omega

lemma fork_labels (h : x.Fits .fork) (u : load (x.pack .fork) = rowF a b c d e) :
    Labels x (d-1) (e-1) (c+1) b (a-1) := by
  obtain ⟨r,s,z⟩ := h
  simp only [load,Plan.pack,rowF,Counts.mk.injEq,Site.m] at r s z u
  constructor <;> omega

lemma path_kind (u : load (x.pack k) = rowP a b c d e) : k = .path :=
  (packKind x k).symm.trans (congrArg Counts.kind u)

lemma fork_kind (u : load (x.pack k) = rowF a b c d e) : k = .fork :=
  (packKind x k).symm.trans (congrArg Counts.kind u)

end Band

end Chime

end Atlas
end LeafSplit
end

/- CrossedPaths -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


def rpath (a d e : ℕ) := rowP a 1 a d e
def rfork (i d a b : ℕ) := rowF i d 0 a b

def climb (i : ℕ) := (B 1-B (i+1))*(B (i-1)-B (i+1))+B (i+1)*(B i-B (i+1))

lemma climb_tip (u : 1 < i) : Tip (climb i) (i:ℤ) (1+1) := by
  have a := gap_tip (by decide) (by omega : 1 < i+1)
  have b := gap_tip (by omega : 0 < i-1) (by omega : i-1 < i+1)
  have m := (face (Nat.succ_pos i)).twist (gap_tip (by omega : 0 < i) (Nat.lt_succ_self i))
  have y := a.times b
  rw [one_mul,show ((1:ℕ):ℤ)+((i-1:ℕ):ℤ)=(i:ℤ) by omega] at y
  rw [one_mul] at m
  exact y.plus m

theorem two_paths (t : Contest G H .path .path x y)
    (p : Labels x (i-1) 1 i (i+1) (i+1))
    (q : Labels y i 1 (i+1) (i+1) (i-1)) : False := by
  have v := p.positive
  have z : 1 < i := by omega
  have s : Mixed (pent (i-1) 1 i (i+1) (i+1)) (climb i) := by
    have u := observation t
    change Mixed _ (Channel.edge x .path T-Channel.edge y .path T) at u
    rw [p.bag,p.path,q.path] at u
    convert u using 1
    unfold climb chain
    ring
  have r := prior s (climb_tip z) (by norm_num)
  simp only [pent,Multiset.count_cons,Multiset.count_zero] at r
  split_ifs at r <;> omega

lemma path_order (h : i < j)
    (t : trio e i (i+1) = trio m j (j+1))
    (u : pair (e+d) (i+(i+1)) = pair (m+d) (j+(j+1))) :
    Done (rpath i d e) (rpath j d m) := by
  have a := triple t
  have b := twin u
  have r : j=i+1 ∧ e=i+1+1 ∧ m=i ∧ d=i+1 := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  intro n G H k l x y v p q
  have a := path_kind p
  have b := path_kind q
  subst k l
  have f := path_labels v.row p
  have g := path_labels v.col q
  rw [Nat.add_sub_cancel] at f g
  exact (two_paths v f g).elim

lemma same_path (h : Fixed .path)
    (t : trio e i (i+1) = trio m j (j+1))
    (u : pair (e+d) (i+(i+1)) = pair (m+d) (j+(j+1))) :
    Done (rpath i d e) (rpath j d m) := by
  rcases lt_trichotomy i j with r|r|r
  · exact path_order r t u
  · subst j
    have y := triple t
    have s : e = m := by omega
    subst m
    intro n G H k l x y v p q
    have a := path_kind p
    have b := path_kind q
    subst k l
    exact h v (Atlas.weights v.row v.col (p.trans q.symm))
  exact Done.turn (path_order r t.symm u.symm)

end Band

end Chime

end Atlas
end LeafSplit
end

/- FluxPole -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}


/-- Coefficient of the simple pole, with its common edge factor removed. -/
def residue (s : Site) (I : Block) (L : Rays) (i : ℕ) :=
  pulse i (slot i L) + mark i s.L * road (rho i) I

lemma read_simple (s : Site) (L : Rays) (g : 0 < i) (h : TwigTree.good I) (e : i ∉ I) :
    Tip (fullRead s (i ::ₘ I) L i) (-1) (residue s I L i * rho i i) := by
  have k : TwigTree.good (i ::ₘ I) := by simpa [TwigTree.good] using And.intro g h
  have p : Tip (current (U^i) s (i ::ₘ I)) (-1) (res i s (i ::ₘ I)) := by
    simpa [e] using tipPole s k g
  have t := (summed L g).plus p
  rw [residue,add_mul,mul_assoc (mark i s.L),mul_comm (road (rho i) I) (rho i i)]
  simp only [fullRead,res,road,Multiset.map_cons,Multiset.prod_cons] at t ⊢
  exact t

lemma residue_tip (s : Site) (L : Rays) (g : 0 < i) (h : TwigTree.good I) (e : i ∉ I) :
    Tip (residue s I L i) 0 ((slot i L).card + earliest i I) := by
  have f := (pulse_tip (slot i L) g).plus ((mark_tip g s.good).mul (road_top g h e))
  rw [one_mul] at f
  exact f

lemma residue_ne (s : Site) (L : Rays) (g : 0 < i) (h : TwigTree.good I) (e : i ∉ I) :
    residue s I L i ≠ 0 := by
  rcases Nat.eq_zero_or_pos (slot i L).card with q|q
  · rw [residue,Multiset.card_eq_zero.mp q,show pulse i 0 = 0 by simp [Sun.pulse],zero_add]
    exact mul_ne_zero (mark_tip g s.good).atOne (road_ne g h)
  apply (residue_tip s L g h e).ne
  have z : 0 ≤ earliest i I := by unfold earliest; split <;> norm_num
  exact (add_pos_of_pos_of_nonneg (by exact_mod_cast q) z).ne'

lemma read_absent (s : Site) (g : 0 < i) (h : TwigTree.good I)
    (p : i ∉ I) (q : i ∉ L.map Ray.g) :
    Tip (fullRead s I L i) (-1) 0 := by
  have z : slot i L = 0 := Multiset.card_eq_zero.mp
    ((slot_count L i).trans (Multiset.count_eq_zero.mpr q))
  have f := (summed L g).plus_right (away s h g p) (by decide)
  rw [z,show pulse i 0 = 0 by simp [Sun.pulse],zero_mul] at f
  exact f

lemma read_repeated (s : Site) (L : Rays) (g : 0 < i) (h : TwigTree.good I)
    (p : 1 < I.count i) : Tip (fullRead s I L i) (-(I.count i:ℤ)) (res i s I) :=
  (summed L g).plus_left (tipPole s h g) (by omega)

/-- A higher pole at the center cannot be matched by terminal terms alone.
For a simple pole the other tree must carry the same length on a terminal. -/
lemma private_pole (g : 0 < i) (h : TwigTree.good I) (k : TwigTree.good J)
    (p : I.count i < J.count i) (e : i ∉ I → i ∉ L.map Ray.g)
    (v : fullRead s I L i = fullRead t J M i) : False := by
  by_cases d : 1 < J.count i
  · have z := read_repeated t M g k d
    rw [← v] at z
    have w := ((summed L g).down (show -(J.count i:ℤ) < -1 by omega)).plus
      ((tipPole s h g).down (by omega))
    rw [zero_add] at w
    exact res_ne t k g (z.unique w)
  have no : i ∉ I := Multiset.count_eq_zero.mp (by omega)
  have u := read_absent s g h no (e no)
  rw [v] at u
  obtain ⟨B,q⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by omega : 0 < J.count i))
  rw [q] at k u d
  rw [Multiset.count_cons_self] at d
  have l := good_rest k
  have b : i ∉ B := Multiset.count_eq_zero.mp (by omega)
  exact mul_ne_zero (residue_ne t M g l b) (rho_ne g g) ((read_simple t M g l b).unique u)

end LeafSplit.Atlas.Exchange
end

/- FluxCenter -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}


structure Twist (G H : SimpleGraph (Fin n)) (x y : Plan) (a : ℕ) : Prop where
  t : Contest G H .fork .fork x y
  pos : 0 < a
  xa : x.A.w = a
  xb : x.B.w = a
  xc : x.C.w = 1
  xd : x.D.w = a+1
  xe : x.E.w = a+1
  ya : y.A.w = a
  yb : y.B.w = a+1
  yc : y.C.w = 1
  yd : y.D.w = a+1
  ye : y.E.w = a

def central (x : Plan) : Block := x.p ::ₘ x.q ::ₘ x.r ::ₘ 0
def short (x : Plan) : Rays := ⟨x.A,x.p,x.hp⟩ ::ₘ ⟨x.B,x.q,x.hq⟩ ::ₘ 0
def apart (x : Plan) : Rays := ⟨x.A,x.p,x.hp⟩ ::ₘ ⟨x.E,x.s,x.hs⟩ ::ₘ 0

lemma central_good (x : Plan) : TwigTree.good (central x) :=
  three_good x.hp x.hq x.hr

lemma all_gaps (x : Plan) : x.gaps = x.s ::ₘ central x := by
  simp only [Plan.gaps,Counts.quad,central,Multiset.cons_swap]

lemma no_arms (h : x.Fits .fork) (p : x.C.w = 1) : x.C.L = 0 := by
  have k : x.C.m+1 = x.C.w := h.mid.2.1
  unfold Site.m at k
  exact Multiset.card_eq_zero.mp (by omega)

namespace Twist
variable (d : Twist G H x y a)
include d


lemma center : x.C = y.C :=
  Site.eq (d.xc.trans d.yc.symm) ((no_arms d.t.row d.xc).trans (no_arms d.t.col d.yc).symm)

lemma first_signal (i : ℕ) :
    fullRead x.C (central x) (if a = 1 then short x else 0) i =
    fullRead y.C (central y) (if a = 1 then apart y else 0) i := by
  have r := (Gleam.Probe.valid (U^i)).first d.t
  have h : a+1 ≠ 1 := by have := d.pos; omega
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Coin.all,ite_true,d.xa,d.xb,d.xc,
    d.xd,d.xe,d.ya,d.yb,d.yc,d.yd,d.ye,assign_eq,assign_ne h,zero_add,add_zero] at r
  by_cases b : a = 1
  · simp only [b,assign_eq] at r
    simp only [fullRead,central,b,ite_true,short,apart,raysum,Multiset.map_cons,
      Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,add_zero,current]
    rw [r,add_right_comm]
  simp only [assign_ne b,add_zero,zero_add] at r
  simp only [fullRead,central,ite_eq_right b,raysum,Multiset.map_zero,Multiset.sum_zero,
    zero_add,current]
  exact r

lemma same_long : x.s = y.s := by
  by_contra h
  have k := d.t.gaps
  rw [all_gaps,all_gaps] at k
  have z := congrArg (Multiset.count x.s) k
  rw [Multiset.count_cons_self,Multiset.count_cons_of_ne h] at z
  apply private_pole x.hs (central_good x) (central_good y) (by omega) _ (d.first_signal x.s)
  intro m
  simp only [central,Multiset.mem_cons,Multiset.notMem_zero,or_false,not_or] at m
  split <;> simp [short,m.1,m.2.1]

lemma same_center : central x = central y := by
  have k := d.t.gaps
  rwa [all_gaps,all_gaps,d.same_long,Multiset.cons_inj_right] at k

end Twist

end LeafSplit.Atlas.Exchange
end

/- FluxLower -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}

namespace Twist
variable (d : Twist G H x y a)
include d


lemma low_sum (k : OpenAt u c) :
    intens u c x.A (x.p ::ₘ 0) + intens u c x.B (x.q ::ₘ 0) =
    intens u c y.A (y.p ::ₘ 0) + intens u c y.E (y.s ::ₘ 0) := by
  let m : Mask := ⟨true,true,false,true,true⟩
  have hx : Allowed m x a := by
    constructor <;> simp [m,d.xa,d.xb,d.xd,d.xe]
  have hy : Allowed m y a := by
    constructor <;> simp [m,d.ya,d.yb,d.yd,d.ye]
  have z : board (onset u c) x .fork m = board (onset u c) y .fork m := by
    have g := d.same_center
    unfold central at g
    simp only [board,mix,Coin.rest,hold,colors,seats,links,wing,m,ite_true,
      Bool.false_eq_true,ite_false,mul_zero,zero_mul,add_zero,mul_one,one_mul,g,d.center]
  have b := k.read d.t hx hy z
  have h : a+1 ≠ a := by omega
  simpa only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,ite_true,Bool.false_eq_true,
    ite_false,d.xa,d.xb,d.xd,d.xe,d.ya,d.yb,d.yd,d.ye,assign_eq,assign_ne h,
    zero_add,add_zero] using b

lemma pair_gaps : x.p ::ₘ x.q ::ₘ (0:Block) = y.p ::ₘ y.s ::ₘ 0 := by
  have e : (short x).map Ray.g = (apart y).map Ray.g := by
    apply gap_congr
    intro i g
    apply sum_congr g
    simpa only [short,apart,raysum,Multiset.map_cons,Multiset.map_zero,
      Multiset.sum_cons,Multiset.sum_zero,add_zero] using d.low_sum (Gleam.Probe.valid (U^i))
  simpa only [short,apart,Multiset.map_cons,Multiset.map_zero] using e

lemma arms : x.A.L+x.B.L = y.A.L+y.E.L := by
  have h : a+1 ≠ a := by omega
  have e := d.t.rows a
  have k := d.same_center
  unfold central at k
  simp only [rowBag,Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,selectAt,Knot.all,d.xa,d.xb,d.xc,d.xd,d.xe,d.ya,d.yb,d.yc,d.yd,d.ye,
    assign_eq,assign_ne h,zero_add,add_zero,k,d.center] at e
  have z : (x.p ::ₘ (0:Block)) + (x.q ::ₘ 0) = (y.p ::ₘ (0:Block)) + (y.s ::ₘ 0) := by
    simpa only [Multiset.cons_add,Multiset.zero_add] using d.pair_gaps
  rw [add_comm (assign a 1 _)] at e
  rw [← add_assoc,← add_assoc (y.A.L+_),add_add_add_comm,add_add_add_comm y.A.L,z] at e
  exact add_right_cancel (add_right_cancel e)

end Twist

end LeafSplit.Atlas.Exchange
end

/- FluxAlign -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}


structure Along (G H : SimpleGraph (Fin n)) (x y : Plan) (a : ℕ)
    : Prop extends Twist G H x y a where
  pa : x.p = y.p
  qb : x.q = y.s
  la : x.A = y.A
  lb : x.B = y.E

lemma tip_equal (h : 0 < i) (k : 0 < j) (z : s.w = t.w)
    (e : Gauge.stamp s (i ::ₘ 0) = Gauge.stamp t (j ::ₘ 0)) :
    i = j ∧ s = t := by
  obtain ⟨p,q⟩ := Gauge.unique (Gleam.Probe.singleton h) (Gleam.Probe.singleton k) e
  exact ⟨by simpa using q,Site.eq z p⟩

namespace Twist
variable (d : Twist G H x y a)
include d


lemma swap : Twist G H x.swap y a :=
  ⟨d.t.swap,d.pos,d.xb,d.xa,d.xc,d.xd,d.xe,d.ya,d.yb,d.yc,d.yd,d.ye⟩

lemma pair_product :
    Gauge.stamp x.A (x.p ::ₘ 0) * Gauge.stamp x.B (x.q ::ₘ 0) =
    Gauge.stamp y.A (y.p ::ₘ 0) * Gauge.stamp y.E (y.s ::ₘ 0) := by
  have z : (x.p ::ₘ (0:Block)) + (x.q ::ₘ 0) = (y.p ::ₘ (0:Block)) + (y.s ::ₘ 0) := by
    simpa only [Multiset.cons_add,Multiset.zero_add] using d.pair_gaps
  simp only [Gauge.stamp,intens]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (road _ y.A.L),← Gauge.road_plus,← Gauge.road_plus,
    d.arms,z,Gauge.road_plus,Gauge.road_plus]

lemma orient : Along G H x y a ∨ Along G H x.swap y a := by
  rcases Gauge.twins (d.low_sum Gauge.valid) d.pair_product with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨r,w⟩ := tip_equal x.hp y.hp (d.xa.trans d.ya.symm) p
    obtain ⟨s,t⟩ := tip_equal x.hq y.hs (d.xb.trans d.ye.symm) q
    exact .inl ⟨d,r,s,w,t⟩
  obtain ⟨r,w⟩ := tip_equal x.hq y.hp (d.xb.trans d.ya.symm) q
  obtain ⟨s,t⟩ := tip_equal x.hp y.hs (d.xa.trans d.ye.symm) p
  exact .inr ⟨d.swap,r,s,w,t⟩

end Twist

end LeafSplit.Atlas.Exchange
end

/- FluxForce -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}


open Coin.Splash

def before : Mask := ⟨false,false,false,true,true⟩
def after : Mask := ⟨false,true,false,true,false⟩

lemma factor_move {R : Type} [CommRing R] (a b v p q r s i j : R) :
    mix .fork ⟨a,b,v,0,0⟩ ⟨p,q,r,s⟩ - mix .fork ⟨a,0,v,0,b⟩ ⟨p,i,j,q⟩ =
    (q-1)*v*b*(1+p*a) := by
  simp only [mix,wing]
  ring

namespace Along
variable (d : Along G H x y a)
include d


lemma board_move (p : Paint K) :
    board p x .fork before - board p y .fork after =
      (tie p x.q-1) * activity p x.C (central x) * activity p x.B (x.q ::ₘ 0) *
        (1+tie p x.p * activity p x.A (x.p ::ₘ 0)) := by
  have g := d.toTwist.same_center
  unfold central at g
  simp only [central,board,before,after,Coin.rest,hold,colors,seats,links,ite_true,
    Bool.false_eq_true,ite_false]
  rw [← g,← d.la,← d.lb,← d.toTwist.center,← d.pa,← d.qb]
  exact factor_move (R:=K) _ _ _ _ _ _ _ _ _

lemma leading (h : OpenAt u c) (z : u ≠ 0) :
    Tip (board (onset u c) x .fork before - board (onset u c) y .fork after) ((a+1:ℕ):ℤ)
      (-c⁻¹ * (factor u c x.q * intens u c x.C (central x) * intens u c x.B (x.q ::ₘ 0))) := by
  rw [d.board_move]
  have m : Tip (1+tie (onset u c) x.p * activity (onset u c) x.A (x.p ::ₘ 0)) 0 1 := by
    have e := (h.vertex x.A (Gleam.Probe.singleton x.hp)).down
      (by exact_mod_cast x.A.pos : (0:ℤ) < (x.A.w:ℤ))
    have b := Tip.one.plus ((edge_tip h x.hp z).mul e)
    rwa [mul_zero,add_zero] at b
  have f := ((((edge_tip h x.hq z).minus Tip.one).twist (h.vertex x.C (central_good x))).times
    (h.vertex x.B (Gleam.Probe.singleton x.hq))).mul m
  rw [d.xc,d.xb,mul_one,add_comm ((1:ℕ):ℤ)] at f
  rw [Nat.cast_add]
  convert f using 1
  unfold factor
  ring

lemma interaction (h : OpenAt u c) (z : u ≠ 0) :
    factor u c x.q * intens u c x.C (central x) * intens u c x.B (x.q ::ₘ 0) =
    (intens u c y.B (y.q ::ₘ 0) + intens u c y.D (y.r ::ₘ y.s ::ₘ 0)) -
    (intens u c x.D (x.r ::ₘ x.s ::ₘ 0) + intens u c x.E (x.s ::ₘ 0)) := by
  have hx : Allowed before x (a+1) := by constructor <;> simp [before,d.xd,d.xe]
  have hy : Allowed after y (a+1) := by constructor <;> simp [after,d.yb,d.yd]
  have w := ((h.probe .fork hy).diff).minus ((h.probe .fork hx).diff)
  rw [register d.t h.law (dot_free h.free),sub_sub_sub_cancel_left,← mul_sub] at w
  have r := mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero h.cz)) ((d.leading h z).unique w)
  simpa only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,
    before,after,ite_true,Bool.false_eq_true,ite_false,d.xd,d.xe,d.yb,d.yd,assign_eq,
    zero_add,add_zero] using r

end Along

end LeafSplit.Atlas.Exchange
end

/- FluxClash -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site} {L M : Rays}


open Coin.Splash

lemma outrank {P Q R S : Block} {b v w z : Site}
    (g : 0 < i) (k : 0 < j) (hi : TwigTree.good I) (hj : TwigTree.good J)
    (hp : TwigTree.good P) (hq : TwigTree.good Q)
    (hr : TwigTree.good R) (hs : TwigTree.good S)
    (p : P.count i < I.count i + J.count i) (q : Q.count i < I.count i + J.count i)
    (r : R.count i < I.count i + J.count i) (l : S.count i < I.count i + J.count i)
    (e : factor V (near (U^i)) j * current (U^i) s I * current (U^i) t J =
      (current (U^i) b P+current (U^i) v Q) - (current (U^i) w R+current (U^i) z S)) :
    False := by
  have f := ((factor_tip g k).twist (tipPole s hi g)).times (tipPole t hj g)
  rw [e] at f
  let n := -(I.count i:ℤ) + -(J.count i:ℤ)
  have d := (((tipPole b hp g).down (show n < -(P.count i:ℤ) by unfold n; omega)).plus
    ((tipPole v hq g).down (by unfold n; omega))).minus
    (((tipPole w hr g).down (by unfold n; omega)).plus
    ((tipPole z hs g).down (by unfold n; omega)))
  rw [sub_self] at d
  exact mul_ne_zero (mul_ne_zero
    (bond_ne (pin_free _ k) pin_ne (pow_ne_zero _ pin_ne) (inc_nonzero g))
    (res_ne s hi g)) (res_ne t hj g) (f.unique d)

namespace Along
variable (d : Along G H x y a)
include d


lemma loss : False := by
  have e := d.toTwist.same_center
  unfold central at e
  rw [d.pa,Multiset.cons_inj_right] at e
  have h := congrArg (Multiset.count x.p) e
  have g : V ≠ 0 := by rw [← map_zero Jet.dot]; exact dot_injective.ne pin_ne
  have w := d.interaction (Gleam.Probe.valid (U^x.p)) g
  refine outrank (s:=x.C) (t:=x.B) (b:=y.B) (v:=y.D) (w:=x.D) (z:=x.E)
    x.hp x.hq (central_good x) (Gleam.Probe.singleton x.hq)
    (Gleam.Probe.singleton y.hq) (pair_good y.hr y.hs)
    (pair_good x.hr x.hs) (Gleam.Probe.singleton x.hs) ?_ ?_ ?_ ?_ w
  all_goals
    simp only [central,d.toTwist.same_long,← d.qb,Multiset.count_cons,
      Multiset.count_zero,ite_true] at h ⊢
    omega

end Along

end LeafSplit.Atlas.Exchange
end

/- FluxFinal -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe Sun

/-- Exchanging the low and high terminals cannot preserve the observations. -/
theorem reject {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {a : ℕ}
    (t : Contest G H .fork .fork x y) (ha : 0 < a)
    (u : x.A.w = a) (v : x.B.w = a) (w : x.C.w = 1) (r : x.D.w = a+1) (s : x.E.w = a+1)
    (U : y.A.w = a) (V : y.B.w = a+1) (W : y.C.w = 1) (R : y.D.w = a+1) (S : y.E.w = a) :
    False := by
  have d : Twist G H x y a := ⟨t,ha,u,v,w,r,s,U,V,W,R,S⟩
  rcases d.orient with z|z <;> exact z.loss

end LeafSplit.Atlas.Exchange
end

/- ForkChord -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


lemma sharp (u : 1 < j) : (B 1-B (j+1))*(B (j-1)-B j) ≠ Q j := by
  have p : 0 < j := by omega
  have q : 0 < j-1 := by omega
  intro h
  rw [first (by omega),gap q (by omega : j-1 < j),depth p,
    show j-(j-1)=1 by omega,show U 1=1-T by rw [U,pow_one],
    mul_mul_mul_comm T,← pow_succ',Nat.sub_add_cancel p] at h
  have e := mul_left_cancel₀ (pow_ne_zero _ (pin_ne (K:=ℚ))) h
  have a := nz p
  have b := nz q
  have c := nz (Nat.succ_pos j)
  have z := clear
  field_simp at e
  rw [Nat.add_sub_cancel] at e
  apply Unequal u
  linear_combination -e

lemma move (u : 1 < j) (w : j < i) (r : 1 < d) :
    Tip ((B 1-B d)*(B (j-1)-B (i-1))) (j:ℤ) 1 := by
  have p := (gap_tip (by decide) r).times (gap_tip (by omega : 0 < j-1) (by omega : j-1 < i-1))
  rwa [one_mul,show ((1:ℕ):ℤ)+((j-1:ℕ):ℤ)=(j:ℤ) by omega] at p

lemma pure_fork (u : 1 < j) (w : j < i) (r : 1 < d)
    (m : Mixed (pent (d-1) (j-1) 1 d (i-1)) ((B 1-B d)*(B (j-1)-B (i-1)))) :
    i=j+1 ∧ d=j := by
  have a := move u w r
  have g := prior m a one_ne_zero
  simp only [pent,Multiset.count_cons,Multiset.count_zero] at g
  have e : i=j+1 ∧ (d=j ∨ d=j+1) := by split_ifs at g <;> omega
  refine ⟨e.1,e.2.resolve_right (fun z => ?_)⟩
  have h := only m a (by
    intro n v
    simp only [pent,Multiset.count_cons,Multiset.count_zero] at v
    split_ifs at v <;> omega)
  rw [z,e.1,Nat.add_sub_cancel] at h
  exact sharp u h

theorem isolate_fork (t : Contest G H .fork .fork x y) (w : j < i)
    (p : Labels x (d-1) (j-1) 1 d (i-1))
    (q : Labels y (d-1) (i-1) 1 d (j-1)) : False := by
  have h := p.positive
  have u : 1 < j := by omega
  have r : 1 < d := by omega
  have m : Mixed (pent (d-1) (j-1) 1 d (i-1)) ((B 1-B d)*(B (j-1)-B (i-1))) := by
    have v := observation t
    change Mixed _ (Channel.edge x .fork T-Channel.edge y .fork T) at v
    rw [p.bag,p.fork,q.fork] at v
    convert v using 1
    unfold bent
    ring
  obtain ⟨e,g⟩ := pure_fork u w r m
  obtain ⟨A,C,D,E,L⟩ := p
  obtain ⟨a,c,b,f,l⟩ := q
  apply Exchange.reject (a:=j-1) t <;> omega

end Band

end Chime

end Atlas
end LeafSplit
end

/- CrossedForks -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


variable {c f : ℕ}

lemma orders {a b c f : ℕ} (h : a=c ∧ b=f ∨ a=f ∧ b=c) :
    pair a b = pair c f := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Multiset.cons_swap _ _ _

lemma middle (v : i ≠ j) (t : trio i a b = trio j c f)
    (u : pair (i+d) (a+b) = pair (j+d) (c+f)) :
    pair a b = pair d j ∧ pair c f = pair d i := by
  have z := triple t
  have r := twin u
  constructor <;> apply orders <;> omega

lemma order_fork (m : Contest G H .fork k x y) (p : Labels x (a-1) (b-1) 1 d e)
    (h : pair a b = pair i j) :
    ∃ X, Contest G H .fork k X y ∧ Labels X (i-1) (j-1) 1 d e := by
  rcases twin h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨x,m,p⟩
  exact ⟨x.swap,m.swap,p.swap⟩

lemma same_fork (z : Fixed .fork) (t : trio i a b = trio j c f)
    (u : pair (i+d) (a+b) = pair (j+d) (c+f)) :
    Done (rfork i d a b) (rfork j d c f) := by
  intro n G H k l x y v p q
  have h := fork_kind p
  have g := fork_kind q
  subst k l
  have p := fork_labels v.row p
  have q := fork_labels v.col q
  by_cases m : i=j
  · subst j
    have h : pair a b=pair c f := (Multiset.cons_inj_right _).mp t
    obtain ⟨X,H,P⟩ := order_fork v p h
    exact z H (P.aligned q)
  obtain ⟨p',q'⟩ := middle m t u
  obtain ⟨X,w,P⟩ := order_fork v p p'
  obtain ⟨Y,r,Q⟩ := order_fork w.turn q q'
  rcases lt_or_gt_of_ne m with h|h
  · exact (isolate_fork r h Q P).elim
  exact (isolate_fork r.turn h P Q).elim

end Band

end Chime

end Atlas
end LeafSplit
end

/- EchoPair -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin

namespace Chime

namespace Band

open Counts
variable {i j a b d e m n₁ : ℕ} {W : Block}


def lower (i j : ℕ) := response (i+1) i - (B 1-B (i+1))*(B (i-1)-B j)

lemma front_lower (u : 1 < i) (v : 0 < j) :
    Tip (lower i j) ((1:ℕ):ℤ) 1 := by
  have m := (face (by omega : 0 < i-1)).minus (face v)
  have q := (gap_tip (by decide) (by omega : 1 < i+1)).mul m
  simpa only [sub_self,mul_zero,sub_zero,lower] using
    (onset (Nat.succ_pos i) u).minus q

lemma low_three (u : 2 < i) : Tip (lower i 1-Q 1) ((2:ℕ):ℤ) 1 := by
  have a := gap_tip (by decide) (by omega : 1 < i+1)
  have b := gap_tip (by decide) (by omega : 1 < i-1)
  have c := long (i:=i) (Nat.succ_pos i) (by omega) (by omega)
  have m := (a.times b).minus (c.down (by omega : ((2:ℕ):ℤ) < (i:ℤ)))
  rw [one_mul,sub_zero] at m
  simp only [Nat.succ_eq_add_one] at m
  convert m using 1 <;> first | (unfold lower; ring) | norm_num

lemma low_two (v : 1 < j) : Tip (Q 1-lower 2 j) ((2:ℕ):ℤ) (1+1) := by
  have a := gap_tip (by decide) (by decide : 1 < 2+1)
  have b := gap_tip (by decide) v
  have c := long (i:=2) (Nat.succ_pos 2) (by decide) (by decide)
  have m := a.times b
  rw [one_mul,show ((1:ℕ):ℤ)+((1:ℕ):ℤ)=((2:ℕ):ℤ) by decide] at m
  change Tip (Q 1-(response (2+1) 2-(B 1-B (2+1))*(B 1-B j))) _ _
  rw [show ∀ a b c : F, a-(b-c)=a-b+c by intros; ring]
  exact c.plus m

lemma pair_eq : Q 1 - lower 2 2 = 2*T^2*(1-T)/U 3 := by
  change Q 1 - (B 3*(B 1-B 2) - (B 1-B 3)*(B 1-B 2)) = _
  rw [Qone,first (by decide : 1 < 2),first (by decide : 1 < 3),core (by decide : 0 < 3)]
  have a := nz (by decide : 0 < 3)
  have b := nz (by decide : 0 < 2)
  field_simp
  unfold U
  norm_num
  ring

lemma pair_ne : Q 1 - lower 2 2 ≠ (2:F)*Q 2 := by
  intro r
  rw [pair_eq,depth (by decide)] at r
  have a := nz (by decide : 0 < 3)
  have b := nz (by decide : 0 < 2)
  have c := clear
  have d : T ≠ 0 := pin_ne
  have two : (2:F) ≠ 0 := by
    have z := dot_injective.ne (by norm_num : (2:ℚ)≠0)
    simpa using z
  field_simp at r
  apply Unequal (i:=2) (by decide)
  change U 1*U 3=U 2^2
  rw [show U 1=1-T by rw [U,pow_one]]
  linear_combination -r

theorem forbid_lower (u : 1 < i) (v : 0 < j) (r : j ≠ i-1)
    (m : Mixed (row i (i+1) j) (lower i j)) : False := by
  have p := front_lower u v
  have w := one_twice u (prior m p one_ne_zero)
  have q := surplus m p
  by_cases b : 2 < i
  · have h : j=1 := by omega
    subst j
    have d := prior q (low_three b) one_ne_zero
    simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at d
    split_ifs at d <;> omega
  have h : i=2 := by omega
  subst i
  have s := opposite q
  rw [neg_sub] at s
  have f := knock s (low_two (by omega)) (by norm_num)
  have z := f.1
  simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at z
  have y : j=2 := by split_ifs at z <;> omega
  subst j
  apply pair_ne
  have a := f.2.2 (by
    intro d u
    simp only [row,pent,Multiset.count_cons,Multiset.count_zero] at u
    split_ifs at u <;> omega)
  simpa only [Rat.cast_add,Rat.cast_one,one_add_one_eq_two,Rat.cast_ofNat] using a

end Band

end Chime

end Atlas
end LeafSplit
end
