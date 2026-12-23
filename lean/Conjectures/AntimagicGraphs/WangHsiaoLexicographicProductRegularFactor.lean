import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.AntimagicGraphs.RegularGraphsComplete

namespace LexLabel

open Finset
open scoped Classical

private def Magic (V : Type) [Fintype V] : Prop :=
  ∃ (f : V → V → ℕ) (s : ℕ),
    (∀ i j, f i j < Fintype.card V * Fintype.card V) ∧
    (∀ i j u v, f i j = f u v → i = u ∧ j = v) ∧
    (∀ i, ∑ j, f i j = s) ∧ (∀ j, ∑ i, f i j = s)

private theorem transport {V W : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (h : Magic W) : Magic V := by
  obtain ⟨f,s,lt,inj,row,col⟩ := h
  refine ⟨fun i j => f (e i) (e j),s,?_,?_,?_,?_⟩
  · intro i j
    rw [Fintype.card_congr e]
    exact lt _ _
  · intro i j u v eq
    obtain ⟨a,b⟩ := inj _ _ _ _ eq
    exact ⟨e.injective a,e.injective b⟩
  · intro i
    exact (e.sum_comp (f (e i))).trans (row _)
  · intro j
    exact (e.sum_comp (fun i => f i (e j))).trans (col _)

private theorem digits {k i j u v : ℕ} (hj : j < k) (hv : v < k)
    (e : k*i+j = k*u+v) : i = u ∧ j = v := by
  have a := congrArg (fun x => x % k) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hv] at a
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega),a⟩

private theorem dig_lt {k n i j : ℕ} (hi : i < n) (hj : j < k) :
    k*i+j < k*n := by
  have h := Nat.mul_le_mul_left k hi
  rw [Nat.mul_succ] at h
  omega

private theorem odd_square {n : ℕ} (ho : Odd n) : Magic (Fin n) := by
  obtain ⟨k,hk⟩ := ho
  have : NeZero n := ⟨by omega⟩
  let f := fun i j : Fin n => n*(i+j).val + (i-j).val
  let s := ∑ i : Fin n, i.val
  refine ⟨f,n*s+s,?_,?_,?_,?_⟩
  · intro i j
    rw [Fintype.card_fin]
    exact dig_lt (i+j).isLt (i-j).isLt
  · intro i j u v e
    obtain ⟨h₁,h₂⟩ := digits (i-j).isLt (u-v).isLt e
    have eq1 : i+j = u+v := Fin.ext h₁
    have eq2 : i-j = u-v := Fin.ext h₂
    have he : i+i = u+u := by
      calc
        _ = i+j+(i-j) := by abel
        _ = u+v+(u-v) := by rw [eq1,eq2]
        _ = u+u := by abel
    have dbl (x : Fin n) : (x+x).val =
        if x.val+x.val < n then x.val+x.val else x.val+x.val-n := by
      rw [Fin.val_add]
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have t := congrArg Fin.val he
    rw [dbl,dbl] at t
    have eq : i = u := Fin.ext (by split_ifs at t <;> omega)
    rw [eq] at eq1
    exact ⟨eq,add_left_cancel eq1⟩
  · intro i
    unfold f
    rw [sum_add_distrib,← mul_sum]
    exact congrArg₂ (· + ·) (congrArg (n*·) (Equiv.sum_comp (Equiv.addLeft i) Fin.val))
      (Equiv.sum_comp (Equiv.subLeft i) Fin.val)
  · intro j
    unfold f
    rw [sum_add_distrib,← mul_sum]
    exact congrArg₂ (· + ·) (congrArg (n*·) (Equiv.sum_comp (Equiv.addRight j) Fin.val))
      (Equiv.sum_comp (Equiv.subRight j) Fin.val)


-- In each two-by-two tile the low digits on opposite colours are
-- complementary. The high digits are a permutation of the four blocks.
private def tile (s t r c : Bool) : ℕ :=
  if s then (if r then (if c then 2 else 3) else (if c then 1 else 0))
  else if t then (if r then (if c then 0 else 2) else (if c then 3 else 1))
  else (if r then (if c then 1 else 3) else (if c then 2 else 0))

private theorem tile_bound : ∀ s t r c, tile s t r c < 4 := by decide
private theorem tile_parity : ∀ s t u r c a b,
    tile s t r c = tile s u a b → (r = c ↔ a = b) := by decide
private theorem tile_inj : ∀ s t r c a b,
    tile s t r c = tile s t a b → r = a ∧ c = b := by decide
private theorem tile_col : ∀ s t c, tile s t true c + tile s t false c = 3 := by decide
private theorem tile_row : ∀ s t : Bool, (s = true → t = false) →
    tile s t false true + tile s t false false + (if s then 1 else 0) =
    2 + 2*(if t then 1 else 0) := by decide
private theorem tile_all : ∀ s t,
    tile s t false true + tile s t false false +
    (tile s t true true + tile s t true false) = 6 := by decide

private def flip {k : ℕ} (i : Fin k) (r c : Bool) := if r = c then i else i.rev
private def low {k : ℕ} (i j : Fin k) (r c : Bool) :=
  k*(flip i r c).val + (flip j r c).val

private theorem low_lt {k : ℕ} (i j : Fin k) (r c : Bool) : low i j r c < k*k :=
  dig_lt (flip i r c).isLt (flip j r c).isLt

private theorem complement {k : ℕ} (i j : Fin k) :
    k*i.val + j.val + (k*i.rev.val + j.rev.val) = k*k-1 := by
  have a : i.val + i.rev.val + 1 = k := by rw [Fin.val_rev]; omega
  have b : j.val + j.rev.val + 1 = k := by rw [Fin.val_rev]; omega
  have e := congrArg (fun x => k*x) a
  simp only [mul_add,mul_one] at e
  omega

private theorem low_row {k : ℕ} (i j : Fin k) (r : Bool) :
    low i j r true + low i j r false = k*k-1 := by
  cases r <;> simp only [low,flip, Bool.false_eq_true, Bool.true_eq_false, ite_false,ite_true] <;> have := complement i j <;> omega
private theorem low_col {k : ℕ} (i j : Fin k) (c : Bool) :
    low i j true c + low i j false c = k*k-1 := by
  cases c <;> simp only [low,flip, Bool.false_eq_true, Bool.true_eq_false, ite_false,ite_true] <;> have := complement i j <;> omega

private theorem selection {k : ℕ} (hk : 2 ≤ k) :
    ∃ S T : Finset (Fin k), (∀ j, j.rev ∈ S ↔ j ∈ S) ∧
      (∀ j ∈ S, j ∉ T) ∧ 2*T.card = k+S.card := by
  rcases Nat.even_or_odd k with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨t,_,e⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin k))) (n := l) (by rw [card_univ,Fintype.card_fin]; omega)
    exact ⟨∅,t,by simp,by simp,by simp [e]; omega⟩
  · let mid : Fin k := ⟨l,by omega⟩
    have rev : mid.rev = mid := Fin.ext (by rw [Fin.val_rev]; unfold mid; simp; omega)
    obtain ⟨t,sub,e⟩ := exists_subset_card_eq (s := univ.erase mid) (n := l+1)
      (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
    refine ⟨{mid},t,?_,?_,?_⟩
    · intro j
      simp only [mem_singleton]
      exact ⟨fun a => by rw [← Fin.rev_rev j,a,rev],fun a => by rw [a,rev]⟩
    · intro j hj ht
      exact (mem_erase.mp (sub ht)).1 (mem_singleton.mp hj)
    · rw [e,card_singleton]; omega


private noncomputable def hi {k : ℕ} (S T : Finset (Fin k)) (j : Fin k) :=
  tile (decide (j ∈ S)) (decide (j ∈ T))

private theorem high_rows {k : ℕ} {S T : Finset (Fin k)}
    (dis : ∀ j ∈ S, j ∉ T) (size : 2*T.card = k+S.card) (r : Bool) :
    (∑ j, (hi S T j r true + hi S T j r false)) = k * 3 := by
  have count (U : Finset (Fin k)) : (∑ j, if j ∈ U then 1 else 0 : ℕ) = U.card := by
    rw [sum_boole]
    simp
  have eq (j : Fin k) :
      hi S T j false true + hi S T j false false + (if j ∈ S then 1 else 0) =
      2 + 2 * (if j ∈ T then 1 else 0) := by
    have d : decide (j ∈ S) = true → decide (j ∈ T) = false := by simpa using dis j
    simpa [hi] using tile_row _ _ d
  have h := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  rw [sum_add_distrib, sum_add_distrib (f := fun _ => 2), ← mul_sum,count,count,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have all := sum_congr (s₁ := univ) rfl
    (fun j _ => tile_all (decide (j ∈ S)) (decide (j ∈ T)))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at all
  unfold hi at *
  cases r <;> omega

private theorem flip_unique {k : ℕ} {i j : Fin k} {r c a b : Bool}
    (e : flip i r c = flip j a b) (p : r = c ↔ a = b) : i = j := by
  by_cases h : r = c
  · simpa [flip,h,p.mp h] using e
  · have eq : i.rev = j.rev := by simpa [flip,h,mt p.mpr h] using e
    simpa using congrArg Fin.rev eq

private theorem even_square {k : ℕ} (hk : 2 ≤ k) : Magic (Fin k × Bool) := by
  obtain ⟨S,T,rv,dis,size⟩ := selection hk
  let f := fun (x y : Fin k × Bool) => k*k*hi S T y.1 x.2 y.2 + low x.1 y.1 x.2 y.2
  refine ⟨f,k*k*(k*3) + k*(k*k-1),?_,?_,?_,?_⟩
  · rintro ⟨i,r⟩ ⟨j,c⟩
    have h := dig_lt (tile_bound (decide (j ∈ S)) (decide (j ∈ T)) r c) (low_lt i j r c)
    exact lt_of_lt_of_eq h (by simp; ring)
  · rintro ⟨i,r⟩ ⟨j,c⟩ ⟨u,a⟩ ⟨v,b⟩ eq
    obtain ⟨h,l⟩ := digits (low_lt i j r c) (low_lt u v a b) eq
    have ⟨di,dj⟩ := digits (flip j r c).isLt (flip v a b).isLt l
    have ej : flip j r c = flip v a b := Fin.ext dj
    have mem : ∀ (z : Fin k) (p q : Bool), flip z p q ∈ S ↔ z ∈ S := by
      intro z p q
      unfold flip
      split
      · rfl
      · exact rv z
    have sm : j ∈ S ↔ v ∈ S := by rw [← mem j r c,ej,mem]
    change hi S T j r c = hi S T v a b at h
    unfold hi at h
    have ee : decide (j ∈ S) = decide (v ∈ S) := by simp only [sm]
    rw [ee] at h
    have p := tile_parity _ _ _ _ _ _ _ h
    have ei := flip_unique (Fin.ext di : flip i r c = flip u a b) p
    have ev := flip_unique ej p
    subst j
    have ⟨er,ec⟩ := tile_inj _ _ _ _ _ _ h
    exact ⟨Prod.ext ei er, Prod.ext rfl ec⟩
  · rintro ⟨i,r⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, f]
    simp_rw [show ∀ j, k*k*hi S T j r true + low i j r true +
        (k*k*hi S T j r false + low i j r false) =
        k*k*(hi S T j r true + hi S T j r false) + (k*k-1) from
      fun j => by rw [mul_add, ← low_row i j r]; ring]
    rw [sum_add_distrib,← mul_sum,high_rows dis size,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  · rintro ⟨j,c⟩
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,f]
    have eq (i : Fin k) : k*k*hi S T j true c + low i j true c +
        (k*k*hi S T j false c + low i j false c) = k*k*3 + (k*k-1) := by
      have h : hi S T j true c + hi S T j false c = 3 := tile_col _ _ _
      rw [← h, ← low_col i j c,mul_add]
      ring
    simp_rw [eq]
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring

private theorem make {V : Type} [Fintype V] (hn : 3 ≤ Fintype.card V) : Magic V := by
  rcases Nat.even_or_odd (Fintype.card V) with ⟨k,h⟩|h
  · exact transport (Fintype.equivOfCardEq (by simp; omega :
      Fintype.card V = Fintype.card (Fin k × Bool))) (even_square (by omega))
  · exact transport (Fintype.equivFin V) (odd_square h)


variable {U W : Type}

private noncomputable def L {G : SimpleGraph U} (e : G.edgeSet) : U :=
  (Quot.out e.val).1
private noncomputable def R {G : SimpleGraph U} (e : G.edgeSet) : U :=
  (Quot.out e.val).2

private theorem ends {G : SimpleGraph U} (e : G.edgeSet) : s(L e,R e) = e.val := by
  change Quot.mk (Sym2.Rel U) (Quot.out e.val) = e.val
  exact Quot.out_eq e.val

private theorem joins {G : SimpleGraph U} (e : G.edgeSet) : G.Adj (L e) (R e) := by
  rw [← G.mem_edgeSet,ends]
  exact e.property

private def lex (G : SimpleGraph U) (H : SimpleGraph W) : SimpleGraph (U × W) :=
  SimpleGraph.fromRel (fun a b => G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2))

private theorem adjacent {G : SimpleGraph U} {H : SimpleGraph W} {u v : U} {i j : W} :
    (lex G H).Adj (u,i) (v,j) ↔ G.Adj u v ∨ (u = v ∧ H.Adj i j) := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · rcases h with a|⟨a,b⟩
      · exact Or.inl a.symm
      · exact Or.inr ⟨a.symm,b.symm⟩
  · intro h
    refine ⟨?_,Or.inl h⟩
    intro e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact h.elim (fun q => q.ne a) (fun q => q.2.ne b)

private abbrev Edges (G : SimpleGraph U) (H : SimpleGraph W) :=
  (U × H.edgeSet) ⊕ (G.edgeSet × W × W)

private noncomputable def edge (G : SimpleGraph U) (H : SimpleGraph W) :
    Edges G H → Sym2 (U × W)
  | .inl (u,e) => s((u,L e),(u,R e))
  | .inr (e,i,j) => s((L e,i),(R e,j))

private theorem same_edge {G : SimpleGraph U} {e f : G.edgeSet}
    (h : s(L e,R e) = s(L f,R f)) : e = f := by
  rw [ends,ends] at h
  exact Subtype.ext h

private theorem edge_inj (G : SimpleGraph U) (H : SimpleGraph W) :
    Function.Injective (edge G H) := by
  rintro (⟨u,e⟩|⟨e,i,j⟩) (⟨v,f⟩|⟨f,a,b⟩) h <;>
    simp only [edge,Sym2.eq_iff,Prod.mk.injEq] at h
  · have uv : u = v := h.elim (fun t => t.1.1) (fun t => t.1.1)
    have ef : e = f := same_edge (Sym2.eq_iff.mpr (h.imp
      (fun t => ⟨t.1.2,t.2.2⟩) (fun t => ⟨t.1.2,t.2.2⟩)))
    rw [uv,ef]
  · exfalso
    apply (joins f).ne
    exact h.elim (fun t => t.1.1.symm.trans t.2.1) (fun t => t.2.1.symm.trans t.1.1)
  · exfalso
    apply (joins e).ne
    exact h.elim (fun t => t.1.1.trans t.2.1.symm) (fun t => t.1.1.trans t.2.1.symm)
  · have ef : e = f := same_edge (Sym2.eq_iff.mpr (h.imp
      (fun t => ⟨t.1.1,t.2.1⟩) (fun t => ⟨t.1.1,t.2.1⟩)))
    subst f
    rcases h with h | h
    · rw [h.1.2,h.2.2]
    · exact False.elim ((joins e).ne h.1.1)

private theorem edge_range (G : SimpleGraph U) (H : SimpleGraph W) :
    Set.range (edge G H) = (lex G H).edgeSet := by
  ext e
  constructor
  · rintro ⟨(⟨u,f⟩|⟨f,i,j⟩),rfl⟩
    · exact (lex G H).mem_edgeSet.mpr (adjacent.mpr (Or.inr ⟨rfl,joins f⟩))
    · exact (lex G H).mem_edgeSet.mpr (adjacent.mpr (Or.inl (joins f)))
  · induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨u,i⟩ := a
      obtain ⟨v,j⟩ := b
      rw [SimpleGraph.mem_edgeSet,adjacent]
      rintro (h|⟨rfl,h⟩)
      · let f : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr h⟩
        have eq : s(L f,R f) = s(u,v) := ends f
        rcases Sym2.eq_iff.mp eq with ⟨e,e'⟩ | ⟨e,e'⟩
        · exact ⟨.inr (f,i,j),by simp only [edge,e,e']⟩
        · exact ⟨.inr (f,j,i),by simp only [edge,e,e']; exact Sym2.eq_swap⟩
      · let f : H.edgeSet := ⟨s(i,j),H.mem_edgeSet.mpr h⟩
        have eq : s(L f,R f) = s(i,j) := ends f
        refine ⟨.inl (u,f),?_⟩
        exact congrArg (Sym2.map (fun x => (u,x))) eq


variable [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
variable (G : SimpleGraph U) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

private def labelable {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] : Prop :=
  ∃ g : Sym2 V → ℕ, Set.BijOn g K.edgeSet (Set.Icc 1 K.edgeFinset.card) ∧
    Function.Injective (fun i => ∑ e ∈ K.incidenceFinset i, g e)

private theorem edge_total :
    Fintype.card (Edges G H) =
      H.edgeFinset.card * Fintype.card U +
      (Fintype.card W * Fintype.card W) * Fintype.card G.edgeSet := by
  unfold Edges
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    H.edgeFinset_card]
  ring

private noncomputable def score (f : Edges G H → ℕ) (u : U × W) : ℕ :=
  ∑ e, if u ∈ edge G H e then f e else 0

private theorem realize [DecidableRel (lex G H).Adj] (f : Edges G H → ℕ)
    (inj : Function.Injective f)
    (bd : ∀ e, 1 ≤ f e ∧ f e ≤ Fintype.card (Edges G H))
    (distinct : Function.Injective (score G H f)) : labelable (lex G H) := by
  let K := lex G H
  let g := Function.extend (edge G H) f (fun _ => 0)
  have he (e) : g (edge G H e) = f e := (edge_inj G H).extend_apply _ _ _
  have full : univ.image (edge G H) = K.edgeFinset := by
    ext x
    rw [SimpleGraph.mem_edgeFinset,mem_image]
    change _ ↔ x ∈ (lex G H).edgeSet
    rw [← edge_range]
    simp [Set.mem_range]
  have count : K.edgeFinset.card = Fintype.card (Edges G H) := by
    rw [← full,card_image_of_injective _ (edge_inj G H),card_univ]
  have im : univ.image f = Icc 1 K.edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      rw [mem_Icc,count]
      exact bd e
    · rw [card_image_of_injective _ inj,card_univ,Nat.card_Icc,count]
      omega
  have rep (e : Sym2 (U × W)) (h : e ∈ K.edgeSet) : ∃ a, edge G H a = e := by
    exact (show e ∈ Set.range (edge G H) by rw [edge_range]; exact h)
  refine ⟨g, ⟨?_,?_,?_⟩, ?_⟩
  · intro e h
    obtain ⟨a,rfl⟩ := rep _ h
    change 1 ≤ g (edge G H a) ∧ g (edge G H a) ≤ K.edgeFinset.card
    rw [he,count]
    exact bd a
  · intro e h e' h' eq
    obtain ⟨a,rfl⟩ := rep _ h
    obtain ⟨b,rfl⟩ := rep _ h'
    rw [he,he] at eq
    exact congrArg _ (inj eq)
  · intro t ht
    have mem : t ∈ univ.image f := by rw [im,mem_Icc]; exact ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    refine ⟨edge G H a, ?_, he a⟩
    rw [← edge_range]
    exact Set.mem_range_self _
  · have eq (x : U × W) : (∑ e ∈ K.incidenceFinset x, g e) = score G H f x := by
      rw [K.incidenceFinset_eq_filter,sum_filter,← full,sum_image (edge_inj G H).injOn]
      simp only [he,score]
    intro x y h
    exact distinct ((eq x).symm.trans (h.trans (eq y)))


private noncomputable def offset (e : G.edgeSet) : ℕ :=
  H.edgeFinset.card * Fintype.card U +
    (Fintype.card W * Fintype.card W) * (Fintype.equivFin G.edgeSet e).val

private noncomputable def labels (f : W → W → ℕ) (g : Sym2 W → ℕ) (j : U → ℕ) :
    Edges G H → ℕ
  | .inl (u,e) => H.edgeFinset.card * j u + g e.val
  | .inr (e,x,y) => offset G H e + f x y + 1

private theorem internal_bounds (g : Sym2 W → ℕ) (j : U → ℕ)
    (gb : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    (jb : ∀ u, j u < Fintype.card U) (u : U) (e : H.edgeSet) :
    1 ≤ H.edgeFinset.card * j u + g e.val ∧
    H.edgeFinset.card * j u + g e.val ≤ H.edgeFinset.card * Fintype.card U := by
  obtain ⟨hl,hu⟩ := gb.1 e.property
  have b := Nat.mul_le_mul_left H.edgeFinset.card (jb u)
  rw [Nat.mul_succ] at b
  omega

private theorem label_bounds (f : W → W → ℕ) (g : Sym2 W → ℕ) (j : U → ℕ)
    (fb : ∀ x y, f x y < Fintype.card W * Fintype.card W)
    (gb : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    (jb : ∀ u, j u < Fintype.card U) (e : Edges G H) :
    1 ≤ labels G H f g j e ∧ labels G H f g j e ≤ Fintype.card (Edges G H) := by
  rw [edge_total]
  rcases e with ⟨u,h⟩|⟨a,x,y⟩
  · have := internal_bounds H g j gb jb u h
    simp only [labels]
    omega
  · have := dig_lt (Fintype.equivFin G.edgeSet a).isLt (fb x y)
    simp only [labels,offset]
    omega

private theorem label_inj (f : W → W → ℕ) (g : Sym2 W → ℕ) (j : U → ℕ)
    (fb : ∀ x y, f x y < Fintype.card W * Fintype.card W)
    (fi : ∀ x y r s, f x y = f r s → x = r ∧ y = s)
    (gb : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    (ji : Function.Injective j) (jb : ∀ u, j u < Fintype.card U) :
    Function.Injective (labels G H f g j) := by
  rintro (⟨u,e⟩|⟨e,x,y⟩) (⟨v,h⟩|⟨h,r,s⟩) eq <;> simp only [labels,offset] at eq
  · obtain ⟨le,ue⟩ := gb.1 e.property
    obtain ⟨lh,uh⟩ := gb.1 h.property
    have e₁ : g e.val - 1 < H.edgeFinset.card := by omega
    have h₁ : g h.val - 1 < H.edgeFinset.card := by omega
    obtain ⟨uv,eh⟩ := digits (i := j u) (u := j v) e₁ h₁ (by omega)
    have he : e = h := Subtype.ext (gb.2.1 e.property h.property (by omega))
    rw [ji uv,he]
  · have := internal_bounds H g j gb jb u e
    omega
  · have := internal_bounds H g j gb jb v h
    omega
  · let q := Fintype.equivFin G.edgeSet
    have aux : Fintype.card W * Fintype.card W * (q e).val + f x y =
        Fintype.card W * Fintype.card W * (q h).val + f r s := by unfold q; omega
    obtain ⟨eh,ys⟩ := digits (fb x y) (fb r s) aux
    have e' : e = h := q.injective (Fin.ext eh)
    obtain ⟨x',y'⟩ := fi _ _ _ _ ys
    rw [e',x',y']


private theorem internal_sum (g : Sym2 W → ℕ) (j : U → ℕ) (u : U) (x : W)
    {k : ℕ} (reg : H.IsRegularOfDegree k) :
    (∑ p : U × H.edgeSet, if (u,x) ∈ edge G H (.inl p)
      then H.edgeFinset.card * j p.1 + g p.2.val else 0) =
      k * (H.edgeFinset.card * j u) + ∑ e ∈ H.incidenceFinset x, g e := by
  have aux (v : U) (e : H.edgeSet) :
      (u,x) ∈ edge G H (.inl (v,e)) ↔ u = v ∧ x ∈ e.val := by
    have mem : x ∈ e.val ↔ x = L e ∨ x = R e := by rw [← ends e,Sym2.mem_iff]
    rw [mem]
    simp only [edge,Sym2.mem_iff,Prod.mk.injEq,and_or_left]
  rw [Fintype.sum_prod_type, sum_eq_single u]
  · simp only [aux, true_and]
    calc
      _ = ∑ e ∈ H.incidenceFinset x, (H.edgeFinset.card * j u + g e) := by
        rw [H.incidenceFinset_eq_filter,sum_filter]
        exact (sum_subtype H.edgeFinset (fun e => H.mem_edgeFinset)
          (f := fun e => if x ∈ e then H.edgeFinset.card * j u + g e else 0)).symm
      _ = _ := by
        rw [sum_add_distrib,sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul]
  · intro v _ hv
    simp [aux,Ne.symm hv]
  · simp

private noncomputable def base (s : ℕ) (u : U) : ℕ :=
  ∑ e : G.edgeSet, if u = L e ∨ u = R e then
    Fintype.card W * offset G H e + s + Fintype.card W else 0

private theorem cross_one (f : W → W → ℕ) (s : ℕ)
    (row : ∀ i, ∑ z, f i z = s) (col : ∀ z, ∑ i, f i z = s)
    (u : U) (x : W) (e : G.edgeSet) :
    (∑ i : W, ∑ z : W, if (u,x) ∈ edge G H (.inr (e,i,z))
      then offset G H e + f i z + 1 else 0) =
      if u = L e ∨ u = R e then Fintype.card W * offset G H e + s + Fintype.card W else 0 := by
  by_cases l : u = L e
  · have aux (i z : W) : (u,x) ∈ edge G H (.inr (e,i,z)) ↔ x = i := by
      simp [edge,Sym2.mem_iff,l,(joins e).ne]
    rw [if_pos (Or.inl l),sum_eq_single x]
    · simp [aux,sum_add_distrib,row]
    · intro i _ hi
      simp [aux,Ne.symm hi]
    · simp
  by_cases r : u = R e
  · have aux (i z : W) : (u,x) ∈ edge G H (.inr (e,i,z)) ↔ x = z := by
      simp [edge,Sym2.mem_iff,r,(joins e).ne.symm]
    rw [if_pos (Or.inr r),sum_comm,sum_eq_single x]
    · simp [aux,sum_add_distrib,col]
    · intro i _ hi
      simp [aux,Ne.symm hi]
    · simp
  · simp [edge,Sym2.mem_iff,l,r]

private theorem score_eq (f : W → W → ℕ) (g : Sym2 W → ℕ) (j : U → ℕ) (s : ℕ)
    (row : ∀ i, ∑ z, f i z = s) (col : ∀ z, ∑ i, f i z = s)
    {k : ℕ} (reg : H.IsRegularOfDegree k) (u : U) (x : W) :
    score G H (labels G H f g j) (u,x) =
      (k * (H.edgeFinset.card * j u) + ∑ e ∈ H.incidenceFinset x, g e) + base G H s u := by
  unfold score
  rw [Fintype.sum_sum_type]
  congr 1
  · exact internal_sum G H g j u x reg
  · unfold base
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    exact cross_one G H f s row col u x e


-- Adapted from BoxAG.ranking in Conjectures.AntimagicGraphs.CartesianProductsAndPrisms.
private theorem ranking {W : Type} [Fintype W] (s : W → ℕ) :
    ∃ j : W → ℕ, Function.Injective j ∧ (∀ v, j v < Fintype.card W) ∧
      ∀ u v, j u < j v → s u ≤ s v := by
  classical
  let N := Fintype.card W
  let f := Fintype.equivFin W
  let t := fun x => s x * N + (f x).val
  have mono (x y : W) (a : s x < s y) : t x < t y := by
    have l := Nat.mul_le_mul_right N (show s x + 1 ≤ s y from a)
    rw [Nat.succ_mul] at l
    have r : (f x).val < N := (f x).isLt
    unfold t;omega
  have ti : Function.Injective t := by
    intro x y h
    rcases lt_trichotomy (s x) (s y) with a|a|a
    · exact ((mono x y a).ne h).elim
    · apply f.injective
      apply Fin.ext
      dsimp only [t] at h
      rw [a] at h
      omega
    · exact ((mono y x a).ne h.symm).elim
  let D := fun x => univ.filter (fun u => t u < t x)
  have lt (x y : W) (a : t x < t y) : (D x).card < (D y).card := by
    apply card_lt_card
    refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans a⟩,?_⟩
    intro b
    exact lt_irrefl _ (mem_filter.mp (b (show x ∈ D y from mem_filter.mpr ⟨mem_univ _,a⟩))).2
  refine ⟨fun x => (D x).card,?_,?_,?_⟩
  · intro x y h
    rcases lt_trichotomy (t x) (t y) with a|a|a
    · exact ((lt x y a).ne h).elim
    · exact ti a
    · exact ((lt y x a).ne h.symm).elim
  · intro x
    rw [← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _,fun b => lt_irrefl _ (mem_filter.mp (b (mem_univ x))).2⟩
  · intro x y hxy
    exact le_of_not_gt fun a => (lt y x (mono y x a)).not_ge hxy.le


private theorem fiber_bounds (g : Sym2 W → ℕ)
    (gb : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    {k : ℕ} (reg : H.IsRegularOfDegree k) (x : W) :
    k ≤ ∑ e ∈ H.incidenceFinset x, g e ∧
    ∑ e ∈ H.incidenceFinset x, g e ≤ k * H.edgeFinset.card := by
  have b (e) (he : e ∈ H.incidenceFinset x) :
      1 ≤ g e ∧ g e ≤ H.edgeFinset.card :=
    gb.1 (H.mem_edgeFinset.mp (H.incidenceFinset_subset x he))
  constructor
  · have t := sum_le_sum (s := H.incidenceFinset x) (fun e he => (b e he).1)
    simpa only [sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul,mul_one] using t
  · have t := sum_le_sum (s := H.incidenceFinset x) (fun e he => (b e he).2)
    simpa only [sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul] using t

private theorem solve [DecidableRel (lex G H).Adj] {k : ℕ}
    (hw : 3 ≤ Fintype.card W) (hk : 2 ≤ k) (reg : H.IsRegularOfDegree k)
    (magicH : labelable H) : labelable (lex G H) := by
  obtain ⟨g,gb,gi⟩ := magicH
  obtain ⟨f,s,fb,fi,row,col⟩ := make hw
  obtain ⟨j,ji,jb,mono⟩ := ranking (base G H s)
  refine realize G H (labels G H f g j) (label_inj G H f g j fb fi gb ji jb)
    (label_bounds G H f g j fb gb jb) ?_
  have step (u v : U) (x y : W) (h : j u < j v) :
      score G H (labels G H f g j) (u,x) < score G H (labels G H f g j) (v,y) := by
    rw [score_eq G H f g j s row col reg,score_eq G H f g j s row col reg,
      ← Nat.mul_assoc,← Nat.mul_assoc]
    have b := mono u v h
    have le := Nat.mul_le_mul_left (k * H.edgeFinset.card) h
    rw [Nat.mul_succ] at le
    have a := (fiber_bounds H g gb reg x).2
    have c := (fiber_bounds H g gb reg y).1
    omega
  rintro ⟨u,x⟩ ⟨v,y⟩ e
  rcases lt_trichotomy (j u) (j v) with h|h|h
  · exact False.elim ((step u v x y h).ne e)
  · have uv := ji h
    subst v
    rw [score_eq G H f g j s row col reg,score_eq G H f g j s row col reg] at e
    have xy : x = y := gi (Nat.add_left_cancel (Nat.add_right_cancel e))
    rw [xy]
  · exact False.elim ((step v u y x h).ne e.symm)

end LexLabel

open LexLabel

theorem Conjectures.AntimagicGraphs.WangHsiaoLexicographicProductRegularFactor : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let lexProd : ∀ {U W : Type}, SimpleGraph U → SimpleGraph W → SimpleGraph (U × W) :=
    fun G H =>
      SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
  exact ∀ (U W : Type) [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : SimpleGraph U) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (lexProd G H).Adj] (k : ℕ),
    2 ≤ Fintype.card U → 3 ≤ Fintype.card W → 2 ≤ k → H.IsRegularOfDegree k →
    IsAntimagic (lexProd G H)) := by
  intro IsAntimagic lexProd U W _ _ _ _ G H _ _ dl k _hu hw hk reg
  letI : DecidableRel (lex G H).Adj := dl
  have h := Conjectures.AntimagicGraphs.RegularGraphsComplete W H k hk reg
  exact solve G H hw hk reg h
