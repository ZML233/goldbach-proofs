import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part23
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part22

/- FluxSolo -/
noncomputable section
namespace LeafSplit.Atlas.Exchange
open Classical Lens Bough Beacon Jet Layers Coin Gleam.Probe
variable {n a i j : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K}
variable {I J : Block} {s t : Site}


lemma sole_observation {b z : Site}
    (m : TwigTree.good I) (l : TwigTree.good J) (p : I.card = 2) (q : J.card = 3)
    (e : 0 < i) (f : 0 < j) (u : s.w = t.w)
    (h : assign 1 s.w (current 0 s (i ::ₘ 0)) + current 0 b I =
      assign 1 s.w (current 0 t (j ::ₘ 0)) + current 0 z J) : False := by
  have r := tip0 b m
  have v := tip0 z l
  have y : current 0 b I = current 0 z J := by
    by_cases k : s.w = 1
    · rw [k,assign_eq,assign_eq] at h
      have a := (leaf_tip s e).plus_right r (by omega)
      rw [h] at a
      have d := a.unique ((leaf_tip t f).plus_right v (by omega))
      have g : i = j := by
        simpa using head_sum (Gleam.Probe.singleton e) (Gleam.Probe.singleton f) d
      subst j
      have w := Site.eq u (head_eq (Gleam.Probe.singleton e) d)
      rw [w] at h
      exact add_left_cancel h
    simpa only [assign_ne k,zero_add] using h
  rw [y] at r
  have a := r.index v (head_ne b m) (head_ne z l)
  omega

/-- At most one trivalent terminal can contribute. Its first coefficient
recovers the terminal. The remaining vertices have different orders at zero. -/
theorem solo {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .path .fork x y) (a : x.A.w = y.A.w) (b : x.B.w = 1)
    (c : x.C.w = y.B.w) (u : 1 < x.C.w) (d : x.D.w = y.D.w) (v : 1 < x.D.w)
    (e : x.E.w = y.E.w) (s : y.C.w = 1) (w : 1 < x.A.w ∨ 1 < x.E.w) : False := by
  have h := (Gleam.Probe.valid 0).first t
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,
    Coin.all,ite_true,← a,b,← c,← d,← e,s,assign_eq,assign_ne u.ne.symm,assign_ne v.ne.symm,add_zero] at h
  have m := pair_good x.hp x.hq
  have l := three_good y.hp y.hq y.hr
  rcases w with z|z
  · rw [assign_ne z.ne.symm,assign_ne z.ne.symm,zero_add,zero_add,add_comm,add_comm (intens _ _ y.C _)] at h
    exact sole_observation (s:=x.E) (t:=y.E) (b:=x.B) (z:=y.C) m l
      (by simp) (by simp) x.hs y.hs e h
  rw [assign_ne z.ne.symm,assign_ne z.ne.symm,add_zero,add_zero] at h
  exact sole_observation (s:=x.A) (t:=y.A) (b:=x.B) (z:=y.C) m l
    (by simp) (by simp) x.hp y.hp a h

end LeafSplit.Atlas.Exchange
end

/- Crossover -/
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


def ThinPair := ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan},
  Contest G H .path .fork x y → x.A.w = 1 → x.B.w = 1 → x.C.w = 2 →
  x.D.w = y.D.w → y.C.w = 1 → y.A.w = 1 →
  ((x.D.w = 1 ∧ y.B.w = 2 ∧ x.E.w = y.E.w) ∨
    (x.D.w = 2 ∧ x.E.w = 1 ∧ ((y.B.w = 2 ∧ y.E.w = 1) ∨ (y.B.w = 1 ∧ y.E.w = 2)))) → False

lemma payment_gap {a b c d e r s u v w : ℕ}
    (t : Contest G H .path .fork x y) (p : Labels x a b c d e) (q : Labels y r s u v w) :
    Mixed (pent a b c d e) (bent r s u v w - chain a b c d e) := by
  have z := observation t
  change Mixed _ (Channel.edge x .path T-Channel.edge y .fork T) at z
  rw [p.path,q.fork,p.bag] at z
  simpa only [neg_sub] using opposite z

lemma direct (s : ThinPair) (t : Contest G H .path .fork x y)
    (p : Labels x (i-1) 1 i d j)
    (q : Labels y (i-1) i 1 d j) : False := by
  have a := p.positive
  have u : 1 < i := by omega
  have h : Mixed (row i d j) (response d i) := by
    unfold row
    convert payment_gap t p q using 1
    unfold bent chain response
    ring
  have l := window (by omega) u h
  obtain ⟨A,B,C,D,E⟩ := p
  obtain ⟨r,v,w,m,n⟩ := q
  by_cases g : 1 < d ∧ (1 < i-1 ∨ 1 < j)
  · exact Exchange.solo t (A.trans r.symm) B (C.trans v.symm) (by omega)
      (D.trans m.symm) (by omega) (E.trans n.symm) w (by omega)
  apply s t <;> omega

lemma upper (s : ThinPair) (t : Contest G H .path .fork x y)
    (p : Labels x (i-1) 1 i i j)
    (q : Labels y (i-1) j 1 i i) (g : j ≠ i) : False := by
  have a := p.positive
  have u : 1 < i := by omega
  have z : row i j i = pent (i-1) 1 i i j := by simp only [row,pent,Multiset.cons_swap]
  have h : Mixed (row i j i) (response j i) := by
    rw [z]
    convert payment_gap t p q using 1
    unfold bent chain response
    ring
  have l := window (by omega) u h
  obtain ⟨A,B,C,D,E⟩ := p
  obtain ⟨r,v,w,m,n⟩ := q
  apply s t <;> omega

lemma below (t : Contest G H .path .fork x y)
    (p : Labels x (i-1) 1 i (i+1) j)
    (q : Labels y i j 1 (i+1) (i-1)) (g : j ≠ i-1) : False := by
  have a := p.positive
  apply forbid_lower (by omega : 1 < i) (by omega : 0 < j) g
  unfold row
  convert payment_gap t p q using 1
  unfold bent chain lower response
  ring

end Band

end Chime

end Atlas
end LeafSplit
end

/- SlantedProof -/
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


open Counts

lemma late (m : Mixed W p) (v : Tip p (i:ℤ) 0)
    (b : ∀ j, 2 ≤ W.count j → j ≤ i) : p = 0 := by
  obtain ⟨S,f,e,r⟩ := m
  change p = ∑ j ∈ S, (f j:F)*Q j at e
  by_cases g : S.Nonempty
  · let k := S.min' g
    have y : k ∈ S := Finset.min'_mem S g
    obtain ⟨l,u,o⟩ := r _ y
    have t (j : ℕ) (z : j ∈ S.erase k) : k < j := by
      obtain ⟨n,d⟩ := Finset.mem_erase.mp z
      exact lt_of_le_of_ne (Finset.min'_le S j d) (Ne.symm n)
    have z := (term u (f k)).plus (tail_sum f (S.erase k) t)
    rw [add_zero,Finset.add_sum_erase S (fun j => (f j:F)*Q j) y,← e] at z
    rcases lt_or_eq_of_le (b k l) with h|h
    · exact (o (z.unique (v.down (by omega)))).elim
    rw [← h] at v
    exact (o (z.unique v)).elim
  rw [e,Finset.not_nonempty_iff_eq_empty.mp g,Finset.sum_empty]

lemma distinct_path (t : Contest G H .path .path x y)
    (a : Labels x (i-1) j i (i+j) (j-1)) (b : Labels y (i-1) (i+j) j i (j-1))
    (v : i ≠ j) : False := by
  have g := a.positive
  have u : 1 < i := by omega
  have w : 1 < j := by omega
  have e : Mixed (pent (i-1) j i (i+j) (j-1)) (dissonance i j) := by
    have p := observation t
    change Mixed _ (Channel.edge x .path T-Channel.edge y .path T) at p
    rw [a.path,b.path,a.bag] at p
    convert p using 1
    unfold chain dissonance
    ring
  apply dissonance_ne u w v
  apply late e (dissonance_faint u w)
  intro n h
  by_contra! r
  have l : n ≠ i-1 := by omega
  have m : n ≠ j := by omega
  have s : n ≠ j-1 := by omega
  have y : n ≠ i := by omega
  simp only [pent,Multiset.count_cons_of_ne l,Multiset.count_cons_of_ne m,
    Multiset.count_cons_of_ne y,Multiset.count_cons,Multiset.count_zero] at h
  split_ifs at h <;> omega

theorem slanted : Slanted := by
  intro i j r n G H k l x y t f g
  have a := path_kind f
  have b := path_kind g
  subst k l
  exact (distinct_path t (path_labels t.row f) (path_labels t.col g) r).elim

end Band

end Chime

end Atlas
end LeafSplit
end

/- LastBends -/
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

lemma cross (s : ThinPair)
    (t : trio e a (a+1) = trio i b c)
    (u : pair (e+d) (a+(a+1)) = pair (i+d) (b+c)) :
    Done (rpath a d e) (rfork i d b c) := by
  intro n G H k l x y z p q
  have r := path_kind p
  have v := fork_kind q
  subst k l
  have p := path_labels z.row p
  have q := fork_labels z.col q
  have strong := p.positive
  by_cases h : e=i
  · subst i
    have m : pair b c=pair a (a+1) := (Multiset.cons_inj_right e).mp t.symm
    obtain ⟨Y,w,Q⟩ := order_fork z.turn q m
    rw [Nat.add_sub_cancel] at Q
    exact (direct s w.turn p Q).elim
  obtain ⟨j,m⟩ := middle h t u
  obtain ⟨Y,w,Q⟩ := order_fork z.turn q m
  rcases twin j with ⟨b,c⟩|⟨b,c⟩
  · subst d i
    rw [Nat.add_sub_cancel] at Q
    exact (upper s w.turn p Q (by omega)).elim
  subst d i
  rw [Nat.add_sub_cancel] at Q
  exact (below w.turn p Q (by omega)).elim

lemma bends (p : Fixed .path) (f : Fixed .fork) (s : ThinPair)
    {a b : Counts} {d : ℕ} {v w u z : Block}
    (m : Bent a d v w) (n : Bent b d u z) (h : v=u) (r : w=z) :
    Done a b := by
  cases m with
  | fork =>
    cases n with
    | fork => exact same_fork f h r
    | path => exact Done.turn (cross s h.symm r.symm)
  | path =>
    cases n with
    | fork => exact cross s h r
    | path => exact same_path p h r

theorem curved (p : Fixed .path) (f : Fixed .fork) (s : ThinPair) : Curved := by
  intro a b d v w m n
  exact bends p f s m n rfl rfl

end Band

end Chime

end Atlas
end LeafSplit
end
