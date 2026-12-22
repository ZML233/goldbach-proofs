import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedExpansion
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Geometry

/- Compare the first two visible coefficients. In particular the least
   terminal order, its multiplicity, and the sum of its spider weights
   depend only on the subforest profile. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs Polynomial
variable {d e : Data} {L M : Multiset ℕ}

def earliest (d : Data) :=
  if d.star then min (min (1+d.a.sum) (1+d.d.sum)) (1+d.c.sum)
  else min (1+d.a.sum) (1+d.d.sum)

lemma before_iff :
    k ≤ earliest d ↔ k ≤ 1+d.a.sum ∧ k ≤ 1+d.d.sum ∧ (d.star → k ≤ 1+d.c.sum) := by
  unfold earliest
  by_cases h : d.star
  · rw [ite_eq_left h]
    simp only [le_min_iff,h,true_implies,and_assoc]
  rw [ite_eq_right h]
  simp only [le_min_iff,h,Bool.false_eq_true,false_implies,and_true]

lemma earliest_lb (v : Valid d) : 3 ≤ earliest d := by
  obtain ⟨_,_,_,ha,hd,hc,ga,_,gc,gd⟩ := v
  have := sum_large ga
  have := sum_large gc
  have := sum_large gd
  rw [before_iff]
  refine ⟨by omega,by omega,?_⟩
  intro t
  rw [ite_eq_left t] at hc
  omega

lemma can_see (v : Valid d) (p : k ≤ earliest d) : Visible d k ∧ Visible d (k+1) := by
  obtain ⟨g,j,h,_⟩ := v
  obtain ⟨a,b,c⟩ := before_iff.mp p
  have q : d.star → k+1 ≤ 1+d.c.sum+d.k := fun t => by have := c t; omega
  exact ⟨⟨by omega,by omega,fun t => (Nat.le_succ k).trans (q t)⟩,
    ⟨by omega,by omega,q⟩⟩

def score (s : Spin R) (d : Data) (k : ℕ) :=
  hit s k d.a + (if d.star then hit s k d.c else 0) + hit s k d.d

def nextScore (s : Spin R) (d : Data) (k : ℕ) :=
  extension s k d.a d.g + (if d.star then extension s k d.c d.k else 0) +
    extension s k d.d d.h

lemma expand (s : Spin R) (v : Valid d) (hk : 2 ≤ k) (p : k ≤ earliest d) :
    Around k (series s d) (baseline s (arms d)) (score s d k) (nextScore s d k) := by
  obtain ⟨hg,hj,hh,_,_,_,ga,gb,gc,gd⟩ := v
  obtain ⟨a,b,c⟩ := before_iff.mp p
  have z : Around k (if d.star then direction s d.c d.k else baseline s d.c)
      (baseline s d.c) (if d.star then hit s k d.c else 0)
      (if d.star then extension s k d.c d.k else 0) := by
    split
    next t => exact terminal_expand s gc hj (c t)
    exact Around.refl _ (baseline_zero s _)
  have x := (Around.refl k (baseline_zero s d.b)).mul (terminal_expand s ga hg a) hk
  have y := (x.mul z hk).mul (terminal_expand s gd hh b) hk
  unfold series arms score nextScore
  rw [add_comm d.a d.b,baseline_add,baseline_add,baseline_add]
  simpa only [zero_add] using y

theorem scores [IsDomain R] (s : Spin R) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (a : Realizes G d) (b : Realizes H e) (hk : 2 ≤ k)
    (p : k ≤ earliest d) (q : k ≤ earliest e) :
    score s d k = score s e k ∧ nextScore s d k = nextScore s e k := by
  have arms_eq := (same_of_csf ht hu a b hs).lengths.1
  have v := valid a
  have w := valid b
  have f := expand s v hk p
  have g := expand s w hk q
  have r := truncated s ht hu hs a b (can_see v p).1 (can_see w q).1
  have t := truncated s ht hu hs a b (can_see v p).2 (can_see w q).2
  rw [f.first,g.first,arms_eq] at r
  have E := add_left_cancel r
  rw [f.second,g.second,arms_eq,E] at t
  exact ⟨E,add_right_cancel (add_left_cancel t)⟩

def plain : Spin ℤ := ⟨0,1,1,1⟩

lemma plain_line (l : ℕ) : line plain l false = 1 ∧ line plain l true = 0 := by
  induction l with
  | zero => simp [line,seed,plain]
  | succ l ih =>
    simp only [line,advance,Spin.bridge,Spin.edge,ih.1,ih.2]
    simp [plain,seed]

lemma plain_block (L : Multiset ℕ) : blockWeight plain L = 1 := by
  have p (l : ℕ) : plain.bridge false (line plain (l-1)) = 1 := by
    rw [Spin.bridge,(plain_line _).1,(plain_line _).2]
    simp [Spin.edge,plain]
  have t : (L.map (fun l => plain.bridge false (line plain (l-1)))).prod = 1 := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons i L ih => rw [Multiset.map_cons,Multiset.prod_cons,p,ih,one_mul]
  rw [blockWeight,sumEnds,spokes,t,spokes]
  simp [seed,plain]

def occurrences (d : Data) (k : ℕ) : ℕ :=
  (if 1+d.a.sum = k then 1 else 0) +
  (if d.star ∧ 1+d.c.sum = k then 1 else 0) +
  (if 1+d.d.sum = k then 1 else 0)

lemma score_plain (d : Data) (k : ℕ) : score plain d k = ↑(occurrences d k) := by
  by_cases t : d.star <;> simp [occurrences,score,hit,t,plain_block]

lemma occurrences_ne (d : Data) : 0 < occurrences d (earliest d) := by
  by_cases t : d.star
  · simp only [occurrences,earliest,t,ite_true,true_and]
    split_ifs <;> omega
  simp only [occurrences,earliest,t,Bool.false_eq_true,ite_false,false_and]
  split_ifs <;> omega

lemma occurrences_small (p : k < earliest d) : occurrences d k = 0 := by
  obtain ⟨a,b,c⟩ := before_iff.mp (show k+1 ≤ earliest d from p)
  have ne : ¬(d.star ∧ 1+d.c.sum = k) := by
    intro t
    have := c t.1
    omega
  simp [occurrences,ne,show 1+d.a.sum ≠ k by omega,show 1+d.d.sum ≠ k by omega]

theorem earliest_eq (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) (a : Realizes G d) (b : Realizes H e) :
    earliest d = earliest e ∧ occurrences d (earliest d) = occurrences e (earliest e) := by
  have x := earliest_lb (valid a)
  have y := earliest_lb (valid b)
  let i := min (earliest d) (earliest e)
  have f := (scores plain ht hu hs a b (k:=i) (by unfold i; omega)
    (min_le_left _ _) (min_le_right _ _)).1
  rw [score_plain,score_plain] at f
  have z : occurrences d i = occurrences e i := by exact_mod_cast f
  rcases lt_trichotomy (earliest d) (earliest e) with j|j|j
  · unfold i at z
    rw [min_eq_left j.le,occurrences_small j] at z
    have := occurrences_ne d
    omega
  · unfold i at z
    rw [j,min_self] at z
    exact ⟨j, by rw [j]; exact z⟩
  unfold i at z
  rw [min_eq_right j.le,occurrences_small j] at z
  have := occurrences_ne e
  omega

end FourHub.Marked
