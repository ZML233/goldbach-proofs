import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedSpin
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Formula

/- The rooted series records the number of omitted vertices in the variable
   X. Its coefficients retain the spin weight of the whole omitted forest. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open Polynomial
variable (s : Spin R)

lemma separate (ht : G.IsTree) (j : Join G A B x y)
    (hc : C ⊆ A) (hd : D ⊆ B) (hx : x ∉ C) :
    factor s G (C ∪ D) = factor s G C * factor s G D := by
  have dj := j.dj.mono hc hd
  have hE : (internal G (C ∪ D)).card = (internal G C).card + (internal G D).card := by
    rw [j.restrict_count ht hc hd]
    simp [hx]
  have hw : part s G (C ∪ D) = part s G C * part s G D := by
    rw [part,subsets dj,part,part,sum_mul]
    refine sum_congr rfl fun P hP => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    have hp := mem_powerset.mp hP
    have hq := mem_powerset.mp hQ
    have ep := j.restrict_count ht (hp.trans hc) (hq.trans hd)
    have eq := j.restrict_count ht (sdiff_subset.trans hc : C \ P ⊆ A)
      (sdiff_subset.trans hd : D \ Q ⊆ B)
    simp [show x ∉ P from fun z => hx (hp z),hx] at ep eq
    have e : cut G (C ∪ D) (P ∪ Q) = cut G C P + cut G D Q := by
      unfold cut
      rw [hE,ep,diff_split dj hp hq,eq]
      have := separated G hp
      have := separated G hq
      omega
    unfold Spin.weight
    rw [e,ep,diff_split dj hp hq,eq,card_union_of_disjoint (dj.mono hp hq)]
    simp only [pow_add]
    ring
  have ub (U : Finset (Fin n)) : (internal G U).card ≤ U.card := by
    rcases U.eq_empty_or_nonempty with rfl|h
    · simp [empty_edges]
    exact Nat.le_of_succ_le (forest_bound ht.2 h)
  unfold factor
  rw [hw,hE,card_union_of_disjoint dj,show C.card+D.card-
      ((internal G C).card+(internal G D).card) =
      (C.card-(internal G C).card)+(D.card-(internal G D).card) by
        have := ub C; have := ub D; omega,pow_add]
  ring

lemma factor_nil (G : SimpleGraph (Fin n)) :
    factor s G ∅ = 1 := by
  simp [factor,part,Spin.weight,cut,empty_edges]

lemma factor_full (ha : full G A) :
    factor s G A = s.cross * part s G A := by
  unfold full at ha
  rw [factor,show A.card-(internal G A).card = 1 by omega,pow_one]

def mon (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : R[X] :=
  X ^ A.card * Polynomial.C (factor s G A)

def term (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n)
    (P : Finset (Fin n)) : R[X] :=
  if full G P ∧ x ∈ P then mon s G (A \ P) else 0

def rootsAt (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) : R[X] :=
  ∑ P ∈ A.powerset, term s G A x P

lemma mon_nil (G : SimpleGraph (Fin n)) : mon s G ∅ = 1 := by
  simp [mon,factor_nil]

lemma mon_join (ht : G.IsTree) (j : Join G A B x y)
    (hc : C ⊆ A) (hd : D ⊆ B) (hx : x ∈ C) :
    mon s G ((A ∪ B) \ (C ∪ D)) = mon s G (A \ C) * mon s G (B \ D) := by
  rw [diff_split j.dj hc hd,mon,mon,mon,
    separate s ht j sdiff_subset sdiff_subset (by simp [hx]),
    card_union_of_disjoint (j.dj.mono sdiff_subset sdiff_subset),pow_add,map_mul]
  ring

lemma term_join (ht : G.IsTree) (j : Join G A B x y)
    (hc : C ⊆ A) (hd : D ⊆ B) :
    term s G (A ∪ B) x (C ∪ D) =
    term s G A x C * ((if D = ∅ then mon s G B else 0) + term s G B y D) := by
  have hn : x ∉ D := fun z => j.nright (hd z)
  by_cases hx : x ∈ C
  · have e := mon_join s ht j hc hd hx
    rcases D.eq_empty_or_nonempty with rfl|hq
    · simp only [union_empty,sdiff_empty] at e
      simp [term,e,hx]
    have h := j.both ht hc hd ⟨x,hx⟩ hq
    unfold term
    rw [h,e]
    by_cases hC : full G C <;> by_cases hD : full G D <;> by_cases hy : y ∈ D <;>
      simp [hx,hC,hD,hy,hq.ne_empty]
  simp [term,hx,hn]

theorem roots_join (ht : G.IsTree) (j : Join G A B x y) :
    rootsAt s G (A ∪ B) x =
      rootsAt s G A x * (mon s G B + rootsAt s G B y) := by
  rw [rootsAt,subsets j.dj,rootsAt,rootsAt,sum_mul]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_congr rfl (fun Q hQ => term_join s ht j (mem_powerset.mp hP) (mem_powerset.mp hQ)),
    ← mul_sum,sum_add_distrib]
  simp

lemma roots_one (G : SimpleGraph (Fin n)) (x : Fin n) :
    rootsAt s G {x} x = 1 := by
  have p : ({x} : Finset (Fin n)).powerset = {∅,{x}} := by
    ext; simp [Finset.subset_singleton_iff]
  simp [rootsAt,p,term,single,mon_nil]

end FourHub.Marked
