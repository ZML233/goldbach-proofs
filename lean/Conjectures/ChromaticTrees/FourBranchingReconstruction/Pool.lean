import Conjectures.ChromaticTrees.FourBranchingReconstruction.Incidence

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree FourBoughs
variable {d e : Data} {s r : Mask} {n : ℕ}

def pool (d : Data) (s : Mask) (n : ℕ) :=
  pick n (d.a.card-1) s.a (d.a+{d.g}) +
    (if d.star then pick n (d.b.card+1) s.b (d.b+{d.g,d.k,d.h})
     else pick n d.b.card s.b (d.b+{d.g,d.k})) +
    (if d.star then pick n (d.c.card-1) s.c (d.c+{d.k})
     else pick n d.c.card s.c (d.c+{d.k,d.h})) +
    pick n (d.d.card-1) s.d (d.d+{d.h})

def amount (d : Data) (s : Mask) (n : ℕ) :=
  tally n (d.a.card-1) s.a + tally n (if d.star then d.b.card+1 else d.b.card) s.b +
  tally n (if d.star then d.c.card-1 else d.c.card) s.c + tally n (d.d.card-1) s.d

lemma badge_expand (n w : ℕ) (m : Bool) (L U V : Multiset ℕ) :
    badgePart n w m L U V =
    X^(U.card-1) * (pins U * tracks V * cardTerm n w m L) := by
  cases m <;> by_cases x : w=n <;> simp [badgePart,present,cardTerm,x,badge]

lemma probe_three (n w : ℕ) (s : Bool) {L : Multiset ℕ} (a : good L)
    {g k h : ℕ} (pg : 0 < g) (pk : 0 < k) (ph : 0 < h)
    (U V : Multiset ℕ) (p : 1 ≤ U.card)
    (q : U+V = ({g,k,h} : Multiset ℕ)) :
    Probe {g,k,h} (badgePart n w s L U V) (tally n w s) (pick n w s (L+U)) := by
  have b : good (U+V) := by
    rw [q]; intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have len := congrArg Multiset.card q
  simp at len
  rw [← q]
  exact probe_part n w s p len a
    (fun i m => b i (Multiset.mem_add.mpr (Or.inl m)))
    (fun i m => b i (Multiset.mem_add.mpr (Or.inr m)))

lemma Valid.gaps_good (a : Valid d) : good (gaps d) := by
  intro i hi
  simp [gaps] at hi
  rcases hi with rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1

set_option maxHeartbeats 500000 in
theorem layer_probe (a : Valid d) (s : Mask) (n : ℕ) :
    Probe (gaps d) (layer d s n) (amount d s n) (pool d s n) := by
  rcases d with ⟨j,A,B,U,D,g,k,h⟩
  obtain ⟨pg,pk,ph,_,_,_,a,b,c,d⟩ := a
  change 0 < g at pg
  change 0 < k at pk
  change 0 < h at ph
  change good A at a
  change good B at b
  change good U at c
  change good D at d
  have x := probe_three n (A.card-1) s.a a pg pk ph {g} {k,h} (by simp) (by
      ext i; simp only [Multiset.count_add,Multiset.insert_eq_cons,Multiset.count_cons,
        Multiset.count_singleton] <;> omega)
  have w := probe_three n (D.card-1) s.d d pg pk ph {h} {g,k} (by simp) (by
      ext i; simp only [Multiset.count_add,Multiset.insert_eq_cons,Multiset.count_cons,
        Multiset.count_singleton] <;> omega)
  cases j
  · have y := probe_three n B.card s.b b pg pk ph {g,k} {h} (by simp) (by
      ext i; simp only [Multiset.count_add,Multiset.insert_eq_cons,Multiset.count_cons,
        Multiset.count_singleton] <;> omega)
    have z := probe_three n U.card s.c c pg pk ph {k,h} {g} (by simp) (by
      ext i; simp only [Multiset.count_add,Multiset.insert_eq_cons,Multiset.count_cons,
        Multiset.count_singleton] <;> omega)
    simp only [layer,pool,amount,gaps,Bool.false_eq_true,ite_false]
    have e := ((x.add y).add z).add w
    simp [badge_expand,pins,tracks] at e
    convert e using 1 <;> first | ring1 | simp
  · have y := probe_three n (B.card+1) s.b b pg pk ph {g,k,h} 0 (by simp) (by simp)
    have z := probe_three n (U.card-1) s.c c pg pk ph {k} {g,h} (by simp) (by
      ext i; simp only [Multiset.count_add,Multiset.insert_eq_cons,Multiset.count_cons,
        Multiset.count_singleton] <;> omega)
    simp only [layer,pool,amount,gaps,ite_true]
    have e := ((x.add y).add z).add w
    simp [badge_expand,pins,tracks] at e
    convert e using 1 <;> first | ring1 | simp

theorem Same.incidence (a : Same d e) {s r : Mask} {n : ℕ}
    (q : layer d s n = layer e r n) :
    amount d s n = amount e r n ∧ pool d s n = pool e r n := by
  have h := layer_probe a.right r n
  rw [← a.lengths.2] at h
  exact (layer_probe a.left s n).eq h a.left.gaps_good q

end FourHub
