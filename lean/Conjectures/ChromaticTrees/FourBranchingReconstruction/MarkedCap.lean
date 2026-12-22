import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedRoot

/- Size bounds force a sufficiently large connected component to contain
   the chosen internal vertex. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open Polynomial

def cap (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) (m : ℕ) :=
  ∀ P ⊆ A, full G P → x ∉ P → P.card ≤ m

lemma cap_trivial (x : Fin n) (h : A.card ≤ k) : cap G A x k :=
  fun _ hp _ _ => (card_le_card hp).trans h

lemma cap_join (ht : G.IsTree) (j : Join G A B x y)
    (a : cap G A x k) (b : B.card ≤ k) : cap G (A ∪ B) x k := by
  intro P hp hf hx
  have ep : P ∩ A ∪ P ∩ B = P := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hp]
  rcases (P ∩ A).eq_empty_or_nonempty with h|h
  · rw [h,empty_union] at ep
    exact (card_le_card (show P ⊆ B from by nth_rw 1 [← ep]; exact inter_subset_right)).trans b
  rcases (P ∩ B).eq_empty_or_nonempty with hh|hh
  · rw [hh,union_empty] at ep
    exact a P (by nth_rw 1 [← ep]; exact inter_subset_right) hf hx
  have g := j.both ht inter_subset_right inter_subset_right h hh
  rw [ep] at g
  exact (hx (mem_inter.mp (g.mp hf).2.2.1).1).elim

lemma cap_span (ht : G.IsTree) (j : Span G A x B y U l)
    (a : cap G A x k) (b : B.card+l ≤ k) : cap G U x k := by
  induction j with
  | direct j => exact cap_join ht j a (by omega)
  | step j _ ih =>
    apply ih
    rw [card_union_of_disjoint j.dj,card_singleton]
    omega

variable (s : Spin R)

lemma slice_root (hk : k ≤ n) (hm : cap G univ x (n-k-1)) :
    slice s G (n-k) = (rootsAt s G univ x).coeff k := by
  have u : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [slice,rootsAt,u,finsetSum_coeff]
  refine sum_congr rfl fun P _ => ?_
  have hp : P.card ≤ n := by simpa using card_le_univ P
  have e : (univ \ P).card = n - P.card := by
    rw [card_sdiff_of_subset (subset_univ P),card_univ,Fintype.card_fin]
  by_cases h : full G P
  · by_cases a : P.card = n-k
    · have hx : x ∈ P := by
        by_contra hn
        have b := hm P (subset_univ P) h hn
        have c := card_pos.mpr h.nonempty
        omega
      simp [term,h,hx,mon,e,a,show n-(n-k) = k by omega,coeff_X_pow]
    have ne : n-P.card ≠ k := by omega
    by_cases hx : x ∈ P
    · simp [term,h,hx,mon,e,a,coeff_X_pow,Ne.symm ne]
    simp [a,term,hx]
  simp [term,h]

variable {L M : Multiset ℕ}

def seed (i : Bool) := if i then s.vertex else 1

def advance (f : Bool → R) (i : Bool) := seed s i * s.bridge i f

def line : ℕ → Bool → R
  | 0 => seed s
  | l+1 => advance s (line l)

def spokes (L : Multiset ℕ) (i : Bool) : R :=
  seed s i * (L.map (fun l => s.bridge i (line s (l-1)))).prod

def dropWeight (m : ℕ) (f : Bool → R) : R[X] :=
  X^m * Polynomial.C (s.cross * sumEnds f)

def omitted (m : ℕ) (f : Bool → R) : ℕ → R[X]
  | 0 => 0
  | l+1 => dropWeight s m f + omitted (m+1) (advance s f) l

def pruning : ℕ → R[X]
  | 0 => 1
  | l+1 => dropWeight s (l+1) (line s l) + pruning l

def baseline (L : Multiset ℕ) : R[X] := (L.map (pruning s)).prod

def direction (L : Multiset ℕ) (g : ℕ) : R[X] :=
  baseline s L + omitted s (1+L.sum) (spokes s L) g

lemma append_spin (ht : G.IsTree) (j : Join G {x} B x y) :
    s.root G ({x} ∪ B) x = advance s (s.root G B y) := by
  funext i
  rw [Spin.root_join _ ht j,Spin.root_one]
  rfl

lemma stick_spin (ht : G.IsTree) (h : Stick G B y l) :
    s.root G B y = line s (l-1) := by
  induction h with
  | one y =>
    funext i
    rw [Spin.root_one]
    rfl
  | @step B x y k b j ih =>
    have h := b.pos
    rw [append_spin s ht j,ih,show k+1-1 = (k-1)+1 by omega,line]

lemma spoke_spin (ht : G.IsTree) (h : Spider G x A L) :
    s.root G A x = spokes s L := by
  induction h with
  | one =>
    funext i
    rw [Spin.root_one]
    simp [spokes,seed]
  | @add A B y L l a b j ih =>
    funext i
    rw [Spin.root_join _ ht j,ih,stick_spin s ht b]
    simp [spokes]
    ring

lemma mon_full (h : full G A) (x : Fin n) :
    mon s G A = dropWeight s A.card (s.root G A x) := by
  rw [mon,factor_full s h,part_split s G A x,dropWeight,sumEnds]

lemma stick_prune (ht : G.IsTree) (h : Stick G B y l) :
    mon s G B + rootsAt s G B y = pruning s l := by
  induction h with
  | one y =>
    rw [mon_full s (single G y) y,card_singleton,stick_spin s ht (.one y),roots_one]
    rfl
  | @step B x y k b j ih =>
    have h := Stick.step b j
    rw [mon_full s (j.edges ht).2 x,h.size,stick_spin s ht h,roots_join s ht j,
      roots_one,one_mul,ih,Nat.add_sub_cancel,pruning]

theorem spider_prune (ht : G.IsTree) (h : Spider G x A L) :
    rootsAt s G A x = baseline s L := by
  induction h with
  | one => simp [roots_one,baseline]
  | @add A B y L l a b j ih =>
    rw [roots_join s ht j,ih,stick_prune s ht b]
    simp [baseline,mul_comm]

theorem span_prune (ht : G.IsTree) (j : Span G A x B y U k) :
    rootsAt s G U x = rootsAt s G A x *
      (rootsAt s G B y + omitted s B.card (s.root G B y) (k+1)) := by
  induction j with
  | @direct B y j =>
    rw [roots_join s ht j,mon_full s j.right y,omitted,omitted,add_zero,add_comm]
  | @step B y U z k h _ ih =>
    rw [ih,roots_join s ht h,roots_one,one_mul,append_spin s ht h,
      card_union_of_disjoint h.dj,card_singleton,add_comm 1 B.card,mon_full s h.right y]
    conv_rhs => rw [omitted]
    ring

theorem terminal_prune (ht : G.IsTree) (h : Spider G y B L) (g : 0 < l)
    (j : Span G A x B y U (l-1)) :
    rootsAt s G U x = rootsAt s G A x * direction s L l := by
  rw [span_prune s ht j,spider_size h,spoke_spin s ht h,spider_prune s ht h,Nat.sub_add_cancel g]
  rfl

lemma baseline_add (L M : Multiset ℕ) :
    baseline s (L+M) = baseline s L * baseline s M := by simp [baseline]

end FourHub.Marked
