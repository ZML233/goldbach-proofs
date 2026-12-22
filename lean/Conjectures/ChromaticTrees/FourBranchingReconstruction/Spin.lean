import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Reconstruct

/- The two-state sum in Carptopus, Trees with four branch vertices,
   Section 2. All weights here are polynomial and work over a commutative ring.
   The subforest and path APIs are from the public Goldbach proofs library. -/
noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

structure Spin (R : Type) where
  vertex : R
  both : R
  neither : R
  cross : R

namespace Spin
variable (s : Spin R)

def edge (i j : Bool) : R := match i,j with
  | true, true => s.both
  | false, false => s.neither
  | _, _ => s.cross

def weight (G : SimpleGraph (Fin n)) (A C : Finset (Fin n)) : R :=
  s.vertex ^ C.card * s.both ^ (internal G C).card *
    s.neither ^ (internal G (A \ C)).card * s.cross ^ cut G A C

def root (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) (i : Bool) : R :=
  ∑ C ∈ A.powerset, if decide (x ∈ C) = i then s.weight G A C else 0

def partition (G : SimpleGraph (Fin n)) : R :=
  ∑ C : Finset (Fin n), s.weight G univ C

theorem partition_eq (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) : s.partition G = s.partition H := by
  have e : poly3 G = poly3 H := by
    unfold poly3
    rw [← bicolor ht, ← bicolor hu]
    exact sums (f := shape) (g := shape) hs (fun μ => mulParts μ _)
  have t (p : ℕ × ℕ × ℕ) :
      (univ.filter fun A => tri G A = p).card = (univ.filter fun A => tri H A = p).card := by
    obtain ⟨a,b,c⟩ := p
    have hc := extract G a b c
    rw [e,extract] at hc
    exact_mod_cast hc.symm
  have fullcount (T : SimpleGraph (Fin n)) (h : T.IsTree) :
      (internal T univ).card = n-1 := by
    have z := full_all h
    unfold full at z
    simp at z
    omega
  have a := sums t (fun p => s.vertex ^ p.1 * s.both ^ p.2.1 * s.neither ^ p.2.2 *
      s.cross ^ (n-1-(p.2.1+p.2.2)))
  simpa only [partition, weight, cut, tri, fullcount G ht, fullcount H hu,
    compl_eq_univ_sdiff] using a

theorem partition_split (G : SimpleGraph (Fin n)) (x : Fin n) :
    s.partition G = s.root G univ x false + s.root G univ x true := by
  rw [partition,root,root,← sum_add_distrib]
  have eq : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [eq]
  apply sum_congr rfl
  intro C _
  cases decide (x ∈ C) <;> simp

lemma union_minus (dj : Disjoint A B) (hc : C ⊆ A) (hd : D ⊆ B) :
    (A ∪ B) \ (C ∪ D) = (A \ C) ∪ (B \ D) := by
  ext z
  have inv : z ∈ A → z ∉ B := fun h => Finset.disjoint_left.mp dj h
  simp only [mem_union,mem_sdiff]
  have c : z ∈ C → z ∈ A := fun h => hc h
  have d : z ∈ D → z ∈ B := fun h => hd h
  tauto

lemma weight_join (ht : G.IsTree) (h : Join G A B x y) (hc : C ⊆ A) (hd : D ⊆ B) :
    s.weight G (A ∪ B) (C ∪ D) =
      s.weight G A C * s.weight G B D * s.edge (decide (x ∈ C)) (decide (y ∈ D)) := by
  have cr : cut G (A ∪ B) (C ∪ D) = cut G A C + cut G B D +
      if decide (x ∈ C) = decide (y ∈ D) then 0 else 1 := by
    unfold cut
    rw [union_minus h.dj hc hd,h.restrict_count ht (Subset.refl _) (Subset.refl _),
      h.restrict_count ht hc hd,h.restrict_count ht sdiff_subset sdiff_subset]
    have ha := separated G hc
    have hb := separated G hd
    by_cases e : x ∈ C <;> by_cases f : y ∈ D <;>
      simp [e,f,h.fst,h.snd] <;> omega
  unfold weight
  rw [cr,card_union_of_disjoint (h.dj.mono hc hd),h.restrict_count ht hc hd,
    union_minus h.dj hc hd,h.restrict_count ht sdiff_subset sdiff_subset]
  by_cases e : x ∈ C <;> by_cases f : y ∈ D <;>
    simp [pow_add,e,f,h.fst,h.snd,edge] <;> ring

def bridge (i : Bool) (z : Bool → R) : R :=
  s.edge i false * z false + s.edge i true * z true

lemma sum_right (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (y : Fin n) (i : Bool) :
    (∑ D ∈ B.powerset, s.weight G B D * s.edge i (decide (y ∈ D))) =
      s.bridge i (s.root G B y) := by
  rw [bridge,root,root,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  cases decide (y ∈ D) <;> simp [mul_comm]

theorem root_join (ht : G.IsTree) (h : Join G A B x y) (i : Bool) :
    s.root G (A ∪ B) x i = s.root G A x i * s.bridge i (s.root G B y) := by
  rw [root,subsets h.dj,root,sum_mul]
  apply sum_congr rfl
  intro C hc
  rw [← s.sum_right,mul_sum]
  apply sum_congr rfl
  intro D hd
  have nx : x ∉ D := fun z => h.nright (mem_powerset.mp hd z)
  rw [s.weight_join ht h (mem_powerset.mp hc) (mem_powerset.mp hd)]
  simp only [mem_union,nx,or_false]
  by_cases a : decide (x ∈ C) = i
  · rw [a,ite_eq_left rfl,ite_eq_left rfl,mul_assoc]
  rw [ite_eq_right a,ite_eq_right a,zero_mul]

theorem root_one (G : SimpleGraph (Fin n)) (x : Fin n) (i : Bool) :
    s.root G {x} x i = if i then s.vertex else 1 := by
  have e : internal G {x} = ∅ := by
    have z := single G x
    rw [full,card_singleton] at z
    exact card_eq_zero.mp (by omega)
  have p : ({x} : Finset (Fin n)).powerset = {∅,{x}} := by
    ext; simp [Finset.subset_singleton_iff]
  cases i <;> simp [root,p,weight,cut,empty_edges,e]

end Spin
end FourHub
