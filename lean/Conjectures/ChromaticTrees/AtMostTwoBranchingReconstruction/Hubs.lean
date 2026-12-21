import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Double
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Alignment

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

def hubs (G : SimpleGraph (Fin n)) := univ.filter fun x => 3 ≤ G.degree x

@[simp] theorem is_hub : x ∈ hubs G ↔ 3 ≤ G.degree x := by simp [hubs]

@[simp] theorem near_all_size (G : SimpleGraph (Fin n)) (x : Fin n) :
    (near G univ x).card = G.degree x := by rw [near_all,card_neighborFinset_eq_degree]

theorem hub_bound (hx : x ∉ hubs G) : (near G univ x).card ≤ 2 := by
  rw [near_all_size]
  rw [is_hub] at hx
  omega

theorem end_exists (ht : G.IsTree) : ∃ x, G.degree x ≤ 1 := by
  by_contra! hc
  have h : (∑ _v : Fin n, (2:ℕ)) ≤ ∑ v : Fin n, G.degree v :=
    sum_le_sum fun v _ => hc v
  rw [sum_const,card_univ,smul_eq_mul,SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  have := ht.card_edgeFinset
  omega

theorem no_hub (ht : G.IsTree) (h : (hubs G).card = 0) :
    ∃ x, Stick G univ x n := by
  obtain ⟨x,hx⟩ := end_exists ht
  obtain ⟨l,hc⟩ := stick_of ht (full_all ht) (mem_univ x)
    (by rwa [near_all_size]) (fun v _ => hub_bound (by rw [card_eq_zero.mp h];simp))
  have hs := hc.size
  rw [card_univ,Fintype.card_fin] at hs
  subst l
  exact ⟨x,hc⟩

theorem one_hub (ht : G.IsTree) (h : (hubs G).card = 1) :
    ∃ x L, Spider G x univ L ∧ 3 ≤ L.card := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  obtain ⟨L,ha,hb⟩ := spider_of ht (full_all ht) (mem_univ x)
    (fun v _ hv => hub_bound (by rw [hx];simpa using hv))
  rw [near_all_size] at hb
  exact ⟨x,L,ha,by rw [hb,← is_hub,hx];simp⟩

def Layout (G : SimpleGraph (Fin n)) (L M : Multiset ℕ) (k : ℕ) :=
  ∃ A B x y, Spider G x A L ∧ Spider G y B M ∧ Span G A x B y univ k

theorem two_hubs (ht : G.IsTree) (h : (hubs G).card = 2) :
    ∃ L M k, Layout G L M k ∧ 2 ≤ L.card ∧ 2 ≤ M.card := by
  obtain ⟨x,y,hxy,hh⟩ := card_eq_two.mp h
  have h1 : 3 ≤ G.degree x := is_hub.mp (by rw [hh];simp)
  have h2 : 3 ≤ G.degree y := is_hub.mp (by rw [hh];simp)
  obtain ⟨A,B,L,M,k,a,b,s,hl,hm⟩ := double_of ht (full_all ht)
    (mem_univ x) (mem_univ y) hxy
    (fun v _ hv hw => hub_bound (by rw [hh];simp [hv,hw]))
  rw [near_all_size] at hl hm
  exact ⟨L,M,k,⟨A,B,x,y,a,b,s⟩,by omega,by omega⟩

variable {L M : Multiset ℕ}

theorem Layout.reverse (a : Layout G L M k) (ht : G.IsTree) : Layout G M L k := by
  obtain ⟨A,B,x,y,h1,h2,h3⟩ := a
  exact ⟨B,A,y,x,h2,h1,h3.flip ht⟩

theorem Layout.iso (ht : G.IsTree) (hu : J.IsTree) (a : Layout G L M k) (b : Layout J L M k) :
    Nonempty (G ≃g J) := by
  obtain ⟨A,B,x,y,h1,h2,h3⟩ := a
  obtain ⟨C,D,z,w,g1,g2,g3⟩ := b
  exact (span_fits ht hu h3 g3 (spider_fits ht hu h1 g1) (spider_fits ht hu h2 g2)).iso

end
end TwigTree
