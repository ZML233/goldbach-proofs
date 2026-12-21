import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.OneHub

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem bridge_of (ht : G.IsTree) (h : Join G A B x z)
    (hy : y ∈ B) (hd : ∀ v ∈ B, v ≠ y → (near G (A ∪ B) v).card ≤ 2) :
    ∃ C R k, Spider G y C R ∧ Span G A x C y (A ∪ B) k ∧
      R.card + 1 = (near G (A ∪ B) y).card := by
  induction B using Finset.strongInductionOn generalizing A x z with
  | _ B ih =>
    by_cases he : z = y
    · subst z
      have hc (v) (hv : v ∈ B) (hn : v ≠ y) : (near G B v).card ≤ 2 :=
        (card_le_card (near_mono _ _ subset_union_right)).trans (hd v hv hn)
      obtain ⟨R,hr,hR⟩ := spider_of ht h.right hy hc
      exact ⟨_,_,0,hr,.direct h,by rw [h.degreeR ht hy,ite_eq_left rfl,hR]⟩
    have hh := hd z h.snd he
    rw [h.degreeR ht h.snd,ite_eq_left rfl] at hh
    have hm : B ≠ {z} := fun e => he (mem_singleton.mp (e ▸ hy : y ∈ ({z} : Finset (Fin n)))).symm
    obtain ⟨D,w,g,rfl⟩ := pop ht h.right h.snd hm (by omega)
    have hdy : y ∈ D := (mem_union.mp hy).resolve_left (fun e => he (mem_singleton.mp e).symm)
    obtain ⟨hd1,hd2⟩ := Finset.disjoint_union_right.mp h.dj
    have h0 : Join G {z} A z x := ⟨g.left,h.left,hd1.symm,g.fst,h.fst,h.edge.symm⟩
    have h1 : Join G ({z} ∪ A) D z w := ⟨(h0.edges ht).2,g.right,Finset.disjoint_union_left.mpr
      ⟨g.dj,hd2⟩,mem_union_left _ g.fst,g.snd,g.edge⟩
    have eq : {z} ∪ A ∪ D = A ∪ ({z} ∪ D) := by rw [union_comm {z} A,union_assoc]
    have hp (v) (hv : v ∈ D) (hn : v ≠ y) :
        (near G ({z} ∪ A ∪ D) v).card ≤ 2 := by rw [eq];exact hd v (mem_union_right _ hv) hn
    obtain ⟨C,R,k,h2,h3,h4⟩ := ih D g.smallerR h1 hdy hp
    rw [eq] at h3 h4
    exact ⟨_,_,_,h2,Span.prepend ht h0 h3,h4⟩

theorem double_of (ht : G.IsTree) (hu : full G U) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) (hd : ∀ v ∈ U, v ≠ x → v ≠ y → (near G U v).card ≤ 2) :
    ∃ A B L R k, Spider G x A L ∧ Spider G y B R ∧ Span G A x B y U k ∧
      L.card + 1 = (near G U x).card ∧ R.card + 1 = (near G U y).card := by
  obtain ⟨A,D,z,e,hdy,rfl⟩ := toward ht hu hx hy hxy
  have h1 (v) (hv : v ∈ A) (he : v ≠ x) : (near G A v).card ≤ 2 :=
    (card_le_card (near_mono _ _ subset_union_left)).trans
      (hd v (mem_union_left _ hv) he (fun h => Finset.disjoint_left.mp e.dj hv (h.symm ▸ hdy)))
  have h2 (v) (hv : v ∈ D) (he : v ≠ y) : (near G (A ∪ D) v).card ≤ 2 :=
    hd v (mem_union_right _ hv) (fun h => e.nright (h ▸ hv)) he
  obtain ⟨L,hl,hL⟩ := spider_of ht e.left e.fst h1
  obtain ⟨B,R,k,hr,hk,hR⟩ := bridge_of ht e hdy h2
  exact ⟨A,B,L,R,k,hl,hr,hk,by rw [e.degree ht e.fst,ite_eq_left rfl,hL],hR⟩

end
end TwigTree
