import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Join

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

theorem near_union (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (x : Fin n) :
    near G (A ∪ B) x = near G A x ∪ near G B x := by
  ext t
  simp only [mem_near,mem_union]
  tauto

theorem Join.degree (h : Join G A B x y) (ht : G.IsTree) (hv : v ∈ A) :
    (near G (A ∪ B) v).card = (near G A v).card + if v = x then 1 else 0 := by
  have hd : Disjoint (near G A v) (near G B v) := h.dj.mono (filter_subset _ _) (filter_subset _ _)
  rw [near_union,card_union_of_disjoint hd]
  by_cases he : v = x
  · have h1 : near G B v = {y} := by
      ext w
      rw [mem_near,mem_singleton]
      exact ⟨fun m => ((h.cross ht hv m.1).mp m.2).2,
        fun e => ⟨e.symm ▸ h.snd,by rw [he,e];exact h.edge⟩⟩
    rw [h1,card_singleton,ite_eq_left he]
  have h1 : near G B v = ∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    he (((h.cross ht hv (mem_near.mp m).1).mp (mem_near.mp m).2).1)
  rw [h1,card_empty,ite_eq_right he]

theorem Join.degreeR (h : Join G A B x y) (ht : G.IsTree) (hw : w ∈ B) :
    (near G (A ∪ B) w).card = (near G B w).card + if w = y then 1 else 0 := by
  rw [union_comm,h.flip.degree ht hw]

theorem Join.smaller (h : Join G A B x y) : A ⊂ A ∪ B :=
  ssubset_iff_of_subset subset_union_left |>.mpr ⟨y,mem_union_right _ h.snd,h.nleft⟩

theorem Join.smallerR (h : Join G A B x y) : B ⊂ A ∪ B :=
  ssubset_iff_of_subset subset_union_right |>.mpr ⟨x,mem_union_left _ h.fst,h.nright⟩

theorem expand_join (ht : G.IsTree) (hu : full G U) (h : Join G A B x y) (hsub : A ∪ B ⊆ U) :
    ∃ C D, Join G C D x y ∧ U = C ∪ D := by
  suffices ∀ k, ∀ P Q, Join G P Q x y → P ∪ Q ⊆ U → U.card ≤ (P ∪ Q).card + k →
      ∃ C D, Join G C D x y ∧ U = C ∪ D from this U.card A B h hsub (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro P Q hp hq hc
    exact ⟨P,Q,hp,(eq_of_subset_of_card_le hq (by omega)).symm⟩
  | succ k ih =>
    intro P Q hp hq hc
    by_cases he : P ∪ Q = U
    · exact ⟨P,Q,hp,he.symm⟩
    obtain ⟨v,hv,hout⟩ := (hp.edges ht).2.next hu ht.2 hq he
    obtain ⟨hx,hpos⟩ := out_in.mp hout
    obtain ⟨w,hw⟩ := card_pos.mp hpos
    obtain ⟨hw',had⟩ := mem_near.mp hw
    have ho : v ∉ P ∧ v ∉ Q := by simpa only [mem_union,not_or] using hx
    rcases mem_union.mp hw' with h1|h1
    · have h2 := (hp.left.extend ht.2 (out_in.mpr ⟨ho.1,card_pos.mpr
        ⟨w,mem_near.mpr ⟨h1,had⟩⟩⟩)).1
      refine ih (insert v P) Q ⟨h2,hp.right,?_,mem_insert_of_mem hp.fst,hp.snd,hp.edge⟩ ?_ ?_
      · exact disjoint_insert_left.mpr ⟨ho.2,hp.dj⟩
      · rw [insert_union];exact insert_subset hv hq
      rw [insert_union,card_insert_of_notMem hx]
      omega
    have h2 := (hp.right.extend ht.2 (out_in.mpr ⟨ho.2,card_pos.mpr
      ⟨w,mem_near.mpr ⟨h1,had⟩⟩⟩)).1
    refine ih P (insert v Q) ⟨hp.left,h2,?_,hp.fst,mem_insert_of_mem hp.snd,hp.edge⟩ ?_ ?_
    · exact disjoint_insert_right.mpr ⟨ho.1,hp.dj⟩
    · rw [union_insert];exact insert_subset hv hq
    rw [union_insert,card_insert_of_notMem hx]
    omega

theorem split_edge (ht : G.IsTree) (hu : full G U) (hx : x ∈ U) (hy : y ∈ U) (he : G.Adj x y) :
    ∃ A B, Join G A B x y ∧ U = A ∪ B :=
  expand_join ht hu (A:={x}) (B:={y}) ⟨single _ _,single _ _,by simpa using he.ne,
    mem_singleton_self _,mem_singleton_self _,he⟩
    (union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy))

end
end TwigTree
