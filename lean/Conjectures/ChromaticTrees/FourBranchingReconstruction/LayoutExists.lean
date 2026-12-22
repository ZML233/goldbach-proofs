import Conjectures.ChromaticTrees.FourBranchingReconstruction.LayoutSides

noncomputable section
namespace FourBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {U V A B C : Finset (Fin n)} {x y z : Fin n}

/-- A side containing at least two branch vertices with another one beyond its cut. -/
def LargeSide (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ A x y, Join G A B x y ∧ A ∪ B = univ ∧
    0 < (localHubs G A).card ∧ 2 ≤ (localHubs G B).card

theorem large_exists (ht : G.IsTree) (hb : (hubs G).card = 4) : ∃ B, LargeSide G B := by
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < (hubs G).card by omega)
  obtain ⟨A,B,y,e,h,he⟩ := toward ht (full_all ht) (mem_univ u) (mem_univ v) hn
  have ha : 0 < (localHubs G A).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨e.fst,hu⟩⟩
  have hc : 0 < (localHubs G B).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨h,hv⟩⟩
  have hall := local_card e
  rw [← he,localHubs,univ_inter,hb] at hall
  rcases le_or_gt 2 (localHubs G B).card with hl|hl
  · exact ⟨B,A,u,y,e,he.symm,ha,hl⟩
  exact ⟨A,B,y,u,e.flip,by rw [union_comm,← he],hc,by omega⟩

theorem absorb (ht : G.IsTree) (e : Join G A (B ∪ C) x y) (f : Join G B C y z) :
    Join G (A ∪ B) C y z := by
  obtain ⟨h1,h2⟩ := Finset.disjoint_union_right.mp e.dj
  have h : Join G A B x y := ⟨e.left,f.left,h1,e.fst,f.fst,e.edge⟩
  exact ⟨(h.edges ht).2,f.right,Finset.disjoint_union_left.mpr ⟨h2,f.dj⟩,
    mem_union_right _ f.fst,f.snd,f.edge⟩

theorem short_arm (ht : G.IsTree) (e : Join G A (B ∪ C) x y)
    (hu : A ∪ (B ∪ C) = univ) (ha : 0 < (localHubs G A).card)
    (hm : ∀ W, LargeSide G W → W.card ≥ (B ∪ C).card) (f : Join G B C y z) :
    (localHubs G C).card ≤ 1 := by
  by_contra! h
  have t := absorb ht e f
  have hq : 0 < (localHubs G (A ∪ B)).card := by
    rw [local_union]
    exact ha.trans_le (card_le_card subset_union_left)
  have hlt := card_lt_card f.smallerR
  exact hlt.not_ge (hm C ⟨A ∪ B,y,z,t,by rw [union_assoc,hu],hq,h⟩)

theorem facing_hub (ht : G.IsTree) (e : Join G A B x y) (hu : A ∪ B = univ)
    (ha : 0 < (localHubs G A).card) (hb : 2 ≤ (localHubs G B).card)
    (hm : ∀ W, LargeSide G W → W.card ≥ B.card) : y ∈ hubs G := by
  by_contra hy
  have hs : B ≠ {y} := by
    intro eq
    have h : (localHubs G B).card ≤ B.card := card_le_card inter_subset_left
    rw [eq,card_singleton] at h
    rw [eq] at hb
    omega
  have hd := hub_bound hy
  rw [← hu,e.degreeR ht e.snd,ite_eq_left rfl] at hd
  obtain ⟨C,z,f,rfl⟩ := pop ht e.right e.snd hs (by omega)
  have h1 := short_arm ht e hu ha hm f
  have h0 : localHubs G {y} = ∅ := by
    ext v
    simp only [localHubs,mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,he⟩
    exact hy he
  rw [local_card f,h0,card_empty] at hb
  omega

theorem terminal (ht : G.IsTree) (e : Join G A B x y)
    (hb : (localHubs G B).card = 1)
    (hd : ∀ v ∈ B, G.degree v = (near G (A ∪ B) v).card) :
    ∃ z R M l, localHubs G B = {z} ∧ Spider G z R M ∧
      Span G A x R z (A ∪ B) l ∧ 2 ≤ M.card := by
  obtain ⟨z,hz⟩ := card_eq_one.mp hb
  have hm := local_member hz
  obtain ⟨R,M,l,t,a,hM⟩ := bridge_of ht e hm.1
    (fun u hu hn => bound_local G _ (local_other hz hu hn))
  have d := is_hub.mp hm.2
  rw [hd z hm.1] at d
  exact ⟨z,R,M,l,hz,t,a,by omega⟩

theorem star_of_split (ht : G.IsTree) (e : Join G A B x y) (hu : A ∪ B = univ)
    (ha : (localHubs G A).card = 1) (hb : (localHubs G B).card = 3)
    (hy : y ∈ hubs G) (hm : ∀ W, LargeSide G W → W.card ≥ B.card) :
    ∃ L M N O g k h, StarForm G L M N O g k h := by
  obtain ⟨w,W,O,h,hw,o,pw,hO⟩ := terminal ht e.flip ha
    (fun v _ => by rw [union_comm B A,hu,near_all_size])
  rw [union_comm B A,hu] at pw
  obtain ⟨v,hv,hvy⟩ : ∃ v ∈ localHubs G B, v ≠ y := by
    obtain ⟨u,h1,w',h2,hn⟩ := one_lt_card.mp (show 1 < (localHubs G B).card by omega)
    by_cases h : u = y
    · exact ⟨w',h2,by rw [← h]; exact hn.symm⟩
    exact ⟨u,h1,h⟩
  obtain ⟨P,C,s,f,hvc,eq⟩ := toward ht e.right e.snd (mem_inter.mp hv).1 hvy.symm
  subst B
  have h1 := short_arm ht e hu (by omega) hm f
  have h2 : 0 < (localHubs G C).card :=
    card_pos.mpr ⟨v,mem_inter.mpr ⟨hvc,(mem_inter.mp hv).2⟩⟩
  have hs := first_side ht e.flip (by rw [union_comm,hu])
  obtain ⟨z,R,N,k,hz,c,pz,hN⟩ := terminal ht f (by omega)
    (fun v hv => by
      rw [hs.deg v (mem_union_right _ hv),ite_eq_right (show v ≠ y from
        fun h => f.nright (h ▸ hv)),add_zero])
  rw [local_card f] at hb
  obtain ⟨u,U,Q,L,M,g,he,a,b,pu,hL,_⟩ := end_pair ht f.left f.fst hy (by omega)
    (fun v hv hn => by
      rw [hs.deg v (mem_union_left _ hv),ite_eq_right hn,add_zero,
        f.degree ht hv,ite_eq_right hn,add_zero])
  have hh : hubs G = {u,y,z,w} := by
    rw [local_cover hu,local_union,hw,hz,he]
    ext
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  exact ⟨L,M,N,O,g+1,k+1,h+1,by omega,by omega,by omega,hL,hN,hO,
    u,y,z,w,U,Q,R,W,P,P ∪ C,hh,a,b,c,o,pu,pz,pw⟩

theorem exists_layout (ht : G.IsTree) (hb : (hubs G).card = 4) :
    ∃ p : Data, Realizes G p := by
  obtain ⟨B,hB,hm⟩ := Set.exists_min_image {C | LargeSide G C} Finset.card
    (Set.toFinite _) (large_exists ht hb)
  obtain ⟨A,x,y,e,hu,ha,hc⟩ := hB
  have hall := local_card e
  rw [hu,localHubs,univ_inter,hb] at hall
  by_cases h : (localHubs G B).card = 2
  · obtain ⟨L,M,N,O,g,k,l,t⟩ := path_of_split ht e hu (by omega) h
    exact ⟨⟨false,L,M,N,O,g,k,l⟩,t⟩
  have hy := facing_hub ht e hu ha hc hm
  obtain ⟨L,M,N,O,g,k,l,t⟩ := star_of_split ht e hu (by omega) (by omega) hy hm
  exact ⟨⟨true,L,M,N,O,g,k,l⟩,t⟩

end FourBoughs
end
