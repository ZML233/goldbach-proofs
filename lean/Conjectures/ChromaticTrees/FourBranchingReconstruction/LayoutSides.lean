import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layout

noncomputable section
namespace FourBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {U V A B C D : Finset (Fin n)} {x y z w : Fin n} {k : ℕ}

/-- The branch vertices of the whole tree that lie in a piece. -/
def localHubs (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) := U ∩ hubs G

theorem local_union (G : SimpleGraph (Fin n)) (U V : Finset (Fin n)) :
    localHubs G (U ∪ V) = localHubs G U ∪ localHubs G V := by
  rw [localHubs,localHubs,localHubs,union_inter_distrib_right]

theorem local_cover (hu : U ∪ V = univ) :
    hubs G = localHubs G U ∪ localHubs G V := by
  rw [← local_union,hu,localHubs,univ_inter]

theorem local_card (e : Join G U V x y) :
    (localHubs G (U ∪ V)).card = (localHubs G U).card + (localHubs G V).card := by
  rw [local_union]
  exact card_union_of_disjoint (e.dj.mono inter_subset_left inter_subset_left)

theorem local_member (hc : localHubs G U = {x}) : x ∈ U ∧ x ∈ hubs G :=
  mem_inter.mp (show x ∈ localHubs G U by rw [hc]; exact mem_singleton_self _)

theorem local_other (hc : localHubs G U = {x}) (hv : y ∈ U) (hn : y ≠ x) :
    y ∉ hubs G := by
  intro h
  have m : y ∈ localHubs G U := mem_inter.mpr ⟨hv,h⟩
  rw [hc] at m
  exact hn (mem_singleton.mp m)

theorem bound_local (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (hy : y ∉ hubs G) :
    (near G A y).card ≤ 2 :=
  (card_le_card (near_mono _ _ (subset_univ _))).trans (hub_bound hy)

/-- At the facing vertex exactly one edge has been cut. -/
structure Side (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x : Fin n) : Prop where
  tree : full G U
  root : x ∈ U
  deg : ∀ v ∈ U, G.degree v = (near G U v).card + if v = x then 1 else 0

theorem first_side (ht : G.IsTree) (e : Join G U V x y) (hu : U ∪ V = univ) :
    Side G U x := by
  refine ⟨e.left,e.fst,?_⟩
  intro v hv
  rw [← near_all_size,← hu,e.degree ht hv]

theorem Side.peel (ht : G.IsTree) (s : Side G ({x} ∪ U) x) (e : Join G {x} U x y) :
    Side G U y := by
  refine ⟨e.right,e.snd,?_⟩
  intro v hv
  have h : v ≠ x := fun he => e.nright (he ▸ hv)
  rw [s.deg v (mem_union_right _ hv),ite_eq_right h,add_zero,e.degreeR ht hv]

/-- Transfer all degree-two vertices facing the other side into the joining span. -/
theorem reach_hub (ht : G.IsTree) (s : Side G U x) (hb : (localHubs G U).card = 2)
    (p : Span G U x V y univ k) :
    ∃ A z l, Side G A z ∧ z ∈ hubs G ∧ localHubs G A = localHubs G U ∧
      Span G A z V y univ l := by
  induction U using Finset.strongInductionOn generalizing x k with
  | _ U ih =>
    by_cases hx : x ∈ hubs G
    · exact ⟨U,x,k,s,hx,rfl,p⟩
    have he : U ≠ {x} := by
      intro e
      have hh : 2 ≤ U.card := by rw [← hb]; exact card_le_card inter_subset_left
      rw [e,card_singleton] at hh
      omega
    have hd := hub_bound hx
    rw [near_all_size,s.deg x s.root,ite_eq_left rfl] at hd
    obtain ⟨A,z,e,rfl⟩ := pop ht s.tree s.root he (by omega)
    have heq : localHubs G ({x} ∪ A) = localHubs G A := by
      ext v
      simp only [localHubs,mem_inter,mem_union,mem_singleton]
      constructor
      · rintro ⟨rfl|h,hv⟩
        · exact (hx hv).elim
        exact ⟨h,hv⟩
      exact fun h => ⟨Or.inr h.1,h.2⟩
    rw [heq] at hb
    obtain ⟨B,u,l,t,hv,hg,hp⟩ := ih A e.smallerR (Side.peel ht s e) hb
      (Span.prepend ht e p)
    exact ⟨B,u,l,t,hv,hg.trans heq.symm,hp⟩

theorem pair_at (hb : (localHubs G U).card = 2) (hx : x ∈ U) (hh : x ∈ hubs G) :
    ∃ y, y ≠ x ∧ localHubs G U = {y,x} := by
  have hm : x ∈ localHubs G U := mem_inter.mpr ⟨hx,hh⟩
  obtain ⟨u,v,hne,he⟩ := card_eq_two.mp hb
  rw [he,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact ⟨v,hne.symm,he.trans (by ext; simp only [mem_insert,mem_singleton]; tauto)⟩
  exact ⟨u,hne,he⟩

theorem end_pair (ht : G.IsTree) (hs : full G U) (hm : y ∈ U) (hy : y ∈ hubs G)
    (hb : (localHubs G U).card = 2)
    (hd : ∀ v ∈ U, v ≠ y → G.degree v = (near G U v).card) :
    ∃ x P Q L M g, localHubs G U = {x,y} ∧ Spider G x P L ∧ Spider G y Q M ∧
      Span G Q y P x U g ∧ 2 ≤ L.card ∧ M.card+1 = (near G U y).card := by
  obtain ⟨x,hxy,he⟩ := pair_at hb hm hy
  have xm : x ∈ U ∧ x ∈ hubs G :=
    mem_inter.mp (show x ∈ localHubs G U by rw [he]; simp)
  have low (v) (hv : v ∈ U) (h1 : v ≠ y) (h2 : v ≠ x) : (near G U v).card ≤ 2 := by
    apply bound_local
    intro hh
    have h : v ∈ localHubs G U := mem_inter.mpr ⟨hv,hh⟩
    rw [he,mem_insert,mem_singleton] at h
    exact h.elim h2 h1
  obtain ⟨Q,P,M,L,g,b,a,l,hM,hL⟩ := double_of ht hs hm xm.1 hxy.symm low
  have dx := is_hub.mp xm.2
  rw [hd x xm.1 hxy] at dx
  exact ⟨x,P,Q,L,M,g,he,a,b,l,by omega,hM⟩

theorem half (ht : G.IsTree) (s : Side G U y) (hy : y ∈ hubs G)
    (hb : (localHubs G U).card = 2) :
    ∃ x P Q L M g, localHubs G U = {x,y} ∧ Spider G x P L ∧ Spider G y Q M ∧
      Span G Q y P x U g ∧ 2 ≤ L.card ∧ 1 ≤ M.card := by
  obtain ⟨x,P,Q,L,M,g,he,a,b,l,hA,hM⟩ := end_pair ht s.tree s.root hy hb
    (fun v hv hn => by rw [s.deg v hv,ite_eq_right hn,add_zero])
  have dy := is_hub.mp hy
  rw [s.deg y s.root,ite_eq_left rfl] at dy
  exact ⟨x,P,Q,L,M,g,he,a,b,l,hA,by omega⟩

theorem path_of_split (ht : G.IsTree) (e : Join G U V x y) (hu : U ∪ V = univ)
    (ha : (localHubs G U).card = 2) (hb : (localHubs G V).card = 2) :
    ∃ A B C D g k h, PathForm G A B C D g k h := by
  have se : Span G U x V y univ 0 := hu ▸ (Span.direct e)
  obtain ⟨L,u,i,sl,hl,eqL,pl⟩ := reach_hub ht (first_side ht e hu) ha se
  obtain ⟨M,v,j,sr,hr,eqM,pr⟩ := reach_hub ht (first_side ht e.flip
    (by rw [union_comm,hu])) hb (pl.flip ht)
  obtain ⟨x',P,Q,A,B,g,hL,a,b,l,hA,hB⟩ := half ht sl hl (by rw [eqL,ha])
  obtain ⟨w,R',R,D,C,h,hM,d,c,r,hD,hC⟩ := half ht sr hr (by rw [eqM,hb])
  have he : hubs G = {x',u,v,w} := by
    rw [local_cover hu,← eqL,← eqM,hL,hM]
    ext
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  exact ⟨A,B,C,D,g+1,j+1,h+1,by omega,by omega,by omega,hA,hB,hC,hD,
    x',u,v,w,P,Q,R,R',L,M,he,a,b,c,d,l,r,pr.flip ht⟩

end FourBoughs
end
