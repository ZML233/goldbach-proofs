import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layout

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {S T : Edges n}

/-- Components within an induced vertex set, with all exterior isolated vertices ignored. -/
def chunks (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (S : Edges n) :=
  univ.filter fun C => C ⊆ A ∧ piece G S C

theorem chunk_mem : C ∈ chunks G A S ↔ C ⊆ A ∧ piece G S C := by simp [chunks]
theorem all_edges (h : S ⊆ internal G A) : S ⊆ G.edgeFinset :=
  h.trans (filter_subset _ _)

theorem covers (ht : G.IsTree) (hs : S ⊆ internal G A) (hx : x ∈ A) :
    ∃ C ∈ chunks G A S, x ∈ C := by
  let F := spanG S
  let B := block F (F.connectedComponentMk x)
  have hp : piece G S B := (piece_iff ht (all_edges hs)).mpr ⟨_,rfl⟩
  have hb : x ∈ B := mem_block.mpr rfl
  have hi : internal G B ⊆ internal G (B ∩ A) := by
    intro e h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,fun v hv =>
      mem_inter.mpr ⟨(mem_filter.mp h).2 v hv,(mem_filter.mp (hs (hp.2.1 h))).2 v hv⟩⟩
  have c := forest_bound ht.2 (show (B ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨hb,hx⟩⟩)
  have e : B ∩ A = B := by
    apply eq_of_subset_of_card_le inter_subset_left
    exact hp.1.ge.trans ((Nat.succ_le_succ (card_le_card hi)).trans c)
  exact ⟨B,chunk_mem.mpr ⟨e ▸ (inter_subset_right : B ∩ A ⊆ A),hp⟩,hb⟩

theorem uniq (ht : G.IsTree) (hs : S ⊆ internal G A)
    (ha : C ∈ chunks G A S) (hb : D ∈ chunks G A S) (hx : x ∈ C) (hy : x ∈ D) :
    C = D := by
  obtain ⟨i,rfl⟩ := (piece_iff ht (all_edges hs)).mp (chunk_mem.mp ha).2
  obtain ⟨j,rfl⟩ := (piece_iff ht (all_edges hs)).mp (chunk_mem.mp hb).2
  rw [← mem_block.mp hx,← mem_block.mp hy]

theorem covered (ht : G.IsTree) (hs : S ⊆ internal G A)
    {Q : Finset (Finset (Fin n))} (h₁ : Q ⊆ chunks G A S)
    (h₂ : ∀ x ∈ A, ∃ C ∈ Q, x ∈ C) : chunks G A S = Q := by
  apply Subset.antisymm _ h₁
  intro C hc
  obtain ⟨x,hx⟩ := (chunk_mem.mp hc).2.1.nonempty
  obtain ⟨D,hd,hy⟩ := h₂ x ((chunk_mem.mp hc).1 hx)
  rw [uniq ht hs hc (h₁ hd) hx hy]
  exact hd

theorem separated_chunks (h : Disjoint A B) : Disjoint (chunks G A S) (chunks G B T) := by
  apply Finset.disjoint_left.mpr
  intro C hc hd
  obtain ⟨x,hx⟩ := (chunk_mem.mp hc).2.1.nonempty
  exact Finset.disjoint_left.mp h ((chunk_mem.mp hc).1 hx) ((chunk_mem.mp hd).1 hx)

theorem chunk_shape (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) :
    (chunks G univ S).val.map Finset.card = shape S := by
  apply Multiset.ext.mpr
  intro k
  rw [Multiset.count_map,← Finset.filter_val,← Finset.card_def,pieces ht hs k]
  congr 1
  ext C
  simp only [mem_filter,chunk_mem,subset_univ,mem_univ,true_and]
  tauto

theorem paired (hs : S ⊆ internal G A) (ht : T ⊆ internal G B) :
    S ∪ T ⊆ internal G (A ∪ B) :=
  union_subset (hs.trans (int_mono _ subset_union_left)) (ht.trans (int_mono _ subset_union_right))

theorem augment (h : Disjoint A B) (ht : T ⊆ internal G B)
    (hc : C ∈ chunks G A S) : C ∈ chunks G (A ∪ B) (S ∪ T) := by
  obtain ⟨c,a,b,e⟩ := chunk_mem.mp hc
  have r : B ⊆ univ \ C := fun _ u => mem_sdiff.mpr ⟨mem_univ _,
    fun v => Finset.disjoint_left.mp h (c v) u⟩
  exact chunk_mem.mpr ⟨c.trans subset_union_left,a,b.trans subset_union_left,
    union_subset e ((ht.trans (int_mono _ r)).trans subset_union_right)⟩

theorem chunk_union (ht : G.IsTree) (h : Disjoint A B)
    (hs : S ⊆ internal G A) (hu : T ⊆ internal G B) :
    chunks G (A ∪ B) (S ∪ T) = chunks G A S ∪ chunks G B T := by
  apply covered ht (paired hs hu)
  · apply union_subset
    · exact fun _ hc => augment h hu hc
    rw [union_comm A B,union_comm S T]
    exact fun _ hc => augment h.symm hs hc
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨C,hc,hv⟩ := covers ht hs hv
    exact ⟨C,mem_union_left _ hc,hv⟩
  obtain ⟨C,hc,hv⟩ := covers ht hu hv
  exact ⟨C,mem_union_right _ hc,hv⟩

theorem preserve (h : G.Adj x y) (hc : C ∈ chunks G A S)
    (hx : x ∉ C) (hy : y ∉ C) : C ∈ chunks G A (insert s(x,y) S) := by
  obtain ⟨c,a,b,e⟩ := chunk_mem.mp hc
  refine chunk_mem.mpr ⟨c,a,b.trans (subset_insert _ _),insert_subset ?_ e⟩
  exact mem_union_right _ (in_pair.mpr ⟨h,by simp [hx],by simp [hy]⟩)

private theorem combine_side (hs : S ⊆ internal G A) (hc : piece G S C)
    (h : Disjoint A D) :
    S ⊆ internal G (C ∪ D) ∪ internal G (univ \ (C ∪ D)) := by
  intro e he
  rcases mem_union.mp (hc.2.2 he) with h₁|h₁
  · exact mem_union_left _ (int_mono _ subset_union_left h₁)
  apply mem_union_right
  refine mem_filter.mpr ⟨(mem_filter.mp h₁).1,?_⟩
  intro v hv
  have r := (mem_filter.mp h₁).2 v hv
  have s := (mem_filter.mp (hs he)).2 v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun a =>
    (mem_sdiff.mp r).2 ((mem_union.mp a).resolve_right (Finset.disjoint_left.mp h s))⟩

theorem combine (ht : G.IsTree) (h : Join G A B x y)
    (hs : S ⊆ internal G A) (hu : T ⊆ internal G B)
    (hc : C ∈ chunks G A S) (hd : D ∈ chunks G B T) (hx : x ∈ C) (hy : y ∈ D) :
    C ∪ D ∈ chunks G (A ∪ B) (insert s(x,y) (S ∪ T)) := by
  obtain ⟨ca,cp⟩ := chunk_mem.mp hc
  obtain ⟨da,dp⟩ := chunk_mem.mp hd
  have j : Join G C D x y := ⟨cp.1,dp.1,h.dj.mono ca da,hx,hy,h.edge⟩
  obtain ⟨r,t⟩ := j.edges ht
  refine chunk_mem.mpr ⟨union_subset_union ca da,t,?_,?_⟩
  · rw [r]
    exact insert_subset_insert _ (union_subset_union cp.2.1 dp.2.1)
  refine insert_subset (mem_union_left _ (in_pair.mpr
    ⟨h.edge,mem_union_left _ hx,mem_union_right _ hy⟩)) (union_subset
      (combine_side hs cp (h.dj.mono_right da)) ?_)
  rw [union_comm C D]
  exact combine_side hu dp (h.dj.symm.mono_right ca)

theorem chunk_glue (ht : G.IsTree) (h : Join G A B x y)
    (hs : S ⊆ internal G A) (hu : T ⊆ internal G B)
    (hc : C ∈ chunks G A S) (hd : D ∈ chunks G B T) (hx : x ∈ C) (hy : y ∈ D) :
    chunks G (A ∪ B) (insert s(x,y) (S ∪ T)) =
      insert (C ∪ D) ((chunks G A S).erase C ∪ (chunks G B T).erase D) := by
  have he : insert s(x,y) (S ∪ T) ⊆ internal G (A ∪ B) := insert_subset
    (in_pair.mpr ⟨h.edge,mem_union_left _ h.fst,mem_union_right _ h.snd⟩) (paired hs hu)
  apply covered ht he
  · refine insert_subset (combine ht h hs hu hc hd hx hy) (union_subset ?_ ?_)
    · intro E hE
      obtain ⟨ne,a⟩ := mem_erase.mp hE
      exact preserve h.edge (augment h.dj hu a) (fun v => ne (uniq ht hs a hc v hx))
        (fun v => h.nleft ((chunk_mem.mp a).1 v))
    intro E hE
    obtain ⟨ne,a⟩ := mem_erase.mp hE
    have s := augment h.dj.symm hs a
    rw [union_comm B A,union_comm T S] at s
    exact preserve h.edge s (fun v => h.nright ((chunk_mem.mp a).1 v))
      (fun v => ne (uniq ht hu a hd v hy))
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨E,he,hv⟩ := covers ht hs hv
    by_cases p : E = C
    · subst E
      exact ⟨_,mem_insert_self _ _,mem_union_left _ hv⟩
    exact ⟨_,mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨p,he⟩)),hv⟩
  obtain ⟨E,he,hv⟩ := covers ht hu hv
  by_cases p : E = D
  · subst E
    exact ⟨_,mem_insert_self _ _,mem_union_right _ hv⟩
  exact ⟨_,mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨p,he⟩)),hv⟩


variable {R : Type} [CommRing R] (v : R) (p : ℕ → R)

/- Split a subforest sum at a bridge. The component containing the specified
vertex carries the monomial v^i until its size i is evaluated by p. -/
def blockWt (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (S : Edges n) :=
  ∏ C ∈ chunks G A S, p C.card

def rootWt (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (S : Edges n) (x : Fin n) :=
  ∏ C ∈ chunks G A S, if x ∈ C then v^C.card else p C.card

def total (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∑ S ∈ (internal G A).powerset, blockWt p G A S

def root (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  ∑ S ∈ (internal G A).powerset, rootWt v p G A S x

theorem from_shape (ht : G.IsTree) :
    total p G univ = ∑ S ∈ G.edgeFinset.powerset, ((shape S).map p).prod := by
  have i : internal G univ = G.edgeFinset := by ext; simp [internal]
  rw [total,i]
  refine sum_congr rfl fun S hs => ?_
  rw [← chunk_shape ht (mem_powerset.mp hs),Multiset.map_map,blockWt,Finset.prod_eq_multiset_prod]
  rfl

theorem from_csf (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ) :
    total p G univ = total p H univ := by
  rw [from_shape p ht,from_shape p hu]
  exact sums (f := shape) (g := shape) hs (fun μ => (μ.map p).prod)

theorem expose (ht : G.IsTree) (hs : S ⊆ internal G A)
    (hc : C ∈ chunks G A S) (hx : x ∈ C) :
    rootWt v p G A S x = v^C.card * ∏ D ∈ (chunks G A S).erase C, p D.card := by
  rw [rootWt,← mul_prod_erase _ _ hc,ite_eq_left hx]
  refine congrArg (v^C.card * ·) (prod_congr rfl fun D hd => ?_)
  obtain ⟨hD,h⟩ := mem_erase.mp hd
  exact ite_eq_right (fun e => hD (uniq ht hs h hc e hx))

theorem absent (ht : G.IsTree) (h : Join G A B x y)
    (hs : S ⊆ internal G A) (hu : T ⊆ internal G B) :
    rootWt v p G (A ∪ B) (S ∪ T) x = rootWt v p G A S x * blockWt p G B T := by
  rw [rootWt,chunk_union ht h.dj hs hu,prod_union (separated_chunks h.dj)]
  refine congrArg (_ * ·) (prod_congr rfl fun D hd => ?_)
  exact ite_eq_right (fun e => h.nright ((chunk_mem.mp hd).1 e))

theorem present (ht : G.IsTree) (h : Join G A B x y)
    (hs : S ⊆ internal G A) (hu : T ⊆ internal G B) :
    rootWt v p G (A ∪ B) (insert s(x,y) (S ∪ T)) x =
      rootWt v p G A S x * rootWt v p G B T y := by
  obtain ⟨C,hc,hx⟩ := covers ht hs h.fst
  obtain ⟨D,hd,hy⟩ := covers ht hu h.snd
  have he : insert s(x,y) (S ∪ T) ⊆ internal G (A ∪ B) := insert_subset
    (in_pair.mpr ⟨h.edge,mem_union_left _ h.fst,mem_union_right _ h.snd⟩) (paired hs hu)
  have dj := h.dj.mono (chunk_mem.mp hc).1 (chunk_mem.mp hd).1
  have ds : Disjoint ((chunks G A S).erase C) ((chunks G B T).erase D) :=
    (separated_chunks h.dj).mono (erase_subset _ _) (erase_subset _ _)
  have hn : C ∪ D ∉ (chunks G A S).erase C ∪ (chunks G B T).erase D := by
    intro g
    rcases mem_union.mp g with a|b
    · exact h.nleft ((chunk_mem.mp (mem_erase.mp a).2).1 (mem_union_right _ hy))
    exact h.nright ((chunk_mem.mp (mem_erase.mp b).2).1 (mem_union_left _ hx))
  rw [expose v p ht hs hc hx,expose v p ht hu hd hy,
    expose v p ht he (combine ht h hs hu hc hd hx hy) (mem_union_left _ hx),
    chunk_glue ht h hs hu hc hd hx hy,erase_insert hn,prod_union ds,
    card_union_of_disjoint dj,pow_add]
  ring

private theorem split_edges {I : Type} [DecidableEq I] {U V : Finset I}
    (hd : Disjoint U V) (f : Finset I → R) :
    (∑ S ∈ (U ∪ V).powerset, f S) = ∑ C ∈ U.powerset, ∑ D ∈ V.powerset, f (C ∪ D) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun q _ => q.1 ∪ q.2) (fun S _ => (S ∩ U,S ∩ V)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨c,d⟩ := mem_product.mp hq
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp c) (mem_powerset.mp d))
  · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨C,D⟩ hq
    obtain ⟨c,d⟩ := mem_product.mp hq
    have hc : C ⊆ U := mem_powerset.mp c
    have he : D ⊆ V := mem_powerset.mp d
    apply Prod.ext
    · change (C ∪ D) ∩ U = C
      ext t
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun e => Finset.disjoint_left.mp hd h.2 (he e)),
        fun a => ⟨Or.inl a,hc a⟩⟩
    change (C ∪ D) ∩ V = D
    ext t
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun e => Finset.disjoint_left.mp hd (hc e) h.2),
      fun a => ⟨Or.inr a,he a⟩⟩
  intro S hS
  change S ∩ U ∪ S ∩ V = S
  rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hS)]

theorem root_join (ht : G.IsTree) (h : Join G A B x y) :
    root v p G (A ∪ B) x = root v p G A x * (root v p G B y + total p G B) := by
  have hn : s(x,y) ∉ internal G A ∪ internal G B := by simp [in_pair,h.nright,h.nleft]
  rw [root,(h.edges ht).1,sum_powerset_insert hn,
    split_edges (int_dis _ h.dj),split_edges (int_dis _ h.dj),← sum_add_distrib,
    root,root,total,sum_mul]
  refine sum_congr rfl fun S hs => ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun T hu => ?_
  rw [absent v p ht h (mem_powerset.mp hs) (mem_powerset.mp hu),
    present v p ht h (mem_powerset.mp hs) (mem_powerset.mp hu),mul_add,add_comm]

theorem root_tip (G : SimpleGraph (Fin n)) (x : Fin n) :
    root v p G {x} x = v := by
  have i : internal G {x} = ∅ := by
    have u := single G x
    rw [full,card_singleton] at u
    exact card_eq_zero.mp (by omega)
  have e : chunks G {x} ∅ = {{x}} := by
    ext A
    rw [chunk_mem,mem_singleton]
    constructor
    · intro h
      rcases Finset.subset_singleton_iff.mp h.1 with h₁|h₁
      · exact False.elim (not_full_empty G (h₁ ▸ h.2.1))
      exact h₁
    rintro rfl
    exact ⟨Subset.refl _,single G x,i.le,empty_subset _⟩
  simp [root,i,rootWt,e]

end Cross
end
