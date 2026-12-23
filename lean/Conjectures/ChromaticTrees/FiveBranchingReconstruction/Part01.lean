import Conjectures.ChromaticTrees.ThreeBranchingReconstruction

/- Parts -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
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

end LeafSplit
end

/- Moment -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

/- At a closed component evaluate the number of marked vertices by the
specified moment sequence. Subtracting this mean implements a cut. -/
def mom (μ : ℕ → R) : R[X] →ₗ[R] R :=
  lsum fun i => (μ i) • (LinearMap.id : R →ₗ[R] R)

theorem mom_pow (μ : ℕ → R) (i : ℕ) : mom μ (X^i) = μ i := by
  rw [X_pow_eq_monomial]
  simp [mom]

theorem mom_one (μ : ℕ → R) : mom μ 1 = μ 0 := by
  simpa using mom_pow μ 0

theorem mom_X (μ : ℕ → R) : mom μ X = μ 1 := by
  simpa using mom_pow μ 1

theorem mom_mul (μ : ℕ → R) (a : R) (p : R[X]) :
    mom μ (C a * p) = a * mom μ p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem mom_const (μ : ℕ → R) (a : R) : mom μ (C a) = a * μ 0 := by
  simpa [mom_one] using mom_mul μ a 1

def center (μ : ℕ → R) (p : R[X]) := p - C (mom μ p)

theorem center_mul (μ : ℕ → R) (a : R) (p : R[X]) :
    center μ (C a * p) = C a * center μ p := by
  rw [center,center,mom_mul,map_mul,mul_sub]

theorem center_idem {μ : ℕ → R} (h : μ 0 = 1) (p : R[X]) :
    center μ (center μ p) = center μ p := by
  simp [center,map_sub,mom_const,h]

theorem center_add (μ : ℕ → R) (p q : R[X]) :
    center μ (p+q) = center μ p + center μ q := by
  simp only [center,map_add]
  ring

theorem center_nat (μ : ℕ → R) (i : ℕ) (p : R[X]) :
    center μ (i*p) = i * center μ p := by
  simpa using center_mul μ (i:R) p

def costs (μ : ℕ → R) (v : R[X]) (i : ℕ) := C (-mom μ (v^i))

theorem evaluated (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (hx : x ∈ A) :
    total (costs μ v) G A = -C (mom μ (root v (costs μ v) G A x)) := by
  rw [total,root,map_sum,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨D,hd,hy⟩ := covers ht (mem_powerset.mp hs) hx
  rw [expose v _ ht (mem_powerset.mp hs) hd hy,blockWt,← mul_prod_erase _ _ hd]
  let b := ∏ E ∈ (chunks G A S).erase D, -mom μ (v^E.card)
  have e : (∏ E ∈ (chunks G A S).erase D, costs μ v E.card) = C b := by
    unfold b costs
    rw [map_prod]
  rw [e,mul_comm (_ ^ _),mom_mul,costs,map_neg,map_mul]
  ring

theorem join_law (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (h : Join G A B x y) :
    root v (costs μ v) G (A ∪ B) x =
    root v (costs μ v) G A x * center μ (root v (costs μ v) G B y) := by
  rw [root_join v _ ht h,evaluated μ v ht h.snd,center,sub_eq_add_neg]

theorem recover (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ ν, countS G ν = countS H ν) (x y : Fin n) :
    mom μ (root v (costs μ v) G univ x) = mom μ (root v (costs μ v) H univ y) := by
  have h := from_csf (costs μ v) ht hu hs
  rw [evaluated μ v ht (mem_univ x),evaluated μ v hu (mem_univ y)] at h
  exact C_injective (neg_injective h)


end LeafSplit
end

/- Medium -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

variable {R : Type} [CommRing R]

/-- Three coordinates for multiplication by X. On centered elements
the two surviving coordinates travel with factors 1 and q. -/
structure Medium (R : Type) where
  q : R
  m : R
  t : R
  r : R

namespace Medium

variable (s : Medium R)

def k := (s.q-1)*s.r
def p := (1-s.q)*s.t

def seq : ℕ → R × R × R
  | 0 => (1,0,0)
  | i+1 =>
    let v := seq i
    (s.m*v.1+s.k*v.2.1+s.p*v.2.2, v.1+v.2.1, v.1+s.q*v.2.2)

def μ (i : ℕ) := (s.seq i).1
def α (i : ℕ) := (s.seq i).2.1
def β (i : ℕ) := (s.seq i).2.2
def M := mom s.μ
def A := mom s.α
def B := mom s.β

theorem scale {f : R[X] →ₗ[R] R} (a : R) (P : R[X]) :
    f (C a * P) = a * f P := by rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem shift (P : R[X]) :
    s.M (X*P) = s.m*s.M P+s.k*s.A P+s.p*s.B P ∧
    s.A (X*P) = s.M P+s.A P ∧
    s.B (X*P) = s.M P+s.q*s.B P := by
  induction P using Polynomial.induction_on' with
  | add f g u v =>
    simp only [mul_add,map_add,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2]
    exact ⟨by ring, by ring, by ring⟩
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm X,← pow_succ']
    simp only [M,A,B,scale,mom_pow,μ,α,β,seq]
    exact ⟨by ring, by ring, by ring⟩

theorem unit : s.M 1 = 1 ∧ s.A 1 = 0 ∧ s.B 1 = 0 := by
  simp [M,A,B,mom_one,μ,α,β,seq]

theorem seed : s.M X = s.m ∧ s.A X = 1 ∧ s.B X = 1 := by
  simpa [s.unit.1,s.unit.2.1,s.unit.2.2] using s.shift 1

def product (P Q : R[X]) : Prop :=
  s.M (P*Q) = s.M P*s.M Q + s.k*s.A P*s.A Q + s.p*s.B P*s.B Q ∧
  s.A (P*Q) = s.M P*s.A Q + s.A P*s.M Q + (1-s.m-s.t)*s.A P*s.A Q +
    s.t*(s.A P*s.B Q+s.B P*s.A Q)-s.t*s.B P*s.B Q ∧
  s.B (P*Q) = s.M P*s.B Q + s.B P*s.M Q - s.r*s.A P*s.A Q +
    s.r*(s.A P*s.B Q+s.B P*s.A Q)+(s.q-s.m-s.r)*s.B P*s.B Q

theorem timesX {P Q : R[X]} (h : s.product P Q) : s.product (X*P) Q := by
  unfold product at *
  have a := s.shift (P*Q)
  have b := s.shift P
  simp only [mul_assoc X P Q,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,h.1,h.2.1,h.2.2,k,p]
  exact ⟨by ring, by ring, by ring⟩

theorem law (P Q : R[X]) : s.product P Q := by
  induction P using Polynomial.induction_on' with
  | add f g u v =>
    unfold product at *
    simp only [add_mul,map_add,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2]
    exact ⟨by ring, by ring, by ring⟩
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction i with
    | zero =>
      rw [pow_zero]
      simp only [product,mul_assoc,scale,s.unit.1,s.unit.2.1,s.unit.2.2,one_mul]
      exact ⟨by ring, by ring, by ring⟩
    | succ j ih =>
      rw [pow_succ',mul_left_comm]
      exact s.timesX ih

theorem projection (P : R[X]) :
    s.M (center s.μ P) = 0 ∧ s.A (center s.μ P) = s.A P ∧ s.B (center s.μ P) = s.B P := by
  simp [M,A,B,center,mom_const,μ,α,β,seq]

end Medium
end LeafSplit
end

/- Relay -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Medium
variable (s : Medium R)

structure Matches (x y z : R) : Prop where
  kr : s.r = -z*s.t
  ml : s.k + 1 - s.m - s.t = x*s.t
  mr : s.p + s.q*(s.q - s.m - s.r) = z*s.t*y

def rootP (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n) :=
  root (X : R[X]) (costs s.μ X) G D v

def relay (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n) :=
  center s.μ (s.rootP G D v)

theorem root_start (G : SimpleGraph (Fin n)) (v : Fin n) :
    s.rootP G {v} v = X := root_tip _ _ _ _

theorem start (G : SimpleGraph (Fin n)) (v : Fin n) :
    s.A (s.relay G {v} v) = 1 ∧ s.B (s.relay G {v} v) = 1 := by
  rw [relay,s.root_start,(s.projection _).2.1,(s.projection _).2.2]
  exact s.seed.2

theorem zeroM (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n) :
    s.M (s.relay G D v) = 0 := (s.projection _).1

theorem tip_add (ht : G.IsTree) (h : Join G A B v w) :
    s.rootP G (A ∪ B) v = s.rootP G A v * s.relay G B w := join_law _ _ ht h

theorem push (ht : G.IsTree) (h : Join G {v} B v w) :
    s.A (s.relay G ({v} ∪ B) v) = s.A (s.relay G B w) ∧
    s.B (s.relay G ({v} ∪ B) v) = s.q*s.B (s.relay G B w) := by
  have j := s.tip_add ht h
  rw [s.root_start] at j
  have f := s.shift (s.relay G B w)
  have g := s.projection (s.rootP G ({v} ∪ B) v)
  rw [s.zeroM,zero_add,zero_add] at f
  rw [j] at g
  unfold relay
  rw [j,g.2.1,g.2.2]
  exact f.2

variable {s} {x y z : R} {P Q : R[X]}

theorem merge (h : s.Matches x y z) (hp : s.M P = 0) (hq : s.M Q = 0) :
    s.A (X*P*Q) = s.t*(x*s.A P*s.A Q + s.A P*s.B Q + s.B P*s.A Q -
      s.q*s.B P*s.B Q) ∧
    s.B (X*P*Q) = z*s.t*(s.A P*s.A Q - s.q*(s.A P*s.B Q+s.B P*s.A Q) +
      y*s.B P*s.B Q) := by
  have r := s.law P Q
  rw [mul_assoc, (s.shift _).2.1,(s.shift _).2.2,r.1,r.2.1,r.2.2,hp,hq]
  constructor
  · unfold p
    linear_combination s.A P*s.A Q*h.ml
  · have e : s.k = s.q*s.r-s.r := by unfold k;ring
    rw [e]
    linear_combination (-s.A P*s.A Q+s.q*(s.A P*s.B Q+s.B P*s.A Q))*h.kr +
       s.B P*s.B Q*h.mr

theorem pairing (ht : G.IsTree) (h : Join G A B v w) :
    s.M (s.rootP G (A ∪ B) v) =
      s.k*s.A (s.relay G A v)*s.A (s.relay G B w) +
      s.p*s.B (s.relay G A v)*s.B (s.relay G B w) := by
  have a := s.projection (s.rootP G A v)
  rw [s.tip_add ht h,(s.law _ _).1,s.zeroM,mul_zero,zero_add]
  simp only [relay,a.2.1,a.2.2]

theorem agrees (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ m, countS G m = countS H m)
    (s : Medium R) (v w : Fin n) :
    s.M (s.rootP G univ v) = s.M (s.rootP H univ w) :=
  recover _ _ ht hu hs v w

end Medium
end LeafSplit
end

/- Lens -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

/-- Parameters of the first variation in which the first mode tends to zero. -/
structure Lens (R : Type) [CommRing R] where
  x : R
  q : R
  h : R
  t : R
  rel : h*t = 1-q

namespace Lens
variable (p : Lens R)

def c := 1+p.x-p.h

/-- The zeroth and first moments when all inputs have the second color. -/
structure Row (R : Type) where
  d : R
  b : R
  r : R
  s : R

def pen (j : Row R) := j.b + p.h*j.d

def nextRow (j : Row R) : Row R :=
  ⟨j.b,p.h*j.d+p.c*j.b,j.s,
     p.h*j.r+p.c*j.s + p.q*p.x^2*j.b - p.x*(1-p.pen j)⟩

def row : ℕ → Row R
  | 0 => ⟨p.t,p.q,0,0⟩
  | i+1 => p.nextRow (row i)

theorem pen_zero : p.pen (p.row 0) = 1 := by
  simp only [pen,row,p.rel]
  ring

theorem pen_next (j : Row R) : p.pen (p.nextRow j) = p.pen j + p.x*j.b := by
  simp only [pen,nextRow,c]
  ring

/-- A centered input. Coordinates are scaled by x, 1, and x squared. -/
structure Wire (R : Type) where
  a : R
  b : R
  s : R

structure Record (R : Type) where
  a : R
  b : R
  d : R
  s : R
  r : R

def Record.out (f : Record R) : Wire R := ⟨f.a,f.b,f.s⟩

def attach (f : Record R) (u : Wire R) : Record R :=
  ⟨(p.h*f.d+f.a+f.b)*u.a + (f.a-p.x*f.b)*u.b,
   (p.h*f.d+p.c*f.b)*u.b, f.b*u.b,
   (p.h*f.r+p.c*f.s)*u.b+(p.h*f.d+p.c*f.b)*u.s+
    f.a*u.a-p.x*f.a*u.b-p.x*f.b*u.a+p.q*p.x^2*f.b*u.b,
   f.s*u.b+f.b*u.s+f.a*u.a⟩

/-- Product of input sums, product of second coordinates, and their linear terms. -/
structure Pack (R : Type) where
  z : R
  b : R
  l : R
  j : R

def pack (u : Wire R) : Pack R := ⟨u.a+u.b,u.b,u.a,u.s⟩

def combine (a b : Pack R) : Pack R :=
  ⟨a.z*b.z,a.b*b.b,a.l*b.b+a.b*b.l,a.j*b.b+a.b*b.j⟩

def empty : Pack R := ⟨1,1,0,0⟩

def summarize (r : Row R) (v : Pack R) : Record R :=
  ⟨v.z - p.pen r*v.b, r.b*v.b, r.d*v.b,
   v.z-v.b-p.pen r*v.l+r.s*v.b+r.b*v.j,
   v.z-v.b-(p.pen r-p.x*r.d)*v.l+r.r*v.b+r.d*v.j⟩

lemma single_wire (u : Wire R) :
    p.summarize (p.row 0) (pack u) =
      ⟨u.a,p.q*u.b,p.t*u.b,p.q*u.s,p.t*(p.x*u.a+u.s)⟩ := by
  simp only [summarize,pack,row,pen,p.rel]
  congr 1 <;> ring

lemma step_pack (r : Row R) (v : Pack R) (u : Wire R) :
    p.attach (p.summarize r v) u =
    p.summarize (p.nextRow r) (combine v (pack u)) := by
  simp only [summarize,attach,combine,pack,nextRow,pen,c]
  congr 1 <;> ring

end Lens
end LeafSplit
end

/- Dye -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

open TrivSqZeroExt
variable (p : Lens R)

def dye : Medium (DualNumber R) :=
  ⟨(p.q,0),(1-p.t*(1+p.x),(1-p.q)*p.t),(p.t,0),(0,-p.t)⟩

theorem pigment :
    p.dye.q.fst = p.q ∧ p.dye.q.snd = 0 ∧
    p.dye.m.fst = 1-p.t*(1+p.x) ∧ p.dye.m.snd = (1-p.q)*p.t ∧
    p.dye.t.fst = p.t ∧ p.dye.t.snd = 0 ∧
    p.dye.r.fst = 0 ∧ p.dye.r.snd = -p.t :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def scan (P : (DualNumber R)[X]) : Wire R :=
  ⟨p.x*(p.dye.A P).fst,(p.dye.B P).fst,p.x^2*(p.dye.B P).snd⟩

def scale (k : R) (f : Record R) : Record R :=
  ⟨k*f.a,k*f.b,k*f.d,k*f.s,k*f.r⟩

def Shows (P : (DualNumber R)[X]) (f : Record R) : Prop :=
  p.x*(p.dye.A P).fst = f.a ∧ (p.dye.B P).fst = f.b ∧
  (p.dye.M P).fst = (1-p.q)*f.d ∧ p.x^2*(p.dye.B P).snd = f.s ∧
  p.x^2*(p.dye.M P).snd = (1-p.q)*f.r

variable {p} {P Q : (DualNumber R)[X]} {f : Record R}

lemma Shows.out (h : p.Shows P f) : p.scan P = f.out := by
  simp only [scan,Record.out,h.1,h.2.1,h.2.2.2.1]

lemma wire_one (p : Lens R) (e : p.dye.M Q = 0) :
    p.Shows (X*Q) (p.summarize (p.row 0) (pack (p.scan Q))) := by
  have h := p.dye.shift Q
  rw [p.single_wire]
  simp only [Shows,scan,h.1,h.2.1,h.2.2,e,Medium.k,Medium.p]
  simp only [p.pigment,fst_add,snd_add,fst_sub,snd_sub,fst_mul,DualNumber.snd_mul,
    fst_zero,snd_zero,fst_one,snd_one]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem Shows.append (h : p.Shows P f) (e : p.dye.M Q = 0) :
    p.Shows (P*Q) (scale p.t (p.attach f (p.scan Q))) := by
  have t := p.dye.law P Q
  obtain ⟨ha,hb,hm,hs,hr⟩ := h
  have eq : p.q-(1-p.t*(1+p.x)) = p.t*p.c := by
    unfold c
    linear_combination p.rel
  unfold Medium.product at t
  simp only [Shows,t.1,t.2.1,t.2.2,e,attach,scale,scan,← ha,← hb,← hs,Medium.k,Medium.p]
  simp only [p.pigment,fst_add,snd_add,fst_sub,snd_sub,fst_mul,DualNumber.snd_mul,
    fst_zero,snd_zero,fst_one,snd_one]
  simp only [hm,eq,sub_zero,zero_add,add_zero,zero_mul,mul_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -p.x*f.d*(p.dye.A Q).fst*p.rel
  · linear_combination -f.d*(p.dye.B Q).fst*p.rel
  · ring
  · linear_combination (p.dye.B Q).fst*hr -
      (p.x^2*f.d*(p.dye.B Q).snd + f.r*(p.dye.B Q).fst)*p.rel
  · ring

end Lens
end LeafSplit
end

/- CollectWires -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

variable (p : Lens R) {k i j : ℕ}
variable {P Q : (DualNumber R)[X]} {U V : Pack R}

/-- The root still awaits a parent edge. Its current number of children is i. -/
def tally (i : ℕ) (U : Pack R) : Record R :=
  scale (p.t^(i-1)) (p.summarize (p.row (i-1)) U)

def atRoot (i : ℕ) (U : Pack R) (P : (DualNumber R)[X]) : Prop :=
  match i with
  | 0 => U = empty ∧ P = X
  | _+1 => p.Shows P (p.tally i U)

def output (i : ℕ) (U : Pack R) : Wire R :=
  match i with
  | 0 => ⟨p.x,1,0⟩
  | _+1 => (p.tally i U).out

lemma attach_scale (z : R) (f : Record R) (u : Wire R) :
    p.attach (scale z f) u = scale z (p.attach f u) := by
  simp only [attach,scale]
  congr 1 <;> ring

lemma empty_combine (v : Pack R) : combine empty v = v := by
  simp [combine,empty]

lemma scale_one (f : Record R) : scale 1 f = f := by simp [scale]

lemma tally_next (i : ℕ) (U : Pack R) (u : Wire R) :
    scale p.t (p.attach (p.tally (i+1) U) u) =
      p.tally (i+2) (combine U (pack u)) := by
  simp only [tally,Nat.add_sub_cancel,p.attach_scale,p.step_pack,
    show i+2-1 = i+1 by omega]
  rw [row,pow_succ']
  simp only [scale]
  congr 1 <;> ring

variable {p}

theorem atRoot.extend (h : p.atRoot i U P) (g : p.dye.M Q = 0) :
    p.atRoot (i+1) (combine U (pack (p.scan Q))) (P*Q) := by
  cases i with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simpa only [atRoot,tally,Nat.add_sub_cancel,pow_zero,scale_one,empty_combine] using
      p.wire_one g
  | succ i =>
    change p.Shows P (p.tally (i+1) U) at h
    have t := h.append g
    rw [tally_next] at t
    exact t

theorem atRoot.read (h : p.atRoot i U P) : p.scan P = p.output i U := by
  cases i with
  | zero =>
    obtain ⟨_,rfl⟩ := h
    simp [scan,output,p.dye.seed.2.1,p.dye.seed.2.2]
  | succ i =>
    change p.Shows P (p.tally (i+1) U) at h
    exact h.out

variable (p)
def across (u : Wire R) (k : ℕ) : Wire R := ⟨u.a,p.q^k*u.b,p.q^k*u.s⟩

theorem lengthen (ht : G.IsTree) (g : Join G {v} B v w) :
    p.scan (p.dye.relay G ({v} ∪ B) v) =
    p.across (p.scan (p.dye.relay G B w)) 1 := by
  have h := p.dye.push ht g
  simp only [scan,across,h.1,h.2,pow_one,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,p.pigment]
  congr 1
  ring

theorem along (ht : G.IsTree) (g : Span G A v B w D k) (h : p.atRoot i U (p.dye.rootP G A v)) :
    p.atRoot (i+1) (combine U (pack (p.across (p.scan (p.dye.relay G B w)) k)))
      (p.dye.rootP G D v) := by
  induction g with
  | direct e =>
    rw [p.dye.tip_add ht e]
    simpa [across] using h.extend (p.dye.zeroM _ _ _)
  | step e g ih =>
    rw [p.lengthen ht e] at ih
    simpa [across,pow_succ,mul_assoc] using ih

theorem atRoot.join {p : Lens R}
    (ht : G.IsTree) (g : Span G A v B w D k)
    (h : p.atRoot i U (p.dye.rootP G A v)) (f : p.atRoot j V (p.dye.rootP G B w)) :
    p.atRoot (i+1) (combine U (pack (p.across (p.output j V) k)))
      (p.dye.rootP G D v) := by
  have e : p.scan (p.dye.relay G B w) = p.output j V := by
    rw [← f.read]
    simp only [scan,Medium.relay,(p.dye.projection _).2.1,(p.dye.projection _).2.2]
  rw [← e]
  exact p.along ht g h

end Lens
end LeafSplit
end

/- Regular -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

variable {K : Type} [Field K]
variable (p : Lens K)
variable {i j k : ℕ} {L : Multiset ℕ} {u v₁ l m a e : K}

def normPack (b z l r : K) : Pack K := ⟨b*z,b,b*l,b*r⟩

def Event (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n)
    (i : ℕ) (z l r : K) : Prop :=
  ∃ b : K, b ≠ 0 ∧ p.atRoot i (normPack b z l r) (p.dye.rootP G A v)

def base (i : ℕ) := (p.row i).b
def fixTerm (i : ℕ) := p.pen (p.row i)
def corr (i : ℕ) := (p.row i).s / p.base i

def ratio (i : ℕ) (u : K) := (u - p.fixTerm i) / p.base i
def trace (i : ℕ) (u l : K) := (u - 1 - p.fixTerm i*l) / p.base i
def block (i : ℕ) (u l r : K) := r + p.trace i u l + p.corr i

structure Regular : Prop where
  q : p.q ≠ 0
  one : 1-p.q ≠ 0
  base : ∀ i, p.base i ≠ 0

theorem Regular.t {p : Lens K} (h : p.Regular) : p.t ≠ 0 :=
  right_ne_zero_of_mul (p.rel.symm ▸ h.one : p.h*p.t ≠ 0)

def armZ (L : Multiset ℕ) := (L.map fun i => 1 + p.x / p.q^(i-1)).prod
def armL (L : Multiset ℕ) := (L.map fun i => p.x / p.q^(i-1)).sum

lemma cable (ht : G.IsTree) (s : Stick G B w k) :
    p.scan (p.dye.relay G B w) = ⟨p.x,p.q^(k-1),0⟩ := by
  induction s with
  | one w =>
    have y := p.dye.start G w
    simp [scan,y.1,y.2]
  | @step B v w k s g ih =>
    have := s.pos
    rw [p.lengthen ht g,ih,show k+1-1=k-1+1 by omega]
    simp [across,pow_succ']

lemma pack_leg (b q z l : K) (hq : q ≠ 0) :
    combine (normPack b z l 0) (pack ⟨p.x,q,0⟩) =
      normPack (b*q) ((1+p.x/q)*z) (p.x/q+l) 0 := by
  simp only [combine,normPack,pack]
  congr 1 <;> field_simp <;> ring

theorem spider {p : Lens K} (h : p.Regular) (ht : G.IsTree) (s : Spider G v A L) :
    p.Event G A v L.card (p.armZ L) (p.armL L) 0 := by
  induction s with
  | one =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [p.dye.root_start]
    simp [armZ,armL,atRoot,normPack,empty]
  | @add A B w L k s l g ih =>
    obtain ⟨b,hb,e⟩ := ih
    have hk := pow_ne_zero (k-1) h.q
    refine ⟨_,mul_ne_zero hb hk,?_⟩
    have q := e.extend (p.dye.zeroM G B w)
    rw [← p.dye.tip_add ht g,p.cable ht l,p.pack_leg _ _ _ _ hk] at q
    simpa [armZ,armL] using q

end Lens
end LeafSplit
end

/- Close -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

variable {K : Type} [Field K]
variable {p : Lens K} {i j k : ℕ} {u z l m a e : K}

def incWire (b w y : K) : Wire K := ⟨b*w,b,b*y⟩

lemma branch_pack (b z l r c w y : K) :
    combine (normPack b z l r) (pack (incWire c w y)) =
      normPack (b*c) (z*(1+w)) (l+w) (r+y) := by
  simp only [combine,pack,incWire,normPack]
  congr 1 <;> ring

lemma send (h : p.Regular) (j k : ℕ) (b z m e : K) :
    p.across (p.output (j+1) (normPack b z m e)) k =
      incWire (p.q^k*p.t^j*b*p.base j) (p.ratio j z / p.q^k) (p.block j z m e) := by
  have hq := h.q
  have hd : (p.row j).b ≠ 0 := h.base j
  simp only [output,tally,Nat.add_sub_cancel,scale,summarize,normPack,Record.out,across,
    incWire,block,ratio,trace,fixTerm,corr,base]
  congr 1 <;> field_simp
  ring

theorem Event.grow (h : p.Regular) (ht : G.IsTree) (s : Span G A v B w D k)
    (f : p.Event G A v i u l a) (g : p.Event G B w (j+1) z m e) :
    p.Event G D v (i+1) (u*(1+p.ratio j z/p.q^k)) (l+p.ratio j z/p.q^k)
      (a+p.block j z m e) := by
  obtain ⟨b,hb,x⟩ := f
  obtain ⟨d,hd,y⟩ := g
  have t := x.join ht s y
  rw [send h,branch_pack] at t
  exact ⟨_,mul_ne_zero hb (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.q) (pow_ne_zero _ h.t)) hd) (h.base j)),t⟩

lemma finish (h : p.Regular) (j : ℕ) (b z m e : K) :
    (p.tally (j+2) (normPack b z m e)).d = p.t^(j+1)*(p.base j*b) ∧
    (p.tally (j+2) (normPack b z m e)).r =
      (p.tally (j+2) (normPack b z m e)).d * p.block j z m e := by
  have hd : (p.row j).b ≠ 0 := h.base j
  simp only [tally,show j+2-1 = j+1 by omega,scale,summarize,normPack,row,
    pen_next,block,trace,fixTerm,corr,base]
  refine ⟨rfl,?_⟩
  simp only [nextRow]
  field_simp
  ring

theorem Event.close (h : p.Regular) (s : p.Event G univ v (j+2) z m e) :
    let M := p.dye.M (p.dye.rootP G univ v)
    M.fst ≠ 0 ∧ p.x^2*M.snd = M.fst*p.block j z m e := by
  obtain ⟨b,hb,c⟩ := s
  change p.Shows _ (p.tally (j+2) (normPack b z m e)) at c
  have t := finish h j b z m e
  dsimp only
  rw [c.2.2.1,c.2.2.2.2,t.2,t.1,mul_assoc]
  exact ⟨mul_ne_zero h.one
    (mul_ne_zero (pow_ne_zero _ h.t) (mul_ne_zero (h.base j) hb)),by ring⟩

theorem blocks (h : p.Regular) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ s, countS G s = countS H s)
    (f : p.Event G univ v (i+2) u l a) (g : p.Event H univ w (j+2) z m e) :
    p.block i u l a = p.block j z m e := by
  have t := p.dye.agrees ht hu hs v w
  obtain ⟨ha,a⟩ := f.close h
  have b := (g.close h).2
  rw [← t] at b
  exact mul_left_cancel₀ ha (a.symm.trans b)

end Lens
end LeafSplit
end

/- Shape -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

/-- A tree assembled from stars of paths by adding one stem at a time. -/
inductive Shape
  | fan (L : Multiset ℕ)
  | link (a b : Shape) (k : ℕ)

def Shape.width : Shape → ℕ
  | fan L => L.card
  | link a _ _ => a.width+1

/-- All non-root branching weights including those from former root vertices. -/
def Shape.inner : Shape → Multiset ℕ
  | fan _ => 0
  | link a b _ => (b.width-1) ::ₘ (a.inner + b.inner)

def Shape.weights (a : Shape) : Multiset ℕ := (a.width-2) ::ₘ a.inner

inductive Draw (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Fin n → Shape → Prop
  | fan {A v L} (p : Spider G v A L) : Draw G A v (.fan L)
  | link {A B D v w a b k} (f : Draw G A v a) (g : Draw G B w b)
      (r : 2 ≤ b.width) (s : Span G A v B w D k) : Draw G D v (.link a b k)

variable {K : Type} [Field K] (p : Lens K)

structure Signal (K : Type) where
  z : K
  l : K
  r : K

def fuse (u v : Signal K) (i k : ℕ) : Signal K :=
  let y := p.ratio i v.z / p.q^k
  ⟨u.z*(1+y),u.l+y,u.r+(v.r+p.trace i v.z v.l)⟩

def process : Shape → Signal K
  | .fan L => ⟨p.armZ L,p.armL L,0⟩
  | .link a b k => p.fuse (process a) (process b) (b.width-1) k

def bias (s : Multiset ℕ) := (s.map p.corr).sum

def total (a : Shape) :=
  let r := p.process a
  r.r+p.trace (a.width-2) r.z r.l

variable {a b : Shape} {p}

lemma readings (h : p.Regular) (ht : G.IsTree) (f : Draw G A v a) :
    p.Event G A v a.width (p.process a).z (p.process a).l ((p.process a).r + p.bias a.inner) := by
  induction f with
  | fan t =>
    simpa [process,Shape.width,Shape.inner,bias] using spider h ht t
  | @link A B D v w a b k f g h₂ s ih ig =>
    rw [show b.width=b.width-1+1 by omega] at ig
    have z := Event.grow h ht s ih ig
    simp only [process,Shape.width,fuse,Shape.inner,bias,Multiset.map_cons,Multiset.map_add,
      Multiset.sum_cons,Multiset.sum_add]
    unfold block at z
    unfold bias at z
    convert z using 1
    ring

lemma whole (h : p.Regular) (ht : G.IsTree) (f : Draw G univ v a)
    (r : 2 ≤ a.width) :
    p.Event G univ v (a.width-2+2) (p.process a).z (p.process a).l
      ((p.process a).r+p.bias a.inner) := by
  rw [Nat.sub_add_cancel r]
  exact readings h ht f

lemma norm_block (p : Lens K) (a : Shape) :
    p.block (a.width-2) (p.process a).z (p.process a).l ((p.process a).r+p.bias a.inner) =
      p.total a + p.bias a.weights := by
  simp only [block,bias,Shape.weights,Multiset.map_cons,Multiset.sum_cons,total]
  ring

/-- The first variation of the scalar readout gives a connected-subtree invariant
for any matched pair of degree multisets. -/
theorem invariant (h : p.Regular) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ m, countS G m = countS H m)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (u : 2 ≤ a.width) (t : 2 ≤ b.width) (e : a.weights = b.weights) :
    p.total a = p.total b := by
  have z := blocks h ht hu hs (whole h ht f u) (whole h hu g t)
  rw [norm_block,norm_block,e] at z
  exact add_right_cancel z

end Lens
end LeafSplit
end

/- Spec -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

abbrev SeriesField (K : Type) [Field K] := FractionRing K⟦X⟧
abbrev up : K⟦X⟧ →+* SeriesField K := algebraMap _ _

/-- Evaluation at the center on the regular elements of the series field. -/
def Spec (x : SeriesField K) (y : K) :=
  ∃ P : K⟦X⟧, up P = x ∧ constantCoeff P = y

namespace Spec

variable {x y : SeriesField K} {a b : K}

lemma inject : Function.Injective (up (K := K)) := IsFractionRing.injective _ _

lemma unique (hx : Spec x a) (hy : Spec x b) : a = b := by
  obtain ⟨P,rfl,rfl⟩ := hx
  obtain ⟨Q,hq,rfl⟩ := hy
  rw [inject hq]

lemma zero : Spec (0 : SeriesField K) 0 := ⟨0,map_zero _,map_zero _⟩
lemma one : Spec (1 : SeriesField K) 1 := ⟨1,map_one _,map_one _⟩
lemma scalar (a : K) : Spec (up (C a)) a := ⟨_,rfl,constantCoeff_C _⟩

lemma ne (h : Spec x a) (ha : a ≠ 0) : x ≠ 0 := fun q => ha ((q ▸ h : Spec 0 a).unique zero)

lemma add (h : Spec x a) (g : Spec y b) : Spec (x+y) (a+b) := by
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨Q,rfl,rfl⟩ := g
  exact ⟨P+Q,map_add _ _ _,map_add _ _ _⟩

lemma sub (h : Spec x a) (g : Spec y b) : Spec (x-y) (a-b) := by
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨Q,rfl,rfl⟩ := g
  exact ⟨P-Q,map_sub _ _ _,map_sub _ _ _⟩

lemma mul (h : Spec x a) (g : Spec y b) : Spec (x*y) (a*b) := by
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨Q,rfl,rfl⟩ := g
  exact ⟨P*Q,map_mul _ _ _,map_mul _ _ _⟩

lemma pow (h : Spec x a) (n : ℕ) : Spec (x^n) (a^n) := by
  obtain ⟨P,rfl,rfl⟩ := h
  exact ⟨P^n,map_pow _ _ _,map_pow _ _ _⟩

lemma inv (h : Spec x a) (ha : a ≠ 0) : Spec x⁻¹ a⁻¹ := by
  obtain ⟨P,rfl,rfl⟩ := h
  refine ⟨P⁻¹,?_,constantCoeff_inv _⟩
  exact eq_inv_of_mul_eq_one_left
    (by rw [← map_mul,PowerSeries.inv_mul_cancel _ ha,map_one])

lemma div (h : Spec x a) (g : Spec y b) (hb : b ≠ 0) : Spec (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hb)

end Spec
end Lens
end LeafSplit
end

/- Center -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

def center (x h : K) : Lens K := ⟨x,1,h,0,by ring⟩

def reach (x h : K) : Lens (SeriesField K) :=
  ⟨up (C x),1-up (C h)*up X,up (C h),up X,by ring⟩

namespace Center

variable {x h : K}
lemma q : Spec (reach x h).q (1:K) := by
  have s : Spec (up (X : K⟦X⟧)) 0 := ⟨X,rfl,constantCoeff_X⟩
  simpa only [reach,mul_zero,sub_zero] using Spec.one.sub ((Spec.scalar h).mul s)

lemma pair (i : ℕ) :
    Spec ((reach x h).base i) ((center x h).base i) ∧
    Spec ((reach x h).fixTerm i) ((center x h).fixTerm i) := by
  induction i with
  | zero =>
    rw [fixTerm,fixTerm,pen_zero,pen_zero]
    exact ⟨q (x := x),Spec.one⟩
  | succ i ih =>
    have e (a : Type) [Field a] (p : Lens a) :
        p.fixTerm (i+1) = p.fixTerm i+p.x*p.base i ∧
        p.base (i+1) = p.fixTerm (i+1)-p.h*p.base i := by
      constructor
      · exact p.pen_next _
      · simp only [base,fixTerm,row,pen,nextRow]
        ring
    have j := ih.2.add ((Spec.scalar x).mul ih.1)
    rw [(e _ (reach x h)).2,(e _ (center x h)).2,
      (e _ (reach x h)).1,(e _ (center x h)).1]
    exact ⟨j.sub ((Spec.scalar h).mul ih.1),j⟩

def Stable (x h : K) := ∀ j, (center x h).base j ≠ 0

lemma Stable.good (s : Stable x h) (hh : h ≠ 0) : (reach x h).Regular := by
  refine ⟨q.ne one_ne_zero,?_,fun j => (pair j).1.ne (s j)⟩
  change 1-(1-up (C h)*up X) ≠ 0
  rw [sub_sub_cancel]
  apply mul_ne_zero ((Spec.scalar h).ne hh)
  rw [← map_zero (up (K := K))]
  exact Spec.inject.ne X_ne_zero

end Center
end Lens
end LeafSplit
end
