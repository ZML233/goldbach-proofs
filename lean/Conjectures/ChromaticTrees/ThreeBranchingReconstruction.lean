import Mathlib
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Reconstruct

/-
  Reconstruction from the ordinary CSF in the three-branch case.
  We use ForestSignature and the TwigTree decomposition of the public
  goldbach-proofs library (Apache-2.0).  The additional statistic marks
  a component and a distinct isolated vertex in a spanning subforest.
-/
noncomputable section
namespace ThreeBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical Polynomial
variable {n m : ℕ} {G H : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}
variable {L M N P Q R : Multiset ℕ}


variable {S : Edges n}

def piece (G : SimpleGraph (Fin n)) (S : Edges n) (A : Finset (Fin n)) :=
  full G A ∧ internal G A ⊆ S ∧ S ⊆ internal G A ∪ internal G (univ \ A)

theorem piece_iff (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) :
    piece G S A ↔ ∃ i, block (spanG S) i = A := by
  let F := spanG S
  have hf : F.IsAcyclic := ht.2.anti (sub_edges hs).2
  have e : @SimpleGraph.edgeFinset _ F (@SimpleGraph.fintypeEdgeSet _ F _ (fun v w => Classical.propDecidable _)) = S := by
    refine Eq.trans ?_ (sub_edges hs).1
    congr 1
    exact Subsingleton.elim _ _
  have h0 : internal F A ⊆ internal G A :=
    fun t h => mem_filter.mpr ⟨hs (e ▸ (mem_filter.mp h).1 : t ∈ S),(mem_filter.mp h).2⟩
  constructor
  · rintro ⟨ha,hb,hc⟩
    have eq : internal F A = internal G A := Subset.antisymm h0
      (fun t h => mem_filter.mpr ⟨by rw [e]; exact hb h,(mem_filter.mp h).2⟩)
    have hh : full F A := by unfold full; rw [eq]; exact ha
    obtain ⟨v,hv⟩ := ha.nonempty
    have ht' := tree_of_full hf hh
    let i := F.connectedComponentMk v
    have h1 : A ⊆ block F i := by
      intro w hw
      have h2 := ht'.connected.preconnected ⟨w,hw⟩ ⟨v,hv⟩
      exact mem_block.mpr (ConnectedComponent.sound (h2.map (Embedding.induce _).toHom))
    refine ⟨i,?_⟩
    by_contra hn
    obtain ⟨w,_,ho⟩ := hh.next (full_block hf i) hf h1 (Ne.symm hn)
    obtain ⟨hwn,htw⟩ := out_in.mp ho
    obtain ⟨u,hu,he⟩ := near_pos.mp htw
    have ht : s(w,u) ∈ S := he.1
    rcases mem_union.mp (hc ht) with h|h
    · exact hwn (in_pair.mp h).2.1
    · exact (mem_sdiff.mp (in_pair.mp h).2.2).2 hu
  rintro ⟨i,hi⟩
  subst A
  have h1 := full_block hf i
  have h2 := forest_bound ht.2 h1.nonempty
  have he := eq_of_subset_of_card_le h0 (Nat.le_of_succ_le_succ (h2.trans h1.ge))
  refine ⟨by rw [full,← he]; exact h1,?_,?_⟩
  · rw [← he]
    exact (filter_subset _ _).trans e.le
  intro t
  induction t using Sym2.inductionOn with
  | _ v w =>
    intro h
    have a : F.Adj v w := ⟨h,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hs h))⟩
    have b : G.Adj v w := mem_edgeFinset.mp (hs h)
    have u := ConnectedComponent.sound a.reachable
    simp only [mem_union,in_pair,mem_sdiff,mem_univ,mem_block]
    change (G.Adj v w ∧ F.connectedComponentMk v = i ∧ F.connectedComponentMk w = i) ∨
      G.Adj v w ∧ (True ∧ F.connectedComponentMk v ≠ i) ∧ True ∧ F.connectedComponentMk w ≠ i
    rw [u]
    tauto

theorem pieces (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) (k : ℕ) :
    (shape S).count k = (univ.filter fun A => A.card = k ∧ piece G S A).card := by
  rw [shape,Multiset.count_map,← Finset.filter_val,← Finset.card_def]
  apply card_bij (fun i _ => block (spanG S) i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.symm,
      (piece_iff ht hs).mpr ⟨i,rfl⟩⟩
  · intro i _ j _ hij
    obtain ⟨x,hx⟩ := surMk (spanG S) i
    have hv := mem_block.mpr hx
    rw [hij] at hv
    exact hx.symm.trans (mem_block.mp hv)
  intro A hA
  obtain ⟨_,he,hp⟩ := mem_filter.mp hA
  obtain ⟨i,rfl⟩ := (piece_iff ht hs).mp hp
  exact ⟨i,mem_filter.mpr ⟨by simp,he.symm⟩,rfl⟩

theorem pointPiece (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) :
    (shape S).count 1 = (univ.filter fun v => piece G S {v}).card := by
  rw [pieces ht hs]
  symm
  apply card_bij (fun v _ => {v})
  · exact fun _ hv => mem_filter.mpr ⟨mem_univ _,card_singleton _,(mem_filter.mp hv).2⟩
  · intro v _ w _ h
    simpa using h
  intro A hA
  obtain ⟨_,h,hp⟩ := mem_filter.mp hA
  obtain ⟨v,rfl⟩ := card_eq_one.mp h
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

theorem point_other (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) (ha : piece G S A) :
    ((univ \ A).filter fun v => piece G S {v}).card =
      (shape S).count 1 - if A.card = 1 then 1 else 0 := by
  rw [pointPiece ht hs]
  by_cases he : A.card = 1
  · obtain ⟨u,rfl⟩ := card_eq_one.mp he
    rw [ite_eq_left he,sdiff_singleton_eq_erase,filter_erase,card_erase_of_mem (show u ∈ univ.filter (fun v => piece G S {v}) from
      mem_filter.mpr ⟨mem_univ _,ha⟩)]
  rw [ite_eq_right he,Nat.sub_zero]
  congr 1
  ext v
  rw [mem_filter,mem_filter,mem_sdiff]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hv => he ?_⟩,h.2⟩⟩
  obtain ⟨i,hi⟩ := (piece_iff ht hs).mp ha
  obtain ⟨j,hj⟩ := (piece_iff ht hs).mp h.2
  have eq := (mem_block.mp (hi.symm ▸ hv : v ∈ block (spanG S) i)).symm.trans
    (mem_block.mp (show v ∈ block (spanG S) j by rw [hj];simp))
  rw [← hi,eq,hj,card_singleton]


theorem joint_iff (hv : v ∉ A) :
    piece G S A ∧ piece G S {v} ↔ full G A ∧ internal G A ⊆ S ∧
      S ⊆ internal G A ∪ internal G ((univ \ A).erase v) := by
  have h0 : internal G {v} = ∅ := by
    have h := single G v
    rw [full,card_singleton] at h
    exact card_eq_zero.mp (by omega)
  simp only [piece,h0,empty_subset,empty_union,single,true_and]
  have h : (S ⊆ internal G A ∪ internal G (univ \ A) ∧
      S ⊆ internal G (univ \ {v})) ↔ S ⊆ internal G A ∪ internal G ((univ \ A).erase v) := by
    rw [← subset_inter_iff]
    have he : (internal G A ∪ internal G (univ \ A)) ∩ internal G (univ \ {v}) =
        internal G A ∪ internal G ((univ \ A).erase v) := by
      ext t
      induction t using Sym2.inductionOn with
      | _ x y =>
        simp only [in_pair,mem_inter,mem_union,mem_sdiff,mem_erase,mem_singleton,mem_univ]
        grind
    rw [he]
  rw [← h]
  tauto

def chance (n : ℕ) (S : Edges n) : Bi := (1-Yv)^S.card * Yv^(n-1-S.card)

theorem sum_chance (ht : G.IsTree) (hv : v ∉ A) (ha : full G A) :
    (∑ S ∈ G.edgeFinset.powerset, if piece G S A ∧ piece G S {v} then chance n S else 0) =
      (1-Yv)^(A.card-1) * Yv^cut G univ A * Yv^(near G (univ \ A) v).card := by
  let B := (univ \ A).erase v
  let E := internal G A
  let F := internal G B
  have hd : Disjoint E F := int_dis _ (disjoint_sdiff_self_right.mono_right (erase_subset _ _))
  have hsub : E ∪ F ⊆ G.edgeFinset := union_subset (filter_subset _ _) (filter_subset _ _)
  have hE : E.card = A.card - 1 := by rw [← show E.card + 1 = A.card from ha];omega
  have hv' : v ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hv⟩
  have ce : n-1 = E.card + F.card + cut G univ A + (near G (univ \ A) v).card := by
    have h1 := separated G (subset_univ A)
    have h2 := internal_erase G hv'
    have h3 := full_all ht
    rw [full,card_univ,Fintype.card_fin] at h3
    unfold cut E F B
    omega
  rw [← sum_filter]
  symm
  calc
    _ = (1-Yv)^E.card * Yv^cut G univ A * Yv^(near G (univ \ A) v).card *
        ∑ T ∈ F.powerset, (1-Yv)^T.card * Yv^(F.card-T.card) := by
        rw [sum_pow_mul_eq_add_pow,sub_add_cancel,one_pow,mul_one,hE]
    _ = _ := by
      rw [mul_sum]
      have h0 (T : Edges n) (hT : T ∈ F.powerset) : (E ∪ T) \ E = T := by
        ext e
        simp only [mem_sdiff,mem_union]
        have h := Finset.disjoint_right.mp hd
        exact ⟨fun g => g.1.resolve_left g.2,fun g => ⟨Or.inr g,h (mem_powerset.mp hT g)⟩⟩
      apply sum_bij (fun T _ => E ∪ T)
      · intro T hT
        have h := union_subset_union (Subset.refl E) (mem_powerset.mp hT)
        exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans hsub),(joint_iff hv).mpr ⟨ha,subset_union_left,h⟩⟩
      · intro T hT V hV eq
        rw [← h0 T hT,eq,h0 V hV]
      · intro S hS
        obtain ⟨_,h1,h2⟩ := (joint_iff hv).mp (mem_filter.mp hS).2
        refine ⟨S \ E,mem_powerset.mpr ?_,union_sdiff_of_subset h1⟩
        intro e he
        exact (mem_union.mp (h2 (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
      intro T hT
      have hh := mem_powerset.mp hT
      have hc := card_le_card hh
      rw [chance,card_union_of_disjoint (hd.mono_right hh),ce,
        show E.card + F.card + cut G univ A + (near G (univ \ A) v).card - (E.card + T.card) =
          cut G univ A + (near G (univ \ A) v).card + (F.card-T.card) by omega,
        pow_add,pow_add,pow_add]
      ring


def mass (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∑ v ∈ A, Yv ^ (near G A v).card

def marked (G : SimpleGraph (Fin n)) :=
  ∑ A : Finset (Fin n), if full G A then
    Xv ^ A.card * Yv ^ cut G univ A * mass G (univ \ A) else 0

def markedAt (G : SimpleGraph (Fin n)) (k : ℕ) :=
  ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = k ∧ full G A),
    Yv ^ cut G univ A * mass G (univ \ A)

def pairWeight (n k : ℕ) (μ : Multiset ℕ) : Bi :=
  ↑(μ.count k) * ↑(μ.count 1 - if k = 1 then 1 else 0) *
    ((1-Yv)^(n-μ.card) * Yv^(n-1-(n-μ.card)))

theorem pairs_sum (ht : G.IsTree) (hs : S ⊆ G.edgeFinset) (k : ℕ) :
    pairWeight n k (shape S) =
    ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = k ∧ full G A),
      ∑ v ∈ univ \ A, if piece G S A ∧ piece G S {v} then chance n S else 0 := by
  have h := rankS ht.2 hs
  rw [pairWeight,pieces ht hs k,show n - (shape S).card = S.card by omega]
  change _ * _ * chance n S = _
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases ha : A.card = k ∧ piece G S A
  · rw [ite_eq_left ha,ite_eq_left (And.intro ha.1 ha.2.1)]
    simp only [ha.2,true_and,← sum_filter,sum_const,nsmul_eq_mul,point_other ht hs ha.2,ha.1]
  rw [ite_eq_right ha]
  split
  next he => simp [show ¬ piece G S A from fun hp => ha ⟨he.1,hp⟩]
  rfl

theorem count_marked (ht : G.IsTree) (k : ℕ) :
    (∑ S ∈ G.edgeFinset.powerset, pairWeight n k (shape S)) =
    (1-Yv)^(k-1) * markedAt G k := by
  rw [sum_congr rfl (fun S h => pairs_sum ht (mem_powerset.mp h) k),sum_comm,markedAt,mul_sum]
  apply sum_congr rfl
  intro A hA
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hA
  rw [sum_comm,← h1,← mul_assoc,mass,mul_sum]
  exact sum_congr rfl fun v hv => sum_chance ht (mem_sdiff.mp hv).2 h2

theorem expand_marked (G : SimpleGraph (Fin n)) :
    marked G = ∑ k ∈ range (n+1), Xv^k * markedAt G k := by
  have hu (A : Finset (Fin n)) (_ : A ∈ univ) : A.card ∈ range (n+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le (by simpa using card_le_univ A)
  rw [marked,← sum_fiberwise_of_maps_to hu]
  refine sum_congr rfl fun k _ => ?_
  rw [markedAt,← filter_filter,mul_sum]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun A ha => ?_
  rw [(mem_filter.mp ha).2,mul_assoc]

theorem mark_eq (ht : G.IsTree) (hh : H.IsTree) (he : ∀ μ, countS G μ = countS H μ) :
    marked G = marked H := by
  have hn : 1-Yv ≠ 0 :=
    fun h => (one_ne_zero : (1:Uni) ≠ 0) (by simpa [Yv] using congrArg (eval (0:Uni)) h)
  rw [expand_marked,expand_marked]
  refine sum_congr rfl fun k _ => congrArg (Xv^k * ·) ?_
  apply mul_left_cancel₀ (pow_ne_zero (k-1) hn)
  rw [← count_marked ht,← count_marked hh]
  exact sums (f := shape) (g := shape) he (pairWeight n k)


theorem mass_split (hd : Disjoint A B) (hs : ∀ v ∈ A, ∀ w ∈ B, ¬ G.Adj v w) :
    mass G (A ∪ B) = mass G A + mass G B := by
  have aux {P Q : Finset (Fin n)} (h : ∀ v ∈ P, ∀ w ∈ Q, ¬ G.Adj v w) (v) (hv : v ∈ P) :
      near G (P ∪ Q) v = near G P v := by
    ext w
    rw [mem_near,mem_near,mem_union]
    exact ⟨fun b => ⟨b.1.resolve_right (fun hw => h v hv w hw b.2),b.2⟩,
      fun b => ⟨Or.inl b.1,b.2⟩⟩
  rw [mass,sum_union hd]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl (fun v hv => by rw [aux hs v hv])
  rw [union_comm]
  have ht (w) (hw : w ∈ B) (v) (hv : v ∈ A) : ¬ G.Adj w v := fun h => hs v hv w hw h.symm
  exact sum_congr rfl (fun w hw => by rw [aux ht w hw])

def rootedMark (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  ∑ C ∈ A.powerset, front Xv Yv G A x C * mass G (A \ C)

def armVal (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  Yv + st Xv Yv G A x

def armMark (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  Yv * mass G A + rootedMark G A x

theorem mark_join (ht : G.IsTree) (h : Join G A B x y) :
    rootedMark G (A ∪ B) x =
    rootedMark G A x * armVal G B y + st Xv Yv G A x * armMark G B y := by
  have part (C) (hc : C ∈ A.powerset) (D) (hd : D ∈ B.powerset) :
      front Xv Yv G (A ∪ B) x (C ∪ D) * mass G ((A ∪ B) \ (C ∪ D)) =
      front Xv Yv G A x C * mass G (A \ C) *
        ((if D = ∅ then Yv else 0) + front Xv Yv G B y D) +
      front Xv Yv G A x C *
        ((if D = ∅ then Yv * mass G B else 0) + front Xv Yv G B y D * mass G (B \ D)) := by
    rw [h.fronts Xv Yv ht (mem_powerset.mp hc) (mem_powerset.mp hd)]
    by_cases hx : x ∈ C
    · rw [diff_split h.dj (mem_powerset.mp hc) (mem_powerset.mp hd),
        mass_split (h.dj.mono (sdiff_subset (t:=C)) (sdiff_subset (t:=D))) (by
          intro v hv w hw a
          have eq := ((h.cross ht (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1).mp a).1
          exact (mem_sdiff.mp hv).2 (eq.symm ▸ hx))]
      split
      · subst D
        rw [sdiff_empty]
        ring
      ring
    simp [front,hx]
  rw [rootedMark,subsets h.dj]
  unfold armVal armMark rootedMark st
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro C hc
  rw [sum_congr rfl (part C hc),sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib]
  simp

@[simp] theorem rootedMark_one (G : SimpleGraph (Fin n)) (x : Fin n) :
    rootedMark G {x} x = 0 := by
  rw [rootedMark,show ({x} : Finset (Fin n)) = insert x ∅ from rfl,sum_powerset_insert (notMem_empty x)]
  simp [front,mass]


theorem degree_count (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    cut G univ C + 2 * (internal G C).card = ∑ v ∈ C, G.degree v := by
  induction C using Finset.induction_on with
  | empty => simp [cut,empty_edges]
  | @insert v C hv ih =>
    have e0 : G.degree v = (near G C v).card + (near G (univ \ C) v).card := by
      rw [← near_all_size,← card_union_of_disjoint
        (show Disjoint (near G C v) (near G (univ \ C) v) from
          disjoint_sdiff_self_right.mono (filter_subset _ _) (filter_subset _ _)),
        ← near_union,union_sdiff_of_subset (subset_univ C)]
    have e1 := internal_erase G (show v ∈ univ \ C from mem_sdiff.mpr ⟨mem_univ _,hv⟩)
    have e2 := separated G (subset_univ C)
    have e3 := separated G (subset_univ (insert v C))
    unfold cut at *
    rw [sdiff_insert,internal_add G hv] at e3 ⊢
    rw [sum_insert hv]
    omega

def extra (G : SimpleGraph (Fin n)) := ∑ w, (G.degree w - 2)

theorem mark_bound (hc : full G C) (hv : v ∈ univ \ C)
    (hw : w ∈ hubs G) (hn : w ∉ insert v C) :
    cut G univ C + (near G (univ \ C) v).card < extra G + 4 := by
  have h1 := degree_count G C
  have h2 : (∑ z ∈ C, G.degree z) ≤ ∑ z ∈ C, (2 + (G.degree z - 2)) :=
    sum_le_sum fun z _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h2
  have h3 : (∑ z ∈ insert w (insert v C), (G.degree z - 2)) ≤ extra G :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert hn,sum_insert (mem_sdiff.mp hv).2] at h3
  have h4 : (near G (univ \ C) v).card ≤ G.degree v := by
    rw [← near_all_size]
    exact card_le_card (near_mono _ _ (subset_univ _))
  rw [is_hub] at hw
  unfold full at hc
  omega

theorem marked_root (hs : ∀ A, full G A → y ∉ A → ∀ v ∈ univ \ A,
    ∃ w ∈ hubs G, w ∉ insert v A) :
    (marked G).coeff (extra G+4) = (rootedMark G univ y).coeff (extra G+4) := by
  rw [marked,rootedMark,powerset_univ,finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro A _
  by_cases ha : full G A
  · by_cases hy : y ∈ A
    · simp [front,ha,hy]
    simp only [front,ha,hy,true_and,ite_true,ite_false,zero_mul,coeff_zero]
    rw [mass,mul_sum,finsetSum_coeff]
    apply sum_eq_zero
    intro v hv
    obtain ⟨w,hw,hn⟩ := hs A ha hy v hv
    rw [mul_assoc,← pow_add]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [show Xv^A.card = Polynomial.C (u^A.card) by simp [Xv],natDegree_C,zero_add,
      show Yv = Polynomial.X from rfl,natDegree_X_pow]
    exact mark_bound ha hv hw hn
  simp [front,ha]

section

def Peak (f : Bi) (k : ℕ) (a : Uni) := f.natDegree ≤ k ∧ f.coeff k = a
variable {f g i j : Bi} {a b c d : Uni}

theorem Peak.mul (h : Peak f k a) (e : Peak g l b) : Peak (f*g) (k+l) (a*b) :=
  ⟨natDegree_mul_le.trans (add_le_add h.1 e.1),
    by rw [coeff_mul_add_eq_of_natDegree_le h.1 e.1,h.2,e.2]⟩

theorem Peak.add (h : Peak f k a) (e : Peak g k b) : Peak (f+g) k (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 e.1),by rw [coeff_add,h.2,e.2]⟩

theorem small_peak (h : f.natDegree < k) : Peak f k 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

theorem Peak.pre (h : Peak f k a) (e : g.natDegree < k) : Peak (g+f) k a := by
  simpa only [zero_add] using (small_peak e).add h

theorem Peak.post (h : Peak f k a) (e : g.natDegree < k) : Peak (f+g) k a :=
  by rw [add_comm]; exact h.pre e

theorem peak_X : Peak Xv 0 u := ⟨by simp [Xv],by simp [Xv]⟩
theorem peak_Y : Peak Yv 1 1 := ⟨natDegree_X_le,coeff_X_one⟩
theorem peak_pow (k : ℕ) : Peak (Xv^k) 0 (u^k) := by
  rw [show Xv^k = Polynomial.C (u^k) by simp [Xv]]
  exact ⟨by simp,coeff_C_zero⟩
theorem peak_row (k : ℕ) : Peak (row Xv k) 0 (row u k) := by
  rw [row_xv]
  exact ⟨by simp,coeff_C_zero⟩

abbrev bouquet (L : Multiset ℕ) := fan Xv Yv L
theorem peak_fan (L : Multiset ℕ) : Peak (bouquet L) L.card (factors L) :=
  ⟨fan_deg L,fan_top L⟩

theorem bouquet_add (L M : Multiset ℕ) : bouquet (L+M) = bouquet L * bouquet M := by
  simp [bouquet,fan]
theorem factors_add (L M : Multiset ℕ) : factors (L+M) = factors L * factors M := by
  simp [factors]

def PairPeak (f g : Bi) (k : ℕ) (a b : Uni) := Peak f k a ∧ Peak g (k+2) b

theorem PairPeak.join (h : PairPeak f g k a b) (e : PairPeak i j l c d) :
    PairPeak (f*i) (g*i + f*j) (k+l) (a*c) (b*c+a*d) := by
  have h1 := h.2.mul e.1
  rw [show k+2+l = k+l+2 by omega] at h1
  have h2 := h.1.mul e.2
  rw [← add_assoc] at h2
  exact ⟨h.1.mul e.1,h1.add h2⟩

def stemPeak (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  PairPeak (st Xv Yv G A x) (rootedMark G A x)
def limbPeak (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  PairPeak (armVal G A x) (armMark G A x)

theorem join_peak (ht : G.IsTree) (h : Join G A B x y)
    (h1 : stemPeak G A x k a b) (h2 : limbPeak G B y l c d) :
    stemPeak G (A ∪ B) x (k+l) (a*c) (b*c+a*d) := by
  rw [stemPeak,h.root_sum Xv Yv ht,mark_join ht h]
  exact PairPeak.join h1 h2


theorem mass_degree (h : ∀ v ∈ A, (near G A v).card ≤ k) : (mass G A).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro v hv
  simpa only [Yv,natDegree_X_pow] using h v hv

theorem mass_unique (hx : x ∈ A) (he : (near G A x).card = k)
    (h : ∀ v ∈ A, v ≠ x → (near G A v).card < k) : Peak (mass G A) k 1 := by
  refine ⟨mass_degree (fun v hv => ?_),?_⟩
  · by_cases e : v = x
    · rw [e,he]
    exact (h v hv e).le
  rw [mass,finsetSum_coeff,sum_eq_single_of_mem x hx,he]
  · exact coeff_X_pow_self _
  intro v hv ne
  apply coeff_eq_zero_of_natDegree_lt
  rw [show Yv = Polynomial.X from rfl,natDegree_X_pow]
  exact h v hv ne

@[simp] theorem near_self (G : SimpleGraph (Fin n)) (x : Fin n) :
    (near G {x} x).card = 0 := by simp [near]

@[simp] theorem mass_one (G : SimpleGraph (Fin n)) (x : Fin n) : mass G {x} = 1 := by
  simp only [mass,sum_singleton,near_self,pow_zero]

theorem mass_join (ht : G.IsTree) (h : Join G A B x y) :
    mass G (A ∪ B) = mass G A + mass G B +
      (Yv-1)*(Yv^(near G A x).card + Yv^(near G B y).card) := by
  have half {C D : Finset (Fin n)} {v w : Fin n} (e : Join G C D v w) :
      (∑ z ∈ C, Yv^(near G (C ∪ D) z).card) =
      mass G C + (Yv-1)*Yv^(near G C v).card := by
    calc
      _ = ∑ z ∈ C, (Yv^(near G C z).card +
          if z = v then (Yv-1)*Yv^(near G C v).card else 0) := by
            refine sum_congr rfl fun z hz => ?_
            rw [e.degree ht hz]
            by_cases he : z = v
            · subst z
              simp only [ite_true,pow_succ]
              ring
            simp [he]
      _ = _ := by rw [sum_add_distrib,sum_ite_eq',ite_eq_left e.fst];rfl
  rw [mass,sum_union h.dj,half h,union_comm A B,half h.flip]
  ring

def tipDegree (l : ℕ) := if l = 1 then 0 else 1

theorem stick_degrees (ht : G.IsTree) (h : Stick G A x l) :
    (near G A x).card = tipDegree l ∧ ∀ v ∈ A, (near G A v).card ≤ 2 := by
  induction h with
  | one => simp [tipDegree]
  | @step B x y k t e ih =>
    have hk := t.pos
    constructor
    · rw [e.degree ht e.fst,near_self,ite_eq_left rfl,tipDegree,ite_eq_right (show k+1 ≠ 1 by omega)]
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain rfl := mem_singleton.mp hv
      rw [e.degree ht e.fst,near_self,ite_eq_left rfl]
      decide
    rw [e.degreeR ht hv]
    split
    next eq => rw [eq,ih.1,tipDegree];split <;> decide
    simpa using ih.2 v hv

def stickMass : ℕ → Bi
  | 0 => 0
  | 1 => 1
  | k+2 => 1 + stickMass (k+1) + (Yv-1)*(1+Yv^tipDegree (k+1))

theorem stick_mass (ht : G.IsTree) (h : Stick G A x l) : mass G A = stickMass l := by
  induction h with
  | one => simp [stickMass]
  | @step B x y k t e ih =>
    rw [mass_join ht e,mass_one,near_self,pow_zero,(stick_degrees ht t).1,ih]
    cases k with
    | zero => exact (Nat.lt_irrefl _ t.pos).elim
    | succ k => rfl

def stickTop : ℕ → Uni
  | 0 => 0
  | l+1 => (stickMass (l+1)).coeff 2 + u * stickTop l

theorem peak_stick (ht : G.IsTree) (h : Stick G A x l) :
    limbPeak G A x 1 (row u l) (stickTop l) := by
  constructor
  · rw [armVal,(stick_formula Xv Yv ht h).1,leg_lin]
    have h1 := peak_Y.mul (peak_row l)
    rw [one_mul,row_xv] at h1
    exact h1.pre (by simp)
  rw [armMark]
  have hp : Peak (Yv * mass G A) 3 ((stickMass l).coeff 2) := by
    have hm : Peak (mass G A) 2 ((stickMass l).coeff 2) :=
      ⟨mass_degree (stick_degrees ht h).2,by rw [stick_mass ht h]⟩
    simpa only [one_mul] using peak_Y.mul hm
  suffices ∀ t, l = t+1 → Peak (rootedMark G A x) 3 (u * stickTop t) by
    obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    subst l
    exact hp.add (this t rfl)
  clear hp
  induction h with
  | one =>
    intro t e
    simp [show t = 0 by omega,Peak,stickTop]
  | @step B x y k t e ih =>
    intro j he
    have hk := t.pos
    have hj : j = k := by omega
    subst j
    rw [mark_join ht e,point_st,rootedMark_one,zero_mul,zero_add]
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    subst k
    have hm : Peak (mass G B) 2 ((stickMass (r+1)).coeff 2) :=
      ⟨mass_degree (stick_degrees ht t).2,by rw [stick_mass ht t]⟩
    have hy := peak_Y.mul hm
    rw [one_mul] at hy
    exact peak_X.mul (hy.add (ih r rfl))


def moments (L : Multiset ℕ) : Bi :=
  (L.map fun i => Polynomial.C (row u i) + Polynomial.X * Polynomial.C (stickTop i)).prod

def moment1 (L : Multiset ℕ) := (moments L).coeff 1

theorem moments_zero (L : Multiset ℕ) : (moments L).coeff 0 = factors L := by
  induction L using Multiset.induction_on with
  | empty => simp [moments,factors]
  | cons i L ih =>
    unfold moments at *
    rw [Multiset.map_cons,Multiset.prod_cons,mul_coeff_zero,ih,factors_cons]
    simp

theorem moment_add (L M : Multiset ℕ) :
    moment1 (L+M) = factors L * moment1 M + moment1 L * factors M := by
  have e : moments (L+M) = moments L * moments M := by simp [moments]
  rw [moment1,e,mul_coeff_one,moments_zero,moments_zero]
  rfl

theorem moment_cons (i : ℕ) (L : Multiset ℕ) :
    moment1 (i ::ₘ L) = row u i * moment1 L + stickTop i * factors L := by
  have e : moments (i ::ₘ L) =
      (Polynomial.C (row u i) + Polynomial.X * Polynomial.C (stickTop i)) * moments L :=
    by simp [moments]
  rw [moment1,e,mul_coeff_one,moments_zero]
  simp [moment1,coeff_C]

theorem peak_spider (ht : G.IsTree) (h : Spider G x A L) :
    stemPeak G A x L.card (u*factors L) (u*moment1 L) := by
  induction h with
  | one =>
    have hz : moment1 0 = 0 := by
      unfold moment1
      apply coeff_eq_zero_of_natDegree_lt
      simp [moments]
    simp [stemPeak,PairPeak,Peak,factors,hz,Xv]
  | @add A B y L l t s e ih =>
    have p := join_peak ht e ih (peak_stick ht s)
    rw [Multiset.card_cons,factors_cons,moment_cons]
    convert p using 1 <;> ring

theorem spider_degrees (ht : G.IsTree) (h : Spider G x A L) :
    (near G A x).card = L.card ∧ ∀ v ∈ A, v ≠ x → (near G A v).card ≤ 2 := by
  induction h with
  | one => simp
  | @add A B y L l t s e ih =>
    constructor
    · rw [e.degree ht e.fst,ite_eq_left rfl,ih.1,Multiset.card_cons]
    intro v hv hn
    rcases mem_union.mp hv with hv|hv
    · rw [e.degree ht hv,ite_eq_right hn,add_zero]
      exact ih.2 v hv hn
    rw [e.degreeR ht hv]
    split
    next eq =>
      rw [eq,(stick_degrees ht s).1,tipDegree]
      split <;> decide
    exact (stick_degrees ht s).2 v hv

/-- The end spider with k additional vertices, rooted at the end facing the centre. -/
inductive Limb (G : SimpleGraph (Fin n)) (x : Fin n) (L : Multiset ℕ) :
    Finset (Fin n) → Fin n → ℕ → Prop
  | base {A : Finset (Fin n)} (s : Spider G x A L) : Limb G x L A x 0
  | step {A : Finset (Fin n)} {v w : Fin n} {k : ℕ}
      (s : Limb G x L A w k) (e : Join G {v} A v w) : Limb G x L ({v} ∪ A) v (k+1)

theorem Limb.hub (s : Limb G x L A v k) : x ∈ A := by
  induction s with
  | base t => exact t.root
  | step _ _ ih => exact mem_union_right _ ih

theorem Limb.degrees (s : Limb G x L A v k) (ht : G.IsTree) :
    (near G A x).card + (if x = v then 1 else 0) = L.card+1 ∧
    ∀ w ∈ A, w ≠ x → (near G A w).card + (if w = v then 1 else 0) ≤ 2 := by
  induction s with
  | base t =>
    exact ⟨by rw [(spider_degrees ht t).1,ite_eq_left rfl],fun w hw hn => by
      rw [ite_eq_right hn,add_zero];exact (spider_degrees ht t).2 w hw hn⟩
  | @step A v w k t e ih =>
    have hx : x ≠ v := fun h => e.nright (h ▸ t.hub)
    constructor
    · rw [e.degreeR ht t.hub,ite_eq_right hx,add_zero]
      exact ih.1
    intro z hz hn
    rcases mem_union.mp hz with hz|hz
    · obtain rfl := mem_singleton.mp hz
      rw [e.degree ht e.fst,near_self,ite_eq_left rfl]
    have h : z ≠ v := fun h => e.nright (h ▸ hz)
    rw [e.degreeR ht hz,ite_eq_right h,add_zero]
    exact ih.2 z hz hn

theorem peak_limb (ht : G.IsTree) (s : Limb G x L A v k) (hl : 2 ≤ L.card) :
    limbPeak G A v L.card (u^(k+1)*factors L) (u^(k+1)*moment1 L + row u k) := by
  induction s with
  | base t =>
    have hs := peak_spider ht t
    have h1 : (mass G _).natDegree ≤ L.card := mass_degree (A:=_) (G:=G)
      (fun v hv => by
        by_cases he : v = x
        · rw [he,(spider_degrees ht t).1]
        exact ((spider_degrees ht t).2 v hv he).trans hl)
    have h2 := (natDegree_mul_le (p:=Yv) (q:=mass G _)).trans (add_le_add peak_Y.1 h1)
    simp only [Nat.zero_add,pow_one,show row u 0 = 0 by simp [row],add_zero]
    exact ⟨hs.1.pre (peak_Y.1.trans_lt hl),hs.2.pre (h2.trans_lt (by omega))⟩
  | @step A v w k t e ih =>
    have h := t.degrees ht
    have hm := mass_unique (G:=G) (mem_union_right {v} t.hub)
      (by rw [e.degreeR ht t.hub];exact h.1 : (near G ({v} ∪ A) x).card = L.card+1)
      (fun a ha hn => by
        rcases mem_union.mp ha with ha|ha
        · obtain rfl := mem_singleton.mp ha
          rw [e.degree ht e.fst,near_self,ite_eq_left rfl]
          omega
        rw [e.degreeR ht ha]
        exact (h.2 a ha hn).trans_lt (by omega))
    have hf := peak_X.mul ih.1
    have hg := (peak_Y.mul hm).add (show Peak (Xv*armMark G A w) (1+(L.card+1))
        (u*(u^(k+1)*moment1 L + row u k)) from by
      rw [show 1+(L.card+1) = 0+(L.card+2) by omega]
      exact peak_X.mul ih.2)
    rw [show 1+(L.card+1) = L.card+2 by omega] at hg
    rw [limbPeak,armVal,armMark,e.root_sum Xv Yv ht,mark_join ht e,point_st,rootedMark_one,
      zero_mul,zero_add,pow_succ u (k+1),row_succ']
    rw [zero_add,armVal] at hf
    constructor
    · convert hf.pre (peak_Y.1.trans_lt hl) using 1
      ring
    convert hg using 1
    ring

end

/- Splitting at the middle hub. -/
theorem transfer (ht : G.IsTree) (a : Join G A ({v} ∪ B) y v) (b : Join G {v} B v w) :
    Join G ({v} ∪ A) B v w := by
  obtain ⟨h1,h2⟩ := Finset.disjoint_union_right.mp a.dj
  have c : Join G {v} A v y := ⟨b.left,a.left,h1.symm,b.fst,a.fst,a.edge.symm⟩
  exact ⟨(c.edges ht).2,b.right,Finset.disjoint_union_left.mpr ⟨b.dj,h2⟩,
    mem_union_left _ b.fst,b.snd,b.edge⟩

theorem limb_of (ht : G.IsTree) (e : Join G A B y v) (hx : x ∈ B)
    (hd : ∀ u ∈ B, u ≠ x → (near G (A ∪ B) u).card ≤ 2) :
    ∃ L k, Limb G x L B v k ∧ L.card+1 = (near G (A ∪ B) x).card := by
  induction B using Finset.strongInductionOn generalizing A v y with
  | _ B ih =>
    by_cases he : v = x
    · subst v
      have hc (u) (hu : u ∈ B) (hn : u ≠ x) : (near G B u).card ≤ 2 :=
        (card_le_card (near_mono _ _ subset_union_right)).trans (hd u hu hn)
      obtain ⟨L,hl,hL⟩ := spider_of ht e.right hx hc
      exact ⟨L,0,.base hl,by rw [e.degreeR ht hx,ite_eq_left rfl,hL]⟩
    have hh := hd v e.snd he
    rw [e.degreeR ht e.snd,ite_eq_left rfl] at hh
    have hm : B ≠ {v} := fun h => he (mem_singleton.mp (h ▸ hx : x ∈ ({v} : Finset (Fin n)))).symm
    obtain ⟨D,w,b,rfl⟩ := pop ht e.right e.snd hm (by omega)
    have hxd := (mem_union.mp hx).resolve_left (fun h => he (mem_singleton.mp h).symm)
    have eq : {v} ∪ A ∪ D = A ∪ ({v} ∪ D) := by ac_rfl
    have hp (u) (hu : u ∈ D) (hn : u ≠ x) :
        (near G ({v} ∪ A ∪ D) u).card ≤ 2 := by rw [eq];exact hd u (mem_union_right _ hu) hn
    obtain ⟨L,k,s,hk⟩ := ih D b.smallerR (transfer ht e b) hxd hp
    exact ⟨L,k+1,.step s b,by rwa [eq] at hk⟩

def Break (G : SimpleGraph (Fin n)) (x y z : Fin n) :=
  ∃ A B v, Join G A B y v ∧ x ∈ B ∧ z ∈ A ∧ A ∪ B = univ

theorem walk_in (ht : G.IsTree) (a : Join G A B y v)
    (hx : x ∈ B) (hz : z ∈ B) (hw : w ∈ A) (hu : A ∪ B = univ)
    (hb : hubs G = {x,w,z}) : Break G w x z ∨ Break G w z x := by
  induction B using Finset.strongInductionOn generalizing A y v with
  | _ B ih =>
    by_cases e : v = x
    · subst v
      exact Or.inl ⟨B,A,y,a.flip,hw,hz,by rw [union_comm,hu]⟩
    by_cases f : v = z
    · subst v
      exact Or.inr ⟨B,A,y,a.flip,hw,hx,by rw [union_comm,hu]⟩
    have t : v ≠ w := fun he => a.nleft (he.symm ▸ hw)
    have hh := hub_bound (G:=G) (x:=v) (by rw [hb];simp [e,t,f])
    rw [← hu,a.degreeR ht a.snd,ite_eq_left rfl] at hh
    have hm : B ≠ {v} := fun h => e (mem_singleton.mp (h ▸ hx : x ∈ ({v} : Finset (Fin n)))).symm
    obtain ⟨D,u,b,rfl⟩ := pop ht a.right a.snd hm (by omega)
    have hxd := (mem_union.mp hx).resolve_left (fun h => e (mem_singleton.mp h).symm)
    have hzd := (mem_union.mp hz).resolve_left (fun h => f (mem_singleton.mp h).symm)
    exact ih D b.smallerR (transfer ht a b) hxd hzd (mem_union_right _ hw)
      (by rw [union_comm {v} A,union_assoc,hu])

theorem middle (ht : G.IsTree) (hb : (hubs G).card = 3) :
    ∃ x y z, hubs G = {x,y,z} ∧ x ≠ y ∧ y ≠ z ∧ Break G x y z := by
  obtain ⟨x,y,z,hxy,hxz,hyz,h⟩ := card_eq_three.mp hb
  obtain ⟨A,B,v,a,hx,hu⟩ := toward ht (full_all ht) (mem_univ y) (mem_univ x) hxy.symm
  have hz : z ∈ A ∪ B := by rw [← hu];simp
  rcases mem_union.mp hz with hz|hz
  · exact ⟨x,y,z,h,hxy,hyz,A,B,v,a,hx,hz,hu.symm⟩
  rcases walk_in ht a hx hz a.fst hu.symm h with hx|hz
  · exact ⟨y,x,z,by rw [h];ext; simp; tauto,hxy.symm,hxz,hx⟩
  exact ⟨y,z,x,by rw [h];ext; simp; tauto,hyz,hxz.symm,hz⟩


def Form (G : SimpleGraph (Fin n)) (L M R : Multiset ℕ) (k l : ℕ) :=
  ∃ x y z v w B A C, hubs G = {x,y,z} ∧ Spider G y B M ∧ Limb G x L A v k ∧ Limb G z R C w l ∧
    Join G B A y v ∧ Join G (B ∪ A) C y w ∧ B ∪ A ∪ C = univ

theorem Form.flip (s : Form G L M R k l) (ht : G.IsTree) : Form G R M L l k := by
  obtain ⟨x,y,z,v,w,B,A,C,h,t,a,c,e,f,hu⟩ := s
  obtain ⟨h1,h2⟩ := Finset.disjoint_union_left.mp f.dj
  have j : Join G B C y w := ⟨e.left,f.right,h1,e.fst,f.snd,f.edge⟩
  refine ⟨z,y,x,w,v,B,C,A,?_,t,c,a,j,
    ⟨(j.edges ht).2,e.right,Finset.disjoint_union_left.mpr ⟨e.dj,h2.symm⟩,
    mem_union_left _ e.fst,e.snd,e.edge⟩,?_⟩
  · rw [h];ext;simp;tauto
  rw [union_right_comm,hu]

theorem form_exists (ht : G.IsTree) (hb : (hubs G).card = 3) :
    ∃ L M R k l, Form G L M R k l ∧ 2 ≤ L.card ∧ 1 ≤ M.card ∧ 2 ≤ R.card := by
  obtain ⟨z,y,x,h0,_,hyx,P,C,w,f,hz,hx,hu⟩ := middle ht hb
  have h : hubs G = {x,y,z} := by rw [h0]; ext; simp; tauto
  have hxy := hyx.symm
  obtain ⟨B,A,v,e,hxa,he⟩ := toward ht f.left f.fst hx hxy.symm
  subst P
  have hn (u) (hy : u ≠ y) (hx : u ≠ x) (hz : u ≠ z) : (near G (B ∪ A ∪ C) u).card ≤ 2 :=
    by rw [hu]; exact hub_bound (by rw [h];simp [hy,hx,hz])
  have hyb : y ∈ B := e.fst
  have hxa' : x ∈ B ∪ A := mem_union_right _ hxa
  have hzc : z ∉ B ∪ A := fun s => Finset.disjoint_left.mp f.dj s hz
  have hm (u) (hB : u ∈ B) (ny : u ≠ y) : (near G B u).card ≤ 2 := by
    have eq := hn u ny (fun i => Finset.disjoint_left.mp e.dj hB (i.symm ▸ hxa))
      (fun i => hzc (mem_union_left _ (i ▸ hB)))
    exact (card_le_card (near_mono _ _ (subset_union_left.trans subset_union_left))).trans eq
  have hl (u) (hA : u ∈ A) (nx : u ≠ x) : (near G (B ∪ A) u).card ≤ 2 := by
    have eq := hn u (fun i => e.nright (i ▸ hA)) nx
      (fun i => hzc (mem_union_right _ (i ▸ hA)))
    exact (card_le_card (near_mono _ _ subset_union_left)).trans eq
  have hr (u) (hC : u ∈ C) (nz : u ≠ z) : (near G (B ∪ A ∪ C) u).card ≤ 2 :=
    hn u (fun i => f.nright (i ▸ hC))
      (fun i => Finset.disjoint_left.mp f.dj hxa' (i ▸ hC)) nz
  obtain ⟨M,t,hM⟩ := spider_of ht e.left e.fst hm
  obtain ⟨L,k,a,hL⟩ := limb_of ht e hxa hl
  obtain ⟨R,l,c,hR⟩ := limb_of ht f hz hr
  have dx : 3 ≤ G.degree x := is_hub.mp (by rw [h];simp)
  have dy : 3 ≤ G.degree y := is_hub.mp (by rw [h];simp)
  have dz : 3 ≤ G.degree z := is_hub.mp (by rw [h];simp)
  rw [← near_all_size,← hu,f.degree ht hxa',ite_eq_right hxy,add_zero] at dx
  rw [← near_all_size,← hu,f.degree ht f.fst,ite_eq_left rfl,
    e.degree ht hyb,ite_eq_left rfl] at dy
  rw [hu,near_all_size] at hR
  exact ⟨L,M,R,k,l,⟨x,y,z,v,w,B,A,C,h,t,a,c,e,f,hu⟩,by omega,by omega,by omega⟩

theorem limb_fits {P : Finset (Fin m)} {i j : Fin m} (ht : G.IsTree) (hu : J.IsTree)
    (a : Limb G x L A v k) (b : Limb J i L P j k) : Fits G J A P v j := by
  induction k generalizing A P v j with
  | zero =>
    cases a with
    | base s => cases b with
      | base t => exact spider_fits ht hu s t
  | succ k ih =>
    cases a with
    | step s e => cases b with
      | step t f => exact Fits.glue ht hu (point _ _ _ _) (ih s t) e f

theorem Form.iso (ht : G.IsTree) (hu : J.IsTree)
    (a : Form G L M R k l) (d : Form J L M R k l) : Nonempty (G ≃g J) := by
  obtain ⟨x,y,z,v,w,B,A,C,_,t,a,c,e,f,h⟩ := a
  obtain ⟨x',y',z',v',w',B',A',C',_,t',a',c',e',f',h'⟩ := d
  have r := Fits.glue ht hu (Fits.glue ht hu (spider_fits ht hu t t') (limb_fits ht hu a a') e e')
    (limb_fits ht hu c c') f f'
  rw [h,h'] at r
  exact r.iso

theorem Limb.good (s : Limb G x L A v k) : good L := by
  induction s with
  | base t => exact t.pos
  | step _ _ ih => exact ih

theorem Form.good (s : Form G L M R k l) : good L ∧ good M ∧ good R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,t,a,c,_⟩ := s
  exact ⟨a.good,t.pos,c.good⟩


theorem side_missing (ht : G.IsTree) (e : Join G A B y v) (hu : A ∪ B = univ)
    (hx : x ∈ A) (hz : z ∈ B) (hc : full G C) (hy : y ∉ C) : x ∉ C ∨ z ∉ C := by
  by_contra! h
  have he : A ∩ C ∪ B ∩ C = C := by rw [← union_inter_distrib_right,hu,univ_inter]
  have h1 := (e.both ht (C:=A ∩ C) (D:=B ∩ C) inter_subset_left inter_subset_left
    ⟨x,mem_inter.mpr ⟨hx,h.1⟩⟩ ⟨z,mem_inter.mpr ⟨hz,h.2⟩⟩).mp (by rwa [he])
  exact hy (mem_inter.mp h1.2.2.1).2

def signal (L M R : Multiset ℕ) (k l : ℕ) : Uni :=
  u^(k+1)*row u l*factors (L+M) + u^(l+1)*row u k*factors (M+R)

theorem Form.signal_value (s : Form G L M R k l) (ht : G.IsTree)
    (hL : 2 ≤ L.card) (hM : 1 ≤ M.card) (hR : 2 ≤ R.card) :
    (marked G).coeff ((L+M+R).card+2) =
      u^(k+l+3)*moment1 (L+M+R) + u*signal L M R k l := by
  obtain ⟨x,y,z,v,w,B,A,C,h,t,a,c,e,f,hu⟩ := s
  have nx : x ≠ y := fun eq => e.nright (eq ▸ a.hub)
  have nz : z ≠ y := fun eq => f.nright (eq ▸ c.hub)
  have hxa : x ∈ B ∪ A := mem_union_right _ a.hub
  have xz : x ≠ z := fun eq => Finset.disjoint_left.mp f.dj hxa (eq.symm ▸ c.hub)
  have dx : G.degree x = L.card+1 := by
    rw [← near_all_size,← hu,f.degree ht hxa,ite_eq_right nx,add_zero,e.degreeR ht a.hub]
    exact (a.degrees ht).1
  have dy : G.degree y = M.card+2 := by
    rw [← near_all_size,← hu,f.degree ht f.fst,ite_eq_left rfl,e.degree ht e.fst,
      ite_eq_left rfl,(spider_degrees ht t).1]
  have dz : G.degree z = R.card+1 := by
    rw [← near_all_size,← hu,f.degreeR ht c.hub]
    exact (c.degrees ht).1
  have extra_eq : extra G + 4 = (L+M+R).card+2 := by
    have h0 : extra G = ∑ v ∈ hubs G, (G.degree v - 2) :=
      (sum_filter_of_ne (p:=fun v => 3 ≤ G.degree v) (fun v _ hv => by omega)).symm
    rw [h0,h,sum_insert (by simp [nx,xz]),sum_insert (by simp [nz.symm]),sum_singleton,dx,dy,dz,
      Multiset.card_add,Multiset.card_add]
    omega
  have root : ∀ U, full G U → y ∉ U → ∀ i ∈ univ \ U, ∃ j ∈ hubs G, j ∉ insert i U := by
    intro U hc hn i hi
    rw [h]
    by_cases he : y = i
    · subst i
      rcases side_missing ht f hu hxa c.hub hc hn with hx|hz
      · exact ⟨x,by simp,by simp [nx,hx]⟩
      exact ⟨z,by simp,by simp [nz,hz]⟩
    exact ⟨y,by simp,by simp [he,hn]⟩
  have pk := join_peak ht f (join_peak ht e (peak_spider ht t) (peak_limb ht a hL)) (peak_limb ht c hR)
  rw [hu,add_comm M.card L.card] at pk
  rw [← extra_eq,marked_root root,extra_eq,Multiset.card_add,Multiset.card_add,pk.2.2,
    signal,moment_add,moment_add,factors_add,factors_add,pow_add,pow_add]
  ring


/- The connected-subtree polynomial, with its two highest relevant levels. -/
theorem limb_formula (ht : G.IsTree) (s : Limb G x L A v k) :
    Yv + st Xv Yv G A v = Yv*row Xv (k+1) + Xv^(k+1)*bouquet L ∧
    away Xv Yv G A v + Yv * st Xv Yv G A v =
      loose Xv Yv L + spine Xv Yv k + Yv*Xv*row Xv (k+1)*bouquet L := by
  induction s with
  | base t =>
    obtain ⟨h1,h2⟩ := spider_formula Xv Yv ht t
    simp [h1,h2,bouquet,spine,row,mul_assoc,Xv,Yv,mul_left_comm]
  | @step A v w k t e ih =>
    rw [e.root_sum Xv Yv ht,e.other_sum Xv Yv ht,point_away,point_st,zero_add,ih.1,ih.2,
      row_succ' Xv (k+1),spine,pow_succ Xv (k+1)]
    constructor
    · ring
    have h := row_succ Xv (k+1)
    have h' := row_succ' Xv (k+1)
    linear_combination Yv * Xv * bouquet L * (h' - h)

def singlePart (L M R : Multiset ℕ) (k l : ℕ) : Bi :=
  row Xv (k+1) * bouquet L + row Xv (l+1) * bouquet R +
  Yv * row Xv (k+1) * row Xv (l+1) * bouquet M

def pairPart (L M : Multiset ℕ) (k l : ℕ) : Bi :=
  Xv^(k+1) * row Xv (l+1) * bouquet (L+M)

def middlePart (L M R : Multiset ℕ) (k l : ℕ) : Bi :=
  pairPart L M k l + pairPart R M l k + singlePart L M R k l

def remainder (L M R : Multiset ℕ) (k l : ℕ) : Bi :=
  spine Xv Yv k + spine Xv Yv l + Xv * Yv * middlePart L M R k l

def total (L M R : Multiset ℕ) (k l : ℕ) : Bi :=
  loose Xv Yv (L+M+R) + remainder L M R k l + Xv^(k+l+3) * bouquet (L+M+R)

theorem Form.polynomial (s : Form G L M R k l) (ht : G.IsTree) :
    gen Xv Yv G univ = total L M R k l := by
  obtain ⟨x,y,z,v,w,B,A,C,h,t,a,c,e,f,hu⟩ := s
  obtain ⟨h1,h2⟩ := limb_formula ht a
  obtain ⟨h3,h4⟩ := limb_formula ht c
  obtain ⟨h5,h6⟩ := spider_formula Xv Yv ht t
  rw [← hu,gen_split Xv Yv G _ y,f.root_sum Xv Yv ht,f.other_sum Xv Yv ht,
    e.root_sum Xv Yv ht,e.other_sum Xv Yv ht,h1,h3,h5,h6,add_assoc (loose Xv Yv M),h2,add_assoc (_+_),h4]
  unfold total remainder middlePart pairPart singlePart bouquet
  simp only [loose,fan,Multiset.map_add,Multiset.sum_add,Multiset.prod_add,pow_add]
  ring

def ordered (L R : Multiset ℕ) (k l : ℕ) :=
  R.card ≤ L.card ∧ (R.card = L.card → k ≤ l)

theorem sorted_form (ht : G.IsTree) (hb : (hubs G).card = 3) :
    ∃ L M R k l, Form G L M R k l ∧ 2 ≤ L.card ∧ 1 ≤ M.card ∧ 2 ≤ R.card ∧ ordered L R k l := by
  obtain ⟨L,M,R,k,l,s,hL,hM,hR⟩ := form_exists ht hb
  by_cases h : ordered L R k l
  · exact ⟨_,_,_,_,_,s,hL,hM,hR,h⟩
  refine ⟨_,_,_,_,_,s.flip ht,hR,hM,hL,?_⟩
  unfold ordered at *
  omega

def headPair (L M : Multiset ℕ) (k l : ℕ) :=
  u^(k+1) * row u (l+1) * factors (L+M)

def headValue (L M R : Multiset ℕ) (k l : ℕ) :=
  headPair L M k l + if R.card = L.card then headPair R M l k else 0

theorem peak_pair (L M : Multiset ℕ) (k l : ℕ) :
    Peak (pairPart L M k l) (L.card+M.card) (headPair L M k l) := by
  simpa only [pairPart,headPair,Multiset.card_add,zero_add] using ((peak_pow (k+1)).mul
    (peak_row (l+1))).mul (peak_fan (L+M))

theorem peak_middle (hL : 2 ≤ L.card) (hM : 1 ≤ M.card) (h : ordered L R k l) :
    Peak (middlePart L M R k l) (L.card+M.card) (headValue L M R k l) := by
  have he := h.1
  have h2 : Peak (pairPart R M l k) (L.card+M.card)
      (if R.card = L.card then headPair R M l k else 0) := by
    split
    next eq => rw [← eq];exact peak_pair R M l k
    exact small_peak ((peak_pair R M l k).1.trans_lt (by omega))
  refine ((peak_pair L M k l).add h2).post ?_
  have a := ((peak_row (k+1)).mul (peak_fan L)).1
  have b := ((peak_row (l+1)).mul (peak_fan R)).1
  have c := (((peak_Y.mul (peak_row (k+1))).mul (peak_row (l+1))).mul (peak_fan M)).1
  unfold singlePart
  exact ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
    (max_le_max a b)) c)).trans_lt (by omega)

theorem peak_rest (hL : 2 ≤ L.card) (hM : 1 ≤ M.card) (h : ordered L R k l) :
    Peak (remainder L M R k l) (1+(L.card+M.card)) (u * headValue L M R k l) := by
  have h1 := (peak_X.mul peak_Y).mul (peak_middle hL hM h)
  rw [mul_one] at h1
  exact h1.pre (((natDegree_add_le _ _).trans (max_le (spine_deg k) (spine_deg l))).trans_lt
    (by omega))

theorem leading_total (hL : 2 ≤ L.card) (hM : 1 ≤ M.card) (hR : 2 ≤ R.card)
    (h : ordered L R k l) : Leading (total L M R k l) (k+l+3) (L+M+R) := by
  refine ⟨_,?_,rfl⟩
  rw [Multiset.card_add,Multiset.card_add]
  exact ((natDegree_add_le _ _).trans (max_le_max (loose_deg _) (peak_rest hL hM h).1)).trans_lt
    (by omega)

section

variable {L' M' R' : Multiset ℕ} {k' l' : ℕ}

structure Regular (L M R : Multiset ℕ) (k l : ℕ) : Prop where
  gl : good L
  gm : good M
  gr : good R
  hl : 2 ≤ L.card
  hm : 1 ≤ M.card
  hr : 2 ≤ R.card
  ord : ordered L R k l

theorem layout (ht : G.IsTree) (hb : (hubs G).card = 3) :
    ∃ L M R k l, Form G L M R k l ∧ Regular L M R k l := by
  obtain ⟨L,M,R,k,l,s,hL,hM,hR,hr⟩ := sorted_form ht hb
  obtain ⟨a,b,c⟩ := s.good
  exact ⟨L,M,R,k,l,s,a,b,c,hL,hM,hR,hr⟩

theorem Regular.all_good (h : Regular L M R k l) : good (L+M+R) :=
  (h.gl.join h.gm).join h.gr

theorem nx : Xv ≠ 0 := Polynomial.C_ne_zero.mpr X_ne_zero
theorem ny : Yv ≠ 0 := X_ne_zero
theorem nu : u ≠ 0 := X_ne_zero

def first (L M R : Multiset ℕ) (k l : ℕ) :=
  row u (l+1)*factors (L+M) +
    if R.card = L.card then u^(l-k)*row u (k+1)*factors (R+M) else 0

theorem Regular.shift (h : Regular L M R k l) :
    headValue L M R k l = u^(k+1) * first L M R k l := by
  unfold headValue headPair first
  split
  next e =>
    have h1 : u^(l+1) = u^(k+1)*u^(l-k) := by
      rw [← pow_add,show k+1+(l-k)=l+1 by have := h.ord.2 e;omega]
    rw [h1]
    ring
  ring

theorem Regular.initial (h : Regular L M R k l) :
    eval 0 (first L M R k l) = if R.card = L.card ∧ k = l then 2 else 1 := by
  rw [first,eval_add,eval_mul,row_zero (Nat.succ_pos _),factors_zero (h.gl.join h.gm)]
  by_cases e : R.card = L.card
  · rw [ite_eq_left e,eval_mul,eval_mul,row_zero (Nat.succ_pos _),factors_zero (h.gr.join h.gm),
      eval_pow,show eval 0 u = 0 from eval_X]
    have := h.ord.2 e
    by_cases f : k = l
    · subst l
      norm_num [e]
    rw [zero_pow (show l-k ≠ 0 by omega)]
    simp [f]
  simp [e]

theorem Regular.first_ne (h : Regular L M R k l) : eval 0 (first L M R k l) ≠ 0 := by
  rw [h.initial]
  split <;> norm_num

theorem Regular.head_ne (h : Regular L M R k l) : headValue L M R k l ≠ 0 := by
  rw [h.shift]
  exact mul_ne_zero (pow_ne_zero _ nu) (fun e => h.first_ne (by rw [e,eval_zero]))

theorem Regular.degree (h : Regular L M R k l) :
    (remainder L M R k l).natDegree = 1 + (L.card + M.card) := by
  have t := peak_rest h.hl h.hm h.ord
  apply le_antisymm t.1 (le_of_not_gt ?_)
  intro he
  exact mul_ne_zero nu h.head_ne (t.2.symm.trans (coeff_eq_zero_of_natDegree_lt he))

theorem first_le {a b : Uni} (hb : eval 0 a ≠ 0) (he : u^k * a = u^l * b) : l ≤ k := by
  by_contra! hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh.le
  have hp : 0 < r := by omega
  rw [hr,pow_add,mul_assoc] at he
  have hf := mul_left_cancel₀ (pow_ne_zero k nu) he
  exact hb (by rw [hf,eval_mul,eval_pow,show eval 0 u = 0 from eval_X,zero_pow hp.ne',zero_mul])

theorem regular_eq (h : Regular L M R k l) (t : Regular L' M' R' k' l')
    (e : total L M R k l = total L' M' R' k' l') :
    k = k' ∧ l = l' ∧ L+M+R = L'+M'+R' ∧ L.card+M.card = L'.card+M'.card ∧
    headValue L M R k l = headValue L' M' R' k' l' ∧
    middlePart L M R k l = middlePart L' M' R' k' l' := by
  have ha := leading_total h.hl h.hm h.hr h.ord
  rw [e] at ha
  obtain ⟨hd,ht⟩ := ha.read (leading_total t.hl t.hm t.hr t.ord) h.all_good t.all_good
  rw [total,total,hd,ht] at e
  have er := add_left_cancel (add_right_cancel e)
  have hc := h.degree
  rw [er,t.degree] at hc
  have eq := (peak_rest h.hl h.hm h.ord).2
  rw [er,← hc,(peak_rest t.hl t.hm t.ord).2] at eq
  have hv := mul_left_cancel₀ nu eq.symm
  have hv' := hv
  rw [h.shift,t.shift] at hv'
  have h1 := first_le h.first_ne hv'
  have h2 := first_le t.first_ne hv'.symm
  have ek : k = k' := by omega
  have el : l = l' := by omega
  subst k' l'
  rw [remainder,remainder] at er
  exact ⟨rfl,rfl,ht,by omega,hv,mul_left_cancel₀ (mul_ne_zero nx ny) (add_left_cancel er)⟩


theorem row_one (k : ℕ) : eval 1 (row u k) = (k : ℂ) := by
  rw [row_eval]
  simp [row]

theorem factors_pos (h : good L) : ∃ n : ℕ, 0 < n ∧ eval 1 (factors L) = (n : ℂ) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨1,by decide,by simp [factors]⟩
  | cons i L ih =>
    obtain ⟨n,hn,he⟩ := ih h.tail
    exact ⟨i*n,Nat.mul_pos (h _ (Multiset.mem_cons_self _ _)) hn,
      by rw [factors_cons,eval_mul,row_one,he,Nat.cast_mul]⟩

theorem no_mixing (h : Regular L M R k l) (t : Regular L' M' R' k l)
    (e : headValue L M R k l = headValue L' M' R' k l)
    (s : signal L M R k l = signal L' M' R' k l)
    (hr : R.card ≠ L.card) (hr' : R'.card = L'.card) : False := by
  have hl := t.ord.2 hr'
  by_cases eq : k = l
  · rw [h.shift,t.shift] at e
    have he := congrArg (eval (0:ℂ)) (mul_left_cancel₀ (pow_ne_zero _ nu) e)
    rw [h.initial,t.initial] at he
    norm_num [hr,hr',eq] at he
  have hkl : k < l := by omega
  rw [headValue,headValue,ite_eq_right hr,ite_eq_left hr',add_zero,headPair,headPair,headPair,add_comm R' M'] at e
  obtain ⟨a,_,ha⟩ := factors_pos (h.gl.join h.gm)
  obtain ⟨b,hb,hb'⟩ := factors_pos (h.gm.join h.gr)
  obtain ⟨c,_,hc⟩ := factors_pos (t.gl.join t.gm)
  obtain ⟨d,hd,hd'⟩ := factors_pos (t.gm.join t.gr)
  have he := congrArg (eval (1:ℂ)) e
  have hs := congrArg (eval (1:ℂ)) s
  simp only [signal,eval_add,eval_mul,row_one,eval_pow,show eval 1 u = 1 from eval_X,
    one_pow,one_mul,ha,hb',hc,hd'] at he hs
  have eqn : (l+1)*a = (l+1)*c + (k+1)*d := by exact_mod_cast he
  have eqs : l*a + k*b = l*c + k*d := by exact_mod_cast hs
  have h0 : (l+1)*(k*b) + l*d = k*d := by
    apply Nat.add_right_cancel (m:=l*((l+1)*c))
    linear_combination (norm := ring) (l+1)*eqs - l*eqn
  have := Nat.mul_lt_mul_of_pos_right hkl hd
  omega

theorem det_ne (h : k ≠ l) :
    row u (l+1)*row u k - row u (k+1)*row u l ≠ 0 := by
  intro he
  have ht := congrArg (eval (1:ℂ)) he
  simp only [eval_sub,eval_mul,row_one,eval_zero,Nat.cast_add,Nat.cast_one] at ht
  apply h
  have eq : (k:ℂ) = l := by linear_combination ht
  exact_mod_cast eq

theorem both_equal (h : Regular L M R k l) (t : Regular L' M' R' k l)
    (e : headValue L M R k l = headValue L' M' R' k l)
    (s : signal L M R k l = signal L' M' R' k l)
    (hr : R.card = L.card) (hr' : R'.card = L'.card)
    (hc : L.card+M.card = L'.card+M'.card)
    (ht : L+M+R = L'+M'+R') (hk : k ≠ l) :
    L = L' ∧ M = M' ∧ R = R' := by
  rw [headValue,headValue,ite_eq_left hr,ite_eq_left hr',headPair,headPair,headPair,headPair] at e
  rw [add_comm R M,add_comm R' M'] at e
  unfold signal at s
  have eq : factors (L+M) = factors (L'+M') := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (k+1) nu) (det_ne hk))
    linear_combination row u k * e - row u (k+1) * s
  have eq' : factors (M+R) = factors (M'+R') := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (l+1) nu) (det_ne hk))
    linear_combination row u (l+1) * s - row u l * e
  have h1 := factors_inj (h.gl.join h.gm) (t.gl.join t.gm)
    (by rw [Multiset.card_add,Multiset.card_add,hc]) eq
  have h2 := factors_inj (h.gm.join h.gr) (t.gm.join t.gr)
    (by rw [Multiset.card_add,Multiset.card_add]; omega) eq'
  rw [h1] at ht
  have h3 := add_left_cancel ht
  rw [h3] at h2
  have h4 := add_right_cancel h2
  rw [h4] at h1
  exact ⟨add_right_cancel h1,h4,h3⟩


theorem Peak.exact_deg {f : Bi} {a : Uni} (h : Peak f k a) (e : a ≠ 0) : f.natDegree = k :=
  le_antisymm h.1 (le_of_not_gt fun hn => e (h.2.symm.trans (coeff_eq_zero_of_natDegree_lt hn)))

theorem no_limb_product (gL : good L) (gM : good M) (gR : good R) (hr : 2 ≤ R.card) (l : ℕ) :
    bouquet L ≠ (Yv * row Xv (l+1) + Xv^(l+1)*bouquet R)*bouquet M := by
  have hu := (peak_pow (l+1)).mul (peak_fan R)
  rw [zero_add] at hu
  have hv := hu.pre ((peak_Y.mul (peak_row (l+1))).1.trans_lt (by omega))
  have p := hv.mul (peak_fan M)
  have a := peak_fan L
  intro e
  rw [e] at a
  have eq := (a.exact_deg (factors_ne gL)).symm.trans
    (p.exact_deg (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nu) (factors_ne gR)) (factors_ne gM)))
  have h := a.2
  rw [eq,p.2] at h
  have hz := factors_zero gL
  rw [← h,eval_mul,eval_mul,eval_pow,show eval 0 u = 0 from eval_X,zero_pow
    (Nat.succ_ne_zero _),zero_mul,zero_mul] at hz
  exact zero_ne_one hz

theorem non_tied (h : Regular L M R k l) (t : Regular L' M' R' k l)
    (e : headValue L M R k l = headValue L' M' R' k l)
    (s : middlePart L M R k l = middlePart L' M' R' k l)
    (hr : R.card ≠ L.card) (hr' : R'.card ≠ L'.card)
    (hc : L.card+M.card = L'.card+M'.card)
    (ht : L+M+R = L'+M'+R') :
    L = L' ∧ M = M' ∧ R = R' := by
  rw [headValue,headValue,ite_eq_right hr,ite_eq_right hr',add_zero,add_zero,headPair,headPair] at e
  have he := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nu) (row_ne (Nat.succ_pos _))) e
  have h1 := factors_inj (h.gl.join h.gm) (t.gl.join t.gm)
    (by rw [Multiset.card_add,Multiset.card_add,hc]) he
  rw [h1] at ht
  have h2 := add_left_cancel ht
  subst R'
  let B := Yv * row Xv (l+1) + Xv^(l+1)*bouquet R
  have heq : bouquet L + B*bouquet M = bouquet L' + B*bouquet M' := by
    unfold middlePart pairPart singlePart at s
    rw [h1,bouquet_add R M,bouquet_add R M'] at s
    apply mul_left_cancel₀ (row_xv_ne k)
    unfold B
    linear_combination s
  have hp := congrArg bouquet h1
  rw [bouquet_add,bouquet_add] at hp
  have hz : (bouquet L - B*bouquet M')*(bouquet M - bouquet M') = 0 := by
    linear_combination hp - bouquet M' * heq
  have hmn : bouquet M = bouquet M' :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (no_limb_product h.gl t.gm h.gr h.hr l)))
  have hm := fan_inj h.gm t.gm h.hm t.hm hmn
  subst M'
  exact ⟨add_right_cancel h1,rfl,rfl⟩

end
section

/-
  In the remaining symmetric case the two outside spiders have p legs
  each, the centre q, and the branches to the centre have common length d.
  Substitute X = t^q, Y = 1 - t^q + Z/t^d, clearing t^d for every leg.
  The resulting central factor reduces to 1+Z^q at t=0.
-/
variable {q p d : ℕ} {L' M' R' : Multiset ℕ}

def reduceT : Bi →+* Uni := Polynomial.mapRingHom (evalRingHom (0:ℂ))

@[simp] theorem reduceT_X : reduceT Xv = 0 := by
  change (Polynomial.C u).map (evalRingHom (0:ℂ)) = 0
  rw [map_C]
  change Polynomial.C (eval 0 u) = (0:Uni)
  rw [show eval 0 u = 0 from eval_X,map_zero]

@[simp] theorem reduceT_Y : reduceT Yv = u := by
  exact map_X _

theorem reduceT_coeff (f : Bi) (i : ℕ) : (reduceT f).coeff i = eval 0 (f.coeff i) :=
  coeff_map (evalRingHom (0:ℂ)) i

theorem reduceT_zero (f : Bi) : reduceT f = 0 ↔ Xv ∣ f := by
  rw [show Xv = Polynomial.C u from rfl,C_dvd_iff_dvd_coeff]
  constructor
  · intro he i
    have h := reduceT_coeff f i
    rw [he,coeff_zero] at h
    rw [← coeff_zero_eq_eval_zero] at h
    exact X_dvd_iff.mpr h.symm
  intro h
  ext i
  rw [reduceT_coeff,coeff_zero,← coeff_zero_eq_eval_zero]
  exact X_dvd_iff.mp (h i)

theorem primeT : Prime Xv := prime_C_iff.mpr prime_X

theorem cp_one (hq : 0 < q) : IsCoprime (1+u^q) u := by
  refine ⟨1,-u^(q-1),?_⟩
  have eq := pow_succ u (q-1)
  rw [Nat.sub_add_cancel hq] at eq
  linear_combination eq

theorem degree_obstruction (hq : 0 < q) {a : Uni} (ha : a ≠ 0)
    (he : a.coeff 0 = 0) (hd : a.natDegree ≤ q) (hv : 1+u^q ∣ a) : False := by
  have h := (cp_one hq).mul_dvd hv (X_dvd_iff.mpr he)
  have hh := (natDegree_le_of_dvd h ha).trans hd
  have hn : 1+u^q ≠ 0 := by
    intro h
    have e := congrArg (eval (0:ℂ)) h
    simp [u,hq.ne'] at e
  rw [natDegree_mul hn nu,show 1+u^q = Polynomial.X^q + Polynomial.C (1:ℂ) by rw [map_one,add_comm],
    natDegree_X_pow_add_C,show u.natDegree = 1 from natDegree_X] at hh
  omega

theorem reduce_argument (hq : 0 < q) {A B U V : Bi} (hA : reduceT A = 1+u^q)
    (hB : IsCoprime (1+u^q) (reduceT B)) (hv : V.coeff 0 = 0) (hd : V.natDegree ≤ q)
    (e : A * U = Xv^k * B * V) : V = 0 := by
  by_contra ne
  have hvf := primeT.finiteMultiplicity_iff_ne_zero.mpr ne
  obtain ⟨W,hw,hn⟩ := hvf.exists_eq_pow_mul_and_not_dvd
  let r := multiplicity Xv V
  change V = Xv^r * W at hw
  have hn' : reduceT W ≠ 0 := mt (reduceT_zero W).mp hn
  have h0 : W.coeff 0 = 0 := by
    rw [hw,show Xv^r = Polynomial.C (u^r) by simp [Xv],coeff_C_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero r nu)
  have h1 : (reduceT W).natDegree ≤ q := by
    have hdw : W ∣ V := ⟨Xv^r,hw.trans (mul_comm _ _)⟩
    exact natDegree_map_le.trans ((natDegree_le_of_dvd hdw ne).trans hd)
  have ha : ¬Xv ∣ A := by
    rw [← reduceT_zero,hA]
    intro hz
    have hh := congrArg (eval (0:ℂ)) hz
    simp [u,hq.ne'] at hh
  have he : A * U = Xv^(k+r) * (B*W) := by rw [e,hw,pow_add];ring
  obtain ⟨T,ht⟩ := primeT.pow_dvd_of_dvd_mul_left (k+r) ha ⟨B*W,he⟩
  rw [ht,mul_left_comm A] at he
  have hex := congrArg reduceT (mul_left_cancel₀ (pow_ne_zero _ nx) he)
  rw [map_mul,map_mul,hA] at hex
  apply degree_obstruction hq hn' (by rw [reduceT_coeff,h0,eval_zero]) h1
  exact hB.dvd_of_dvd_mul_left ⟨reduceT T,hex.symm⟩


theorem hom_row {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (a : A) (i : ℕ) :
    g (row a i) = row (g a) i := by simp [row]

theorem row_at_zero {A : Type} [CommRing A] {l : ℕ} (hl : 0 < l) : row (0:A) l = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [row_succ',zero_mul,add_zero]

def scaled (q d : ℕ) (L : Multiset ℕ) : Bi :=
  (L.map fun i => Xv^d + Yv * row (Xv^q) i).prod

theorem scaled_cons (q d t : ℕ) (L : Multiset ℕ) :
    scaled q d (t ::ₘ L) = (Xv^d + Yv * row (Xv^q) t) * scaled q d L := by simp [scaled]

theorem reduce_scaled (hq : 0 < q) (hd : 0 < d) (hL : good L) :
    reduceT (scaled q d L) = u^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [scaled]
  | cons i L ih =>
    rw [scaled_cons,map_mul,map_add,map_pow,map_mul,hom_row,map_pow,reduceT_X,reduceT_Y,
      zero_pow hd.ne',zero_pow hq.ne',row_at_zero (hL i (Multiset.mem_cons_self _ _)),
      zero_add,mul_one,ih hL.tail,Multiset.card_cons,pow_succ']

theorem scaled_zero (q d : ℕ) (L : Multiset ℕ) :
    (scaled q d L).coeff 0 = (u^d)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [scaled]
  | cons i L ih =>
    rw [scaled_cons,mul_coeff_zero,coeff_add,mul_coeff_zero,
      show Xv^d = Polynomial.C (u^d) by simp [Xv],coeff_C_zero,
      show Yv.coeff 0 = 0 from coeff_X_zero,zero_mul,add_zero,ih,Multiset.card_cons,pow_succ']

theorem comp_row (q i : ℕ) : (row u i).comp (u^q) = row (u^q) i := by
  induction i with
  | zero => simp [row]
  | succ i ih => rw [row_succ,row_succ,add_comp,ih,pow_comp,show u.comp (u^q) = u^q from X_comp]

theorem peak_scaled (q d : ℕ) (L : Multiset ℕ) :
    Peak (scaled q d L) L.card ((factors L).comp (u^q)) := by
  induction L using Multiset.induction_on with
  | empty => simp [scaled,Peak,factors]
  | cons i L ih =>
    have e : row (Xv^q) i = Polynomial.C (row (u^q) i) := by rw [hom_row,map_pow]
    have h : Peak (Yv * row (Xv^q) i) 1 (row (u^q) i) := by
      rw [e]
      simpa only [one_mul] using peak_Y.mul
        (show Peak (Polynomial.C (row (u^q) i)) 0 (row (u^q) i) from ⟨by simp,coeff_C_zero⟩)
    have h1 := (h.pre ((peak_pow d).1.trans_lt (by decide))).mul ih
    rw [scaled_cons,Multiset.card_cons,factors_cons,mul_comp,comp_row,add_comm L.card]
    exact h1

theorem scaled_inj (hq : 0 < q) (h : good L) (h' : good L') (hc : L.card = L'.card)
    (he : scaled q d L = scaled q d L') : L = L' := by
  have h1 := (peak_scaled q d L).2
  rw [he,hc,(peak_scaled q d L').2] at h1
  have hh : (factors L'-factors L).comp (u^q) = 0 := by rw [sub_comp,h1,sub_self]
  apply factors_inj h h' hc
  rcases comp_eq_zero_iff.mp hh with a|⟨_,a⟩
  · exact (sub_eq_zero.mp a).symm
  have b := congrArg Polynomial.natDegree a
  rw [show u = Polynomial.X from rfl,natDegree_X_pow,natDegree_C] at b
  omega


theorem split_low (hd : 0 < d) {A B : Bi} (hle : p < q) :
    ∃ C : Bi, (Xv^d)^p*A + (Xv^d)^q*B = Xv^(d*p) * C ∧ reduceT C = reduceT A := by
  refine ⟨A + (Xv^d)^(q-p)*B,?_,?_⟩
  · rw [pow_mul,mul_add,← mul_assoc _ _ B,← pow_add,Nat.add_sub_of_le hle.le]
  simp [hd.ne',show q-p ≠ 0 by omega]

theorem initial_factor (hq : 0 < q) (hd : 0 < d) (hp : 2 ≤ p)
    {A B : Bi} (hA : reduceT A = u) (hB : reduceT B = u^p + u^p) :
    ∃ k : ℕ, ∃ C : Bi, (Xv^d)^(p-1)*A + (Xv^d)^q*B = Xv^k*C ∧
      IsCoprime (1+u^q) (reduceT C) := by
  rcases lt_trichotomy (p-1) q with h|h|h
  · obtain ⟨C,e,hc⟩ := split_low (A:=A) (B:=B) hd h
    exact ⟨_,C,e,by rw [hc,hA];exact cp_one hq⟩
  · refine ⟨d*q,A+B,by rw [h,pow_mul,mul_add],?_⟩
    rw [map_add,hA,hB,show p = q+1 by omega,pow_succ]
    obtain ⟨a,b,ha⟩ := cp_one hq
    refine ⟨a + 2*b*u,-b,?_⟩
    linear_combination ha
  obtain ⟨C,e,hc⟩ := split_low (A:=B) (B:=A) hd h
  refine ⟨_,C,(add_comm _ _).trans e,?_⟩
  rw [hc,hB,← two_mul]
  have hu : IsCoprime (1+u^q) (2:Uni) := by
    refine ⟨0,Polynomial.C ((2:ℂ)⁻¹),?_⟩
    rw [zero_mul,zero_add,show (2:Uni) = Polynomial.C (2:ℂ) by rw [map_ofNat],← map_mul,
      inv_mul_cancel₀ (by norm_num),map_one]
  exact hu.mul_right (cp_one hq).pow_right

def pivot (q d : ℕ) := (Xv^d * (1-Xv^q) + Yv) * row (Xv^q) d

def coupled (p q d : ℕ) (L R : Multiset ℕ) :=
  (Xv^d)^(p-1) * pivot q d + (Xv^d)^q * (scaled q d L + scaled q d R)

theorem scaled_middle (hq : 0 < q) (hd : 0 < d) (hp : 2 ≤ p)
    (hL : good L) (hR : good R) (hM : good M) (hM' : good M')
    (el : L.card = p) (er : R.card = p) (em : M.card = q) (em' : M'.card = q)
    {U : Bi} (e : (1+scaled q d M) * U = coupled p q d L R * (scaled q d M' - scaled q d M)) :
    M = M' := by
  have h1 : reduceT (pivot q d) = u := by
    simp [pivot,hom_row,hq.ne',hd.ne',row_at_zero hd]
  have h2 : reduceT (scaled q d L + scaled q d R) = u^p+u^p := by
    rw [map_add,reduce_scaled hq hd hL,reduce_scaled hq hd hR,el,er]
  obtain ⟨k,C,he,cp⟩ := initial_factor hq hd hp h1 h2
  rw [coupled,he] at e
  have h3 := reduce_argument hq (by rw [map_add,map_one,reduce_scaled hq hd hM,em]) cp
    (by rw [coeff_sub,scaled_zero,scaled_zero,em,em',sub_self])
    ((natDegree_sub_le _ _).trans (max_le ((peak_scaled q d M').1.trans_eq em')
        ((peak_scaled q d M).1.trans_eq em))) e
  exact scaled_inj hq hM hM' (em.trans em'.symm) (sub_eq_zero.mp h3).symm

end

variable {q p d : ℕ} {L' M' R' : Multiset ℕ}

abbrev KFrac := FractionRing Bi
abbrev incl : Bi →+* KFrac := algebraMap Bi KFrac

theorem incl_inj : Function.Injective incl := IsFractionRing.injective Bi KFrac

def specializeXY (q d : ℕ) : Bi →+* KFrac :=
  eval₂RingHom (eval₂RingHom ((incl.comp Polynomial.C).comp Polynomial.C) (incl (Xv^q)))
    (1 - incl (Xv^q) + incl Yv / incl (Xv^d))

theorem specializeX (q d : ℕ) : specializeXY q d Xv = incl (Xv^q) := by
  rw [specializeXY,coe_eval₂RingHom,show Xv = Polynomial.C u from rfl,eval₂_C,
    coe_eval₂RingHom,show u = Polynomial.X from rfl,eval₂_X]

theorem specializeY (q d : ℕ) :
    incl (Xv^d) * specializeXY q d Yv = incl (Xv^d)*(1-incl (Xv^q))+incl Yv := by
  have he : incl (Xv^d) ≠ 0 := (map_ne_zero_iff incl incl_inj).mpr (pow_ne_zero d nx)
  rw [specializeXY,coe_eval₂RingHom,show Yv = Polynomial.X from rfl,eval₂_X,
    mul_add,mul_div_cancel₀ _ he]

theorem leg_identity {A : Type} [CommRing A] (x : A) (l : ℕ) :
    x^l + (1-x) * row x l = 1 := by
  induction l with
  | zero => simp [row]
  | succ l ih => rw [row_succ,pow_succ];linear_combination ih

theorem scale_leg (q d l : ℕ) :
    incl (Xv^d + Yv * row (Xv^q) l) = incl (Xv^d) * specializeXY q d (leg Xv Yv l) := by
  rw [leg,map_add,map_add,map_mul,map_mul,map_pow (specializeXY q d),hom_row,hom_row,specializeX,
    mul_add,← mul_assoc _ (specializeXY q d Yv),specializeY]
  linear_combination -incl (Xv^d) * leg_identity (incl (Xv^q)) l

theorem scale_bouquet (q d : ℕ) (L : Multiset ℕ) :
    incl (scaled q d L) = incl (Xv^d)^L.card * specializeXY q d (bouquet L) := by
  induction L using Multiset.induction_on with
  | empty => simp [scaled,bouquet,fan]
  | cons i L ih =>
    have h : bouquet (i ::ₘ L) = leg Xv Yv i * bouquet L := by simp [bouquet,fan]
    rw [scaled_cons,map_mul,scale_leg,ih,h,map_mul,Multiset.card_cons,pow_succ]
    ring

theorem scale_pivot (q d : ℕ) :
    incl (pivot q d) = incl (Xv^d) * specializeXY q d (Yv * row Xv d) := by
  rw [pivot,map_mul,map_add,map_mul,map_sub,map_one,hom_row,map_mul,hom_row,specializeX,
    ← mul_assoc,specializeY]

theorem scale_coupled (hp : 2 ≤ p) (el : L.card = p) (er : R.card = p) (q d : ℕ) :
    incl (coupled p q d L R) =
      incl (Xv^d)^p * specializeXY q d (Yv * row Xv d + Xv^d * (bouquet L + bouquet R)) := by
  rw [coupled,map_add,map_mul,map_mul,map_pow incl (Xv^d) (p-1),map_pow incl (Xv^d) q,scale_pivot,map_add,
    scale_bouquet,scale_bouquet,el,er,map_add,map_mul (specializeXY q d) (Xv^d),map_add,
    map_pow (specializeXY q d),specializeX,
    show incl (Xv^q)^d = incl (Xv^d)^q by rw [← map_pow incl,← map_pow incl,← pow_mul,← pow_mul,mul_comm q d],
    ← mul_assoc _ (incl (Xv^d)) _,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  ring

theorem scaled_equation (hp : 2 ≤ p) (el : L.card = p) (er : R.card = p)
    (el' : L'.card = p) (er' : R'.card = p) (em : M.card = q) (em' : M'.card = q)
    (he : (1+Xv^d*bouquet M) * ((bouquet L + bouquet R) - (bouquet L' + bouquet R')) =
      (Yv*row Xv d + Xv^d*(bouquet L' + bouquet R')) * (bouquet M' - bouquet M)) :
    (1+scaled q d M) *
      ((Xv^d)^q * ((scaled q d L + scaled q d R) - (scaled q d L' + scaled q d R'))) =
      coupled p q d L' R' * (scaled q d M' - scaled q d M) := by
  apply incl_inj
  rw [map_mul,map_mul,map_mul incl (coupled p q d L' R'),scale_coupled hp el' er',map_add,map_one,scale_bouquet,em,map_pow incl (Xv^d) q,
    map_sub,map_add,map_add,scale_bouquet,scale_bouquet,scale_bouquet,scale_bouquet,el,er,el',er',
    map_sub,scale_bouquet,scale_bouquet,em,em']
  have e := congrArg (specializeXY q d) he
  rw [map_mul,map_mul,map_add,map_one,map_mul,map_pow,specializeX,
    show incl (Xv^q)^d = incl (Xv^d)^q by rw [← map_pow incl,← map_pow incl,← pow_mul,← pow_mul,mul_comm q d],
    map_sub,map_add,map_add,map_sub] at e
  linear_combination (incl (Xv^d)^p * incl (Xv^d)^q) * e


theorem symmetric_eq (s : middlePart L M R k k = middlePart L' M' R' k k) :
    (1+Xv^(k+1)*bouquet M) * ((bouquet L + bouquet R) - (bouquet L' + bouquet R')) =
      (Yv*row Xv (k+1) + Xv^(k+1)*(bouquet L' + bouquet R')) * (bouquet M' - bouquet M) := by
  unfold middlePart pairPart singlePart at s
  simp only [bouquet_add] at s
  apply mul_left_cancel₀ (row_xv_ne k)
  linear_combination s

theorem tied (h : Regular L M R k k) (t : Regular L' M' R' k k)
    (s : middlePart L M R k k = middlePart L' M' R' k k)
    (hr : R.card = L.card) (hr' : R'.card = L'.card)
    (hc : L.card+M.card = L'.card+M'.card) (ht : L+M+R = L'+M'+R') :
    (L = L' ∧ M = M' ∧ R = R') ∨ (L = R' ∧ M = M' ∧ R = L') := by
  have ce := congrArg Multiset.card ht
  simp only [Multiset.card_add] at ce
  have el : L'.card = L.card := by omega
  have er : R'.card = L.card := by omega
  have em : M'.card = M.card := by omega
  have e := symmetric_eq s
  have es := scaled_equation h.hl rfl hr el er rfl em e
  have eq := scaled_middle h.hm (Nat.succ_pos k) h.hl t.gl t.gr h.gm t.gm el er rfl em es
  subst M'
  rw [sub_self,mul_zero] at e
  have hn : 1 + Xv^(k+1) * bouquet M ≠ 0 := by
    intro eq
    have he := congrArg reduceT eq
    simp at he
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)
  rw [add_right_comm L M R,add_right_comm L' M R'] at ht
  have hs := add_right_cancel ht
  have hp := congrArg bouquet hs
  rw [bouquet_add,bouquet_add] at hp
  have hz : (bouquet L - bouquet L') * (bouquet L - bouquet R') = 0 := by
    linear_combination bouquet L * hv - hp
  rcases mul_eq_zero.mp hz with ha|ha
  · have hl := fan_inj h.gl t.gl (by have := h.hl;omega) (by have := t.hl;omega) (sub_eq_zero.mp ha)
    subst L'
    exact Or.inl ⟨rfl,rfl,add_left_cancel hs⟩
  have hl := fan_inj h.gl t.gr (by have := h.hl;omega) (by have := t.hr;omega) (sub_eq_zero.mp ha)
  subst R'
  rw [add_comm L' L] at hs
  exact Or.inr ⟨rfl,rfl,add_left_cancel hs⟩

theorem compare_forms (h : Regular L M R k l) (t : Regular L' M' R' k l)
    (e : headValue L M R k l = headValue L' M' R' k l)
    (s : signal L M R k l = signal L' M' R' k l)
    (v : middlePart L M R k l = middlePart L' M' R' k l)
    (hc : L.card+M.card = L'.card+M'.card)
    (ht : L+M+R = L'+M'+R') :
    (L = L' ∧ M = M' ∧ R = R') ∨ (k = l ∧ L = R' ∧ M = M' ∧ R = L') := by
  by_cases hr : R.card = L.card
  · by_cases hr' : R'.card = L'.card
    · by_cases hk : k = l
      · subst l
        exact (tied h t v hr hr' hc ht).imp_right (fun p => ⟨rfl,p⟩)
      exact Or.inl (both_equal h t e s hr hr' hc ht hk)
    exact (no_mixing t h e.symm s.symm hr' hr).elim
  by_cases hr' : R'.card = L'.card
  · exact (no_mixing h t e s hr hr').elim
  exact Or.inl (non_tied h t e v hr hr' hc ht)

theorem reconstruct_three (ht : G.IsTree) (hu : J.IsTree)
    (hb : (hubs G).card = 3) (hc : UniformPendant.same G J) : Nonempty (G ≃g J) := by
  have hn := same_order hc
  subst m
  have hs := recover ht hu hc
  have eg := stats ht hu hs
  have hJ : (hubs J).card = 3 := (eg.degrees (3 ≤ ·)).symm.trans hb
  obtain ⟨L,M,R,k,l,f,h⟩ := layout ht hb
  obtain ⟨L',M',R',k',l',g,t⟩ := layout hu hJ
  have e := invariance Xv Yv eg
  rw [f.polynomial ht,g.polynomial hu] at e
  obtain ⟨rfl,rfl,he,hn,ha,hm⟩ := regular_eq h t e
  have hv := f.signal_value ht h.hl h.hm h.hr
  rw [mark_eq ht hu hs,he,g.signal_value hu t.hl t.hm t.hr] at hv
  have eq := mul_left_cancel₀ nu (add_left_cancel hv.symm)
  rcases compare_forms h t ha eq hm hn he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Form.iso ht hu f g
  exact Form.iso ht hu f (g.flip hu)

end ThreeBoughs
end


theorem Conjectures.ChromaticTrees.ThreeBranchingReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → branchCount T = 3 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount n m T T' ht hu hb he
  exact ThreeBoughs.reconstruct_three ht hu hb he
