import Mathlib

/- Hamilton cycles in abelian Cayley graphs and Cartesian products.

The walk and permutation formulations are related using the positions
visited by a closed walk. The quotient argument follows one full turn
and then translates the orbit by its total increment.

The two-generator argument uses square exchanges. Connectivity can
be checked by summing differences of an integer function constant
along edges of one color, first along the original cyclic subgroups
and then across them.

For the product theorem of Aubert and Schneider (1982) we give a strip
construction. One of the old factors connects the layers with alternating
exchanges at two consecutive edges. Along the other factor, a column
records the incoming, outgoing and vertical edge colors. For heights
three and four, the tables below give explicit certificates of connectivity
and of repeatable two-column insertions. The latter permit arbitrary
distances between the distinguished columns. The number of layers
then increases by two via the same alternating four-edge path.
-/

section


namespace HamDecomp
def HasHamiltonDecomp {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

def PermDecomp {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (π : Fin k → Equiv.Perm V),
    (∀ i, (π i).IsCycleOn (Set.univ : Set V)) ∧
    (∀ i x, G.Adj x (π i x)) ∧
    (∀ i j, (i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x)) ∧
    (∀ e ∈ G.edgeSet, ∃ i x, e = s(x, π i x))
end HamDecomp

end

section

open SimpleGraph
namespace HamDecomp
variable {A : Type} [AddCommGroup A]

lemma walk_mem {s : Set A} {x y : A} (w : (addCayley s).Walk x y) :
    y - x ∈ AddSubgroup.closure s := by
  induction w with
  | nil => simp
  | @cons x z y adj w ih =>
    have hz : z - x ∈ AddSubgroup.closure s := by
      rcases ((addCayley_adj s x z).mp adj).2 with h|h
      · rw [sub_eq_neg_add]
        exact AddSubgroup.subset_closure h
      · rw [show z - x = -(-z+x) by abel]
        exact (AddSubgroup.closure s).neg_mem (AddSubgroup.subset_closure h)
    rw [show y - x = y - z + (z - x) by abel]
    exact (AddSubgroup.closure s).add_mem ih hz

lemma reachable_closure {s : Set A} {g : A} (hg : g ∈ AddSubgroup.closure s) :
    ∀ x, (addCayley s).Reachable x (x+g) := by
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    intro x
    by_cases he : x=x+g
    · rw [← he]
    exact Adj.reachable ((addCayley_adj' s x (x+g)).mpr ⟨he,g,hg,Or.inl rfl⟩)
  | zero => intro x; rw [add_zero]
  | add a b ha hb iha ihb =>
    intro x
    rw [← add_assoc]
    exact (iha x).trans (ihb _)
  | neg a ha ih =>
    intro x
    have h := (ih (x+ -a)).symm
    rw [add_assoc,neg_add_cancel,add_zero] at h
    exact h

lemma connected_iff (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) :
    (SimpleGraph.addCayley (S : Set A)).Connected ↔ AddSubgroup.closure (S : Set A) = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    obtain ⟨w⟩ := h.preconnected 0 x
    simpa using walk_mem w
  · intro h
    refine ⟨?_⟩
    intro x y
    have hg : y - x ∈ AddSubgroup.closure (S : Set A) := by rw [h]; trivial
    simpa [show x + (y - x) = y by abel] using reachable_closure hg x

end HamDecomp

end

section

open SimpleGraph SimpleGraph.Walk Equiv.Perm
namespace HamDecomp
variable {V : Type} {G : SimpleGraph V}

lemma aligned_edges {x : V} (c : G.Walk x x) (π : Equiv.Perm V)
    (next : ∀ i < c.length, π (c.getVert i) = c.getVert (i+1))
    (all : ∀ v, ∃ i < c.length, c.getVert i = v) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ v, e = s(v,π v) := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    refine ⟨c.getVert i,?_⟩
    rw [← he,getElem_edges hi,next i (by rwa [length_edges] at hi)]
  · rintro ⟨v,rfl⟩
    obtain ⟨i,hi,rfl⟩ := all v
    refine List.mem_iff_getElem.mpr ⟨i,by rwa [length_edges],?_⟩
    rw [getElem_edges,next i hi]

lemma build_walk (f : ℕ → V) (n : ℕ) (adj : ∀ i, G.Adj (f i) (f (i+1))) :
    ∃ w : G.Walk (f 0) (f n), w.length = n ∧ ∀ i ≤ n, w.getVert i = f i := by
  induction n generalizing f with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro i hi
    rw [show i = 0 from by omega,getVert_zero]
  | succ n ih =>
    obtain ⟨w,hlen,hv⟩ := ih (fun i => f (i+1)) (fun i => adj (i+1))
    refine ⟨.cons (adj 0) w,by rw [length_cons,hlen],?_⟩
    intro i hi
    cases i with
    | zero => rw [getVert_zero]
    | succ i =>
      rw [getVert_cons_succ]
      exact hv i (by omega)

lemma all_cycle (π : Equiv.Perm V) (x : V) (hc : ∀ y, π.SameCycle x y) :
    π.IsCycleOn Set.univ := by
  refine ⟨?_,fun a _ b _ => (hc a).symm.trans (hc b)⟩
  refine ⟨fun a _ => Set.mem_univ _,π.injective.injOn,?_⟩
  intro y _
  obtain ⟨z,hz⟩ := π.surjective y
  exact ⟨z,Set.mem_univ _,hz⟩

variable [Fintype V] [DecidableEq V]

lemma to_perm {x : V} (c : G.Walk x x) (h : c.IsHamiltonianCycle) :
    ∃ π : Equiv.Perm V, π.IsCycleOn Set.univ ∧ (∀ v, G.Adj v (π v)) ∧
      ∀ e, e ∈ c.edges ↔ ∃ v, e = s(v,π v) := by
  let left : Fin c.length ≃ V :=
    (finCongr (h.length_eq.trans h.isHamiltonian_dropLast.length_support.symm)).trans
      h.isHamiltonian_dropLast.getVertEquiv
  let right : Fin c.length ≃ V :=
    (finCongr (h.length_eq.trans h.isHamiltonian_tail.length_support.symm)).trans
      h.isHamiltonian_tail.getVertEquiv
  let π : Equiv.Perm V := left.symm.trans right
  have hl (i : Fin c.length) : left i = c.getVert i.val :=
    getVert_dropLast i.isLt
  have hr (i : Fin c.length) : right i = c.getVert (i.val+1) := getVert_tail _
  have next (i : ℕ) (hi : i < c.length) : π (c.getVert i) = c.getVert (i+1) := by
    have aux : π (left ⟨i,hi⟩) = right ⟨i,hi⟩ := by simp [π]
    exact (congrArg π (hl ⟨i,hi⟩)).symm.trans (aux.trans (hr _))
  have all (v : V) : ∃ i < c.length, c.getVert i = v := by
    obtain ⟨i,hi⟩ := left.surjective v
    exact ⟨i.val,i.isLt,(hl i).symm.trans hi⟩
  refine ⟨π,all_cycle π x ?_,?_,aligned_edges c π next all⟩
  · intro v
    obtain ⟨i,hi,rfl⟩ := all v
    induction i with
    | zero => rw [getVert_zero]
    | succ i ih =>
      rw [← next i (by omega)]
      exact (ih (by omega)).apply_right
  · intro v
    obtain ⟨i,hi,rfl⟩ := all v
    rw [next i hi]
    exact c.adj_getVert_succ hi

lemma to_walk (π : Equiv.Perm V) (hπ : π.IsCycleOn Set.univ)
    (ha : ∀ x, G.Adj x (π x)) (hn : 3 ≤ Fintype.card V) (x : V) :
    ∃ c : G.Walk x x, c.IsHamiltonianCycle ∧
      ∀ e, e ∈ c.edges ↔ ∃ v, e = s(v,π v) := by
  let n := Fintype.card V
  let f (i : ℕ) := (π ^ i) x
  have next (i : ℕ) : π (f i) = f (i+1) := by simp [f,pow_succ']
  have adj (i : ℕ) : G.Adj (f i) (f (i+1)) := by rw [← next]; exact ha _
  have hf : π.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa
  have h0 : f 0 = x := by simp [f]
  have hend : f n = x := by simpa [n,f] using hf.pow_card_apply (Finset.mem_univ x)
  obtain ⟨w,hw,hw'⟩ := build_walk f n adj
  let c := w.copy h0 hend
  have hc : c.length = n := by rw [show c = _ from rfl,length_copy,hw]
  have hget (i : ℕ) (hi : i ≤ n) : c.getVert i = f i := (w.getVert_copy i h0 hend).trans (hw' i hi)
  have all (v : V) : ∃ i < c.length, c.getVert i = v := by
    obtain ⟨i,hi,he⟩ := hf.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ v)
    rw [Finset.card_univ] at hi
    exact ⟨i,hc.symm ▸ hi,(hget i hi.le).trans he⟩
  have hn' : 3 ≤ n := hn
  refine ⟨c,?_,aligned_edges c π ?_ all⟩
  · rw [isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card,
      Nat.card_eq_fintype_card,isHamiltonian_iff_support_get_bijective,
      Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
    have ht : c.tail.support.length = n := by rw [length_support,length_tail,hc]; omega
    refine ⟨⟨?_,ht⟩,hn⟩
    have get_eq (i : Fin c.tail.support.length) : c.tail.support.get i = π (f i.val) := by
      have hi := i.isLt
      have hlen := length_support c.tail
      rw [List.get_eq_getElem,← getVert_eq_support_getElem c.tail (n:=i.val) (by omega),getVert_tail,
        hget _ (by omega), next]
    intro i j eq
    rw [get_eq,get_eq] at eq
    apply Fin.ext
    apply hf.injOn_pow_apply (Finset.mem_univ x) _ _ (π.injective eq)
    · rw [Set.mem_Iio,Finset.card_univ]
      exact i.isLt.trans_eq ht
    · rw [Set.mem_Iio,Finset.card_univ]
      exact j.isLt.trans_eq ht
  · intro i hi
    rw [hc] at hi
    rw [hget i hi.le,hget (i+1) hi,next]

lemma perm_iff (G : SimpleGraph V) (k : ℕ) (hn : 3 ≤ Fintype.card V) :
    HasHamiltonDecomp G k ↔ PermDecomp G k := by
  constructor
  · rintro ⟨u,c,hc,hd,he⟩
    choose π hp ha hm using fun i => to_perm (c i) (hc i)
    refine ⟨π,hp,ha,?_,?_⟩
    · intro i j hij x
      have hx := (hm j s(x,π j x)).mpr ⟨x,rfl⟩
      have hx' := hd j i hij.symm _ hx
      constructor
      · intro eq
        exact hx' ((hm i _).mpr ⟨x,by rw [eq]⟩)
      · intro eq
        exact hx' ((hm i _).mpr ⟨(π i)⁻¹ x,by
          rw [eq,Equiv.Perm.inv_def]
          simp⟩)
    · intro e h
      obtain ⟨i,hi⟩ := he e h
      exact ⟨i,(hm i e).mp hi⟩
  · rintro ⟨π,hp,ha,hd,he⟩
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    choose c hc hm using fun i => to_walk (π i) (hp i) (ha i) hn u
    refine ⟨fun _ => u,c,hc,?_,?_⟩
    · intro i j hij e h hi
      obtain ⟨x,rfl⟩ := (hm i e).mp h
      obtain ⟨y,hy⟩ := (hm j _).mp hi
      rcases Sym2.eq_iff.mp hy with ⟨rfl,h⟩ | ⟨h,h'⟩
      · exact (hd i j hij _).1 h.symm
      · exact (hd i j hij y).2 (by rw [← h,← h',Equiv.Perm.inv_def]; simp)
    · intro e h
      obtain ⟨i,x,hx⟩ := he e h
      exact ⟨i,(hm i e).mpr ⟨x,hx⟩⟩
end HamDecomp

end

section

open SimpleGraph Equiv.Perm
namespace HamDecomp

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q]
variable (q : A →+ Q) (σ : Equiv.Perm Q) (step : Q → A)
  (hp : ∀ a, q (step a) = σ a - a)

def lifted : Equiv.Perm A where
  toFun x := x + step (q x)
  invFun x := x - step (σ.symm (q x))
  left_inv x := by
    dsimp only
    have h := hp (q x)
    rw [map_add,h,show q x + (σ (q x) - q x) = σ (q x) by abel,
        σ.symm_apply_apply,add_sub_cancel_right]
  right_inv x := by
    dsimp only
    have h := hp (σ.symm (q x))
    rw [map_sub,h,σ.apply_symm_apply,sub_sub_cancel,sub_add_cancel]

include hp in
lemma lift_proj (x : A) : q (lifted q σ step hp x) = σ (q x) := by
  change q (x + step (q x)) = _
  rw [map_add,hp]
  abel

include hp in
lemma lift_proj_pow (x : A) (n : ℕ) :
    q ((lifted q σ step hp ^ n) x) = (σ ^ n) (q x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' σ,Equiv.Perm.mul_apply,lift_proj,ih,Equiv.Perm.mul_apply]

include hp in
lemma lift_pow (x : A) (n : ℕ) :
    (lifted q σ step hp ^ n) x =
      x + ∑ i ∈ Finset.range n, step ((σ ^ i) (q x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Finset.sum_range_succ,← add_assoc]
    change (lifted q σ step hp ^ n) x + step (q ((lifted q σ step hp ^ n) x)) = _
    rw [lift_proj_pow,ih]

omit [AddCommGroup Q] in
lemma cycle_sum [Fintype Q] (hs : σ.IsCycleOn Set.univ) (a : Q) :
    (∑ i ∈ Finset.range (Fintype.card Q), step ((σ ^ i) a)) = finsum step := by
  classical
  have h : σ.IsCycleOn ((Finset.univ : Finset Q) : Set Q) := by simpa
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_bij (fun i _ => (σ ^ i) a)
  · exact fun _ _ => Finset.mem_univ _
  · intro i hi j hj eq
    apply h.injOn_pow_apply (Finset.mem_univ a) _ _ eq
    · simpa only [Set.mem_Iio,Finset.card_univ] using (Finset.mem_range.mp hi)
    · simpa only [Set.mem_Iio,Finset.card_univ] using (Finset.mem_range.mp hj)
  · intro b hb
    obtain ⟨n,hn,e⟩ := h.exists_pow_eq (Finset.mem_univ a) hb
    exact ⟨n,Finset.mem_range.mpr (by simpa using hn),e⟩
  · exact fun _ _ => rfl

lemma additive_cycle (π : Equiv.Perm A) (u : A)
    (hu : ∀ x, π.SameCycle x (x+u)) {t : A} (ht : t ∈ AddSubgroup.closure ({u} : Set A)) :
    ∀ x, π.SameCycle x (x+t) := by
  induction ht using AddSubgroup.closure_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact hu
  | zero => intro x; rw [add_zero]
  | add a b ha hb iha ihb =>
    intro x
    rw [← add_assoc]
    exact (iha x).trans (ihb _)
  | neg a ha ih =>
    intro x
    have h := (ih (x+ -a)).symm
    rw [add_assoc,neg_add_cancel,add_zero] at h
    exact h

include hp in
lemma lift_cycle [Fintype Q] (hs : σ.IsCycleOn Set.univ)
    (ht : ∀ x, q x = 0 → x ∈ AddSubgroup.closure ({finsum step} : Set A)) :
    (lifted q σ step hp).IsCycleOn Set.univ := by
  classical
  let π := lifted q σ step hp
  have h : σ.IsCycleOn ((Finset.univ : Finset Q) : Set Q) := by simpa
  have hu (x : A) : π.SameCycle x (x+finsum step) := by
    rw [← cycle_sum σ step hs (q x),← lift_pow q σ step hp x]
    exact SameCycle.rfl.pow_right
  apply all_cycle π 0
  intro y
  obtain ⟨n,_,hn⟩ := h.exists_pow_eq (Finset.mem_univ (q 0)) (Finset.mem_univ (q y))
  let x := (π ^ n) 0
  have hxy : q x = q y := (lift_proj_pow q σ step hp 0 n).trans hn
  have hc := additive_cycle π _ hu (ht (y - x) (by rw [map_sub,hxy,sub_self])) x
  rw [show x + (y-x) = y by abel] at hc
  exact SameCycle.rfl.pow_right.trans hc

lemma lift_coverage {k : ℕ} (S : Finset A)
    (hneg : ∀ s ∈ S, -s ∈ S)
    (hker : ∀ s ∈ S, q s ≠ 0)
    (inj : Set.InjOn q (S : Set A))
    (σ : Fin k → Equiv.Perm Q) (step : Fin k → Q → A)
    (hs : ∀ i a, step i a ∈ S)
    (hp : ∀ i a, q (step i a) = σ i a - a)
    (hc : ∀ e ∈ (addCayley (q '' (S : Set A))).edgeSet, ∃ i a, e = s(a,σ i a)) :
    ∀ e ∈ (addCayley (S : Set A)).edgeSet, ∃ i x, e = s(x,lifted q (σ i) (step i) (hp i) x) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    have hyx : y - x ∈ S := by
      rcases ((addCayley_adj _ x y).mp ((mem_edgeSet _).mp h)).2 with ht|ht
      · rwa [sub_eq_neg_add]
      · rw [show y - x = -(-y + x) by abel]
        exact hneg _ ht
    have hyx' : x - y ∈ S := by
      rw [← neg_sub]
      exact hneg _ hyx
    have hne : q x ≠ q y := by
      intro e
      exact hker _ hyx (by rw [map_sub,e,sub_self])
    have hqq : s(q x,q y) ∈ (addCayley (q '' (S : Set A))).edgeSet := by
      apply (mem_edgeSet _).mpr
      exact (addCayley_adj _ _ _).mpr ⟨hne,Or.inl ⟨_,hyx,by rw [map_sub,sub_eq_neg_add]⟩⟩
    obtain ⟨i,a,eq⟩ := hc _ hqq
    rcases Sym2.eq_iff.mp eq with ⟨ex,ey⟩|⟨ex,ey⟩
    · have hn : step i (q x) = y - x :=
        inj (hs _ _) hyx (by rw [hp,map_sub,ex,ey])
      refine ⟨i,x,?_⟩
      change s(x,y) = s(x,x+step i (q x))
      rw [hn,show x+(y-x)=y by abel]
    · have hn : step i (q y) = x - y :=
        inj (hs _ _) hyx' (by rw [hp,map_sub,ey,ex])
      refine ⟨i,y,?_⟩
      change s(x,y) = s(y,y+step i (q y))
      rw [hn,show y+(x-y)=x by abel,Sym2.eq_swap]

lemma quotient_lift :
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
        (K : AddSubgroup A) (S : Finset A) (k : ℕ),
      (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → (∀ s ∈ S, s ∉ K) →
      Set.InjOn ⇑(QuotientAddGroup.mk' K) (S : Set A) →
      3 ≤ Nat.card (A ⧸ K) →
      (∃ (σ : Fin k → Equiv.Perm (A ⧸ K)) (step : Fin k → (A ⧸ K) → A),
        (∀ i, (σ i).IsCycleOn (Set.univ : Set (A ⧸ K))) ∧
        (∀ i q, step i q ∈ S) ∧
        (∀ i q, QuotientAddGroup.mk' K (step i q) = σ i q - q) ∧
        (∀ i j, i ≠ j → ∀ q, σ j q ≠ σ i q ∧ σ j q ≠ (σ i)⁻¹ q) ∧
        (∀ e ∈ (SimpleGraph.addCayley (⇑(QuotientAddGroup.mk' K) '' (S : Set A))).edgeSet,
          ∃ i q, e = s(q, σ i q)) ∧
        (∀ i, AddSubgroup.closure ({finsum (step i)} : Set A) = K)) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) := by
  intro A _ _ _ K S k h0 hneg hker inj hcard h
  classical
  obtain ⟨σ,step,hs,ht,hp,hd,hc,hcl⟩ := h
  let q := QuotientAddGroup.mk' K
  let π (i : Fin k) := lifted q (σ i) (step i) (hp i)
  have hA : 3 ≤ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard.trans (Nat.card_le_card_of_surjective q (QuotientAddGroup.mk'_surjective K))
  apply (perm_iff _ _ hA).mpr
  refine ⟨π,?_,?_,?_,?_⟩
  · let := Fintype.ofFinite (A ⧸ K)
    intro i
    apply lift_cycle q (σ i) (step i) (hp i) (hs i)
    intro x hx
    rw [hcl i]
    exact (QuotientAddGroup.eq_zero_iff x).mp hx
  · intro i x
    apply (addCayley_adj' _ _ _).mpr
    refine ⟨?_,step i (q x),ht _ _,Or.inl rfl⟩
    intro he
    change x = x + step i (q x) at he
    have hz : step i (q x) = 0 := (add_left_cancel (he.symm.trans (add_zero x).symm))
    exact h0 (hz ▸ ht i (q x))
  · intro i j hij x
    obtain ⟨hne,hne'⟩ := hd i j hij (q x)
    constructor
    · intro e
      have eq := congrArg q e
      rw [show π j = _ from rfl,show π i = _ from rfl,lift_proj,lift_proj] at eq
      exact hne eq
    · intro e
      have ex : π i (π j x) = x := by rw [e,Equiv.Perm.inv_def]; simp
      have eq := congrArg q ex
      change q (lifted q (σ i) (step i) (hp i) (lifted q (σ j) (step j) (hp j) x)) = q x at eq
      rw [lift_proj,lift_proj] at eq
      apply hne'
      rw [Equiv.Perm.inv_def]
      exact (σ i).eq_symm_apply.mpr eq
  · exact lift_coverage q S hneg
      (fun s h hs => hker s h ((QuotientAddGroup.eq_zero_iff s).mp hs)) inj σ step ht hp hc

end HamDecomp

end

section


namespace HamDecomp
open SimpleGraph Equiv
variable {V : Type} {H : SimpleGraph V}

def Two (H : SimpleGraph V) : Prop :=
  ∀ x, ∃ a b, a ≠ b ∧ ∀ y, H.Adj x y ↔ y = a ∨ y = b

lemma Two.neighbors (h : Two H) {x a b : V} (ha : H.Adj x a) (hb : H.Adj x b)
    (hab : a ≠ b) (y : V) : H.Adj x y ↔ y = a ∨ y = b := by
  obtain ⟨u,v,_,he⟩ := h x
  rw [he] at ha hb ⊢
  grind

lemma Two.walk (h : Two H) (x : V) :
    ∃ f : ℕ → V, (∀ i, H.Adj (f i) (f (i+1))) ∧ ∀ i, f i ≠ f (i+2) := by
  have e : ∀ a b, H.Adj a b → ∃ c, H.Adj b c ∧ a ≠ c := by
    intro a b ab
    obtain ⟨u,v,ne,he⟩ := h b
    by_cases eq : a = u
    · exact ⟨v, (he v).mpr (.inr rfl), by rwa [eq]⟩
    exact ⟨u,(he u).mpr (.inl rfl),eq⟩
  choose next hn he using e
  let step (d : H.Dart) : H.Dart := ⟨(d.snd,next _ _ d.adj),hn _ _ d.adj⟩
  obtain ⟨u,_,_,hu⟩ := h x
  let start : H.Dart := ⟨(x,u),(hu u).mpr (.inl rfl)⟩
  let d (n : ℕ) := step^[n] start
  have st (n : ℕ) : d (n+1) = step (d n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (d n).fst,?_,?_⟩
  · intro i
    dsimp only
    rw [st]
    exact (d i).adj
  intro i
  change (d i).fst ≠ (d (i+1+1)).fst
  rw [st,st]
  exact he _ _ (d i).adj

lemma Two.noReverse (h : Two H) {f : ℕ → V} (a : ∀ i, H.Adj (f i) (f (i+1)))
    (ne : ∀ i, f i ≠ f (i+2)) (i j : ℕ) (e : f i = f (j+1)) (g : f (i+1) = f j) :
    False := by
  suffices p : ∀ d i j : ℕ, j = i+d → f i = f (j+1) → f (i+1) = f j → False by
    rcases le_total i j with lt | lt
    · exact p (j-i) i j (by omega) e g
    exact p (i-j) j i (by omega) g.symm e.symm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b c bd eb gb
    by_cases z : d=0
    · rw [show c=b by omega] at eb
      exact (a b).ne eb
    by_cases zn : d=1
    · rw [show c=b+1 by omega] at eb
      exact ne b eb
    have eq := h.neighbors (a (c-1)).symm
      (show H.Adj (f (c-1+1)) (f (c+1)) by rw [show c-1+1=c by omega]; exact a c)
      (by rw [show c+1=c-1+2 by omega]; exact ne _) (f (b+2))
    rw [show c-1+1=c by omega, ← gb,← eb] at eq
    have hh := (eq.mp (a (b+1))).resolve_right (ne b).symm
    exact ih (d-2) (by omega) (b+1) (c-1) (by omega) (by rwa [show c-1+1=c by omega]) hh

lemma Two.nextSame (h : Two H) {f : ℕ → V} (a : ∀ i, H.Adj (f i) (f (i+1)))
    (ne : ∀ i, f i ≠ f (i+2)) (i j : ℕ) (e : f i = f j) : f (i+1) = f (j+1) := by
  have sub (b c : ℕ) (hc : 0 < c) (bc : f b = f c) : f (b+1) = f (c+1) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    have hp := h.neighbors (a c).symm (a (c+1)) (ne c) (f (b+1))
    rw [← bc] at hp
    exact (hp.mp (a b)).resolve_left (h.noReverse a ne b c bc)
  by_cases hj : 0 < j
  · exact sub i j hj e
  by_cases hi : 0 < i
  · exact (sub j i hi e.symm).symm
  rw [show i=j by omega]

lemma closedCover (hc : H.Connected) (p : V → Prop) (base : ∃ v, p v)
    (go : ∀ u, p u → ∀ v, H.Adj u v → p v) : ∀ v, p v := by
  obtain ⟨x,hx⟩ := base
  intro v
  obtain ⟨w⟩ := hc x v
  induction w with
  | nil => assumption
  | cons e _ ih => exact ih (go _ hx _ e)


lemma Two.orient [Finite V] (h : Two H) (hc : H.Connected) :
    ∃ p : Perm V, p.IsCycleOn Set.univ ∧
      ∀ x y, H.Adj x y ↔ y = p x ∨ y = p⁻¹ x := by
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨f,a,ne⟩ := h.walk x
  obtain ⟨i,j,ij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have start : ∃ i j, i < j ∧ f i = f j := by
    rcases ij.lt_or_gt with h|h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  obtain ⟨r,t,rt,eq⟩ := start
  let p (v : V) := ∃ i, r ≤ i ∧ f i = v
  have ahead (v) (hv : p v) : ∃ i, r ≤ i ∧ f (i+1) = v := by
    obtain ⟨b,rb,rfl⟩ := hv
    by_cases he : b = r
    · exact ⟨t-1,by omega,by rw [show t-1+1=t by omega,he,eq]⟩
    exact ⟨b-1,by omega,by rw [show b-1+1=b by omega]⟩
  have all : ∀ v, p v := by
    refine closedCover hc p ⟨_,r,le_rfl,rfl⟩ ?_
    intro u hu v hv
    obtain ⟨i,le,rfl⟩ := ahead u hu
    rcases (h.neighbors (a i).symm (a (i+1)) (ne i) v).mp hv with rfl|rfl
    · exact ⟨i,le,rfl⟩
    · exact ⟨i+2,by omega,rfl⟩
  choose index _ hi using (show ∀ v, p v from all)
  let q (u : V) := f (index u + 1)
  have he (i : ℕ) : q (f i) = f (i+1) := h.nextSame a ne _ _ (hi _)
  have sur : Function.Surjective q := by
    intro u
    obtain ⟨i,_,rfl⟩ := ahead u (all u)
    exact ⟨f i,he i⟩
  let σ : Perm V := Equiv.ofBijective q ⟨(Finite.injective_iff_surjective).mpr sur,sur⟩
  have hs (i) : σ (f i) = f (i+1) := he i
  have cycle (i) : σ.SameCycle (f 0) (f i) := by
    induction i with
    | zero => exact .rfl
    | succ i ih => rw [← hs]; exact ih.apply_right
  refine ⟨σ,⟨Set.bijOn_univ.mpr σ.bijective,?_⟩,?_⟩
  · intro u _ v _
    rw [← hi u,← hi v]
    exact (cycle _).symm.trans (cycle _)
  intro u v
  obtain ⟨i,_,rfl⟩ := ahead u (all u)
  have inv : σ⁻¹ (f (i+1)) = f i := by rw [← hs]; simp
  rw [h.neighbors (a i).symm (a (i+1)) (ne i) v, inv, hs, or_comm]

theorem factorDecomp [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (P : Fin k → SimpleGraph V) (pc : ∀ i, (P i).Connected) (pr : ∀ i, Two (P i))
    (cov : ∀ x y, G.Adj x y ↔ ∃ i, (P i).Adj x y)
    (dis : ∀ i j, i ≠ j → ∀ x y, (P i).Adj x y → ¬ (P j).Adj x y) :
    PermDecomp G k := by
  choose σ sc se using fun i => (pr i).orient (pc i)
  have e (i) (x) : (P i).Adj x (σ i x) := (se i x _).mpr (.inl rfl)
  refine ⟨σ,sc,fun i x => (cov _ _).mpr ⟨i,e i x⟩,?_,?_⟩
  · intro i j ne x
    have nj : ¬ (P i).Adj x (σ j x) := dis j i ne.symm _ _ (e j x)
    rw [se,not_or] at nj
    exact nj
  intro ed
  induction ed using Sym2.inductionOn with
  | _ x y =>
    intro hed
    obtain ⟨i,ei⟩ := (cov x y).mp (G.mem_edgeSet.mp hed)
    rcases (se i x y).mp ei with rfl|rfl
    · exact ⟨i,x,rfl⟩
    exact ⟨i,(σ i)⁻¹ x,by simp⟩

theorem twoDecomp [Fintype V] {G P Q : SimpleGraph V} (pc : P.Connected)
    (qc : Q.Connected) (pr : Two P) (qr : Two Q)
    (cov : ∀ x y, G.Adj x y ↔ P.Adj x y ∨ Q.Adj x y)
    (dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y) : PermDecomp G 2 := by
  refine factorDecomp ![P,Q] ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exact pc; exact qc
  · intro i; fin_cases i; exact pr; exact qr
  · intro x y; simp [Fin.exists_fin_two,cov]
  intro i j ne x y
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact dis x y | exact fun e f => dis x y f e

theorem threeDecomp [Fintype V] {G P Q T : SimpleGraph V} (pc : P.Connected)
    (qc : Q.Connected) (tc : T.Connected) (pr : Two P) (qr : Two Q) (tr : Two T)
    (cov : ∀ x y, G.Adj x y ↔ P.Adj x y ∨ Q.Adj x y ∨ T.Adj x y)
    (dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y)
    (dpt : ∀ x y, P.Adj x y → ¬ T.Adj x y)
    (dqt : ∀ x y, Q.Adj x y → ¬ T.Adj x y) : PermDecomp G 3 := by
  refine factorDecomp ![P,Q,T] ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exact pc; exact qc; exact tc
  · intro i; fin_cases i; exact pr; exact qr; exact tr
  · intro x y; simp [Fin.exists_fin_succ,cov]
  intro i j ne x y
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact dis x y
    | exact dpt x y
    | exact dqt x y
    | exact fun e f => dis x y f e
    | exact fun e f => dpt x y f e
    | exact fun e f => dqt x y f e

end HamDecomp


end

section

namespace HamDecomp
open SimpleGraph
variable {V : Type}

/-- A four-edge alternating path and the two Hamilton factors containing it. -/
structure Setup (G R B : SimpleGraph V) (t v x u w : V) : Prop where
  cr : R.Connected
  cb : B.Connected
  tr : Two R
  tb : Two B
  cover : ∀ a b, G.Adj a b ↔ R.Adj a b ∨ B.Adj a b
  dis : ∀ a b, R.Adj a b → ¬ B.Adj a b
  pos : [t,v,x,u,w].Nodup
  tv : R.Adj t v
  vx : B.Adj v x
  xu : B.Adj x u
  uw : R.Adj u w

def Expandable (G : SimpleGraph V) (t v x u : V) (m : ℕ) [NeZero m] : Prop :=
  ∃ P Q T : SimpleGraph (Fin m × V),
    P.Connected ∧ Q.Connected ∧ T.Connected ∧ Two P ∧ Two Q ∧ Two T ∧
    (∀ a b, (boxProd (cycleGraph m) G).Adj a b ↔ P.Adj a b ∨ Q.Adj a b ∨ T.Adj a b) ∧
    (∀ a b, P.Adj a b → ¬ Q.Adj a b) ∧ (∀ a b, P.Adj a b → ¬ T.Adj a b) ∧
    (∀ a b, Q.Adj a b → ¬ T.Adj a b) ∧
    (∀ y, P.Adj (0,y) (1,y) ↔ y = t ∨ y = v) ∧
    (∀ y, Q.Adj (0,y) (1,y) ↔ y = x ∨ y = u)
end HamDecomp

end

section

namespace HamDecomp
open SimpleGraph Equiv
variable {V : Type}

def tags [DecidableEq V] (t v x u y : V) : ℕ :=
  if y = v then 1 else if y = t then 2 else if y = x then 3 else if y = u then 4 else 0

def layout (a b c : ℕ) : List ℕ :=
  [1,2] ++ List.replicate a 0 ++ [3] ++ List.replicate b 0 ++ [4] ++ List.replicate c 0

structure Cylinder [DecidableEq V] (G R B : SimpleGraph V) (t v x u w : V)
    (ρ : Perm V) (xs : List V) (a b c : ℕ) : Prop extends Setup G R B t v x u w where
  adj : ∀ p q, R.Adj p q ↔ q = ρ p ∨ p = ρ q
  anti : ∀ p, p ≠ ρ (ρ p)
  ns : xs.Nodup
  all : ∀ y, y ∈ xs
  chain : (xs ++ [v]).IsChain (fun i j => ρ i = j)
  start : xs.head? = some v
  labels : xs.map (tags t v x u) = layout a b c
  hb : 1 ≤ b
end HamDecomp

end

section

namespace HamDecomp
open SimpleGraph

def BV (m d i : ℕ) : Prop :=
  i+1 < m ∧ (d = 3 ∨ d = 1 ∧ i = 1 ∨ d = 4 ∧ (i = 0 ∨ i = 2))

def BVLink {V : Type} (m : ℕ) (v x u : V) (i : ℕ) (a b : V) : Prop :=
  ((i = 1 ∨ i = 2) ∧ (a = v ∧ b = x ∨ a = x ∧ b = v)) ∨
    ((i ≤ 1 ∨ m = 4) ∧ (a = u ∧ b = x ∨ a = x ∧ b = u))

structure Blue {V : Type} [DecidableEq V] {m : ℕ} [NeZero m]
    (B : SimpleGraph V) (v t x u : V) (Q : SimpleGraph (Fin m × V)) : Prop where
  con : Q.Connected
  two : Two Q
  rule : ∀ (i j : Fin m) (a b : V), Q.Adj (i,a) (j,b) ↔
    (i = j ∧ B.Adj a b ∧ ¬ BVLink m v x u i.val a b) ∨
      a = b ∧ ((j = i+1 ∧ BV m (tags t v x u a) i.val) ∨
        (i = j+1 ∧ BV m (tags t v x u a) j.val))
end HamDecomp

end

section

namespace HamDecomp.Strip

/-- A column of three or four vertices. The first number records its place
in the alternating path. The other numbers encode the sets of rows of
horizontal edges assigned to the third factor on the left and right,
and of vertical edges assigned to the first factor. -/
structure Tile where
  d : ℕ
  l : ℕ
  r : ℕ
  z : ℕ
deriving DecidableEq

def bv (m d i : ℕ) : Bool :=
  decide (i+1 < m ∧ (d = 3 ∨ d = 1 ∧ i = 1 ∨ d = 4 ∧ (i = 0 ∨ i = 2)))

theorem bv_true (m d i : ℕ) : bv m d i = true ↔ BV m d i := by
  simp [bv,BV]

variable {m : ℕ} [NeZero m]
abbrev Col (m : ℕ) := Fin m → Bool

def Tile.legal (m : ℕ) [NeZero m] (t : Tile) : Prop :=
  (t.z.testBit 0 = true ↔ t.d = 1 ∨ t.d = 2) ∧
  ∀ i : Fin m, (t.z.testBit i.val = true → bv m t.d i.val = false) ∧
    ((t.z.testBit i.val).toNat + (t.z.testBit (i-1).val).toNat =
      (t.l.testBit i.val).toNat + (t.r.testBit i.val).toNat)

instance instLegal (m : ℕ) [NeZero m] (t : Tile) : Decidable (t.legal m) := by
  unfold Tile.legal
  infer_instance

def Seq (m : ℕ) [NeZero m] : ℕ → ℕ → List Tile → Prop
| l,r,[] => l = r
| l,r,t::ts => t.l = l ∧ t.legal m ∧ Seq m t.r r ts

instance instSeq (m : ℕ) [NeZero m] (l r : ℕ) (ts : List Tile) :
    Decidable (Seq m l r ts) := by
  induction ts generalizing l with
  | nil => rw [Seq]; infer_instance
  | cons t ts ih =>
    rw [Seq]
    haveI := ih t.r
    infer_instance

def Tile.vert (m : ℕ) (t : Tile) (white : Bool) (i : ℕ) : Bool :=
  if white then !(t.z.testBit i || bv m t.d i) else t.z.testBit i

def Tile.pin (m : ℕ) (t : Tile) (white : Bool) (i : ℕ) : Bool :=
  (t.d == 3) || white && ((t.d == 1 && (i == 1 || i == 2)) ||
    (t.d == 4 && (decide (i ≤ 1) || m == 4)))

structure Step (white : Bool) (X : Col m) (t : Tile) (l y r : Col m) : Prop where
  enter : ∀ i : Fin m, t.l.testBit i.val = white → y i = l i
  exit : ∀ i : Fin m, t.r.testBit i.val = white → y i = r i
  vert : ∀ i : Fin m, t.vert m white i.val = true → y i = y (i+1)
  pin : ∀ i : Fin m, t.pin m white i.val = true → y i = X i

def AllEq (X y : Col m) : Prop := ∀ i, y i = X 0

def Run (white : Bool) (X : Col m) : List Tile → Col m → Col m → Prop → Prop
| [], l,r,p => l = r ∧ p
| t :: ts, l,r,p => ∃ y q p', Step white X t l y q ∧ Run white X ts q r p' ∧
    (p ↔ AllEq X y ∧ p')

def Fixed (m : ℕ) [NeZero m] (ts : List Tile) : Prop :=
  ∀ w (X l : Col m) p, Run w X ts l l p → p

def Refines (m : ℕ) [NeZero m] (ts us : List Tile) : Prop :=
  ∀ w (X l r : Col m) p, Run w X ts l r p → ∃ q, Run w X us l r q ∧ (q → p)

theorem Seq.append {l r k : ℕ} {ts us : List Tile}
    (h : Seq m l k ts) (h' : Seq m k r us) : Seq m l r (ts ++ us) := by
  induction ts generalizing l with
  | nil =>
    rw [Seq] at h
    rwa [List.nil_append,h]
  | cons t ts ih =>
    rw [Seq] at h
    rw [List.cons_append,Seq]
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem runAppend (w) (X l r : Col m) (p : Prop) (ts us : List Tile) :
    Run w X (ts ++ us) l r p ↔
    ∃ y s t, Run w X ts l y s ∧ Run w X us y r t ∧ (p ↔ s ∧ t) := by
  induction ts generalizing l p with
  | nil =>
    simp only [List.nil_append,Run]
    refine ⟨fun h => ⟨l,True,p,⟨rfl,trivial⟩,h,by simp⟩,?_⟩
    rintro ⟨y,s,t,⟨rfl,hs⟩,h,he⟩
    have hp : p = t := propext (by simpa [hs] using he)
    rwa [hp]
  | cons a ts ih =>
    rw [List.cons_append,Run]
    constructor
    · rintro ⟨x,z,q,k,h,hq⟩
      obtain ⟨y,s,t,h1,h2,he⟩ := (ih z q).mp h
      exact ⟨y,AllEq X x ∧ s,t,⟨x,z,s,k,h1,Iff.rfl⟩,h2,by rw [hq,he,and_assoc]⟩
    rintro ⟨y,s,t,h1,h2,he⟩
    rw [Run] at h1
    obtain ⟨x,z,q,k,h,hq⟩ := h1
    exact ⟨x,z,q ∧ t,k,(ih z _).mpr ⟨y,q,t,h,h2,Iff.rfl⟩,by rw [he,hq,and_assoc]⟩

theorem Refines.id (m : ℕ) [NeZero m] (ts : List Tile) : Refines m ts ts :=
  fun _ _ _ _ p h => ⟨p,h,fun h => h⟩

theorem Refines.trans {ts us vs} (h : Refines m ts us) (g : Refines m us vs) :
    Refines m ts vs := by
  intro w X l r p hp
  obtain ⟨q,hq,eq⟩ := h _ _ _ _ _ hp
  obtain ⟨s,hs,es⟩ := g _ _ _ _ _ hq
  exact ⟨s,hs,eq ∘ es⟩

theorem Refines.append {ts us vs ws} (h : Refines m ts us) (g : Refines m vs ws) :
    Refines m (ts ++ vs) (us ++ ws) := by
  intro w X l r p hp
  obtain ⟨y,s,t,h1,h2,he⟩ := (runAppend w X l r p ts vs).mp hp
  obtain ⟨a,ha,ea⟩ := h _ _ _ _ _ h1
  obtain ⟨b,hb,eb⟩ := g _ _ _ _ _ h2
  exact ⟨a ∧ b,(runAppend _ _ _ _ _ _ _).mpr ⟨y,a,b,ha,hb,Iff.rfl⟩,
    fun hh => he.mpr ⟨ea hh.1,eb hh.2⟩⟩

theorem Refines.fixed {ts us} (h : Refines m ts us) (g : Fixed m us) : Fixed m ts := by
  intro w X l p hp
  obtain ⟨q,hq,eq⟩ := h _ _ _ _ _ hp
  exact eq (g _ _ _ _ hq)

def Pump (m : ℕ) [NeZero m] (t : Tile) : Prop :=
  ∃ a b, Seq m t.l t.r (a ++ [t] ++ b) ∧
    (a ++ b).map Tile.d = [0,0] ∧ Refines m (a ++ [t] ++ b) [t]

theorem pumpMore {t : Tile} (p : Pump m t) (ht : t.legal m) (dt : t.d = 0) (n : ℕ) :
    ∃ ts, Seq m t.l t.r ts ∧ ts.map Tile.d = List.replicate (1+2*n) 0 ∧ Refines m ts [t] := by
  induction n with
  | zero => exact ⟨[t],⟨rfl,ht,rfl⟩,by simp [dt],Refines.id _ _⟩
  | succ n ih =>
    obtain ⟨ts,h1,h2,h3⟩ := ih
    obtain ⟨a,b,seq,ds,ref⟩ := p
    have cut {a b : List Tile} {l r} (h : Seq m l r (a ++ t::b)) :
        Seq m l t.l a ∧ Seq m t.r r b := by
      induction a generalizing l with
      | nil => exact ⟨h.1.symm,h.2.2⟩
      | cons z zs hi =>
        have hh := hi h.2.2
        exact ⟨⟨h.1,h.2.1,hh.1⟩,hh.2⟩
    rw [List.append_assoc,List.singleton_append] at seq
    obtain ⟨la,lb⟩ := cut seq
    refine ⟨a ++ ts ++ b,(la.append h1).append lb,?_,
      (((Refines.id _ a).append h3).append (Refines.id _ b)).trans ref⟩
    rw [List.map_append] at ds
    have hh := List.length_append (as:=a.map Tile.d) (bs:=b.map Tile.d)
    rw [ds] at hh
    have ha : a.map Tile.d = List.replicate (a.map Tile.d).length 0 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨rfl,fun z h => by have := ds ▸ List.mem_append_left (b.map Tile.d) h; simpa using this⟩
    have hb : b.map Tile.d = List.replicate (b.map Tile.d).length 0 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨rfl,fun z h => by have := ds ▸ List.mem_append_right (a.map Tile.d) h; simpa using this⟩
    rw [List.map_append,List.map_append,h2,ha,hb,← List.replicate_add,← List.replicate_add]
    simp only [List.length_cons,List.length_nil] at hh
    congr 1
    omega

end HamDecomp.Strip

end

section

namespace HamDecomp.Strip
variable {m : ℕ} [NeZero m]

def HasTiles (m : ℕ) [NeZero m] (ds : List ℕ) : Prop :=
  ∃ ts : List Tile, ts.map Tile.d = ds ∧ (∃ l, Seq m l l ts) ∧ Fixed m ts

def Stretch (m : ℕ) [NeZero m] (l r : ℕ) (ds : List ℕ) (us : List Tile) : Prop :=
  ∃ ts, Seq m l r ts ∧ ts.map Tile.d = ds ∧ Refines m ts us

theorem Stretch.append {ts us : List Tile} {ds es : List ℕ} {l k r}
    (h : Stretch m l k ds ts) (h' : Stretch m k r es us) :
    Stretch m l r (ds ++ es) (ts ++ us) := by
  obtain ⟨x,p1,p2,p3⟩ := h
  obtain ⟨y,q1,q2,q3⟩ := h'
  exact ⟨x ++ y,p1.append q1,by rw [List.map_append,p2,q2],p3.append q3⟩

theorem base (m : ℕ) [NeZero m] (l r : ℕ) (ds : List ℕ) (us : List Tile)
    (h : Seq m l r us) (d : us.map Tile.d = ds) : Stretch m l r ds us :=
  ⟨us,h,d,Refines.id _ _⟩

theorem stretchOne {t : Tile} (h : Pump m t) (l : t.legal m) (d : t.d = 0) (k : ℕ) :
    Stretch m t.l t.r (List.replicate (1+2*k) 0) [t] :=
  pumpMore h l d k

theorem stretchTwo {t : Tile} (h : Pump m t) (l : t.legal m) (d : t.d = 0) (k : ℕ)
    (z : Tile) (h1 : z.legal m) (h2 : z.d = 0) (h3 : t.r = z.l) :
    Stretch m t.l z.r (List.replicate (2+2*k) 0) [t,z] := by
  have b := base m t.r z.r [0] [z] ⟨h3.symm,h1,rfl⟩ (by simp [h2])
  have t' := (stretchOne h l d k).append b
  rw [show 2+2*k=1+2*k+1 by omega,List.replicate_add]
  exact t'

theorem close {ts ds l} (h : Stretch m l l ds ts) (f : Fixed m ts) : HasTiles m ds := by
  obtain ⟨us,seq,ds,ref⟩ := h
  exact ⟨us,ds,⟨l,seq⟩,ref.fixed f⟩

theorem all3 (X y : Col 3) (h0 : y 0 = X 0) (h1 : y 1 = X 0) (h2 : y 2 = X 0) :
    AllEq X y := by intro i; fin_cases i <;> assumption

theorem all4 (X y : Col 4) (h0 : y 0 = X 0) (h1 : y 1 = X 0) (h2 : y 2 = X 0)
    (h3 : y 3 = X 0) : AllEq X y := by intro i; fin_cases i <;> assumption

theorem succRun {w} {X l r : Col m} {p} {t ts} (h : Run w X (t::ts) l r p) :
    ∃ y q p', Step w X t l y q ∧ Run w X ts q r p' ∧ (p ↔ AllEq X y ∧ p') := by
  rwa [Run] at h

theorem emptyRun {w} {X l r : Col m} {p} (h : Run w X [] l r p) : l = r ∧ p := by
  rwa [Run] at h

theorem contract {w} {X l r : Col m} {p : Prop} {t} (y : Col m)
    (step : Step w X t l y r) (hp : AllEq X y → p) :
    ∃ q, Run w X [t] l r q ∧ (q → p) :=
  ⟨AllEq X y,⟨y,r,True,step,⟨rfl,trivial⟩,by simp⟩,hp⟩

end HamDecomp.Strip

end

section

namespace HamDecomp.Strip
open SimpleGraph Equiv

variable {V : Type} {m : ℕ} [NeZero m]

structure Assign [DecidableEq V] (t v x u : V) (ρ : Perm V) (m : ℕ) [NeZero m] (g : V → Tile) : Prop where
  tag : ∀ y, (g y).d = tags t v x u y
  legal : ∀ y, (g y).legal m
  link : ∀ y, (g y).r = (g (ρ y)).l

def Rule (ρ : Perm V) (g : V → Tile) (v x u : V) (white : Bool)
    (P : SimpleGraph (Fin m × V)) : Prop :=
  ∀ (i j : Fin m) (a b : V), P.Adj (i,a) (j,b) ↔
    (i = j ∧ ((b = ρ a ∧ (g a).r.testBit i.val = white) ∨
      (a = ρ b ∧ (g b).r.testBit i.val = white) ∨
      (white = true ∧ BVLink m v x u i.val a b))) ∨
    (a = b ∧ ((j = i+1 ∧ (g a).vert m white i.val = true) ∨
      (i = j+1 ∧ (g a).vert m white j.val = true)))

def Pair (G : SimpleGraph V) (ρ : Perm V) (g : V → Tile) (t v x u : V)
    (Q : SimpleGraph (Fin m × V)) : Prop :=
  ∃ P T : SimpleGraph (Fin m × V),
    Rule ρ g v x u false P ∧ Rule ρ g v x u true T ∧ Two P ∧ Two T ∧
    (∀ a b, (boxProd (cycleGraph m) G).Adj a b ↔ P.Adj a b ∨ Q.Adj a b ∨ T.Adj a b) ∧
    (∀ a b, P.Adj a b → ¬ Q.Adj a b) ∧ (∀ a b, P.Adj a b → ¬ T.Adj a b) ∧
    (∀ a b, Q.Adj a b → ¬ T.Adj a b) ∧
    (∀ y, P.Adj (0,y) (1,y) ↔ y = t ∨ y = v) ∧
    (∀ y, Q.Adj (0,y) (1,y) ↔ y = x ∨ y = u)
end HamDecomp.Strip

end

section

namespace HamDecomp.Strip
open SimpleGraph Equiv

variable {V : Type} {m : ℕ} [NeZero m]

lemma place [DecidableEq V] {xs : List V} (ns : xs.Nodup) {ts : List Tile}
    (len : xs.length = ts.length) : ∃ g : V → Tile, xs.map g = ts := by
  induction xs generalizing ts with
  | nil =>
    have he : ts = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨fun _ => ⟨0,0,0,0⟩,he.symm⟩
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp ns
    cases ts with
    | nil => simp at len
    | cons t ts =>
      obtain ⟨g,hg⟩ := ih nd (Nat.succ.inj len)
      refine ⟨fun x => if x = a then t else g x,?_⟩
      rw [List.map_cons,ite_eq_left rfl,← hg]
      congr 1
      exact List.map_congr_left fun y hy => ite_eq_right (show y ≠ a from fun e => no (e ▸ hy))

def headD (xs : List V) (v : V) := xs.head?.getD v

lemma chainHead {ρ : Perm V} {y v : V} {xs : List V}
    (h : (y::xs ++ [v]).IsChain (fun a b => ρ a = b)) :
    ρ y = headD xs v ∧ (xs ++ [v]).IsChain (fun a b => ρ a = b) := by
  cases xs with
  | nil => exact List.isChain_cons_cons.mp h
  | cons z zs => exact List.isChain_cons_cons.mp h

lemma seqToLinks {g : V → Tile} {v : V} {ρ : Perm V} {xs : List V} {l}
    (h : (xs ++ [v]).IsChain (fun a b => ρ a = b))
    (s : Seq m l (g v).l (xs.map g)) :
    (g (headD xs v)).l = l ∧
    ∀ y ∈ xs, (g y).legal m ∧ (g y).r = (g (ρ y)).l := by
  induction xs generalizing l with
  | nil => exact ⟨s.symm,by simp⟩
  | cons y ys ih =>
    obtain ⟨hy,hy'⟩ := chainHead h
    rw [List.map_cons,Seq] at s
    obtain ⟨hy0,hys⟩ := ih hy' s.2.2
    refine ⟨s.1,?_⟩
    intro x xmem
    rcases List.mem_cons.mp xmem with rfl|k
    · exact ⟨s.2.1,by rw [hy,hy0]⟩
    exact hys x k

variable [DecidableEq V]
variable {G R B : SimpleGraph V} {t v x u w : V} {ρ : Perm V} {xs : List V}
variable {a b c : ℕ} {g : V → Tile}

theorem assignment (hc : Cylinder G R B t v x u w ρ xs a b c)
    (tt : HasTiles m (layout a b c)) :
    ∃ f : V → Tile, Assign t v x u ρ m f ∧ Fixed m (xs.map f) := by
  obtain ⟨ts,td,⟨l,s⟩,h⟩ := tt
  have hd := td.trans hc.labels.symm
  obtain ⟨g,rfl⟩ := place hc.ns (ts:=ts) (by simpa using (congrArg List.length hd).symm)
  have ha : (g v).l = l := by
    obtain ⟨ys,he⟩ := List.head?_eq_some_iff.mp hc.start
    rw [he,List.map_cons,Seq] at s
    exact s.1
  rw [←ha] at s
  obtain ⟨_,hp⟩ := seqToLinks hc.chain s
  rw [List.map_map] at hd
  exact ⟨g,⟨fun y => List.map_inj_left.mp hd y (hc.all y),fun y => (hp y (hc.all y)).1,
    fun y => (hp y (hc.all y)).2⟩,h⟩

omit [DecidableEq V] in
lemma runOfStep {W} {X : Col m} (paint : V → Col m)
    (h : ∀ y, Step W X (g y) (paint y) (paint y) (paint (ρ y)))
    (con : (xs ++ [v]).IsChain (fun a b => ρ a = b)) :
    Run W X (xs.map g) (paint (headD xs v)) (paint v)
      (∀ y ∈ xs, AllEq X (paint y)) := by
  induction xs with
  | nil => exact ⟨rfl,by simp⟩
  | cons z zs ih =>
    obtain ⟨hz,hz'⟩ := chainHead con
    rw [List.map_cons,Run]
    exact ⟨paint z,paint (headD zs v),_,hz ▸ h z,ih hz',by simp⟩

lemma pinEq {W : Bool} {a : V} {i : Fin m}
    (h : (g a).pin m W i.val = true) (ha : Assign t v x u ρ m g) :
    a = x ∨ W = true ∧ BVLink m v x u i.val a x := by
  rw [Tile.pin,ha.tag] at h
  unfold tags at h
  unfold BVLink
  by_cases hv : a = v
  · rw [ite_eq_left hv] at h
    simp at h
    exact Or.inr ⟨h.1,Or.inl ⟨h.2,Or.inl ⟨hv,rfl⟩⟩⟩
  by_cases ht : a = t
  · simp [ht,show t ≠ v by rwa [← ht]] at h
  by_cases hx : a = x
  · exact Or.inl hx
  by_cases hu : a = u
  · rw [ite_eq_right hv,ite_eq_right ht,ite_eq_right hx,ite_eq_left hu] at h
    simp at h
    exact Or.inr ⟨h.1,Or.inr ⟨h.2,Or.inl ⟨hu,rfl⟩⟩⟩
  simp [hv,ht,hx,hu] at h

theorem connected {W : Bool} {P : SimpleGraph (Fin m × V)}
    (hc : Cylinder G R B t v x u w ρ xs a b c) (ha : Assign t v x u ρ m g)
    (hf : Fixed m (xs.map g)) (hr : Rule ρ g v x u W P) : P.Connected := by
  classical
  let paint : V → Col m := fun y i => decide (P.Reachable (0,x) (i,y))
  have same {i j y z} (e : P.Adj (i,y) (j,z)) : paint y i = paint z j := by
    have eq : P.Reachable (0,x) (i,y) ↔ P.Reachable (0,x) (j,z) :=
      ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
    simp only [paint,decide_eq_decide]
    exact eq
  have step (y) : Step W (paint x) (g y) (paint y) (paint y) (paint (ρ y)) := by
    refine ⟨fun _ _ => rfl,?_,?_,?_⟩
    · exact fun i h => same ((hr _ _ _ _).mpr (.inl ⟨rfl,.inl ⟨rfl,h⟩⟩))
    · exact fun i h => same ((hr _ _ _ _).mpr (.inr ⟨rfl,.inl ⟨rfl,h⟩⟩))
    intro i h
    rcases pinEq h ha with rfl|h'
    · rfl
    exact same ((hr _ _ _ _).mpr (.inl ⟨rfl,.inr (.inr h')⟩))
  have run := runOfStep paint step hc.chain
  have hhead : headD xs v = v := by simp [headD,hc.start]
  rw [hhead] at run
  have all := hf _ _ _ _ run
  have root : paint x 0 = true := decide_eq_true (show P.Reachable (0,x) (0,x) from .refl _)
  have hit (q : Fin m × V) : P.Reachable (0,x) q := by
    obtain ⟨i,y⟩ := q
    exact of_decide_eq_true ((all y (hc.all y) i).trans root)
  have : Nonempty (Fin m × V) := ⟨(0,x)⟩
  exact ⟨fun a b => (hit a).symm.trans (hit b)⟩

end HamDecomp.Strip

end
