import Mathlib
import Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne.Three
import Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne.Five

/- Pass to signed basis coordinates and lift one coordinate at a time.
   Ranks one and two start the induction. In the three small cases
   below the greedy bound we use six explicit quotient decompositions,
   checked together with witnesses for every edge and every switch. -/

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {S₀ : Finset (Vec p r)} {v₀ : Vec p r}

lemma Normal.three {v : Vec 3 3} (h : Normal v) : Ready (grid v) 3 27 4 := by
  have he : v = ![v 0,v 1,v 2] := by funext i;fin_cases i <;> rfl
  have hq : ∀ x y z : ZMod 3, (![x,y,z] : Vec 3 3) ≠ 0 →
      (![x,y,z] : Vec 3 3) ≠ axis 3 0 → 2*x.val < 3 → y.val ≤ x.val → z.val ≤ y.val →
      (![x,y,z] : Vec 3 3) = ![1,1,0] ∨ (![x,y,z] : Vec 3 3) = ![1,1,1] := by decide
  have ht := hq (v 0) (v 1) (v 2)
  rw [← he] at ht
  rcases ht h.nz (ne_of_mem_of_not_mem (axis_mem _) h.new).symm (h.small 0)
    (h.sorted (by decide : (0:Fin 3) ≤ 1)) (h.sorted (by decide : (1:Fin 3) ≤ 2)) with rfl|rfl
  · exact C3110.ready h
  exact C3111.ready h

section
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma Normal.five {v : Vec 5 2} (h : Normal v) : Ready (grid v) 5 25 3 := by
  have he : v = ![v 0,v 1] := by funext i;fin_cases i <;> rfl
  have hq : ∀ x y : ZMod 5, (![x,y] : Vec 5 2) ≠ 0 →
      (![x,y] : Vec 5 2) ≠ axis 5 0 → 2*x.val < 5 → y.val ≤ x.val →
      (![x,y] : Vec 5 2) = ![2,0] ∨ (![x,y] : Vec 5 2) = ![1,1] ∨
      (![x,y] : Vec 5 2) = ![2,1] ∨ (![x,y] : Vec 5 2) = ![2,2] := by decide
  have ht := hq (v 0) (v 1)
  rw [← he] at ht
  rcases ht h.nz (ne_of_mem_of_not_mem (axis_mem _) h.new).symm (h.small 0)
    (h.sorted (by decide : (0:Fin 2) ≤ 1)) with rfl|rfl|rfl|rfl
  · exact C520.ready h
  · exact C511.ready h
  · exact C521.ready h
  exact C522.ready h

end

set_option maxHeartbeats 1000000 in
theorem Normal.pack {v : Vec p r} (h : Normal v) (hp : 2<p) (ho : p % 2=1) (hr : 1≤r) :
    Packed (adjNet (grid v)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h₁ : r=0
    · subst r;exact h.line hp
    by_cases h₂ : r=1
    · subst r;exact h.plane hp ho
    have hr' : 2≤r := by omega
    by_cases h₃ : p=3 ∧ r=2
    · obtain ⟨rfl,rfl⟩ := h₃
      obtain ⟨_,_,_,hq,_⟩ := h.three
      exact hq.plain ((h.valid hp).rows)
    by_cases h₄ : p=3 ∧ r=3
    · obtain ⟨rfl,rfl⟩ := h₄
      exact h.raise hp ho hr' (h.shorten hr').three
    by_cases h₅ : p=5 ∧ r=2
    · obtain ⟨rfl,rfl⟩ := h₅
      exact h.raise hp ho hr' (h.shorten hr').five
    exact h.recur hp ho hr' (by omega) (by omega) (ih (h.shorten hr') (by omega))

/- Extract a basis from the original generating set before choosing
   the extra element. The signed axes occupy at most 2r places. -/
set_option maxHeartbeats 1000000 in
lemma choose_frame (h : Valid S₀ (r+1)) :
    ∃ e : Vec p r ≃+ Vec p r, ∀ i, e.symm (axis p i) ∈ S₀ := by
  have hs : Submodule.span (ZMod p) (S₀ : Set (Vec p r)) = ⊤ := by
    let U := Submodule.span (ZMod p) (S₀ : Set (Vec p r))
    have he : AddSubgroup.closure (S₀ : Set (Vec p r)) ≤ U.toAddSubgroup :=
      (AddSubgroup.closure_le _).mpr fun x hx => Submodule.subset_span hx
    rw [h.generates] at he
    exact top_unique (fun x _ => he (AddSubgroup.mem_top x))
  obtain ⟨J,hJ,hspan,hli⟩ := exists_linearIndependent (ZMod p) (S₀ : Set (Vec p r))
  rw [hs] at hspan
  have hr : Set.range (fun a : J => (a : Vec p r)) = J := by ext; simp
  let B := Module.Basis.mk hli (by rw [hr,hspan])
  have hc : Fintype.card J = r := by
    rw [← Module.finrank_eq_card_basis B]
    change Module.finrank (ZMod p) (Fin r → ZMod p) = _
    rw [Module.finrank_pi,Fintype.card_fin]
  let b := B.reindex (Fintype.equivFinOfCardEq hc)
  let e : Vec p r ≃+ Vec p r := b.equivFun.toAddEquiv
  refine ⟨e,fun i => ?_⟩
  have he : e.symm (axis p i) = b i := by
    apply e.symm_apply_eq.mpr
    funext j
    change axis p i j = b.equivFun (b i) j
    simp [axis,Pi.single_apply,Module.Basis.equivFun_self,eq_comm]
  rw [he]
  unfold b
  rw [Module.Basis.reindex_apply]
  exact hJ (show B _ ∈ J from by rw [Module.Basis.mk_apply];exact Subtype.property _)

lemma signed_bound {A : Type} [AddCommGroup A] (T : Finset A) :
    (signedSet T).card ≤ T.card+T.card := by
  refine (card_union_le _ _).trans ?_
  rw [card_image_of_injective _ neg_injective]

lemma additional (h : Valid S₀ (r+1)) (e : Vec p r ≃+ Vec p r) :
    ∃ x ∈ S₀, e x ∉ signedSet (axes p r) := by
  have ht : (signedSet (axes p r)).card < (S₀.image e).card := by
    have ha : (axes p r).card ≤ r := card_image_le.trans
      (by rw [card_univ,Fintype.card_fin])
    refine (signed_bound _).trans_lt ?_
    rw [card_image_of_injective _ e.injective,h.size]
    omega
  obtain ⟨_,hb,hn⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact ⟨x,hx,hn⟩

def signAt (a : ZMod p) : ZMod p ≃+ ZMod p :=
  if 2*a.val < p then AddEquiv.refl _ else AddEquiv.neg _

lemma low_half (ho : p % 2=1) (a : ZMod p) : 2*(signAt a a).val < p := by
  rw [signAt]
  split
  · exact ‹2*a.val < p›
  rename_i hh
  have ha : a ≠ 0 := by intro he;rw [he,ZMod.val_zero] at hh;omega
  letI : NeZero a := ⟨ha⟩
  change 2*(-a).val < p
  rw [ZMod.val_neg_of_ne_zero]
  omega

def arrange (v : Vec p r) (σ : Equiv.Perm (Fin r)) : Vec p r ≃+ Vec p r :=
  (AddEquiv.piCongrRight (fun i => signAt (v i))).trans
    (AddEquiv.arrowCongr σ.symm (AddEquiv.refl _))

lemma arrange_apply (v x : Vec p r) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    arrange v σ x i = signAt (v (σ i)) (x (σ i)) := rfl

set_option maxHeartbeats 1000000 in
lemma arrange_axis (v : Vec p r) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (arrange v σ).symm (axis p i) ∈ signedSet (axes p r) := by
  have he : arrange v σ (axis p (σ i)) = axis p i ∨
      arrange v σ (axis p (σ i)) = -axis p i := by
    have ho (j : Fin r) (hj : j≠i) : arrange v σ (axis p (σ i)) j = 0 := by
      rw [arrange_apply,axis_off (σ.injective.ne hj),map_zero]
    by_cases h : 2*(v (σ i)).val < p
    · left
      funext j
      by_cases hj : j=i
      · rw [hj,arrange_apply,axis_on,axis_on,signAt,ite_eq_left h];rfl
      rw [ho j hj,axis_off hj]
    right
    funext j
    rw [Pi.neg_apply]
    by_cases hj : j=i
    · rw [hj,arrange_apply,axis_on,axis_on,signAt,ite_eq_right h];rfl
    rw [ho j hj,axis_off hj,neg_zero]
  rw [mem_signed]
  rcases he with hh|hh
  · left
    rw [(arrange v σ).symm_apply_eq.mpr hh.symm]
    exact axis_mem _
  right
  rw [← map_neg,(arrange v σ).symm_apply_eq.mpr hh.symm]
  exact axis_mem _

lemma normalize (ho : p % 2=1) (hn : v₀ ≠ 0) (ha : v₀ ∉ signedSet (axes p r)) :
    ∃ σ, Normal (arrange v₀ σ v₀) := by
  let f := fun i => OrderDual.toDual (signAt (v₀ i) (v₀ i)).val
  let σ := Tuple.sort f
  refine ⟨σ,?_,?_,fun i => low_half ho _,?_⟩
  · exact fun he => hn ((arrange v₀ σ).injective (he.trans (map_zero _).symm))
  · intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    have ht := arrange_axis v₀ σ i
    rw [hi,AddEquiv.symm_apply_apply] at ht
    exact ha ht
  intro i j hij
  exact Tuple.monotone_sort f hij

lemma in_frame (h : Valid S₀ (r+1)) (e : Vec p r ≃+ Vec p r)
    (he : ∀ i, e.symm (axis p i) ∈ S₀) (hv : v₀ ∈ signedSet (axes p r)) :
    e.symm v₀ ∈ S₀ := by
  have ht (x) (hx : x ∈ axes p r) : e.symm x ∈ S₀ := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact he i
  rcases mem_signed.mp hv with hh|hh
  · exact ht _ hh
  simpa using h.symm _ (ht _ hh)

set_option maxHeartbeats 1000000 in
lemma grid_image (h : Valid S₀ (r+1)) (hv : Normal v₀) (hp : 2<p)
    (f : Vec p r ≃+ Vec p r) (hf : ∀ i, f.symm (axis p i) ∈ S₀) (hw : f.symm v₀ ∈ S₀) :
    rays v₀ = S₀.image f := by
  apply eq_of_subset_of_card_le
  · have ht (x) (hx : x ∈ spokes v₀) : f.symm x ∈ S₀ := by
      rcases mem_insert.mp hx with rfl|hx
      · exact hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hf i
    intro x hx
    refine mem_image.mpr ⟨_,?_,f.apply_symm_apply x⟩
    rcases mem_signed.mp hx with hh|hh
    · exact ht _ hh
    simpa using h.symm _ (ht _ hh)
  rw [card_image_of_injective _ f.injective,h.size,(hv.valid hp).size]

set_option maxHeartbeats 1000000 in
theorem decompose (h : Valid S₀ (r+1)) (hp : 2<p) (ho : p % 2=1) (hr : 1≤r) :
    Packed (adjNet (cay S₀)) := by
  obtain ⟨e,he⟩ := choose_frame h
  obtain ⟨x,hx,ha⟩ := additional h e
  have hn : e x ≠ 0 := fun hh => (ne_of_mem_of_not_mem hx h.nz)
    (e.injective (hh.trans (map_zero e).symm))
  obtain ⟨σ,hv⟩ := normalize ho hn ha
  let f := e.trans (arrange (e x) σ)
  have hf (i : Fin r) : f.symm (axis p i) ∈ S₀ := in_frame h e he (arrange_axis _ _ _)
  have hw : f.symm (arrange (e x) σ (e x)) ∈ S₀ := by
    change f.symm (f x) ∈ S₀
    rwa [f.symm_apply_apply]
  have ht := grid_image h hv hp f hf hw
  apply via_equiv f.toEquiv _ (hv.pack hp ho hr)
  intro a b
  rw [h.adj,grid,(hv.valid hp).adj,ht]
  change b-a ∈ S₀ ↔ f b - f a ∈ S₀.image f
  rw [← map_sub,mem_image]
  exact ⟨fun h' => ⟨_,h',rfl⟩,fun ⟨y,hy,hy'⟩ => f.injective hy' ▸ hy⟩

end
end LiftOdd

theorem Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (p r : ℕ), Nat.Prime p → Odd p → 1 ≤ r →
    ∀ (S : Finset (Fin r → ZMod p)),
      IsValidCayleyGen S (r + 1) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set (Fin r → ZMod p))) (r + 1)) := by
  intro HasHamiltonDecomp IsValidCayleyGen p r hp ho hr S hS
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hk,hz,hs,hc,hg⟩ := hS
  have hv : CaySq.Valid S (r+1) := ⟨hk,hz,hs,hc,hg⟩
  have hm := Nat.odd_iff.mp ho
  have h₃ : 2 < p := by have := hp.two_le;omega
  exact CaySq.tours _ (LiftOdd.decompose hv h₃ hm hr) hv.rows
