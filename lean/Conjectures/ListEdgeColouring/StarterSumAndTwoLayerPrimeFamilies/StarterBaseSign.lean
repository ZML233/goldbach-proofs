import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleSigns
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleCompletion

open scoped Classical BigOperators
open Finset StarterResearch

namespace StarterSingle

variable {p : ℕ} [Fact p.Prime]

def innerIdx (i : Fin (p-1)) : Fin (p+1) :=
  Fin.castSucc (⟨i.val+1, by have := i.isLt; omega⟩ : Fin p)

theorem innerIdx_strict : StrictMono (innerIdx (p:=p)) := by
  intro i j h
  change i.val+1 < j.val+1
  exact Nat.add_lt_add_right h _

theorem finVert_is_inner (i : Fin (p-1)) :
    finVert p i = singleOrder p (innerIdx i) := by
  rw [show innerIdx i = (Fin.castSucc (⟨i.val+1,by have := i.isLt; omega⟩ : Fin p)) from rfl,
      singleOrder_finite]
  change some (nonzeroEmb p i) = some (ZMod.finEquiv p _)
  apply congrArg some
  apply ZMod.val_injective p
  have hi : i.val+1<p := by have := i.isLt; omega
  change (((i.val+1 : ℕ) : ZMod p)).val = (ZMod.finEquiv p ⟨i.val+1,hi⟩).val
  rw [ZMod.val_natCast_of_lt hi,zval_equiv]

noncomputable def insideEdge {A : Finset (Sym2 (Fin (p-1)))}
    (hA : isStarter p A) : A ↪ Edge p where
  toFun e := ⟨finPair p e.val,notDiag_map (finVert p) e.val (hA.1 _ e.prop)⟩
  inj' e f h := Subtype.ext ((finPair p).injective (congrArg Subtype.val h))

def starterVal (A : Finset (Sym2 (Fin (p-1)))) : A ↪ Sym2 (Fin (p-1)) :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem attach_val_map (A : Finset (Sym2 (Fin (p-1)))) :
    A.attach.map (starterVal A)=A := by
  ext e
  constructor
  · rintro h
    obtain ⟨e',_,rfl⟩ := Finset.mem_map.mp h
    exact e'.prop
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e,he⟩,Finset.mem_attach _ _,rfl⟩

theorem complete_is_insert {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) :
    completeStarter A = insert (spoke 0) (A.attach.map (insideEdge hA)) := by
  ext e
  rw [mem_completeStarter,mem_insert,mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨⟨f,hf⟩,mem_attach _ _,Subtype.ext he⟩
  · rintro ⟨f,_,rfl⟩
    exact ⟨f.val,f.prop,rfl⟩

theorem outer_no_cross_mem (B P : Finset (Edge p)) :
    ((P ⊆ insert (spoke 0) B ∧ P.card = 2) ∧
        LecCross.Cross (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) P) ↔
      ((P ⊆ B ∧ P.card = 2) ∧
        LecCross.Cross (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) P) := by
  classical
  constructor
  · rintro ⟨⟨hP,h2⟩,hX⟩
    refine ⟨⟨?_,h2⟩,hX⟩
    obtain ⟨a,b,c,d,hab,hbc,hcd,e,he,f,hf,hE,hF⟩ := hX
    have hp := (Fact.out : p.Prime).pos
    have hh : (Fin.castSucc (0:Fin p)) < Fin.last p := hp
    have hne : e ≠ f := by
      intro h
      subst f
      have hh' := LecCross.ord_inj (hab.trans hbc) (hbc.trans hcd) (hE.symm.trans hF)
      exact hab.ne hh'.1
    have hs : ({e,f} : Finset (Edge p)) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact he
      · rw [mem_singleton.mp hx]; exact hf
    have htwo : ({e,f} : Finset (Edge p)).card = 2 := Finset.card_pair hne
    have hPe : P = {e,f} := (Finset.eq_of_subset_of_card_le hs (by rw [h2,htwo])).symm
    have heB : e∈B := by
      rcases mem_insert.mp (hP he) with h|h
      · have hc := (LecCross.ord_inj (hab.trans hbc) hh
          (hE.symm.trans (h ▸ spoke_zero_formula (p:=p)))).2
        rw [hc] at hcd
        exact ((Fin.le_last d).not_gt hcd).elim
      · exact h
    have hfB : f∈B := by
      rcases mem_insert.mp (hP hf) with h|h
      · have hb := (LecCross.ord_inj (hbc.trans hcd) hh
          (hF.symm.trans (h ▸ spoke_zero_formula (p:=p)))).1
        rw [hb] at hab
        exact ((Fin.zero_le a).not_gt hab).elim
      · exact h
    simp [hPe,insert_subset_iff,heB,hfB]
  · rintro ⟨⟨hP,h2⟩,hX⟩
    exact ⟨⟨hP.trans (subset_insert _ _),h2⟩,hX⟩

theorem ms_remove_outer (B : Finset (Edge p)) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) (insert (spoke 0) B) =
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) B := by
  unfold LecCross.MS
  apply congrArg (fun T : Finset (Finset (Edge p)) => (-1 : ℤ)^T.card)
  ext P
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  exact outer_no_cross_mem B P


abbrev starterCross' (p : ℕ) (P : Finset (Sym2 (Fin (p-1)))) : Prop :=
  ∃ a b c d : Fin (p-1), a<b ∧ b<c ∧ c<d ∧ s(a,c)∈P ∧ s(b,d)∈P

theorem inside_sorted {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) (e : A) :
    ∃ a b : Fin (p-1), a<b ∧ e.val=s(a,b) ∧ (insideEdge hA e).val =
      s(singleOrder p (innerIdx a),singleOrder p (innerIdx b)) := by
  obtain ⟨a,b,hne,hE⟩ := LecCross.sympair (hA.1 _ e.prop)
  have aux (a b : Fin (p-1)) (he : e.val=s(a,b)) :
      (insideEdge hA e).val = s(singleOrder p (innerIdx a),singleOrder p (innerIdx b)) := by
    change e.val.map (finVert p) = _
    rw [he,Sym2.map_mk,finVert_is_inner,finVert_is_inner]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨a,b,h,hE,aux a b hE⟩
  · exact ⟨b,a,h,hE.trans Sym2.eq_swap,aux b a (hE.trans Sym2.eq_swap)⟩

theorem inside_cross {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) (P : Finset A) :
    LecCross.Cross (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)
      (P.map (insideEdge hA)) ↔ starterCross' p (P.map (starterVal A)) := by
  constructor
  · rintro ⟨a,b,c,d,hab,hbc,hcd,u,hu,v,hv,hU,hV⟩
    obtain ⟨e,he,rfl⟩ := mem_map.mp hu
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hv
    obtain ⟨i,k,hik,hi,hik'⟩ := inside_sorted hA e
    obtain ⟨j,l,hjl,hj,hjl'⟩ := inside_sorted hA f
    obtain ⟨ha,hc⟩ := LecCross.ord_inj (hab.trans hbc) (innerIdx_strict hik) (hU.symm.trans hik')
    obtain ⟨hb,hd⟩ := LecCross.ord_inj (hbc.trans hcd) (innerIdx_strict hjl) (hV.symm.trans hjl')
    rw [ha,hb] at hab
    rw [hb,hc] at hbc
    rw [hc,hd] at hcd
    exact ⟨i,j,k,l,innerIdx_strict.lt_iff_lt.mp hab,
      innerIdx_strict.lt_iff_lt.mp hbc,innerIdx_strict.lt_iff_lt.mp hcd,
      mem_map.mpr ⟨e,he,hi⟩,mem_map.mpr ⟨f,hf,hj⟩⟩
  · rintro ⟨a,b,c,d,hab,hbc,hcd,he,hf⟩
    obtain ⟨e,he',hE⟩ := mem_map.mp he
    obtain ⟨f,hf',hF⟩ := mem_map.mp hf
    have hV (x : A) (i j : Fin (p-1)) (h : starterVal A x=s(i,j)) :
        (insideEdge hA x).val = s(singleOrder p (innerIdx i),singleOrder p (innerIdx j)) := by
      change x.val.map (finVert p) = _
      change x.val = s(i,j) at h
      rw [h,Sym2.map_mk,finVert_is_inner,finVert_is_inner]
    exact ⟨innerIdx a,innerIdx b,innerIdx c,innerIdx d,
      innerIdx_strict hab,innerIdx_strict hbc,innerIdx_strict hcd,
      insideEdge hA e,mem_map.mpr ⟨e,he',rfl⟩,
      insideEdge hA f,mem_map.mpr ⟨f,hf',rfl⟩,hV e a c hE,hV f b d hF⟩

theorem starter_sign_count_chart {X : Type} (S : Finset X)
    (e : X ↪ Sym2 (Fin (p-1))) (G : Finset X → Prop) [DecidablePred G]
    (h : ∀ P, starterCross' p (P.map e) ↔ G P) :
    starterSign p (S.map e) = (-1 : ℤ)^((S.powersetCard 2).filter G).card := by
  unfold starterSign
  exact congrArg (fun z : ℕ => (-1 : ℤ)^z)
    (powerset_filter_map_card S e 2 (starterCross' p) G h)

theorem sign_base_starter {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) (completeStarter A) =
      starterSign p A := by
  let H (P : Finset A) := starterCross' p (P.map (starterVal A))
  letI : DecidablePred H := fun P => Classical.propDecidable (H P)
  calc
    _ = LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)
          (insert (spoke 0) (A.attach.map (insideEdge hA))) :=
      congrArg (LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)) (complete_is_insert hA)
    _ = LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)
          (A.attach.map (insideEdge hA)) := ms_remove_outer _
    _ = (-1 : ℤ)^((A.attach.powersetCard 2).filter H).card :=
      matching_sign_count_chart Subtype.val (singleOrder p) A.attach (insideEdge hA) H (inside_cross hA)
    _ = starterSign p (A.attach.map (starterVal A)) :=
      (starter_sign_count_chart A.attach (starterVal A) H (fun _ => Iff.rfl)).symm
    _ = _ := congrArg (starterSign p) (attach_val_map A)


theorem single_fixed_trace (hp : Odd p) :
    (∑ T ∈ (F p).filter fixed, LecCross.factorizationSign
      (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) T) =
      (-1 : ℤ)^((p-1)/2) * signedStarterCount p := by
  rw [signedStarterCount,Finset.mul_sum]
  rw [← Finset.sum_coe_sort ((F p).filter fixed) (fun T => LecCross.factorizationSign
    (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) T)]
  rw [← Finset.sum_coe_sort (starters p) (fun A => (-1 : ℤ)^((p-1)/2)*starterSign p A)]
  symm
  let e := Equiv.ofBijective _ (orbitFamily_bijective (p:=p))
  apply Fintype.sum_equiv e
  intro A
  change (-1 : ℤ)^((p-1)/2)*starterSign p A.val =
    LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) (orbitFamily A.val)
  rw [orbitFamily,sign_spoke_orbit hp (completeStarter_perfect (mem_starters.mp A.prop))
    (completeStarter_has_spoke A.val),sign_base_starter (mem_starters.mp A.prop)]



end StarterSingle
