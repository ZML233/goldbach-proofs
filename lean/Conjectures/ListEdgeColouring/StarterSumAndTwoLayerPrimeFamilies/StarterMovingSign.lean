import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterWingChart
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSignSplit
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterBaseSign
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitRebuild

open Finset StarterResearch
open scoped Classical BigOperators

namespace StarterTwoLayer

variable {p : ℕ} [Fact p.Prime]

theorem diag_cross_translate (t x d : ZMod p) :
    edgeTranslate (diagonal t) (crossEdge x d) = crossEdge (x+t) d := by
  apply Subtype.ext
  change (s((false,x),(true,x+d)) : Sym2 (Vert p)).map (translate (diagonal t)) =
    s((false,x+t),(true,(x+t)+d))
  rw [Sym2.map_mk,diagonal_translate,diagonal_translate]
  simp [add_assoc,add_left_comm,add_comm]

theorem edge_of_wing_spoke (b : Bool) (d t : ZMod p) :
    completedWingEdge b (center (!b) d+t) (StarterSingle.spoke (center b d+t)) = crossEdge t d := by
  apply Subtype.ext
  cases b
  · change s((true,d+t),(false,0+t)) = s((false,t),(true,t+d))
    rw [zero_add,add_comm d t]
    exact Sym2.eq_swap
  · change s((false,0+t),(true,d+t)) = s((false,t),(true,t+d))
    rw [zero_add,add_comm d t]

theorem wing_image_eq (b : Bool) (d t : ZMod p)
    (A : Finset (Sym2 (Fin (p-1)))) (hA : isStarter p A) :
    (StarterSingle.translate (center b d+t) (StarterSingle.completeStarter A)).map
      (completedWingEdge b (center (!b) d+t)) =
    insert (crossEdge t d) (matchImage (diagonal t) (liftWing b d A)) := by
  ext f
  simp only [mem_map,mem_insert]
  constructor
  · rintro ⟨e,he,rfl⟩
    rcases (StarterSingle.translate_complete_mem _ e).mp he with rfl|⟨x,y,hxy,hE⟩
    · exact .inl (edge_of_wing_spoke b d t)
    · let e₀ : Edge p := ⟨s((b,center b d+StarterSingle.nonzeroEmb p x),
                                 (b,center b d+StarterSingle.nonzeroEmb p y)),by
        exact StarterSingle.notDiag_map ⟨wingPoint b d,wingPoint_injective b d⟩
          (s(x,y)) (hA.1 _ hxy)⟩
      have h₀ : e₀ ∈ liftWing b d A := mem_liftWing.mpr ⟨s(x,y),hxy,rfl⟩
      refine .inr (mem_map.mpr ⟨e₀,h₀,Subtype.ext ?_⟩)
      change e₀.val.map (translate (diagonal t)) = e.val.map (completedWingPoint b (center (!b) d+t))
      simp only [hE,show e₀.val=s(wingPoint b d x,wingPoint b d y) from rfl,
        Sym2.map_mk,diagonal_translate]
      change s((b,(center b d+StarterSingle.nonzeroEmb p x)+t),
          (b,(center b d+StarterSingle.nonzeroEmb p y)+t)) =
        s((b,(center b d+t)+StarterSingle.nonzeroEmb p x),
          (b,(center b d+t)+StarterSingle.nonzeroEmb p y))
      rw [add_right_comm (center b d) _ t,add_right_comm (center b d) _ t]
  · rintro (rfl|hf)
    · exact ⟨StarterSingle.spoke (center b d+t),
        (StarterSingle.translate_complete_mem _ _).mpr (.inl rfl),edge_of_wing_spoke b d t⟩
    · obtain ⟨e₀,he₀,rfl⟩ := mem_map.mp hf
      obtain ⟨g,hg,hq⟩ := mem_liftWing.mp he₀
      obtain ⟨x,y,rfl⟩ : ∃ x y : Fin (p-1), g=s(x,y) := by
        induction g using Sym2.inductionOn with | _ i j => exact ⟨i,j,rfl⟩
      let a := center b d+t
      have hne : x≠y := by
        intro h
        exact hA.1 _ hg (Sym2.mk_isDiag_iff.mpr h)
      let e : StarterSingle.Edge p := StarterSingle.edge
        (u:=some (a+StarterSingle.nonzeroEmb p x)) (v:=some (a+StarterSingle.nonzeroEmb p y))
        (fun h => hne ((StarterSingle.nonzeroEmb p).injective (add_left_cancel (Option.some.inj h))))
      refine ⟨e,(StarterSingle.translate_complete_mem _ e).mpr (.inr ⟨x,y,hg,rfl⟩),Subtype.ext ?_⟩
      change e.val.map (completedWingPoint b (center (!b) d+t)) = e₀.val.map (translate (diagonal t))
      rw [hq,Sym2.map_mk]
      change s((b,(center b d+t)+StarterSingle.nonzeroEmb p x),
          (b,(center b d+t)+StarterSingle.nonzeroEmb p y)) =
        (s(wingPoint b d x,wingPoint b d y) : Sym2 (Vert p)).map (translate (diagonal t))
      rw [Sym2.map_mk,diagonal_translate,diagonal_translate]
      change _ = s((b,(center b d+StarterSingle.nonzeroEmb p x)+t),
          (b,(center b d+StarterSingle.nonzeroEmb p y)+t))
      rw [add_right_comm (center b d) _ t,add_right_comm (center b d) _ t]

theorem rotated_wing_layer (b : Bool) (d t : ZMod p) (A : Finset (Sym2 (Fin (p-1))))
    {e : Edge p} (he : e ∈ matchImage (diagonal t) (liftWing b d A))
    {v : Vert p} (hv : v ∈ e.val) : v.1=b := by
  obtain ⟨f,hf,rfl⟩ := mem_map.mp he
  change v ∈ f.val.map (translate (diagonal t)) at hv
  obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
  exact (incident_liftWing hf hx).1

theorem layer_false_rank (i : Fin (p+p)) : (finToLayers p i).1=false ↔ i.val<p := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [finToLayers_left,j.isLt]
  · rw [finToLayers_right]
    simp

theorem no_cross_separate_layers (e f : Edge p)
    (he : ∀ v ∈ e.val, v.1=false) (hf : ∀ v ∈ f.val, v.1=true) :
    ¬ LecCross.Cross (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding {e,f} := by
  intro h
  obtain ⟨a,b,c,d,hab,hbc,hcd,u,hu,v,hv,hU,hV⟩ := h
  have ne : u≠v := by
    intro q; subst v
    exact hab.ne (LecCross.ord_inj (hab.trans hbc) (hbc.trans hcd) (hU.symm.trans hV)).1
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact ne rfl
  · have hc := (layer_false_rank c).mp (he _ (by rw [hU];exact Sym2.mem_mk_right _ _))
    have hb : ¬ b.val<p := fun k => Bool.false_ne_true (((layer_false_rank b).mpr k).symm.trans
      (hf _ (by rw [hV];exact Sym2.mem_mk_left _ _)))
    have hb' : b.val<c.val := hbc
    omega
  · have hb := (layer_false_rank b).mp (he _ (by rw [hV];exact Sym2.mem_mk_left _ _))
    have ha : ¬ a.val<p := fun k => Bool.false_ne_true (((layer_false_rank a).mpr k).symm.trans
      (hf _ (by rw [hU];exact Sym2.mem_mk_left _ _)))
    have ha' : a.val<b.val := hab
    omega
  · exact ne rfl

theorem sign_anchor_rotated (hp : Odd p) (d t : ZMod p)
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) (hB : isStarter p B) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding
      (matchImage (diagonal t) (anchorPair d A B)) =
    LecCross.MS (Subtype.val : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p))
      (StarterSingle.singleOrder p) (StarterSingle.translate t (StarterSingle.completeStarter A)) *
    LecCross.MS (Subtype.val : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p))
      (StarterSingle.singleOrder p) (StarterSingle.translate (d+t) (StarterSingle.completeStarter B)) := by
  let L := matchImage (diagonal t) (liftWing false d A)
  let R := matchImage (diagonal t) (liftWing true d B)
  have hLR : Disjoint L R := Finset.disjoint_left.mpr (fun {e} he hf =>
    Bool.false_ne_true ((rotated_wing_layer false d t A he (Sym2.out_fst_mem _)).symm.trans
      (rotated_wing_layer true d t B hf (Sym2.out_fst_mem _))))
  have hLs : crossEdge t d∉L := fun h =>
    Bool.false_ne_true (rotated_wing_layer false d t A h (Sym2.mem_mk_right _ _)).symm
  have hRs : crossEdge t d∉R := fun h =>
    Bool.false_ne_true (rotated_wing_layer true d t B h (Sym2.mem_mk_left _ _))
  have hΓ (e : Edge p) (he : e∈L) (f : Edge p) (hf : f∈R) :
      ¬ LecCross.Cross (Subtype.val : Edge p → Sym2 (Vert p)) (finToLayers p).toEmbedding {e,f} :=
    no_cross_separate_layers e f (fun _ => rotated_wing_layer false d t A he)
      (fun _ => rotated_wing_layer true d t B hf)
  have hN : matchImage (diagonal t) (anchorPair d A B) = insert (crossEdge t d) (L∪R) := by
    change (insert (crossEdge 0 d) (liftWing false d A ∪ liftWing true d B)).map
      (edgeTranslate (diagonal t)).toEmbedding = _
    rw [Finset.map_insert,Finset.map_union,Equiv.toEmbedding_apply,diag_cross_translate,zero_add]
    rfl
  have hParts := signs_join_bridge (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding
    L R (crossEdge t d) hLR hLs hRs hΓ
  rw [hN,hParts]
  have hA' : insert (crossEdge t d) L = _ := (wing_image_eq false d t A hA).symm
  have hB' : insert (crossEdge t d) R = _ := (wing_image_eq true d t B hB).symm
  rw [hA',hB']
  rw [wing_chart_MS hp _ _ _ (StarterSingle.translate_perfect _
    (StarterSingle.completeStarter_perfect hA)),wing_chart_MS hp _ _ _
    (StarterSingle.translate_perfect _ (StarterSingle.completeStarter_perfect hB))]
  simp [center]

theorem orbit_anchor_injective (d : ZMod p) (A B : Finset (Sym2 (Fin (p-1)))) :
    Function.Injective (fun t : ZMod p => matchImage (diagonal t) (anchorPair d A B)) := by
  intro t u h
  let M := anchorPair d A B
  change matchImage (diagonal t) M = matchImage (diagonal u) M at h
  have hShift : diagonal (t-u) = diagonal (-u) + diagonal t := by unfold diagonal; simp [sub_eq_add_neg,add_comm]
  have hFix : matchImage (diagonal (t-u)) M = M := by
    rw [hShift,matchImage_add,h,← matchImage_add]
    have hq : diagonal (-u) + diagonal u=0 := by simp [diagonal]
    rw [hq,matchImage_zero]
  have hE : crossEdge (t-u) d ∈ M := by
    rw [←hFix]
    exact mem_map.mpr ⟨crossEdge 0 d,mem_anchorPair.mpr (.inl rfl),by
      simpa only [Equiv.toEmbedding_apply,zero_add] using diag_cross_translate (t-u) 0 d⟩
  exact sub_eq_zero.mp (anchorPair_only_cross hE).1

theorem sign_orbit_anchor (hp : Odd p) (d : ZMod p)
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) (hB : isStarter p B) :
    LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding
      (univ.image (fun t : ZMod p => matchImage (diagonal t) (anchorPair d A B))) =
    starterSign p A * starterSign p B := by
  unfold LecCross.factorizationSign
  rw [prod_image (fun _ _ _ _ h => orbit_anchor_injective d A B h)]
  simp_rw [sign_anchor_rotated hp d _ hA hB]
  rw [prod_mul_distrib]
  let w (K : Finset (Sym2 (Fin (p-1)))) (x : ZMod p) :=
    LecCross.MS (Subtype.val : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p))
      (StarterSingle.singleOrder p) (StarterSingle.translate x (StarterSingle.completeStarter K))
  change (∏ x : ZMod p, w A x) * (∏ x : ZMod p, w B (d+x)) = _
  rw [Fintype.prod_equiv (Equiv.addLeft d) (fun x => w B (d+x)) (w B) (fun _ => rfl)]
  have h (K : Finset (Sym2 (Fin (p-1)))) (hK : isStarter p K) :
      (∏ x : ZMod p, w K x) = (-1 : ℤ)^((p-1)/2)*starterSign p K := by
    have hh := StarterSingle.sign_spoke_orbit hp (StarterSingle.completeStarter_perfect hK)
      (StarterSingle.completeStarter_has_spoke K)
    unfold LecCross.factorizationSign at hh
    rw [prod_image (fun _ _ _ _ h =>
      StarterSingle.translate_inj_spoke (StarterSingle.completeStarter_perfect hK)
        (StarterSingle.completeStarter_has_spoke K) h),
      StarterSingle.sign_base_starter hK] at hh
    exact hh
  rw [h A hA,h B hB]
  calc
    _ = (((-1:ℤ)^((p-1)/2))^2) * (starterSign p A * starterSign p B) := by ring
    _ = _ := by rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow,one_mul]


end StarterTwoLayer
