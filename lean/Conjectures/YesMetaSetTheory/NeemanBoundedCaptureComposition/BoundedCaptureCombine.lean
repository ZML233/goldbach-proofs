import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition.BoundedCaptureName
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.SetTheory.FunctionConstruction

/-! # Neeman 4.3.9 的后继捕获组合

把两个旧投影的值配对，利用同一泛型内的共同加强同时读出被复制代表
和支撑。新捕获表在实际的超幂商和坍塌图上求值。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ it_capture_pair_projection_l {A C D F G : M.Domain}
    (f : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A C) (g : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G A D) :
    ∃ P J, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P C D ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) J A P ∧
      ∀ p c, Rd_entry_d p c J ↔ M.mem p A ∧
        ∃ l r, Rd_entry_d p l F ∧ Rd_entry_d p r G ∧ KPair_d M c l r := by
  obtainₛ P, product := ⟪C × D⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ J, graph, read := ⟪p ∈ A ↦ c ∈ P |
    ∃ l r, rd_entry0_sat_l(p,l,F) ∧ rd_entry0_sat_l(p,r,G) ∧ kpair0_sat_l(c,l,r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨l, _, pl⟩ := f.2.2 p hp
    obtain_dep ⟨r, _, pr⟩ := g.2.2 p hp
    obtain_dep ⟨c, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total l r
    exact ⟨c, l, r, pl, pr, tag⟩
  case unique =>
    rintro p _ c c' ⟨l,r,pl,pr,tag⟩ ⟨l',r',pl',pr',tag'⟩
    have el := f.1.2 p l l' pl pl'
    have er := g.1.2 p r r' pr pr'
    subst l' r'
    exact ((kp_pair_l (ZF.modelsKP Z))).unique tag tag'
  case bound =>
    rintro p c _ ⟨l,r,pl,pr,tag⟩
    exact (product c).mpr ⟨l,f.output_mem_of_pairMember pl,r,g.output_mem_of_pairMember pr,tag⟩
  exact ⟨P,J,product,graph,read⟩

set_predicate It_capture_graph_slice_d / it_capture_graph_slice_m (W x y a) in M :=
  ⟪∃ w, kpair0_sat_l(w,x,y) ∧ rd_entry0_sat_l(w,a,W)⟫

noncomputable def It_capture_graph_at_d (F W x y p : M.Domain) : Prop :=
  ∃ a, Rd_entry_d p a F ∧ It_capture_graph_slice_d W x y a

private set_predicate It_copy_capture_row_d / it_copy_capture_row_m
    (X Y f a q g W V w c) in M :=
  ⟪∃ x ∈ X, ∃ y ∈ Y, kpair0_sat_l(w,x,y) ∧ ∃ l r, kpair0_sat_l(c,l,r) ∧
    ∃ s t u v, rd_entry0_sat_l(x,s,f) ∧ rd_entry0_sat_l(x,t,a) ∧
      It_capture_graph_slice_d(W,s,u,l) ∧ It_capture_graph_slice_d(V,t,v,r) ∧
      Ep_value_d(q,g,v,u,y)⟫

include Z in
private theoremₛ it_copy_capture_rows_l {X Y f a q g W V P : M.Domain} :
    ∃ U, ∀ w c, Rd_entry_d w c U ↔ M.mem c P ∧ It_copy_capture_row_d X Y f a q g W V w c := by
  obtainₛ D, pairs := ⟪X × Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, product := ⟪D × P⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U, read := ⟪z ∈ E | ∃ w c, kpair0_sat_l(z,w,c) ∧
    It_copy_capture_row_d(X,Y,f,a,q,g,W,V,w,c)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨U, fun w c => ⟨?_, ?_⟩⟩
  · rintro ⟨z, tag, zu⟩
    obtain_dep ⟨ze,w',c',tag',h⟩ := (read z).mp zu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain_dep ⟨w',_,c',hc,tag'⟩ := (product z).mp ze
    exact ⟨(kpair_injective_l M tag' tag).2 ▸ hc,h⟩
  · rintro ⟨hc,h⟩
    have row := h
    obtain_dep ⟨x,hx,y,hy,tag,_⟩ := row
    obtain_dep ⟨z,edge⟩ := ((kp_pair_l (ZF.modelsKP Z))).total w c
    exact ⟨z,edge,(read z).mpr ⟨(product z).mpr ⟨w,(pairs w).mpr ⟨x,hx,y,hy,tag⟩,c,hc,edge⟩,
      w,c,edge,h⟩⟩

/-- Combine the two captures appearing in Neeman 4.3.9 (6).
    The maps f and a give the chosen representatives and supports, and q and g
    are the actual limit projection and realization of the target ultrapower.
    The new table is obtained by separation before choosing a generic. -/
theoremₛ it_intermediary_successor_capture_l
    {A R z C D F G W V X Y f a q g : M.Domain}
    (projF : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A C) (projG : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G A D)
    (left : It_capture_monotone_d A R z F W) (right : It_capture_monotone_d A R z G V) :
    ∃ P J U, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P C D ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) J A P ∧
      It_capture_monotone_d A R z J U ∧
      ∀ {H : M.Domain → Prop}, Generic_d M A R z H → ∀ x y,
        (∃ p, H p ∧ It_capture_graph_at_d J U x y p) ↔
          M.mem x X ∧ M.mem y Y ∧ ∃ s t u v,
            Rd_entry_d x s f ∧ Rd_entry_d x t a ∧ Ep_value_d q g v u y ∧
            (∃ p, H p ∧ It_capture_graph_at_d F W s u p) ∧
            ∃ p, H p ∧ It_capture_graph_at_d G V t v p := by
  obtain_dep ⟨P,J,product,projection,readProj⟩ := it_capture_pair_projection_l Z projF projG
  obtain_dep ⟨U,readTable⟩ :=
    it_copy_capture_rows_l Z (X := X) (Y := Y) (f := f) (a := a) (q := q) (g := g) (W := W) (V := V) (P := P)
  have read x y p (hp : M.mem p A) :
      It_capture_graph_at_d J U x y p ↔ M.mem x X ∧ M.mem y Y ∧ ∃ s t u v,
        Rd_entry_d x s f ∧ Rd_entry_d x t a ∧ Ep_value_d q g v u y ∧
        It_capture_graph_at_d F W s u p ∧ It_capture_graph_at_d G V t v p := by
    constructor
    · rintro ⟨c,pc,w,tag,wc⟩
      obtain_dep ⟨_,l,r,pl,pr,lr⟩ := (readProj p c).mp pc
      obtain_dep ⟨_,x',hx,y',hy,tag',l',r',lr',s,t,u,v,xs,xt,sl,vr,value⟩ := (readTable w c).mp wc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M lr lr'
      exact ⟨hx,hy,s,t,u,v,xs,xt,value,⟨l,pl,sl⟩,⟨r,pr,vr⟩⟩
    · rintro ⟨hx,hy,s,t,u,v,xs,xt,value,⟨l,pl,sl⟩,⟨r,pr,vr⟩⟩
      obtain_dep ⟨w,tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total x y
      obtain_dep ⟨c,lr⟩ := ((kp_pair_l (ZF.modelsKP Z))).total l r
      have hc := (product c).mpr ⟨l,projF.output_mem_of_pairMember pl,r,projG.output_mem_of_pairMember pr,lr⟩
      exact ⟨c,(readProj p c).mpr ⟨hp,l,r,pl,pr,lr⟩,w,tag,
        (readTable w c).mpr ⟨hc,x,hx,y,hy,tag,l,r,lr,s,t,u,v,xs,xt,sl,vr,value⟩⟩
  have strengthen {K L x y p p'} (rule : It_capture_monotone_d A R z K L)
      (hp' : M.mem p' A) (below : Below_d M A R z p p')
      (old : It_capture_graph_at_d K L x y p') : It_capture_graph_at_d K L x y p := by
    obtain_dep ⟨c,p'c,w,tag,wc⟩ := old
    obtain_dep ⟨d,pd,wd⟩ := rule p p' hp' below w ⟨c,p'c,wc⟩
    exact ⟨d,pd,w,tag,wd⟩
  refine ⟨P,J,U,product,projection,?_,?_⟩
  · intro p p' hp' below w hit
    obtain_dep ⟨c,p'c,wc⟩ := hit
    obtain_dep ⟨_,x,hx,y,hy,tag,_⟩ := (readTable w c).mp wc
    obtain_dep ⟨_,_,s,t,u,v,xs,xt,value,oldF,oldG⟩ :=
      (read x y p' hp').mp ⟨c,p'c,w,tag,wc⟩
    obtain_dep ⟨d,pd,w',tag',wd⟩ := (read x y p below.1).mpr
      ⟨hx,hy,s,t,u,v,xs,xt,value,strengthen left hp' below oldF,strengthen right hp' below oldG⟩
    exact ⟨d,pd,((kp_pair_l (ZF.modelsKP Z))).unique tag' tag ▸ wd⟩
  · intro H generic x y
    constructor
    · rintro ⟨p,hp,hit⟩
      obtain_dep ⟨hx,hy,s,t,u,v,xs,xt,value,hitF,hitG⟩ := (read x y p (generic.proper p hp).1).mp hit
      exact ⟨hx,hy,s,t,u,v,xs,xt,value,⟨p,hp,hitF⟩,⟨p,hp,hitG⟩⟩
    · rintro ⟨hx,hy,s,t,u,v,xs,xt,value,⟨p,hp,hitF⟩,⟨p',hp',hitG⟩⟩
      obtain_dep ⟨r,hr,rp,rp'⟩ := generic.directed p p' hp hp'
      have rA := generic.proper r hr
      exact ⟨r,hr,(read x y r rA.1).mpr ⟨hx,hy,s,t,u,v,xs,xt,value,
        strengthen left (generic.proper p hp).1 ⟨rA.1,rA.2,rp⟩ hitF,
        strengthen right (generic.proper p' hp').1 ⟨rA.1,rA.2,rp'⟩ hitG⟩⟩

/-- The captured relation is an actual set in the forcing extension.
    Every entry between two checked coordinates comes from a condition in
    the original generic, including when the table is a composite capture. -/
theoremₛ it_capture_graph_value_l {A R z b F W : M.Domain}
    {H : M.Domain → Prop} (O : Cond_order_d M A R z) (generic : Generic_d M A R z H)
    (hb : H b) (e : M.Domain → (extension_l M Z A R z H).Domain)
    (checks : ∀ x s, Check_d M b x s → Qval_d M A R z H s (e x))
    (injective : Function.Injective e)
    (full : ∀ x y, (extension_l M Z A R z H).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) :
    ∃ τ, ∃ Y : (extension_l M Z A R z H).Domain, Qval_d M A R z H τ Y ∧
      ∀ x y, Entry_d (extension_l M Z A R z H) (e x) (e y) Y ↔
        ∃ p, H p ∧ It_capture_graph_at_d F W x y p := by
  let E := extension_l M Z A R z H
  obtain_dep ⟨τ,name,rows⟩ := it_capture_name_l Z (F := F) (W := W) (generic.proper b hb).1
  obtain_dep ⟨Y,value,members⟩ := it_capture_value_l Z O generic hb e checks name rows
  refine ⟨τ,Y,value,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨v,tag,hv⟩
    obtain_dep ⟨a,p,hp,hit,ev⟩ := (members v).mp hv
    obtain_dep ⟨w,xy⟩ := ((kp_pair_l (ZF.modelsKP Z))).total x y
    have ew := kpair_unique_l E (extension_ext_l O Z generic) (image_kpair_l e full xy) tag
    have aw := injective (ev.trans ew.symm)
    obtain_dep ⟨c,pc,ac⟩ := hit
    exact ⟨p,hp,c,pc,w,xy,aw ▸ ac⟩
  · rintro ⟨p,hp,c,pc,v,tag,vc⟩
    exact ⟨e v,image_kpair_l e full tag,(members (e v)).mpr ⟨v,p,hp,⟨c,pc,vc⟩,rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
