import Conjectures.YesMetaSetTheory.NeemanCofinalPrefixAssembly.IntermediaryPrefixAssembly
import Conjectures.YesMetaSetTheory.NeemanIntermediaryRightLimit.IntermediaryTailFactor
import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubCanonicalLimit

/-! # Neeman 4.2.8 的中介右极限腿

沿同一条无换源尾段，以七列并图的 τ 列和复制末端的入腿构造相容锥。
中介极限及其右腿由该锥给出。每个旧前缀对该右腿给出精确的点值方程。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_intermediary_right_cone_row_d / it_intermediary_right_cone_row_m
    (U P i h) in M using Z.1 :=
  ⟪∃ f g, rd_entry0_sat_l(i,f,U) ∧ rd_entry0_sat_l(i,g,P) ∧ it_comp_sat_l(f,g,h)⟫

private theoremₛ it_intermediary_right_cone_l
    {ω α T Q G Q' G' B C d Y S P U : M.Domain}
    (mid : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (copy : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q' G')
    (inside : M.MemberSubset C α) (covered : M.MemberSubset C B)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U) (dom : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U)
    (typed : ∀ i f a X V b W R, Rd_entry_d i f U → Rd_entry_d i a Q → Rd_entry_d i b Q' →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X V → Smdl_d (kp_pair_l (ZF.modelsKP Z)) b W R → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X W f)
    (square : ∀ i j f g τ ρ, M.mem i C → M.mem j C → It_map_d G i j f → It_map_d G' i j g →
      Rd_entry_d i τ U → Rd_entry_d j ρ U →
      ∀ x y u v, Rd_entry_d x y f → Rd_entry_d x u τ → Rd_entry_d u v g → Rd_entry_d y v ρ)
    (copyLegs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' d Y S P) :
    ∃ P₀, It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d Y S P₀ ∧
      ∀ i h, Rd_entry_d i h P₀ ↔ M.mem i C ∧
        ∃ f g, Rd_entry_d i f U ∧ Rd_entry_d i g P ∧ It_comp_d f g h := by
  have compose {i f g a X V : M.Domain} (hi : M.mem i C)
      (row : Rd_entry_d i f U) (leg : Rd_entry_d i g P)
      (ha : Rd_entry_d i a Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X V) :
      ∃ h, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X Y h ∧ It_comp_d f g h := by
    obtain_dep ⟨b,W,R,hb,mw⟩ := copy.model_l Z (inside i hi)
    exact it_comp_elementary_l Z (typed i f a X V b W R row ha hb mx mw)
      (copyLegs.elementary i g b W R leg hb mw)
  obtainₛ D, _range, P₀, graph, read := ⟪i ∈ C ↦ h | It_intermediary_right_cone_row_d(U,P,i,h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨f,hf⟩ := (dom i).mp (inside i hi)
    obtain_dep ⟨g,hg⟩ := (copyLegs.domain i).mp (covered i hi)
    obtain_dep ⟨a,X,V,ha,mx⟩ := mid.model_l Z (inside i hi)
    obtain_dep ⟨h,_,comp⟩ := compose hi hf hg ha mx
    exact ⟨h,f,g,hf,hg,comp⟩
  case unique =>
    intro i _ h k left right
    obtain_dep ⟨f,g,hf,hg,comp⟩ := left
    obtain_dep ⟨f',g',hf',hg',comp'⟩ := right
    have ef := fn.2 i f' f hf' hf
    have eg := copyLegs.function.2 i g' g hg' hg
    subst f' g'
    exact comp.unique_l Z.1 comp'
  refine ⟨P₀,⟨copyLegs.model,graph.1,graph.2.1,?_,?_⟩,read⟩
  · intro i h a X V ih ha mx
    obtain_dep ⟨hi,f,g,hf,hg,comp⟩ := (read i h).mp ih
    obtain_dep ⟨k,elem,comp'⟩ := compose hi hf hg ha mx
    exact comp'.unique_l Z.1 comp ▸ elem
  · intro i j e h k edge ih jk x y z xy yz
    obtain_dep ⟨hi,f,g,hf,hg,comp⟩ := (read i h).mp ih
    obtain_dep ⟨hj,f',g',hf',hg',comp'⟩ := (read j k).mp jk
    obtain_dep ⟨a,X,V,ha,mx⟩ := mid.model_l Z (inside i hi)
    obtain_dep ⟨a',X',V',ha',mx'⟩ := mid.model_l Z (inside j hj)
    obtain_dep ⟨b,Y₀,R,hb,my⟩ := copy.model_l Z (inside i hi)
    obtain_dep ⟨b',Y₁,R',hb',my'⟩ := copy.model_l Z (inside j hj)
    obtain_dep ⟨e',edge'⟩ := copy.map_l Z (mid.map_bound_l Z edge)
    have m := mid.elementary i j e a X V a' X' V' edge ha ha' mx mx'
    have t := typed i f a X V b Y₀ R hf ha hb mx my
    have t' := typed j f' a' X' V' b' Y₁ R' hf' ha' hb' mx' my'
    have c := copy.elementary i j e' b Y₀ R b' Y₁ R' edge' hb hb' my my'
    obtain_dep ⟨u,hu,xu⟩ := t.1.1.2.2 x (m.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨v,_,uv⟩ := c.1.1.2.2 u hu
    obtain_dep ⟨w,yw,wz⟩ := (comp'.2 y z).mp yz
    have yv := square i j e e' f f' hi hj edge edge' hf hf' x y u v xy xu uv
    have eq := t'.1.1.1.2 y w v yw yv
    exact (comp.2 x z).mpr ⟨u,xu,copyLegs.commute i j e' g g' edge' hg hg' u v z uv (eq ▸ wz)⟩

/-- 从原树和见证取无换源尾段，在该尾段的中介秩层上构造实际传递极限。
    由各前缀的右方块验证相容性，输出右腿的全部点值和精确复合图。 -/
theoremₛ It_intermediary_prefix_columns_d.limit_right_l
    {ω root len α T Q G E Θ A T₀ N₀ J₀ Q' G' B d Y S P : M.Domain} {F : Fin 7 → M.Domain}
    (columns : It_intermediary_prefix_columns_d Z ω α T A F)
    (tree : It_tree_core_d Z ω root len T Q G E)
    (witness : It_drop_witness_d Z ω len Q G E Θ)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (hα : M.mem α len) (limit : M.IsLimitOrdinal α)
    (mid : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T₀ N₀ J₀) (copy : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T₀ Q' G')
    (orderRead : ∀ i j, Rd_entry_d i j T₀ ↔ M.mem j α ∧ Rd_entry_d i j T)
    (midLiteral : ∀ i b, Rd_entry_d i b N₀ → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (copyInside : ∀ i, M.mem i α → Rd_entry_d i α T → M.mem i B)
    (copyTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (copyLegs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' d Y S P)
    (elementary : ∀ n β H i f a X V b W R, Rd_entry_d n β A → Rd_entry_d n H (F 6) →
      (M.mem i β ∨ i = β) → Rd_entry_d i f H → Rd_entry_d i a N₀ → Rd_entry_d i b Q' →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X V → Smdl_d (kp_pair_l (ZF.modelsKP Z)) b W R → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X W f)
    (square : ∀ n β H i j f g τ ρ, Rd_entry_d n β A → Rd_entry_d n H (F 6) →
      (M.mem j β ∨ j = β) → M.mem i j →
      (∀ s, Rd_entry_d i s T → M.mem s α → Rd_entry_d s j T → ¬ It_witness_switch_d T G Θ s) →
      It_map_d J₀ i j f → It_map_d G' i j g → Rd_entry_d i τ H → Rd_entry_d j ρ H →
      ∀ x y u v, Rd_entry_d x y f → Rd_entry_d x u τ → Rd_entry_d u v g → Rd_entry_d y v ρ) :
    ∃ U : Fin 7 → M.Domain, ∃ Switch D C L A₀ p H₀ R₀ q c N W J τ,
      (∀ s, M.mem s Switch ↔ It_witness_switch_d T G Θ s) ∧
      (∀ i, M.mem i C ↔ M.mem i α ∧ Rd_entry_d i α T ∧ ∀ s, M.mem s D → M.mem s i) ∧
      (∀ i, M.mem i α → ∃ j, M.mem j C ∧ M.mem i j) ∧
      (∀ i s, M.mem i C → Rd_entry_d i s T → M.mem s α → Rd_entry_d s α T → ¬ M.mem s Switch) ∧
      It_system_d C L N₀ J₀ A₀ p H₀ R₀ ∧ Di_limit_d A₀ p H₀ R₀ q N W ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c N W ∧ M.TransitiveSet N ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω C N₀ J₀ c N W J ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y τ ∧
      (∀ a, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (U a) ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α (U a) ∧
        ∀ n β H, Rd_entry_d n β A → Rd_entry_d n H (F a) →
          ∀ i, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → ∀ f, Rd_entry_d i f (U a) ↔ Rd_entry_d i f H) ∧
      (∀ z y, Rd_entry_d z y τ ↔ ∃ i f g j x u, M.mem i C ∧
        Rd_entry_d i f (U 6) ∧ Rd_entry_d i g P ∧ Rd_entry_d i j J ∧
        Rd_entry_d x z j ∧ Rd_entry_d x u f ∧ Rd_entry_d u y g) ∧
      ∀ n β H i f g j, Rd_entry_d n β A → Rd_entry_d n H (F 6) →
        (M.mem i β ∨ i = β) → Rd_entry_d i f H → Rd_entry_d i g P → Rd_entry_d i j J →
        ∃ h, It_comp_d f g h ∧ It_comp_d j τ h := by
  obtain_dep ⟨Switch,D,C,L,_,_,_,_,_,_,_,_,_,readS,_,_,_,readC,readL,cofinal,clean,_,_,_,originalSystem,_,_⟩ :=
    witness.canonical_switch_limit_l Z tree literal hα limit
  obtain_dep ⟨_,_,_,_,U,charts⟩ := columns.assemble_l Z tree.omega tree.diagram.order hα limit
  have inside : M.MemberSubset C α := fun i hi => ((readC i).mp hi).1
  have covered : M.MemberSubset C B := fun i hi => copyInside i (inside i hi) ((readC i).mp hi).2.1
  have directedRead i j :
      Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ Rd_entry_d i j T₀ := by
    refine (readL i j).trans ⟨?_,?_⟩
    · exact fun ⟨hi,hj,edge⟩ => ⟨hi,hj,(orderRead i j).mpr ⟨inside j hj,edge⟩⟩
    · exact fun ⟨hi,hj,edge⟩ => ⟨hi,hj,((orderRead i j).mp edge).2⟩
  have wide : 4 ≤ (6 : Fin 7).val := by decide
  have old {n β H i f : M.Domain} (nβ : Rd_entry_d n β A) (nH : Rd_entry_d n H (F 6))
      (hi : M.mem i β ∨ i = β) : Rd_entry_d i f (U 6) ↔ Rd_entry_d i f H :=
    (charts 6).2.2.2 n β H nβ nH i (hi.imp id (fun eq => ⟨wide,eq⟩)) f
  have rowTyped i f a X V b W R (row : Rd_entry_d i f (U 6)) (ha : Rd_entry_d i a N₀)
      (hb : Rd_entry_d i b Q') (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X V) (mw : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b W R) :
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X W f := by
    obtain_dep ⟨n,β,H,nβ,nH,hi,hf⟩ := ((charts 6).2.2.1 i f).mp row
    exact elementary n β H i f a X V b W R nβ nH (hi.imp id And.right) hf ha hb mx mw
  have rowSquare i j f g τ ρ (hi : M.mem i C) (hj : M.mem j C)
      (hf : It_map_d J₀ i j f) (hg : It_map_d G' i j g)
      (hτ : Rd_entry_d i τ (U 6)) (hρ : Rd_entry_d j ρ (U 6))
      x y u v (xy : Rd_entry_d x y f) (xu : Rd_entry_d x u τ) (uv : Rd_entry_d u v g) :
      Rd_entry_d y v ρ := by
    have edge := mid.map_bound_l Z hf
    rcases mid.order.forward i j edge with eq | lt
    · subst j
      have eq₁ := mid.identity i f hf x y xy
      have eq₂ := copy.identity i g hg u v uv
      have eq₃ := (charts 6).1.2 i τ ρ hτ hρ
      exact eq₃ ▸ eq₂ ▸ eq₁ ▸ xu
    · obtain_dep ⟨n,β,H,nβ,nH,hjβ,hjρ⟩ := ((charts 6).2.2.1 j ρ).mp hρ
      have jOld : M.mem j β ∨ j = β := hjβ.imp id And.right
      have iβ : M.mem i β := jOld.elim
        (fun jβ => (limit.1.mem (columns.terminal n β nβ).1).transitive j jβ i lt)
        (fun eq => eq ▸ lt)
      have normal s (is : Rd_entry_d i s T) (sα : M.mem s α) (sj : Rd_entry_d s j T) :
          ¬ It_witness_switch_d T G Θ s := fun sw =>
        clean i s hi is sα (tree.diagram.order.trans s j α sj ((readC j).mp hj).2.1) ((readS s).mpr sw)
      exact square n β H i j f g τ ρ nβ nH jOld lt normal hf hg
        ((old nβ nH (Or.inl iβ)).mp hτ) hjρ x y u v xy xu uv
  obtain_dep ⟨P₀,maps,route⟩ := it_intermediary_right_cone_l Z mid copy inside covered
    (charts 6).1 (charts 6).2.1 rowTyped rowSquare copyLegs
  have nonempty : ∃ i, M.mem i C := by
    obtain_dep ⟨i,hi⟩ := limit.2.1
    obtain_dep ⟨j,hj,_⟩ := cofinal i hi
    exact ⟨j,hj⟩
  obtain_dep ⟨A₀,p,H₀,R₀,q,c,N,W,J,τ,sys,lim,mn,tn,cone,last,_legRead,commute⟩ :=
    it_tail_transitive_factor_l Z tree.omega mid inside originalSystem.system.order directedRead
      nonempty midLiteral copyTarget maps
  have composed {i f g : M.Domain} (hi : M.mem i C)
      (hf : Rd_entry_d i f (U 6)) (hg : Rd_entry_d i g P) :
      ∃ h, Rd_entry_d i h P₀ ∧ It_comp_d f g h := by
    obtain_dep ⟨h,hh⟩ := (maps.domain i).mp hi
    obtain_dep ⟨_,f',g',hf',hg',comp⟩ := (route i h).mp hh
    have ef := (charts 6).1.2 i f' f hf' hf
    have eg := copyLegs.function.2 i g' g hg' hg
    exact ⟨h,hh,ef ▸ eg ▸ comp⟩
  refine ⟨U,Switch,D,C,L,A₀,p,H₀,R₀,q,c,N,W,J,τ,readS,readC,cofinal,clean,sys,lim,mn,tn,cone,last,
    fun a => ⟨(charts a).1,(charts a).2.1,(charts a).2.2.2⟩,?_,?_⟩
  · intro z y
    constructor
    · intro zy
      obtain_dep ⟨i,j,x,hj,xz⟩ := cone.cover z (last.1.1.input_mem_of_pairMember zy)
      have hi := (cone.domain i).mpr ⟨j,hj⟩
      obtain_dep ⟨h,hh⟩ := (maps.domain i).mp hi
      obtain_dep ⟨_,f,g,hf,hg,comp⟩ := (route i h).mp hh
      have xy := ((commute i h j hh hj).2 x y).mpr ⟨z,xz,zy⟩
      obtain_dep ⟨u,xu,uy⟩ := (comp.2 x y).mp xy
      exact ⟨i,f,g,j,x,u,hi,hf,hg,hj,xz,xu,uy⟩
    · rintro ⟨i,f,g,j,x,u,hi,hf,hg,hj,xz,xu,uy⟩
      obtain_dep ⟨h,hh,comp⟩ := composed hi hf hg
      have xy := (comp.2 x y).mpr ⟨u,xu,uy⟩
      obtain_dep ⟨z',xz',zy⟩ := ((commute i h j hh hj).2 x y).mp xy
      obtain_dep ⟨b,X,V,hb,mx⟩ := mid.model_l Z (inside i hi)
      have map := cone.elementary i j b X V hj hb mx
      exact map.1.1.1.2 x z' z xz' xz ▸ zy
  · intro n β H i f g j nβ nH hi hf hg hj
    obtain_dep ⟨h,hh,comp⟩ := composed ((cone.domain i).mpr ⟨j,hj⟩) ((old nβ nH hi).mpr hf) hg
    exact ⟨h,comp,commute i h j hh hj⟩

end YesMetaZFC.SetTheory.LargeCardinal
