import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 实际无换源尾段的传递极限和右因子

有共同良基目标的相容腿证明带标号商良基。以一个字面隶属分量传递外延性，
对商作 Mostowski 坍塌，再在同一极限上构造初等因子。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ it_tail_literal_ext_l {b X S : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X S) (transitive : M.TransitiveSet X) : Wc_ext_d X S := by
  intro x hx y hy same
  apply Z.1.eq_of_same_members x y
  intro z
  constructor
  · intro hzx
    have hz := transitive x hx z hzx
    exact ((model.2 z y).mp ((same z hz).mp ((model.2 z x).mpr ⟨hz,hx,hzx⟩))).2.2
  · intro hzy
    have hz := transitive y hy z hzy
    exact ((model.2 z x).mp ((same z hz).mpr ((model.2 z y).mpr ⟨hz,hy,hzy⟩))).2.2

/-- 从同一实际尾段上的相容初等腿构造传递极限及其到共同目标的因子。
    输出所有规范入腿与右因子的复合式。 -/
theoremₛ it_tail_transitive_factor_l {ω α T Q G C L d Y S P : M.Domain}
    (hω : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (inside : M.MemberSubset C α) (directed : Di_order_d C L)
    (orderRead : ∀ i j, Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ Rd_entry_d i j T)
    (nonempty : ∃ i, M.mem i C) (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (maps : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d Y S P) :
    ∃ A p H R q c N W J τ, It_system_d C L Q G A p H R ∧ Di_limit_d A p H R q N W ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c N W ∧ M.TransitiveSet N ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G c N W J ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N Y τ ∧
      (∀ i j, Rd_entry_d i j J ↔ M.mem i C ∧ It_project_d q i j) ∧
      ∀ i f j, Rd_entry_d i f P → Rd_entry_d i j J → It_comp_d j τ f := by
  obtain_dep ⟨A,p,H,R,system⟩ := it_system_l Z hω diagram directed inside orderRead
  have elementary := system.elementary_l Z hω diagram inside orderRead
  obtain_dep ⟨i,hi⟩ := nonempty
  obtain_dep ⟨b,hb⟩ := (diagram.model_domain i).mp (inside i hi)
  obtain_dep ⟨X,U,mx,tx⟩ := literal i b hb
  obtain_dep ⟨x,hx⟩ := mx.1.2.1
  obtain_dep ⟨a,pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
  have ha := (system.tags.nodes a).mpr ⟨i,x,hi,pair,b,X,U,hb,mx.1.1,hx⟩
  obtain_dep ⟨c₀,q₀,N₀,W₀,rawLimit,rawModel⟩ := di_model_exists_l Z system.system ⟨a,ha⟩
  have targetWf := (it_wf_mem_l (ZF.modelsKP Z) target).read_l (kp_pair_l (ZF.modelsKP Z)) target.1
  have well := it_realizer_wf_l Z diagram inside system rawLimit (maps.realizer_l Z hω) targetWf
  obtain_dep ⟨j,hj,_⟩ := it_stage_limit_l Z hω diagram system elementary rawLimit rawModel hi hb mx.1
  have ext := hj.extensional_l Z hω mx.1 rawModel (it_tail_literal_ext_l Z mx tx)
  obtain_dep ⟨N,e,_,c,W,tn,_,bij,mn,map,_,_,_⟩ := wc_smaps_l Z hω rawModel well ext
  obtain_dep ⟨J,q,cone,projection,nativeRead,legRead⟩ :=
    it_limit_cone_l Z hω diagram inside system elementary rawLimit rawModel mn.1 map bij.2
  have limit := di_limit_iso_l (ZF.modelsKP Z) rawLimit bij projection nativeRead mn.1.2.2
    (fun _ _ _ _ vx vy => map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hω rawModel mn.1 vx vy)
  obtain_dep ⟨τ,hτ,law⟩ := it_embedding_factor_l Z hω diagram inside system elementary limit mn.1 maps
  refine ⟨A,p,H,R,q,c,N,W,J,τ,system,limit,mn,tn,cone,hτ,legRead,?_⟩
  intro i f g hf hg
  obtain_dep ⟨b',X',R',hb',model⟩ := diagram.model_l Z (inside i ((cone.domain i).mpr ⟨g,hg⟩))
  have fMap := maps.elementary i f b' X' R' hf hb' model
  have gMap := cone.elementary i g b' X' R' hg hb' model
  have factors {x z y : M.Domain} (xz : Rd_entry_d x z g) (xy : Rd_entry_d x y f) :
      Rd_entry_d z y τ := by
    obtain_dep ⟨a',tag,az⟩ := (((legRead i g).mp hg).2.2 x z).mp xz
    exact law a' i x f z y tag hf az xy
  refine ⟨fMap.1.1.1.1,fun x y => ⟨?_,?_⟩⟩
  · intro xy
    obtain_dep ⟨z,_,xz⟩ := gMap.1.1.2.2 x (fMap.1.1.input_mem_of_pairMember xy)
    exact ⟨z,xz,factors xz xy⟩
  · rintro ⟨z,xz,zy⟩
    obtain_dep ⟨y',_,xy⟩ := fMap.1.1.2.2 x (gMap.1.1.input_mem_of_pairMember xz)
    exact hτ.1.1.1.2 z y' y (factors xz xy) zy ▸ xy

end YesMetaZFC.SetTheory.LargeCardinal
