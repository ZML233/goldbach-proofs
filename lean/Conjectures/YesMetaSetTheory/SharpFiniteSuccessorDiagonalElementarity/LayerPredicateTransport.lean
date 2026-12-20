import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.NamedPredicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 实数谓词 Jensen 层沿初等图的像

真实图先搬运层递归的集合证书。限制同一张图得到两层间的集合嵌入。
谓词通过层内的实数对象解释，故扩张公式对两层各自的全部元素量化。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在包含 ω 的真实 Jensen 层中，截取 ω 的谓词迹即取得原实数对象。 -/
theoremₛ sharp_predicate_real_mem_l (z : M.Models ZF) {D ω a U : M.Domain}
    (oa : M.IsOrdinal a) (level : Ja_value_d D a U)
    (ωU : M.mem ω U) (real : M.MemberSubset D ω) : M.mem D U := by
  have cut : Ra_cut_d D ω D := ra_cut_iff_l.mpr fun x =>
    ⟨fun hx => ⟨real x hx, hx⟩, And.right⟩
  exact (ja_value_closed_l (ZF.models_kpi_l z) oa level).2 ω ωU D cut

variable (z : M.Models ZF)

private theoremₛ sharp_jensen_transitive_source_l {T : M.Domain} (tr : M.TransitiveSet T)
    (nt : Nonempty {x // M.mem x T}) {r i W : (rt_model_l T nt).Domain}
    (h : Ja_value_d r i W) : Ja_value_d r.val i.val W.val := by
  let e : (rt_model_l T nt).Domain → M.Domain := Subtype.val
  have injective : Function.Injective e := fun _ _ same => Subtype.ext same
  have full (s : (rt_model_l T nt).Domain) (x : M.Domain) :
      M.mem x (e s) ↔ ∃ t : (rt_model_l T nt).Domain, (rt_model_l T nt).mem t s ∧ e t = x :=
    ⟨fun hx => ⟨⟨x, tr s.val s.property x hx⟩, hx, rfl⟩, fun ⟨t, ht, eq⟩ => eq ▸ ht⟩
  exact Ja_value_d.image_l (M := rt_model_l T nt) (N := M) e injective full h

private theorem sharp_graph_formula_l {ω c C R d X S j : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l C nc) n) (η : Env (rt_model_l X nx) n)
    (pairs : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let ρ' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1) n := ⟨ρ.bound, ρ.free⟩
  let η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := S) dst.1.2.1) n := ⟨η.bound, η.free⟩
  have left : Formula.satisfies ρ φ ↔ Formula.satisfies ρ' φ :=
    smem_formula_l (kp_pair_l (ZF.modelsKP z)) src nc φ ρ
  have right : Formula.satisfies η φ ↔ Formula.satisfies η' φ :=
    smem_formula_l (kp_pair_l (ZF.modelsKP z)) dst nx φ η
  have moved : Formula.satisfies ρ' φ ↔ Formula.satisfies η' φ :=
    smap_source_l (kp_pair_l (ZF.modelsKP z)) z hw src.1 dst.1 map φ closed ρ' η' (fun i => pairs i)
  exact left.trans (moved.trans right.symm)

private noncomputable def sharp_jensen_query_m : Formula 1 3 :=
  ja_value_m (.bound 0) (.bound 1) (.bound 2)

private theorem sharp_jensen_query_closed_l : sharp_jensen_query_m.FreeClosed :=
  ja_value_m_freeClosed (.bound (0 : Fin 3)) (.bound 1) (.bound 2) rfl rfl rfl

private def sharp_jensen_query_env_l {N : Structure.{u}} (q a U : N.Domain) : Env N 3 :=
  ⟨Fin.cases q (Fin.cases a (fun _ => U)), fun _ => q⟩

private theorem sharp_jensen_query_sat_l {N : Structure.{u}} (q a U : N.Domain) :
    Formula.satisfies (sharp_jensen_query_env_l (N := N) q a U) sharp_jensen_query_m ↔
      Ja_value_d (M := N) q a U :=
  ja_value_sat_l (sharp_jensen_query_env_l (N := N) q a U) (.bound 0) (.bound 1) (.bound 2)

private theorem sharp_jensen_graph_value_l {ω c C R d X S j : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (p α U : (rt_model_l C nc).Domain) (q β V : (rt_model_l X nx).Domain)
    (pq : Rd_entry_d p.val q.val j) (ab : Rd_entry_d α.val β.val j)
    (uv : Rd_entry_d U.val V.val j) (layer : Ja_value_d (M := rt_model_l C nc) p α U) :
    Ja_value_d (M := rt_model_l X nx) q β V := by
  let ρ := sharp_jensen_query_env_l (N := rt_model_l C nc) p α U
  let η := sharp_jensen_query_env_l (N := rt_model_l X nx) q β V
  let relates (i : Fin 3) := Rd_entry_d (ρ.bound i).val (η.bound i).val j
  have pairs (i : Fin 3) : relates i :=
    Fin.cases (motive := relates) pq
      (Fin.cases (motive := fun k => relates k.succ) ab (fun _ => uv)) i
  have moved := sharp_graph_formula_l z hw src dst map (nc := nc) (nx := nx) sharp_jensen_query_m
    sharp_jensen_query_closed_l ρ η pairs
  exact (sharp_jensen_query_sat_l (N := rt_model_l X nx) q β V).mp
    (moved.mp ((sharp_jensen_query_sat_l (N := rt_model_l C nc) p α U).mpr layer))

/-- 在源模型内部构造递归层，初等性和背景中的唯一性识别整个目标层。 -/
theoremₛ sharp_predicate_layer_image_l {ω c C R d X S j D a b V : M.Domain}
    (hw : M.IsOmega ω) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} (zC : (rt_model_l C nc).Models ZF)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j)
    (fix : Rd_entry_d D D j) (ab : Rd_entry_d a b j) (level : Ja_value_d D b V) :
    ∃ U, Ja_value_d D a U ∧ Rd_entry_d U V j := by
  let nx : Nonempty {x // M.mem x X} := ⟨⟨D, map.1.1.output_mem_of_pairMember fix⟩⟩
  let A := rt_model_l C nc
  let B := rt_model_l X nx
  let p : A.Domain := ⟨D, map.1.1.input_mem_of_pairMember fix⟩
  let q : B.Domain := ⟨D, map.1.1.output_mem_of_pairMember fix⟩
  let α : A.Domain := ⟨a, map.1.1.input_mem_of_pairMember ab⟩
  let β : B.Domain := ⟨b, map.1.1.output_mem_of_pairMember ab⟩
  have existsU : ∃ U : A.Domain, Ja_value_d (M := A) p α U :=
    ja_value_exists_l (M := A) (ZF.models_kpi_l zC) p α
  obtain ⟨U, hU⟩ := existsU
  have funJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) j C X := map.1.1
  obtain ⟨Y, hY, uy⟩ := funJ.2.2 U.val U.property
  let v : B.Domain := ⟨Y, hY⟩
  have hv : Ja_value_d (M := B) q β v :=
    sharp_jensen_graph_value_l z hw src dst map (nc := nc) (nx := nx) p α U q β v fix ab uy hU
  have targetLevel : Ja_value_d (M := M) D b Y :=
    sharp_jensen_transitive_source_l trX nx (r := q) (i := β) (W := v) hv
  have sourceLevel : Ja_value_d (M := M) D a U.val :=
    sharp_jensen_transitive_source_l trC nc (r := p) (i := α) (W := U) hU
  have same : Y = V := ja_value_unique_l (M := M) (A := D) (a := b)
    (ZF.models_kpi_l z) targetLevel level
  exact ⟨U.val, sourceLevel, same ▸ uy⟩

/-- 原图的真实限制取值于整个目标层，运行在任意背景模型内部。 -/
theoremₛ sharp_layer_graph_restrict_l {ω c C R d X S j U V : M.Domain}
    (hw : M.IsOmega ω) (trC : M.TransitiveSet C)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j) (uv : Rd_entry_d U V j) :
    ∃ G, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) G U V ∧
      ∀ x y, Rd_entry_d x y G ↔ M.mem x U ∧ Rd_entry_d x y j := by
  obtainₛ G, restriction := ⟪j ↾ U⟫ using (kp_pair_l (ZF.modelsKP z))
  have funX := restriction.isSetFunctionFromTo map.1.1
    (fun x hx => trC U (map.1.1.input_mem_of_pairMember uv) x hx)
  have read (x y : M.Domain) :
      Rd_entry_d x y G ↔ M.mem x U ∧ Rd_entry_d x y j := restriction.2 x y
  have bound (x y : M.Domain) (xy : Rd_entry_d x y G) : M.mem y V :=
    (map.member_l (kp_pair_l (ZF.modelsKP z)) z hw src dst ((read x y).mp xy).2 uv).mp ((read x y).mp xy).1
  exact ⟨G, ⟨⟨funX.1, funX.2.1,
    fun x hx => (funX.2.2 x hx).imp fun y hy => ⟨bound x y hy.2, hy.2⟩⟩,
    fun x y t xt yt => map.1.2 x y t ((read x t).mp xt).2 ((read y t).mp yt).2⟩, read⟩

/-- 固定的实数作为两层的命名参数，传输任意自由闭合的扩张公式。 -/
theoremₛ sharp_named_layer_truth_l {ω c C R d X S j D U V : M.Domain}
    (hw : M.IsOmega ω) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j) (fix : Rd_entry_d D D j)
    (uv : Rd_entry_d U V j) (trU : M.TransitiveSet U) (trV : M.TransitiveSet V)
    (du : M.mem D U) (dv : M.mem D V)
    {nu : Nonempty {x // M.mem x U}} {nv : Nonempty {x // M.mem x V}}
    {n} (f : LpExpandedFormula n) (closed : f.FreeClosed)
    (ρ : Env (rt_model_l U nu) n) (η : Env (rt_model_l V nv) n)
    (points : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    lp_expanded_satisfies_l (fun x : (rt_model_l U nu).Domain => M.mem x.val D) ρ f ↔
      lp_expanded_satisfies_l (fun x : (rt_model_l V nv).Domain => M.mem x.val D) η f := by
  let p : Formula 1 (n + 1) := sharp_named_formula_m f .newest (fun i => .bound i.succ)
  have cp : p.FreeClosed := sharp_named_formula_closed_l f closed _ _ rfl (fun _ => rfl)
  let q : Formula 1 (n + 2) := lr_rel_m p .newest (fun i => .bound i.succ)
  have cq : q.FreeClosed := lr_rel_closed_l p cp _ _ rfl (fun _ => rfl)
  have dq : q.IsDelta0 := lr_rel_delta_l p _ _
  let σ {T : M.Domain} {nt : Nonempty {x // M.mem x T}} (θ : Env (rt_model_l T nt) n) : Env M (n + 2) :=
    ((image_env_l (M := rt_model_l T nt) (N := M) Subtype.val θ).push D).push T
  have decode {T : M.Domain} (tr : M.TransitiveSet T) (dT : M.mem D T)
      {nt : Nonempty {x // M.mem x T}} (θ : Env (rt_model_l T nt) n) :
      Formula.satisfies (σ θ) q ↔
        lp_expanded_satisfies_l (fun x : (rt_model_l T nt).Domain => M.mem x.val D) θ f := by
    let name : (rt_model_l T nt).Domain := ⟨D, dT⟩
    have params (i : Fin (n + 1)) :
        (.bound i.succ : Term (n + 2)).eval (σ θ) = ((θ.push name).bound i).val :=
      Fin.cases rfl (fun _ => rfl) i
    exact (sc_relative_sat_l tr nt p cp (θ.push name) (σ θ) .newest
      (fun i => .bound i.succ) rfl params).trans
        (sharp_named_formula_sat_l (rt_model_ext_l z.1 tr nt) f closed name .newest
          (fun i => .bound i.succ) (θ.push name) θ rfl (fun _ => rfl))
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP z)) z hw trC trX src dst map q cq dq (σ ρ) (σ η)
    (Fin.cases uv (Fin.cases fix points))
  exact (decode trU du ρ).symm.trans (moved.trans (decode trV dv η))

end YesMetaZFC.SetTheory.InnerModel
