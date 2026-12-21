import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedInitialInclusion
import Conjectures.YesMetaSetTheory.SharpNormalSupportGroundHeight.NormalSupportGroundHeight
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportGroundFixed
import YesMetaZFC.Model.SetTheory.LevyReflection

/-! # 原命名 Jensen 层在同一正规测度的长支撑坍塌中的像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

private noncomputable def sharp_support_height_m : Formula 1 2 :=
  .conj (Formula.forallMem .newest (.conj (.mem .newest (.bound 2)) (KP.ord0_m .newest)))
    (Formula.forallMem (.bound 1) (.imp (KP.ord0_m .newest) (.mem .newest (.bound 1))))

private theorem sharp_support_height_closed_l : sharp_support_height_m.FreeClosed :=
  ⟨(Formula.forallMem_freeClosed _ _).mpr ⟨rfl,⟨⟨rfl,rfl⟩,KP.ord0_m_freeClosed _ rfl⟩⟩,
    (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,⟨KP.ord0_m_freeClosed _ rfl,⟨rfl,rfl⟩⟩⟩⟩

private theorem sharp_support_height_delta_l : sharp_support_height_m.IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (KP.ord0_delta_l _)))
    (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem ..)))

private theorem sharp_support_height_sat_l (C : M.Models ZFC) (ρ : Env M 2) :
    Formula.satisfies ρ sharp_support_height_m ↔ Ra_height_d (ρ.bound 0) (ρ.bound 1) := by
  have readsOrdinal (x : M.Domain) :
      Formula.satisfies (ρ.push x) (KP.ord0_m .newest) ↔ M.IsOrdinal x :=
    KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l C)) (ρ.push x) .newest
  simp only [sharp_support_height_m, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_imp_iff, readsOrdinal]
  exact ⟨fun h x => ⟨h.1 x, fun hx => h.2 x hx.1 hx.2⟩,
    fun h => ⟨fun x => (h x).mp, fun x hx ox => (h x).mpr ⟨hx,ox⟩⟩⟩

/-- 原 Jensen 源放入实际秩层后，与其长支撑像共用空支撑初等图。 -/
structure Sharp_relative_measured_long_layer_m {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (ℓ : M.Domain) where
  ambientSource : M.Domain
  ambientTarget : M.Domain
  sourceCode : M.Domain
  sourceRelation : M.Domain
  targetCode : M.Domain
  targetRelation : M.Domain
  graph : M.Domain
  criticalImage : M.Domain
  index : M.Domain
  carrier : M.Domain
  source_transitive : M.TransitiveSet ambientSource
  target_transitive : M.TransitiveSet ambientTarget
  source_model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sourceCode ambientSource sourceRelation
  target_model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) targetCode ambientTarget targetRelation
  elementary : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω sourceCode targetCode ambientSource ambientTarget graph
  support : ∃ S G D q f, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S ambientSource ∧
    Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f ambientTarget targetCode targetRelation ∧
    (∀ x y, Rd_entry_d x y D ↔ M.mem x ambientSource ∧ x = y) ∧
    ∀ x t y, M.mem x ambientSource → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y graph ↔ Nm_stage_value_d q f t y)
  critical_row : Rd_entry_d κ criticalImage graph
  index_row : Rd_entry_d source.α index graph
  layer_row : Rd_entry_d source.X carrier graph
  name_row : Rd_entry_d a a graph
  length_ordinal : M.IsOrdinal ℓ
  index_ordinal : M.IsOrdinal index
  layer : Ja_value_d a index carrier
  name_mem : M.mem a carrier
  height : Ra_height_d criticalImage carrier
  covers : M.MemberSubset ℓ criticalImage

private noncomputable def sharp_support_jensen_m : Formula 1 3 :=
  ja_value_m .newest (.bound 1) (.bound 2)

private theorem sharp_support_jensen_closed_l : sharp_support_jensen_m.FreeClosed :=
  ja_value_m_freeClosed (.newest : Term 3) (.bound 1) (.bound 2) rfl rfl rfl

private def sharp_support_jensen_env_l {N : Structure.{u}} (a α X : N.Domain) : Env N 3 :=
  ⟨Fin.cases a (Fin.cases α (fun _ => X)), fun _ => a⟩

private theorem sharp_support_jensen_sat_l {N : Structure.{u}} (a α X : N.Domain) :
    Formula.satisfies (sharp_support_jensen_env_l (N := N) a α X) sharp_support_jensen_m ↔
      Ja_value_d (M := N) a α X :=
  ja_value_sat_l (sharp_support_jensen_env_l (N := N) a α X) .newest (.bound 1) (.bound 2)

private theoremₛ sharp_support_reflect_jensen_l (C : M.Models ZFC) {κ a α X : M.Domain}
    (layer : Ja_value_d a α X) (nameMem : M.mem a X) :
    ∃ V, M.TransitiveSet V ∧ M.mem κ V ∧
      ∃ (αV : M.mem α V) (xV : M.mem X V) (aV : M.mem a V),
        Ja_value_d (M := rt_model_l V ⟨⟨a, aV⟩⟩) ⟨a, aV⟩ ⟨α, αV⟩ ⟨X, xV⟩ := by
  obtainₛ P, hp := ⟪{X, α}⟫
  obtainₛ Q, hq := ⟪{κ, P}⟫
  obtain_dep ⟨_, V, rank, _, qV, reflect⟩ :=
    ZF.lr_reflect_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) sharp_support_jensen_m sharp_support_jensen_closed_l Q
  have xt : M.TransitiveSet V := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank
  have κV : M.mem κ V := xt Q qV κ ((hq κ).mpr (.inl rfl))
  have pV : M.mem P V := xt Q qV P ((hq P).mpr (.inr rfl))
  have xV : M.mem X V := xt P pV X ((hp X).mpr (.inl rfl))
  have αV : M.mem α V := xt P pV α ((hp α).mpr (.inr rfl))
  have aV : M.mem a V := xt X xV a nameMem
  let nv : Nonempty {x // M.mem x V} := ⟨⟨a, aV⟩⟩
  let A := rt_model_l V nv
  let ρ : Env A 3 := sharp_support_jensen_env_l (N := A) ⟨a, aV⟩ ⟨α, αV⟩ ⟨X, xV⟩
  let σ : Env M 3 := image_env_l (M := A) (N := M) Subtype.val ρ
  let inRank (i : Fin 3) : Prop := M.mem (σ.bound i) V
  have params (i : Fin 3) : inRank i :=
    Fin.cases (motive := inRank) aV
      (Fin.cases (motive := fun h => inRank h.succ) αV (fun _ => xV)) i
  have truth : Formula.satisfies σ sharp_support_jensen_m :=
    (ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mpr layer
  have inside : Formula.satisfies ρ sharp_support_jensen_m :=
    (sc_relative_sat_l xt nv sharp_support_jensen_m sharp_support_jensen_closed_l
      ρ (σ.push V) .newest (fun i => .bound i.succ) rfl (fun _ => rfl)).mp
        ((reflect σ params).mp truth)
  have recursiveLayer : Ja_value_d (M := A) ⟨a, aV⟩ ⟨α, αV⟩ ⟨X, xV⟩ :=
    (sharp_support_jensen_sat_l (N := A) ⟨a, aV⟩ ⟨α, αV⟩ ⟨X, xV⟩).mp inside
  exact ⟨V, xt, κV, αV, xV, aV, recursiveLayer⟩

private theorem sharp_support_graph_truth_l {𝒞 : OrderedPairConvention} (P : 𝒞.Interpretation M)
    (z : M.Models ZF) {ω c V R d Y J j : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d P c V R) (dst : Smem_d P d Y J) (map : Smap_d P ω c d V Y j)
    {nv : Nonempty {x // M.mem x V}} {ny : Nonempty {x // M.mem x Y}}
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l V nv) n) (η : Env (rt_model_l Y ny) n)
    (pairs : ∀ i, M.PairMember P (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let ρ' : Env (smdl_structure_l P (X := V) (R := R) src.1.2.1) n := ⟨ρ.bound, ρ.free⟩
  let η' : Env (smdl_structure_l P (X := Y) (R := J) dst.1.2.1) n := ⟨η.bound, η.free⟩
  have sourceIff : Formula.satisfies ρ φ ↔ Formula.satisfies ρ' φ :=
    smem_formula_l P (c := c) (X := V) (R := R) src nv φ ρ
  have targetIff : Formula.satisfies η φ ↔ Formula.satisfies η' φ :=
    smem_formula_l P (c := d) (X := Y) (R := J) dst ny φ η
  have moved : Formula.satisfies ρ' φ ↔ Formula.satisfies η' φ :=
    smap_source_l P z (ω := ω) (c := c) (d := d) (X := V) (Y := Y) (R := R) (S := J)
      (j := j) hw src.1 dst.1 map φ closed ρ' η' (fun i => pairs i)
  exact sourceIff.trans (moved.trans targetIff.symm)

private theorem sharp_support_jensen_graph_value_l {𝒞 : OrderedPairConvention}
    (P : 𝒞.Interpretation M) (z : M.Models ZF) {ω c V R d Y J j : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d P c V R) (dst : Smem_d P d Y J)
    (map : Smap_d P ω c d V Y j)
    {nv : Nonempty {x // M.mem x V}} {ny : Nonempty {x // M.mem x Y}}
    (a α X : (rt_model_l V nv).Domain) (q β T : (rt_model_l Y ny).Domain)
    (aq : M.PairMember P a.val q.val j) (αβ : M.PairMember P α.val β.val j)
    (xT : M.PairMember P X.val T.val j)
    (layer : Ja_value_d (M := rt_model_l V nv) a α X) :
    Ja_value_d (M := rt_model_l Y ny) q β T := by
  let A : Structure.{u} := rt_model_l V nv
  let B : Structure.{u} := rt_model_l Y ny
  let ρ : Env A 3 := sharp_support_jensen_env_l (N := A) a α X
  let η : Env B 3 := sharp_support_jensen_env_l (N := B) q β T
  let relates (i : Fin 3) : Prop := M.PairMember P (ρ.bound i).val (η.bound i).val j
  have pairs (i : Fin 3) : relates i :=
    Fin.cases (motive := relates) aq
      (Fin.cases (motive := fun h => relates h.succ) αβ (fun _ => xT)) i
  have moved : Formula.satisfies ρ sharp_support_jensen_m ↔ Formula.satisfies η sharp_support_jensen_m :=
    sharp_support_graph_truth_l P z (ω := ω) (c := c) (V := V) (R := R) (d := d)
      (Y := Y) (J := J) (j := j) hw src dst map (nv := nv) (ny := ny)
      sharp_support_jensen_m sharp_support_jensen_closed_l ρ η pairs
  have truth : Formula.satisfies ρ sharp_support_jensen_m :=
    (sharp_support_jensen_sat_l (N := A) a α X).mpr layer
  exact (sharp_support_jensen_sat_l (N := B) q β T).mp (moved.mp truth)

private theorem sharp_support_jensen_absolute_l {Y : M.Domain}
    (yt : M.TransitiveSet Y) (ny : Nonempty {x // M.mem x Y})
    {q β T : (rt_model_l Y ny).Domain} (layer : Ja_value_d (M := rt_model_l Y ny) q β T) :
    Ja_value_d (M := M) q.val β.val T.val := by
  let B : Structure.{u} := rt_model_l Y ny
  let e : B.Domain → M.Domain := Subtype.val
  have injective : Function.Injective e := fun _ _ same => Subtype.ext same
  have full (s : B.Domain) (x : M.Domain) :
      M.mem x (e s) ↔ ∃ t : B.Domain, B.mem t s ∧ e t = x :=
    ⟨fun hx => ⟨⟨x, yt s.val s.property x hx⟩, hx, rfl⟩, fun ⟨t, ht, eq⟩ => eq ▸ ht⟩
  exact Ja_value_d.image_l (M := B) (N := M) e injective full (A := q) (a := β) (Y := T) layer

private theorem sharp_support_jensen_image_l (C : M.Models ZFC)
    {ω c V R d Y J j a α X β T : M.Domain}
    (hw : M.IsOmega ω) (yt : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c V R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d V Y j)
    {aV : M.mem a V} {αV : M.mem α V} {xV : M.mem X V}
    {aY : M.mem a Y} {βY : M.mem β Y} {tY : M.mem T Y}
    (aa : Rd_entry_d a a j) (αβ : Rd_entry_d α β j) (xT : Rd_entry_d X T j)
    (inside : Ja_value_d (M := rt_model_l V ⟨⟨a, aV⟩⟩) ⟨a, aV⟩ ⟨α, αV⟩ ⟨X, xV⟩) :
    Ja_value_d a β T := by
  let nv : Nonempty {x // M.mem x V} := ⟨⟨a, aV⟩⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨⟨a, aY⟩⟩
  let A : Structure.{u} := rt_model_l V nv
  let B : Structure.{u} := rt_model_l Y ny
  let sourceName : A.Domain := ⟨a, aV⟩
  let sourceIndex : A.Domain := ⟨α, αV⟩
  let sourceCarrier : A.Domain := ⟨X, xV⟩
  let targetName : B.Domain := ⟨a, aY⟩
  let targetIndex : B.Domain := ⟨β, βY⟩
  let targetCarrier : B.Domain := ⟨T, tY⟩
  have namePair : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sourceName.val targetName.val j := aa
  have indexPair : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sourceIndex.val targetIndex.val j := αβ
  have layerPair : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) sourceCarrier.val targetCarrier.val j := xT
  have sourceLayer : Ja_value_d (M := A) sourceName sourceIndex sourceCarrier := inside
  have targetLayer : Ja_value_d (M := B) targetName targetIndex targetCarrier :=
    sharp_support_jensen_graph_value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) (ω := ω) (c := c) (V := V) (R := R) (d := d)
      (Y := Y) (J := J) (j := j) hw src dst map (nv := nv) (ny := ny)
      sourceName sourceIndex sourceCarrier targetName targetIndex targetCarrier
      namePair indexPair layerPair sourceLayer
  exact sharp_support_jensen_absolute_l (Y := Y) yt ny
    (q := targetName) (β := targetIndex) (T := targetCarrier) targetLayer

private theorem sharp_support_height_image_l (C : M.Models ZFC)
    {ω c V R d Y J j κ b X T : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet V) (yt : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c V R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d V Y j)
    (κb : Rd_entry_d κ b j) (xT : Rd_entry_d X T j) (height : Ra_height_d κ X) :
    Ra_height_d b T := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => X), fun _ => κ⟩
  let η : Env M 2 := ⟨Fin.cases b (fun _ => T), fun _ => b⟩
  let relates (i : Fin 2) : Prop := Rd_entry_d (ρ.bound i) (η.bound i) j
  have pairs (i : Fin 2) : relates i := Fin.cases (motive := relates) κb (fun _ => xT) i
  have moved : Formula.satisfies ρ sharp_support_height_m ↔
      Formula.satisfies η sharp_support_height_m :=
    smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw xt yt src dst map sharp_support_height_m
      sharp_support_height_closed_l sharp_support_height_delta_l ρ η pairs
  exact (sharp_support_height_sat_l C η).mp
    (moved.mp ((sharp_support_height_sat_l C ρ).mpr height))

/-- 用有限背景反射读出同一长支撑图中的真实相对 Jensen 层和序数高度。 -/
theoremₛ Sharp_relative_measured_source_m.long_named_layer_l {ω κ U a ℓ : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ)
    (lim : M.IsLimitOrdinal ℓ) :
    Nonempty (Sharp_relative_measured_long_layer_m C source ℓ) := by
  obtain_dep ⟨V, xt, κV, αV, xV, aV, inside⟩ :=
    sharp_support_reflect_jensen_l C (κ := κ) source.layer source.name_mem
  have ωV : M.mem ω V := xt κ κV ω above
  obtain_dep ⟨c,R,src⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ⟨κ,κV⟩
  have card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ :=
    ed_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1 source.measure.ultra source.measure.nonprincipal source.measure.complete
  obtain_dep ⟨S,G,D,q,f,Y,d,J,j,b,space,funs,stage,diag,yt,dst,map,κb,_,cover⟩ :=
    nm_support_ground_height_l C source.omega card above lim source.measure xt κV src
  obtain_dep ⟨β,βY,αβ⟩ := map.1.1.2.2 source.α αV
  obtain_dep ⟨T,tY,xT⟩ := map.1.1.2.2 source.X xV
  have fixedOmega := Smap_d.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.omega xt yt src dst map ωV
  have fixedNatural := Smap_d.natural_l (ZFC.models_zf_l C) source.omega xt yt src dst map ωV
  have aa := Smap_d.fixed_subset_l (ZFC.models_zf_l C) source.omega xt yt src dst map
    fixedOmega fixedNatural aV source.real
  have aY : M.mem a Y := map.1.1.output_mem_of_pairMember aa
  have βOrd : M.IsOrdinal β := map.ordinal_l (ZFC.models_zf_l C) source.omega xt yt src dst αβ source.index_ordinal
  have aT : M.mem a T := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.omega src dst aa xT).mp source.name_mem
  have actual : Ja_value_d a β T :=
    sharp_support_jensen_image_l C source.omega yt src dst map
      (aV := aV) (αV := αV) (xV := xV) (aY := aY) (βY := βY) (tY := tY)
      aa αβ xT inside
  have height : Ra_height_d b T :=
    sharp_support_height_image_l C source.omega xt yt src dst map κb xT source.height
  exact ⟨{
    ambientSource := V
    ambientTarget := Y
    sourceCode := c
    sourceRelation := R
    targetCode := d
    targetRelation := J
    graph := j
    criticalImage := b
    index := β
    carrier := T
    source_transitive := xt
    target_transitive := yt
    source_model := src
    target_model := dst
    elementary := map
    support := ⟨S,G,D,q,f,space,funs,stage,diag,cover.2⟩
    critical_row := κb
    index_row := αβ
    layer_row := xT
    name_row := aa
    length_ordinal := lim.1
    index_ordinal := βOrd
    layer := actual
    name_mem := aT
    height := height
    covers := cover.1 }⟩

/-- 每个真实相对 Jensen 层都作为集合属于一个同测度的长支撑像。 -/
theoremₛ Sharp_relative_measured_source_m.long_named_cover_layer_l {ω κ U a γ W : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ)
    (oγ : M.IsOrdinal γ) (level : Ja_value_d a γ W) :
    ∃ (ℓ : M.Domain) (target : Sharp_relative_measured_long_layer_m C source ℓ),
      M.mem W target.carrier := by
  have oω := source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C))
  obtain_dep ⟨δ,product,_⟩ := ZF.ordinalMultiplication_existsUnique (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω oγ
  have oδ := ZF.ordinalMultiplication_isOrdinal (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) oω oγ product
  have height := ja_height_l (ZFC.models_zf_l C) source.omega oγ product level
  obtain_dep ⟨ℓ,add,_⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ oω
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) oδ).limit_value
    (source.omega.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l C))) add
  obtain_dep ⟨e,empty,eω⟩ := source.omega.1.1
  have δℓ := (ZF.ordinalAddition_mem_iff (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) oω add).mpr
    (.inr ⟨e,eω,(ZF.ordinalAddition_zero_iff (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) empty).mpr rfl⟩)
  obtain_dep ⟨target⟩ := source.long_named_layer_l C above lim
  have δT := ((target.height δ).mp (target.covers δ δℓ)).1
  have absent (h : M.mem δ W) : False := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) δ ((height δ).mpr ⟨h,oδ⟩)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) oγ target.index_ordinal with eq | before | after
  · have same := ja_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l C)) (eq ▸ level) target.layer
    exact (absent (same.symm ▸ δT)).elim
  · exact ⟨ℓ,target,ja_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l C)) before level target.layer⟩
  · exact (absent (ja_value_mono_l (ZF.models_kpi_l (ZFC.models_zf_l C)) (oγ.transitive _ after) target.layer level δ δT)).elim

/-- 有限个真类参数落在同一实际长支撑目标层。 -/
theoremₛ Sharp_relative_measured_source_m.long_named_cover_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ)
    {n : Nat} (xs : Fin n → (ja_model_l (ZFC.models_zf_l C) a).Domain) :
    ∃ (ℓ : M.Domain) (target : Sharp_relative_measured_long_layer_m C source ℓ),
      ∀ i, M.mem (xs i).val target.carrier := by
  obtain_dep ⟨γ,W,ord,level,inside⟩ := ja_member_finite_l (ZFC.models_zf_l C)
    (fun i => (xs i).val) (fun i => (xs i).property)
  obtain_dep ⟨ℓ,target,live⟩ := source.long_named_cover_layer_l C above ord level
  exact ⟨ℓ,target,fun i => ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer W live (xs i).val (inside i)⟩

namespace Sharp_relative_measured_long_layer_m

variable {C} {ω κ U a ℓ : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (target : Sharp_relative_measured_long_layer_m C source ℓ)

/-- 原空支撑图在两层的实际元组上搬运扩张语言的任意公式。 -/
theoremₛ named_truth_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x target.carrier}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (ρ : Env (rt_model_l source.X nx) n) (η : Env (rt_model_l target.carrier ny) n)
    (rows : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val target.graph) :
    lp_expanded_satisfies_l (fun x : (rt_model_l source.X nx).Domain => M.mem x.val a) ρ p ↔
      lp_expanded_satisfies_l (fun x : (rt_model_l target.carrier ny).Domain => M.mem x.val a) η p :=
  sharp_named_layer_truth_l (ZFC.models_zf_l C) source.omega target.source_transitive target.target_transitive
    target.source_model target.target_model target.elementary target.name_row target.layer_row
    (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) source.layer) (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer) source.name_mem target.name_mem
    p closed ρ η rows

/-- 编号、元数和原 `D` 位沿同一个长支撑常值图进入实际命名层。 -/
theoremₛ read_ground_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x target.carrier}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ (g : Fin n → (rt_model_l source.X nx).Domain)
        (h : Fin n → (rt_model_l target.carrier ny).Domain),
        (∀ i, M.mem (g i).val source.H) → (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (∀ i, Rd_entry_d (g i).val (h i).val target.graph) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l target.carrier ny).Domain => M.mem x.val a)
          ⟨h,fun _ => ⟨a,target.name_mem⟩⟩ p) := by
  obtain_dep ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,read⟩ :=
    source.read_expanded_l (ZFC.models_zf_l C) (nx := nx) p closed
  refine ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,fun g h inside ordered rows => ?_⟩
  exact (read g inside ordered).trans (target.named_truth_l p closed
    ⟨g,fun _ => ⟨a,source.name_mem⟩⟩ ⟨h,fun _ => ⟨a,target.name_mem⟩⟩ rows)

/-- 原 `κ` 高度层的每个实际对象在同一个长支撑空支撑图上逐点固定。 -/
theoremₛ fixed_source_l (above : M.mem ω κ) {x : M.Domain} (hx : M.mem x source.X) :
    Rd_entry_d x x target.graph := by
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain_dep ⟨S,G,D,q,f,space,funs,stage,diag,ground⟩ := target.support
  have layer := target.elementary.1.1.input_mem_of_pairMember target.layer_row
  exact nm_stage_ground_fixed_l C source.omega source.limit.1 above target.length_ordinal
    source.measure space funs target.source_transitive target.source_model diag stage target.elementary
    ground rank x (target.source_transitive source.X layer x hx) (source.rank_subset_l rank x hx)

/-- 原层包含进长支撑目标时沿用相同的集合坐标。 -/
def source_inclusion_l (above : M.mem ω κ) {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x target.carrier}} (x : (rt_model_l source.X nx).Domain) :
    (rt_model_l target.carrier ny).Domain :=
  ⟨x.val,(target.elementary.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.omega target.source_model target.target_model
    (target.fixed_source_l above x.property) target.layer_row).mp x.property⟩

/-- 原递增尾部在任意长支撑目标中按相同坐标读取同一个公式位。 -/
theoremₛ read_source_l (above : M.mem ω κ) {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x target.carrier}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ g : Fin n → (rt_model_l source.X nx).Domain,
        (∀ i, M.mem (g i).val source.H) → (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l target.carrier ny).Domain => M.mem x.val a)
          ⟨fun i => target.source_inclusion_l above (g i),fun _ => ⟨a,target.name_mem⟩⟩ p) := by
  obtain_dep ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,read⟩ :=
    target.read_ground_l (nx := nx) (ny := ny) p closed
  exact ⟨len,q,l,F,r,num,bit,arity,form,number,pair,nat,fun g inside ordered =>
    read g (fun i => target.source_inclusion_l above (g i)) inside ordered
      (fun i => target.fixed_source_l above (g i).property)⟩

end Sharp_relative_measured_long_layer_m

end YesMetaZFC.SetTheory.InnerModel
