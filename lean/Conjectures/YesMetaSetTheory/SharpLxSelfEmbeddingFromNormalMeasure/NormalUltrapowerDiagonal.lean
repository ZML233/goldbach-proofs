import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 正规类超幂对角像的共尾性及临界点

用实际有界坍塌图在原模型中分离最小反例。序数对角像不会下降，
低秩常值的全部前驱则由原完备性提供，因而低秩对角值逐点固定。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)

private set_predicate Nu_collapse_const_d / nu_collapse_const_m (κ p J a x) in M :=
  ⟪∃ f b, Rs_const_d(κ, a, f) ∧ esp_entry(f, b, p) ∧ esp_entry(b, x, J)⟫

variable {X R c G p C T Y J : M.Domain}
variable (h : Nu_bounded_collapse_d Z κ U X R c G p C T Y J)
include h

private theoremₛ nu_collapse_const_read_l {a x} (read : Nu_collapse_const_d κ p J a x) :
    ∃ q, Nu_image_d (kp_pair_l (ZF.modelsKP Z)) hU.1 a q ∧ Nu_collapsed_link_d Z hU p J q x := by
  obtain_dep ⟨f, b, const, fb, bx⟩ := read
  have hf := h.stage.model.map.functions f (h.stage.model.map.projection.input_mem_of_pairMember fb)
  have fn := fn0_function_l (ZF.modelsKP Z) hf
  let rep : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ := ⟨f, fn.1, fn.2.1⟩
  exact ⟨nu_class_l (kp_pair_l (ZF.modelsKP Z)) hU.1 rep, ⟨rep, const, rfl⟩, ⟨b, ⟨rep, fb, rfl⟩, bx⟩⟩

private theoremₛ nu_collapse_const_exists_l {a q} (ha : M.mem a X)
    (image : Nu_image_d (kp_pair_l (ZF.modelsKP Z)) hU.1 a q) :
    ∃ x, Nu_collapse_const_d κ p J a x ∧ Nu_collapsed_link_d Z hU p J q x := by
  obtain_dep ⟨f, const, fq⟩ := image
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f.graph κ X :=
    ⟨f.function, f.domain, fun ξ hξ => ⟨a, ha, const ξ hξ⟩⟩
  obtain_dep ⟨b, hb, fb⟩ := h.stage.model.map.projection.2.2 f.graph
    ((h.stage.functions f.graph).mpr (fn0_of_function_l (ZF.modelsKP Z) fn))
  obtain_dep ⟨x, _, bx⟩ := h.bijection.1.1.2.2 b hb
  exact ⟨x, ⟨f.graph, b, const, fb, bx⟩, ⟨b, ⟨f, fb, fq⟩, bx⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
variable {ω κ U V : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)

private theoremₛ nu_collapse_ordinal_cofinal_l
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (complete : Ed_complete_d κ κ U)
    (i : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain → M.Domain) (values : ∀ q, Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q (i q))
    (inj : Function.Injective i)
    (full : ∀ q x, M.mem x (i q) ↔ ∃ r, ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).mem r q ∧ i r = x) :
    ∀ a, M.IsOrdinal a → ∃ q, M.mem a (i q) := by
  intro a oa
  obtain_dep ⟨b, ob, sb⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) oa
  obtain_dep ⟨_, X, rank, bX⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) b
  have tx := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank
  obtain_dep ⟨R, c, G, p, C, T, stage⟩ := nu_bounded_stage_exists_l (ZFC.models_zf_l hZFC) hU tx ⟨b, bX⟩
  obtain_dep ⟨Y, J, h⟩ := nu_bounded_collapse_exists_l hZFC hU hw wκ complete stage
  obtainₛ A, hA := ⟪t ∈ X | Ord(t) ∧ ∃ z, Nu_collapse_const_d(κ, p, J, t, z) ∧ z ∈ t⟫
  have noDescent t (ht : M.mem t A) : False := by
    obtain_dep ⟨s, hs, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) ⟨t, ht⟩
    obtain_dep ⟨sX, os, z, sz, zs⟩ := (hA s).mp hs
    obtain_dep ⟨q, qs, qz⟩ := nu_collapse_const_read_l (ZFC.models_zf_l hZFC) hU h sz
    obtain ⟨r, rz⟩ := nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) z
    obtain_dep ⟨y, zy, ry⟩ := nu_collapse_const_exists_l (ZFC.models_zf_l hZFC) hU h (tx s sX z zs) rz
    have yMem : M.mem y z := (h.link_member_l (ZFC.models_zf_l hZFC) hU ry qz).mpr
      ((nu_image_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 hU.2.1 rz qs).mpr zs)
    exact least z ((hA z).mpr ⟨tx s sX z zs, os.mem zs, y, zy, yMem⟩) zs
  obtain ⟨q, bq⟩ := nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) b
  obtain_dep ⟨x, bx, qx⟩ := nu_collapse_const_exists_l (ZFC.models_zf_l hZFC) hU h bX bq
  have eq : i q = x := nu_collapse_value_unique_l (ZFC.models_zf_l hZFC) hU (values q)
    ⟨X, R, c, G, p, C, T, Y, J, h, qx⟩
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let η : Env ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))) 1 := ⟨fun _ => q, fun _ => q⟩
  have oq : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).IsOrdinal q := by
    apply (Formula.satisfies_isOrdinal_iff η .newest).mp
    exact (nu_project_elementary_l hZFC hU (Formula.isOrdinal .newest)
      (Formula.isOrdinal_freeClosed _ rfl) ρ η (fun _ => bq)).mpr
      ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ob)
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC hU)
  have oi := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP (ZFC.models_zf_l hZFC)) i inj full).mp oq
  have ox : M.IsOrdinal x := eq ▸ oi
  have ax : M.mem a x := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) ob ox with e | bx' | xb
    · exact e ▸ sb.predecessor_mem
    · exact ox.transitive b bx' a sb.predecessor_mem
    · exact (noDescent b ((hA b).mpr ⟨bX, ob, x, bx, xb⟩)).elim
  exact ⟨q, eq.symm ▸ ax⟩

private theoremₛ nu_collapse_fixed_rank_l
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V)
    (i : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain → M.Domain) (values : ∀ q, Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q (i q))
    {a q} (aV : M.mem a V) (image : Nu_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 a q) : i q = a := by
  classical
  obtain_dep ⟨_, X, rX, aX⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) a
  have tx := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rX
  have tv := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank
  obtain_dep ⟨R, c, G, p, C, T, stage⟩ := nu_bounded_stage_exists_l (ZFC.models_zf_l hZFC) hU tx ⟨a, aX⟩
  obtain_dep ⟨Y, J, h⟩ := nu_bounded_collapse_exists_l hZFC hU hw wκ complete stage
  obtain_dep ⟨x, ax, qx⟩ := nu_collapse_const_exists_l (ZFC.models_zf_l hZFC) hU h aX image
  have same : i q = x := nu_collapse_value_unique_l (ZFC.models_zf_l hZFC) hU (values q)
    ⟨X, R, c, G, p, C, T, Y, J, h, qx⟩
  refine same.trans ?_
  apply Classical.byContradiction
  intro hxa
  obtainₛ A, hA := ⟪t ∈ X | t ∈ V ∧ ∃ z, Nu_collapse_const_d(κ, p, J, t, z) ∧ ¬ (z = t)⟫
  have aA : M.mem a A := (hA a).mpr ⟨aX, aV, x, ax, hxa⟩
  obtain_dep ⟨t, ht, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) ⟨a, aA⟩
  obtain_dep ⟨tX, tV, z, tz, ne⟩ := (hA t).mp ht
  obtain_dep ⟨r, tr, rz⟩ := nu_collapse_const_read_l (ZFC.models_zf_l hZFC) hU h tz
  have low := nu_rank_pred_l (ZFC.models_zf_l hZFC) hZFC hw wκ hκ hU hn complete rank tV tr
  have fixed {b s} (bt : M.mem b t) (bs : Nu_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 b s) :
      Nu_collapsed_link_d (ZFC.models_zf_l hZFC) hU p J s b := by
    have bX := tx t tX b bt
    obtain_dep ⟨w, bw, sw⟩ := nu_collapse_const_exists_l (ZFC.models_zf_l hZFC) hU h bX bs
    have wb : w = b := Classical.byContradiction (fun hwb => least b
      ((hA b).mpr ⟨bX, tv t tV b bt, w, bw, hwb⟩) bt)
    exact wb ▸ sw
  refine ne ((ZFC.models_zf_l hZFC).1.eq_of_same_members z t (fun y => ?_))
  constructor
  · intro yz
    obtain_dep ⟨s, sy, sr⟩ := (h.link_predecessor_l (ZFC.models_zf_l hZFC) hU rz).1 y yz
    obtain_dep ⟨b, bt, bs⟩ := (low s).mp sr
    exact ((h.link_eq_l (ZFC.models_zf_l hZFC) hU sy (fixed bt bs)).mpr rfl).symm ▸ bt
  · intro yt
    obtain ⟨s, ys⟩ := nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) y
    exact (h.link_member_l (ZFC.models_zf_l hZFC) hU (fixed yt ys) rz).mpr ((low s).mpr ⟨y, yt, ys⟩)

/-- 同一测度给出初等对角、序数共尾的成员满回嵌及实际移动的临界点。 -/
theoremₛ nu_normal_collapsed_diagonal_l
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V) :
    ∃ (i : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain → M.Domain) (j : M.Domain → ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain),
      Pe_d (M := M) (N := (nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))) j ∧ Function.Injective i ∧
      (∀ q x, M.mem x (i q) ↔ ∃ r, ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).mem r q ∧ i r = x) ∧
      (∀ a, M.IsOrdinal a → ∃ q, M.mem a (i q)) ∧
      (∀ a, M.mem a V → i (j a) = a) ∧ M.mem κ (i (j κ)) := by
  obtain_dep ⟨i, values, inj, full⟩ := nu_collapse_class_l hZFC hU hw wκ complete
  let j (a : M.Domain) : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain := Classical.choose (nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) a)
  have image (a : M.Domain) : Nu_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 a (j a) :=
    Classical.choose_spec (nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) a)
  have elem : Pe_d (M := M) (N := (nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))) j := by
    intro n φ closed ρ
    exact (nu_project_elementary_l hZFC hU φ closed ρ (image_env_l j ρ)
      (fun k => image (ρ.bound k))).symm
  have cofinal := nu_collapse_ordinal_cofinal_l hZFC hU hw wκ complete i values inj full
  have fixed a (ha : M.mem a V) : i (j a) = a :=
    nu_collapse_fixed_rank_l hZFC hU hw wκ hκ hn complete rank i values ha (image a)
  obtain_dep ⟨s, sid⟩ := nu_identity_exists_l (ZFC.models_zf_l hZFC) κ
  let seed : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).Domain := nu_class_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 s
  have seedEq : i seed = κ := by
    apply (ZFC.models_zf_l hZFC).1.eq_of_same_members
    intro z
    refine (full seed z).trans ?_
    constructor
    · rintro ⟨r, rs, eq⟩
      obtain_dep ⟨a, aκ, ar⟩ := (nu_identity_seed_l (ZFC.models_zf_l hZFC) hκ hU hn complete normal sid r).mp rs
      have rj := (nu_image_eq_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 hU.2.1 ar (image a)).mpr rfl
      have ra : i r = a := (congrArg i rj).trans (fixed a (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank aκ))
      rw [← eq, ra]
      exact aκ
    · intro zκ
      exact ⟨j z, (nu_identity_seed_l (ZFC.models_zf_l hZFC) hκ hU hn complete normal sid (j z)).mpr ⟨z, zκ, image z⟩,
        fixed z (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank zκ)⟩
  have below : ((nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC))).mem seed (j κ) := by
    obtain_dep ⟨f, const, fj⟩ := image κ
    rw [← fj]
    exact (nu_class_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 s f).mpr
      ⟨κ, hU.1.2.1, fun ξ hξ => ⟨ξ, κ, sid ξ hξ, const ξ hξ, hξ⟩⟩
  exact ⟨i, j, elem, inj, full, cofinal, fixed, (full (j κ) κ).mpr ⟨seed, below, seedEq⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
