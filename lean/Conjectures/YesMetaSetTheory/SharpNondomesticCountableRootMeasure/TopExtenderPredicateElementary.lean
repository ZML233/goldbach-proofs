import Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure.DefinableExpansion
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderPredicate

/-! # 源内测度图定义的主动谓词初等性

同一个测度图参数定义对角关系。原隶属图搬运此参数，由内部程序翻译
得到扩充语言中的初等性，包括背景模型内的非标准程序。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def nd_top_graph_query_m : Formula 1 6 :=
  .conj (kpair0_m (.bound 5) (.bound 2) (.bound 1))
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (.mem (.bound 1) .newest))

private noncomputable def nd_top_graph_relation_m : Formula 1 3 :=
  .disj (.mem (.bound 2) (.bound 1)) (.conj (Formula.extensionalEq (.bound 2) (.bound 1))
    (.existsE (.existsE (.existsE nd_top_graph_query_m))))

private theorem nd_top_graph_relation_closed_l : nd_top_graph_relation_m.FreeClosed :=
  ⟨⟨rfl, rfl⟩, (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
    kpair0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rfl, rfl⟩

private theoremₛ nd_top_graph_relation_sat_l {c X R F}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X)
    (x y : {x : M.Domain // M.mem x X}) (fX : M.mem F X) :
    Formula.satisfies (sexp_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) x y ⟨F, fX⟩)
      nd_top_graph_relation_m ↔
      M.mem x.val y.val ∨ x.val = y.val ∧
        ∃ a B U, KPair_d M x.val a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1
  have atom (ρ : Env N 6) :
      Formula.satisfies ρ nd_top_graph_query_m ↔ KPair_d M (ρ.bound 5).val (ρ.bound 2).val (ρ.bound 1).val ∧
        Rd_entry_d (ρ.bound 2).val (ρ.bound 0).val (ρ.bound 3).val ∧ M.mem (ρ.bound 1).val (ρ.bound 0).val := by
    have delta : nd_top_graph_query_m.IsDelta0 :=
      .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))
    apply (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) mx tx delta ρ).trans
    simp only [nd_top_graph_query_m, Formula.satisfies_conj_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1,
      Formula.satisfies_mem_iff] <;> rfl
  let ρ : Env N 3 := sexp_env_l x y ⟨F, fX⟩
  have member : Formula.satisfies ρ (.mem (.bound 2) (.bound 1)) ↔ M.mem x.val y.val :=
    (Formula.satisfies_mem_iff ..).trans (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 x y)
  have equal : Formula.satisfies ρ (Formula.extensionalEq (.bound 2) (.bound 1)) ↔ x.val = y.val :=
    (Formula.satisfies_extensionalEq_iff_eq (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 tx Z.1) ρ _ _).trans (show
      x = y ↔ x.val = y.val from ⟨congrArg Subtype.val, Subtype.ext⟩)
  have test :
      Formula.satisfies ρ (.existsE (.existsE (.existsE nd_top_graph_query_m))) ↔
        ∃ a B U, KPair_d M x.val a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
    simp only [Formula.satisfies_exists_iff, atom]
    change (∃ a B U : N.Domain, KPair_d M x.val a.val B.val ∧ Rd_entry_d a.val U.val F ∧ M.mem B.val U.val) ↔ _
    constructor
    · rintro ⟨a, B, U, tag, row, yes⟩
      exact ⟨a.val, B.val, U.val, tag, row, yes⟩
    · rintro ⟨a, B, U, tag, row, yes⟩
      have ab := tag.mem_l M tx x.property
      exact ⟨⟨a, ab.1⟩, ⟨B, ab.2⟩, ⟨U, (rd_entry_transitive_l tx fX row).2⟩, tag, row, yes⟩
  exact (Formula.satisfies_disj_iff ..).trans (or_congr member
    ((Formula.satisfies_conj_iff ..).trans (and_congr equal test)))

private theoremₛ nd_top_graph_defines_l {c X R F A e U}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (fX : M.mem F X)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X A U) (trace : Nd_top_predicate_d X F A)
    (x y : {x : M.Domain // M.mem x X}) :
    Rd_entry_d x.val y.val U ↔
      Formula.satisfies (sexp_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) x y ⟨F, fX⟩)
        nd_top_graph_relation_m := by
  exact (sx.2.2 x.val y.val).trans ((and_iff_right x.property).trans ((and_iff_right y.property).trans
    ((or_congr Iff.rfl (and_congr Iff.rfl ((trace x.val).trans (and_iff_right x.property)))).trans
      (nd_top_graph_relation_sat_l Z mx tx x y fX).symm)))

/-- 原图送出实际测度图时，也保留由它定义的全部内部谓词语言。 -/
theoremₛ Smap_d.top_owned_predicate_l {ω c d X R Y S F F' A B f}
    (hw : M.IsOmega ω) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (ff : Rd_entry_d F F' f)
    (trace : Nd_top_predicate_d X F A) (trace' : Nd_top_predicate_d Y F' B) :
    Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B f := by
  obtain_dep ⟨x, U, sx⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z mx.1.2.1 (fun p hp => ((trace p).mp hp).1)
  obtain_dep ⟨y, V, sy⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z my.1.2.1 (fun p hp => ((trace' p).mp hp).1)
  have map' := map.definable_relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 my.1 sx.1 sy.1 ff
    nd_top_graph_relation_m nd_top_graph_relation_closed_l
    (nd_top_graph_defines_l Z mx tx (map.1.1.input_mem_of_pairMember ff) sx trace)
    (nd_top_graph_defines_l Z my ty (map.1.1.output_mem_of_pairMember ff) sy trace')
  exact ⟨x, U, y, V, sx, sy, map'⟩

end YesMetaZFC.SetTheory.LargeCardinal
