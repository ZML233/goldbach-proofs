import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion

/-! # 同一类并中的强性与 Woodin 真值 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

theoremₛ Nd_top_prefix_family_d.class_ordinal_l (a : (h.class_model_l Z).Domain) :
    (h.class_model_l Z).IsOrdinal a ↔ M.IsOrdinal a.val := by
  obtain ⟨i, ha⟩ := a.property
  let x : (h.cut_model_l Z i).Domain := ⟨a.val, ha⟩
  let ρ : Env (h.cut_model_l Z i) 1 := ⟨fun _ => x, fun _ => x⟩
  have tr := h.include_elementary_l Z i (Formula.isOrdinal .newest) (by simp -implicitDefEqProofs) ρ
  have move : (h.cut_model_l Z i).IsOrdinal x ↔ (h.class_model_l Z).IsOrdinal (h.include_cut_l Z i x) :=
    (Formula.satisfies_isOrdinal_iff ρ .newest).symm.trans
      (tr.trans (Formula.satisfies_isOrdinal_iff (image_env_l (h.include_cut_l Z i) ρ) .newest))
  have eq : h.include_cut_l Z i x = a := Subtype.ext rfl
  have read := rt_ordinal_iff_l (h.cut_transitive_l Z i) (h.cut_nonempty_l Z i) (ZF.modelsKP Z) x
  have agreement : (h.cut_model_l Z i).IsOrdinal x ↔ (h.class_model_l Z).IsOrdinal a := eq ▸ move
  exact agreement.symm.trans read

/-- The original root strongness family supplies a higher witness in an actual
stage. The canonical leg and the inclusion of its bounded limit both carry
that witness into the class model. -/
theoremₛ Nd_top_prefix_family_d.class_strongs_l {U : M.Domain}
    (rootCut : Nd_rank_cut_d (h.stage h.root).carrier (h.stage h.root).critical U)
    (strong : Nd_cut_strongs_d U) (a : (h.class_model_l Z).Domain)
    (oa : (h.class_model_l Z).IsOrdinal a) :
    ∃ μ : (h.class_model_l Z).Domain, (h.class_model_l Z).mem a μ ∧ Nd_rank_strong_d (h.class_pair_l Z) μ := by
  have ord := (h.class_ordinal_l Z a).mp oa
  obtain ⟨i, hi⟩ := h.cut_covers_ordinals_l Z a.val ord
  let s := h.stage i
  have cut := h.cut_rank_l Z i
  have below := cut.hierarchy.ordinal_height_l Z s.source.transitive cut.member ord hi
  obtain_dep ⟨μ, _, aμ, sourceStrong⟩ :=
    cut.strong_above_l Z s.source.transitive (h.cut_strongs_l Z rootCut strong i) below
  have native := sourceStrong
  obtain ⟨hμ, _⟩ := native
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, ib, lim, old, cone, mn, tn, stages, _⟩ := h.boundedPrefix i
  obtain_dep ⟨ν, V, _, _, _, nv, enter, _, targetCut, _, elementary, _, legs⟩ :=
    h.class_prefix_l Z lim old cone mn tn stages
  obtain_dep ⟨f, hf⟩ := (cone.domain i.val).mp ib
  obtain_dep ⟨_, uv, rows⟩ := legs i ib f hf
  have map := cone.elementary i.val f s.code s.carrier s.relation hf (stages i ib).1 s.model.1
  obtain_dep ⟨y, _, μy⟩ := map.1.1.2.2 μ (s.source.transitive (h.cut Z i) cut.member μ hμ)
  have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z old.tree.omega s.model mn μy uv).mp hμ
  let x : (h.cut_model_l Z i).Domain := ⟨μ, hμ⟩
  let yV : (rt_model_l V nv).Domain := ⟨y, hy⟩
  have same : μ = (enter yV).val := congrArg Subtype.val ((rows x yV).mp μy)
  have targetStrong := (cut.strong_image_l Z targetCut old.tree.omega s.source.transitive tn
    s.model mn map uv μy).mp sourceStrong
  have ambientMem : M.mem a.val μ := aμ
  have classMem : (h.class_model_l Z).mem a (enter yV) := by
    change M.mem a.val (enter yV).val
    exact Eq.mp (congrArg (M.mem a.val) same) ambientMem
  exact ⟨enter yV, classMem, Nd_cut_strong_d.elementary_image_l hy targetStrong
    enter elementary (h.class_pair_l Z) (h.class_ext_l Z)⟩

/-- Cofinality of the Woodin witnesses in a critical cut transfers as
one sentence, including bounds outside the root cut. -/
theoremₛ Nd_top_prefix_family_d.class_woodins_of_cut_l (i : {i : M.Domain // M.IsOrdinal i}) (wds : Wd_proper_d (h.cut_pair_l Z i)) :
    Wd_proper_d (h.class_pair_l Z) := by
  obtain ⟨x⟩ := h.cut_nonempty_l Z i
  let ρ : Env (h.cut_model_l Z i) 0 := ⟨Fin.elim0, fun _ => x⟩
  have ext := rt_model_ext_l Z.1 (h.cut_transitive_l Z i) (h.cut_nonempty_l Z i)
  have source := (wd_proper_sat_l (h.cut_pair_l Z i) ext ρ).mpr wds
  have moved := (h.include_elementary_l Z i (wd_proper_m kpair_convention_l) (wd_proper_closed_l) ρ).mp source
  exact (wd_proper_sat_l (h.class_pair_l Z) (h.class_ext_l Z) (image_env_l (h.include_cut_l Z i) ρ)).mp moved

/-- The original transition, tests, and the two cofinality assertions are all
interpreted through the same class union and its literal inclusions. -/
theoremₛ Nd_top_prefix_family_d.class_pair_semantics_l {U : M.Domain}
    (rootCut : Nd_rank_cut_d (h.stage h.root).carrier (h.stage h.root).critical U)
    (strongs : Nd_cut_strongs_d U) (wds : Wd_proper_d (h.cut_pair_l Z h.root))
    (i j : {i : M.Domain // M.IsOrdinal i}) (ij : i.val = j.val ∨ M.mem i.val j.val) :
    (∀ A, ∃ x, h.contains Z x ∧ ¬ M.mem x A) ∧
    (∀ a : (h.class_model_l Z).Domain, (h.class_model_l Z).IsOrdinal a →
      ∃ μ : (h.class_model_l Z).Domain, (h.class_model_l Z).mem a μ ∧
        Nd_rank_strong_d (h.class_pair_l Z) μ) ∧
    Wd_proper_d (h.class_pair_l Z) ∧
    ∃ f, h.edge i.val j.val f ∧ Rd_entry_d (h.stage i).critical (h.stage j).critical f ∧
      (M.mem i.val j.val → M.mem (h.stage i).critical (h.stage j).critical) ∧
      Pe_d (M := h.cut_model_l Z i) (N := h.class_model_l Z) (h.include_cut_l Z i) ∧
      Pe_d (M := h.cut_model_l Z j) (N := h.class_model_l Z) (h.include_cut_l Z j) ∧
      (∀ (x : (h.cut_model_l Z i).Domain) (y : (h.cut_model_l Z j).Domain),
        Rd_entry_d x.val y.val f ↔ h.include_cut_l Z i x = h.include_cut_l Z j y) ∧
      (∀ x, M.mem x (h.cut Z i) → ((h.stage i).accepts Z x ↔ h.class_accepts Z x)) ∧
      ∀ x, M.mem x (h.cut Z j) → ((h.stage j).accepts Z x ↔ h.class_accepts Z x) := by
  obtain_dep ⟨f, edge, critical, rise, left, right, graph⟩ := h.class_edge_l Z i j ij
  exact ⟨h.class_proper_l Z, h.class_strongs_l Z rootCut strongs, h.class_woodins_of_cut_l Z h.root wds,
    f, edge, critical, rise, left, right, graph, fun _ hx => h.class_accepts_l Z i hx, fun _ hx => h.class_accepts_l Z j hx⟩

end YesMetaZFC.SetTheory.LargeCardinal
