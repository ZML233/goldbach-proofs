import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredReal
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMReal
import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import Conjectures.YesMetaSetTheory.SharpRelativeDelta0ClassTruth.MeasuredNamedDelta0ClassTruth

theorem Conjectures.YesMetaSetTheory.SharpRelativeDelta0ClassTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  (∀ (Z : M.Models YesMetaZFC.SetTheory.ZF) {a X : M.Domain}
    (layer : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a X)
    (tr : M.TransitiveSet X) {nx : Nonempty {x : M.Domain // M.mem x X}} (ha : M.mem a X)
    {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) (closed : p.FreeClosed)
    (bounded : (YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_m p
      (YesMetaZFC.SetTheory.Definitional.Term.newest : YesMetaZFC.SetTheory.Definitional.Term (n + 1))
      (fun i => .bound i.succ)).IsDelta0)
    (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx) n),
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    let S := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx
    let intoClass (x : S.Domain) : L.Domain := ⟨x.val, layer.transitive_l Z x.property⟩
    YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l (fun x : S.Domain => M.mem x.val a) ρ p ↔
    YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
      (YesMetaZFC.SetTheory.image_env_l intoClass ρ) p) ∧
  (∀ (C : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ U a : M.Domain}
    (source : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m
      (YesMetaZFC.SetTheory.ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ),
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    let FullTruth {n : Nat} (η : YesMetaZFC.SetTheory.Env L n)
        (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) :=
      YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a) η p
    let Bounded {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) :=
      (YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_m p
        (YesMetaZFC.SetTheory.Definitional.Term.newest : YesMetaZFC.SetTheory.Definitional.Term (n + 1))
        (fun i => .bound i.succ)).IsDelta0
    let Code (n : Nat) (len q l F r num bit : M.Domain) :=
      YesMetaZFC.SetTheory.Internal.Num_d n len ∧
      YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
      YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω
    ∃ (image : M.Domain → M.Domain)
      (target : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a (image source.X))
      (name : M.mem a (image source.X)),
      (∀ x : M.Domain, ∃ q,
        YesMetaZFC.SetTheory.LargeCardinal.Nu_image_d I source.measure.ultra.1 x q ∧
        YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z source.measure.ultra q (image x)) ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d a (image source.α) (image source.X) ∧
      M.mem κ (image source.H) ∧
      (∀ {ny : Nonempty {y : M.Domain // M.mem y (image source.X)}}
        {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n),
        p.FreeClosed → Bounded p →
        ∃ len q l F r num bit, Code n len q l F r num bit ∧
          ∀ g : Fin n → (YesMetaZFC.SetTheory.InnerModel.rt_model_l (image source.X) ny).Domain,
            (∀ i, M.mem (g i).val (image source.H)) →
            (∀ i j, i < j → M.mem (g i).val (g j).val) →
            let S := YesMetaZFC.SetTheory.InnerModel.rt_model_l (image source.X) ny
            let intoClass (x : S.Domain) : L.Domain := ⟨x.val, target.transitive_l Z x.property⟩
            M.mem bit source.D ↔ FullTruth
              (YesMetaZFC.SetTheory.image_env_l intoClass ⟨g, fun _ => ⟨a, name⟩⟩) p) ∧
      (∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed → Bounded p →
        ∃ len q l F r num bit, Code 1 len q l F r num bit ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ (image source.E) ∧
          (M.mem bit source.D ↔ FullTruth
            ⟨fun _ => ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a source.limit.1⟩,
             fun _ => ⟨a, YesMetaZFC.SetTheory.InnerModel.sharp_relative_em_real_in_l Z source.omega source.real⟩⟩ p))) := by
  intro M
  refine ⟨?_, ?_⟩
  · intro Z a X layer tr nx ha n p closed bounded ρ
    let S := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    have sameMap :
        (YesMetaZFC.SetTheory.InnerModel.sharp_named_layer_class_map_l Z layer (nx := nx) :
          S.Domain → L.Domain) =
        (fun x : S.Domain => ⟨x.val, layer.transitive_l Z x.property⟩) := by
      funext x
      apply Subtype.ext
      rfl
    have reads := @YesMetaZFC.SetTheory.InnerModel.sharp_named_delta0_layer_class_l M Z
      a X layer tr nx ha n p closed bounded ρ
    rw [sameMap] at reads
    exact reads
  · intro C ω κ U a source above
    dsimp only
    obtain ⟨window⟩ :=
      YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m.normal_window_l C source above
    refine ⟨window.image, window.target_in_class_l, window.name_mem, window.diagonal,
      window.layer, window.critical_in_window, ?_, ?_⟩
    · intro ny n p closed bounded
      let nx : Nonempty {x : M.Domain // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
      obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
        YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_window_m.read_delta0_class_l
          window (nx := nx) (ny := ny) p closed bounded
      refine ⟨len, q, l, F, r, num, bit, ⟨arity, form, number, pair, nat⟩, ?_⟩
      intro g inH ordered
      let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
      let S := YesMetaZFC.SetTheory.InnerModel.rt_model_l (window.image source.X) ny
      let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
      have sameMap :
          (YesMetaZFC.SetTheory.InnerModel.sharp_named_layer_class_map_l Z window.target_in_class_l
            (nx := ny) : S.Domain → L.Domain) =
          (fun x : S.Domain => ⟨x.val, window.target_in_class_l.transitive_l Z x.property⟩) := by
        funext x
        apply Subtype.ext
        rfl
      have reads := read g inH ordered
      rw [sameMap] at reads
      exact reads
    · intro p closed bounded
      obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, row, read⟩ :=
        YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_window_m.critical_delta0_class_l
          window p closed bounded
      exact ⟨len, q, l, F, r, num, bit, ⟨arity, form, number, pair, nat⟩, row, read⟩
