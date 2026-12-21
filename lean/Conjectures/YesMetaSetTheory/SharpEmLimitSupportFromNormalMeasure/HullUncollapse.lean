import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.SetTheory.InnerModel.Jensen.Definable
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 基数高度上真正的壳逆坍缩

凝聚给出实际坍缩图。若原层的序数恰为小于 κ 的序数，且壳中有
κ 的集合编码单射，则坍缩的 Jensen 层仍为原层。逆图在原层上
实现初等自嵌入，并可用图证明初段和尾部基数的不动性。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {C X : M.Domain}

/-- 无需假定单层满足 KP。序数的有界语法通过传递载体绝对。 -/
theoremₛ sharp_layer_ordinal_l (k : M.Models KP) (tr : M.TransitiveSet C)
    (hn : Nonempty {x // M.mem x C}) {n : Nat} (ρ : Env (rt_model_l C hn) n) (t : Term n) :
    Formula.satisfies ρ (KP.ord0_m t) ↔ M.IsOrdinal (t.eval ρ).val := by
  exact (rt_model_delta_l tr hn (KP.ord0_delta_l t) ρ).trans
    ((KP.ord0_sat_l k _ t).trans (Iff.of_eq (congrArg M.IsOrdinal
      (eval_image_env_l (M := rt_model_l C hn) (N := M) Subtype.val ρ t))))

/-- 用全初等包含导出凝聚所需的 Σ₁ 见证等价。 -/
theoremₛ sharp_layer_sigma1_l (hX : Nonempty {x // M.mem x X})
    (hC : Nonempty {x // M.mem x C}) (sub : M.MemberSubset X C)
    (elem : @Pe_d (rt_model_l X hX) (rt_model_l C hC)
      (fun x => ⟨x.val, sub x.val x.property⟩)) : S1_sub_d X C := by
  refine ⟨sub, hX, ?_⟩
  intro hX' hC' n φ ρ η same
  let p : Definitional.ClosedFormula coreSignature 1 n := .existsE φ.code
  let incl : (rt_model_l X hX).Domain → (rt_model_l C hC).Domain :=
    fun x => ⟨x.val, sub x.val x.property⟩
  have environment : (image_env_l incl ρ).bound = η.bound :=
    funext fun i => Subtype.ext (same i)
  exact (Definitional.ClosedFormula.denote_iff p ρ).trans
    ((elem p.erase p.closed ρ).trans
      ((Formula.closed_env_l (ρ := image_env_l incl ρ) (η := η) p.erase p.closed environment).trans
        (Definitional.ClosedFormula.denote_iff p η).symm))

/-- 由内部凝聚图构造整个原层上的逆坍缩；`X` 正是该初等映射的像。 -/
theoremₛ sharp_hull_uncollapse_l (ZC : M.Models ZFC) {ω κ : M.Domain}
    (hw : M.IsOmega ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (hX : Nonempty {x // M.mem x X}) (hC : Nonempty {x // M.mem x C})
    (sub : M.MemberSubset X C)
    (elem : @Pe_d (rt_model_l X hX) (rt_model_l C hC)
      (fun x => ⟨x.val, sub x.val x.property⟩))
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ X) :
    ∃ F, Mc_iso_d X C F ∧ ∃ j : (rt_model_l C hC).Domain → (rt_model_l C hC).Domain,
      Pe_d j ∧ ∀ x, Rd_entry_d (j x).val x.val F := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let N := rt_model_l C hC
  let H := rt_model_l X hX
  let incl : H.Domain → N.Domain := fun x => ⟨x.val, sub x.val x.property⟩
  have trC := jh_value_transitive_l K layer
  obtain_dep ⟨β, B, F, hB, iso, _⟩ :=
    jc_condensation_l K card.1 layer (sharp_layer_sigma1_l hX hC sub elem)
  have trB := jh_value_transitive_l K hB.2
  let hBn := iso.toMc_map_d.nonempty_l hX
  let T := rt_model_l B hBn
  have total (x : T.Domain) : ∃ y : H.Domain, Rd_entry_d y.val x.val F := by
    obtain ⟨y, hy⟩ := iso.onto x.val x.property
    exact ⟨⟨y, (iso.function.bound_l hy).1⟩, hy⟩
  obtain_dep ⟨f, graph⟩ := Classical.axiomOfChoice total
  let g : T.Domain → N.Domain := fun x => incl (f x)
  have gElem : Pe_d g := by
    intro n φ hφ ρ
    exact (iso.toMc_map_d.formula_l hX hBn φ hφ (image_env_l f ρ) ρ
      (fun i => graph (ρ.bound i))).symm.trans
        (elem φ hφ (image_env_l f ρ))
  have gOrdinal {x : T.Domain} (hx : M.IsOrdinal x.val) : M.IsOrdinal (g x).val := by
    let ρ : Env T 1 := ⟨fun _ => x, fun _ => x⟩
    let φ := KP.ord0_m (.newest : Term 1)
    exact (sharp_layer_ordinal_l k trC hC (image_env_l g ρ) .newest).mp
      ((gElem φ (KP.ord0_m_freeClosed _ rfl) ρ).mp
        ((sharp_layer_ordinal_l k trB hBn ρ .newest).mpr hx))
  have level : β = κ := by
    rcases KP.ordinal_trichotomy_l k hB.1 card.1 with eq | lt | gt
    · exact eq
    · obtain_dep ⟨ν, νκ, inf, bν, _⟩ := ZF.common_cardinal_l I Z card.1 wκ lt lt
      obtain ⟨_, hf₀⟩ := large
      obtain ⟨_, hf₁⟩ := jh_cardinal_bound_l ZC hw inf hB.1 bν hB.2
      obtain ⟨_, hf₂⟩ := ZF.exists_compositionInjection Z I hf₀ (iso.bijection_l k).1
      exact (ZF.cardinal_not_le_member_l I Z card νκ
        (ZF.exists_compositionInjection Z I hf₂ hf₁)).elim
    · obtain ⟨κ', succ⟩ := KP.exists_successor k κ
      obtain ⟨D, hD⟩ := jh_value_exists_l K κ'
      let φ : UnarySchema 0 := { code := closedₛ KP.ord0_m .newest }
      obtain ⟨d, hd⟩ : ∃ d, M.mem d C := hC.elim fun x => ⟨x.val, x.property⟩
      let ρ : Env N 0 := ⟨Fin.elim0, fun _ => ⟨d, hd⟩⟩
      obtain_dep ⟨A, hAD, hA⟩ := jh_definable_l K card.1 succ layer hD hC φ ρ
      have eqA : A = κ := Z.1.eq_of_same_members A κ (fun x => by
        apply (hA x).trans
        constructor
        · rintro ⟨hx, h⟩
          have ox : M.IsOrdinal x := (sharp_layer_ordinal_l k trC hC (ρ.push ⟨x, hx⟩) .newest).mp
            ((UnarySchema.denote_iff φ ρ ⟨x, hx⟩).mp h)
          exact (height x ox).mp hx
        · intro hx
          have ox := card.1.mem hx
          have hxC := (height x ox).mpr hx
          exact ⟨hxC, (UnarySchema.denote_iff φ ρ ⟨x, hxC⟩).mpr
            ((sharp_layer_ordinal_l k trC hC (ρ.push ⟨x, hxC⟩) .newest).mpr ox)⟩)
      have κ'β : M.MemberSubset κ' β := by
        intro x hx
        rcases (succ x).mp hx with low | same
        · exact hB.1.transitive κ gt x low
        · exact (Z.1.eq_of_same_members x κ same).symm ▸ gt
      have κB := jh_value_mono_l K κ'β hD hB.2 κ (eqA ▸ hAD)
      let x : T.Domain := ⟨κ, κB⟩
      have og := gOrdinal (x := x) card.1
      have gκ := (height (g x).val og).mp (g x).property
      have bounds := mc_value_ordinal_bound_l K og
        (iso.toMc_map_d.canonical_l K trB (graph x))
      exact (KP.mem_irrefl_d k (g x).val (bounds.2 _ gκ)).elim
  have eq := jh_value_unique_l K (level ▸ hB.2) layer
  subst B
  exact ⟨F, iso, g, gElem, graph⟩

variable {F : M.Domain} {hC : Nonempty {x // M.mem x C}}
variable {j : (rt_model_l C hC).Domain → (rt_model_l C hC).Domain}

/-- 一整个传递首段位于壳中时，逆坍缩逐点固定该首段。 -/
theoremₛ sharp_uncollapse_fixed_l (K : M.Models KPi) (tr : M.TransitiveSet C)
    (iso : Mc_iso_d X C F) (graph : ∀ x, Rd_entry_d (j x).val x.val F)
    {a : M.Domain} (ta : M.TransitiveSet a) (sub : M.MemberSubset a X)
    (x : (rt_model_l C hC).Domain) (hx : M.mem x.val a) : j x = x := by
  obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x.val (sub _ hx)
  have eq := mc_fixed_transitive_l K ta sub hx (iso.toMc_map_d.canonical_l K tr xy)
  have xx : Rd_entry_d x.val x.val F := by simpa only [← eq] using xy
  exact Subtype.ext (iso.injective _ _ x.val (graph x) xx)

/-- 尾部基数以下已有足够多的壳元素时，该基数在坍缩下不变。 -/
theoremₛ sharp_uncollapse_cardinal_l (Z : M.Models ZF) (tr : M.TransitiveSet C)
    (iso : Mc_iso_d X C F) (graph : ∀ x, Rd_entry_d (j x).val x.val F)
    (x : (rt_model_l C hC).Domain)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) x.val) (xX : M.mem x.val X)
    {A : M.Domain} (AX : M.MemberSubset A X) (Ax : M.MemberSubset A x.val)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) x.val A) : j x = x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x.val xX
  obtain ⟨oy, yx⟩ := mc_value_ordinal_bound_l K card.1 (iso.toMc_map_d.canonical_l K tr xy)
  have eq : y = x.val := by
    rcases KP.ordinal_trichotomy_l k oy card.1 with eq | lt | gt
    · exact eq
    · obtainₛ R, restriction := ⟪F ↾ A⟫ using I
      have fn := restriction.isSetFunctionFromTo (fn0_function_l k iso.function) AX
      have inj : M.IsSetInjectionFromTo I R A y := by
        refine ⟨⟨fn.1, fn.2.1, ?_⟩, fun a b z az bz => ?_⟩
        · intro a ha
          obtain_dep ⟨z, _, az⟩ := fn.2.2 a ha
          exact ⟨z, (iso.member a x.val z y ((restriction.2 a z).mp az).2 xy).mp (Ax a ha), az⟩
        · exact iso.injective a b z ((restriction.2 a z).mp az).2 ((restriction.2 b z).mp bz).2
      obtain ⟨G, hG⟩ := large
      exact (ZF.cardinal_not_le_member_l I Z card lt (ZF.exists_compositionInjection Z I hG inj)).elim
    · exact (KP.mem_irrefl_d k x.val (yx _ gt)).elim
  exact Subtype.ext (iso.injective _ _ x.val (graph x) (eq ▸ xy))

/-- 逆坍缩把首段的端点送到壳中大于等于它的最小序数。 -/
theoremₛ sharp_uncollapse_cut_l (Z : M.Models ZF) (tr : M.TransitiveSet C)
    (iso : Mc_iso_d X C F) (graph : ∀ x, Rd_entry_d (j x).val x.val F)
    (elem : Pe_d j) (a : (rt_model_l C hC).Domain) (ord : M.IsOrdinal a.val)
    (sub : M.MemberSubset a.val X) :
    M.IsOrdinal (j a).val ∧ M.mem (j a).val X ∧ ¬ M.mem (j a).val a.val ∧
      ∀ x, M.mem x X → M.mem x (j a).val → M.mem x a.val := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env (rt_model_l C hC) 1 := ⟨fun _ => a, fun _ => a⟩
  let φ := KP.ord0_m (.newest : Term 1)
  have imageOrd : M.IsOrdinal (j a).val :=
    (sharp_layer_ordinal_l k tr hC (image_env_l j ρ) .newest).mp
      ((elem φ (KP.ord0_m_freeClosed _ rfl) ρ).mp
        ((sharp_layer_ordinal_l k tr hC ρ .newest).mpr ord))
  have fixed x hx := sharp_uncollapse_fixed_l K tr iso graph ord.transitive sub x hx
  refine ⟨imageOrd, (iso.function.bound_l (graph a)).1, ?_, ?_⟩
  · intro low
    have edge := (iso.member _ _ _ _ (graph (j a)) (graph a)).mpr low
    rw [fixed (j a) low] at edge
    exact KP.mem_irrefl_d k _ edge
  · intro x hx less
    obtain_dep ⟨y, hy, xy⟩ := iso.function.2.1 x hx
    have low := (iso.member _ _ _ _ xy (graph a)).mp less
    let z : (rt_model_l C hC).Domain := ⟨y, hy⟩
    have edge := graph z
    rw [fixed z low] at edge
    have eq := iso.injective _ _ _ xy edge
    exact eq.symm ▸ low

end YesMetaZFC.SetTheory.InnerModel
