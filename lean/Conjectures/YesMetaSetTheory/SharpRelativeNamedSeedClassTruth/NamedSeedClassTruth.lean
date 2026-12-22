import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedLongTermRead
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode

/-! # 从原命名种子码经较长项商读回全相对类 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω B S u₀ : M.Domain}

/-- 一位对所有实际短枚举行统一读回。每个源坐标都带有同一项
    在两份取值图中的行，以及较长逆坍塌图中的原边。 -/
def SharpSeedClassBit_d (W W' : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (E E' k k' V b : M.Domain)
    (j : (la_model_l S (ZF.models_kpi_l Z)).Domain → (la_model_l S (ZF.models_kpi_l Z)).Domain)
    {n m : Nat} (r : Fin m → M.Domain) (φ : Formula 1 (n + m + 1)) : Prop :=
  ∀ (indices a : Fin n → M.Domain),
    (∀ i, Rd_entry_d (indices i) (a i) E) →
    (∀ i l, i < l → M.mem (indices i) (indices l)) →
    (∃ ρ : Env (la_model_l S (ZF.models_kpi_l Z)) (n + m + 1),
      ∀ i, Rd_entry_d (ρ.bound i).val (Pr_values_l a r u₀ i) k) ∧
    ∀ ρ : Env (la_model_l S (ZF.models_kpi_l Z)) (n + m + 1),
      (∀ i, Rd_entry_d (ρ.bound i).val (Pr_values_l a r u₀ i) k) →
      (∀ i, Rd_entry_d (indices i) (a i) E') ∧
      (∀ i, ∃ t, Rd_entry_d t (Pr_values_l a r u₀ i) W.values ∧
        Rd_entry_d t (Pr_values_l a r u₀ i) W'.values ∧
        Rd_entry_d (ρ.bound i).val (Pr_values_l a r u₀ i) k') ∧
      (M.mem b V ↔ Formula.satisfies ρ φ) ∧
      (M.mem b V ↔ Formula.satisfies (image_env_l j ρ) φ)

private theorem named_seed_source_env_l
    {W : SharpSeedMeasuredWindow_m Z ω B S u₀} {δ C k E L : M.Domain}
    (stage : SharpSeedMeasuredStage_d Z W δ C k E L)
    (hw : M.IsOmega ω) (point : M.mem u₀ B)
    {n m : Nat} (indices a : Fin n → M.Domain) (r : Fin m → M.Domain)
    (rb : ∀ i, M.mem (r i) B) (rows : ∀ i, Rd_entry_d (indices i) (a i) E) :
    ∃ ρ : Env (la_model_l S (ZF.models_kpi_l Z)) (n + m + 1),
      ∀ i, Rd_entry_d (ρ.bound i).val (Pr_values_l a r u₀ i) k := by
  obtain ⟨_, _, _, _, _, _, _, _, union, terms, chart⟩ := stage.stage.realization
  let d := chart.layer
  obtain ⟨α, oα, _, level, _⟩ :=
    er_relative_levels_l Z d.source_transitive d.target_transitive d.source_zf d.target_zf
      d.graph d.elementary d.seed d.height d.cut d.level
  have lift {x : M.Domain} (hx : ∃ y, Rd_entry_d y x k) :
      ∃ y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d y.val x k := by
    obtain ⟨y, edge⟩ := hx
    exact ⟨⟨y, α, C, ⟨oα, level⟩, d.graph.input_mem_of_pairMember edge⟩, edge⟩
  have named {x : M.Domain} (hx : M.mem x B) :
      ∃ y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d y.val x k := by
    obtain ⟨t, edge⟩ := terms.seed_l Z hw W.source d.target_transitive ((union x).mpr (Or.inl hx))
    exact lift (chart.term_entry_l Z terms edge)
  have present (i : Fin (n + m + 1)) :
      ∃ y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d y.val (Pr_values_l a r u₀ i) k := by
    refine Fin.lastCases (motive := fun i =>
      ∃ y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d y.val (Pr_values_l a r u₀ i) k) ?_ (fun l => ?_) i
    · simpa only [Pr_values_l, Fin.lastCases_last] using named point
    · refine Fin.addCases (m := n) (n := m) (motive := fun l =>
        ∃ y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d y.val (Pr_values_l a r u₀ l.castSucc) k)
        (fun l => ?_) (fun l => ?_) l
      · simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left] using
          lift (stage.represented (a l) (stage.enumerates.1.1.output_mem_of_pairMember (rows l)))
      · simpa only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_right] using named (rb l)
  obtain ⟨w, edges⟩ := wt_collect_l present
  exact ⟨⟨w, fun _ => ⟨S, la_seed_l S (ZF.models_kpi_l Z)⟩⟩, edges⟩

/-- 原蓝图的同一位先读取短枚举，然后由原项在较长商中的取值
    实现较长公式赋值。较长层反射和实际全类图给出两端真值。 -/
theorem SharpSeedMeasuredBlueprint_d.read_full_class_l
    {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀} {D p V δ C k E L γ C' k' E' L' : M.Domain}
    (blue : SharpSeedMeasuredBlueprint_d Z W D)
    (left : SharpSeedMeasuredStage_d Z W δ C k E L)
    (right : SharpSeedMeasuredStage_d Z W' γ C' k' E' L')
    (hw : M.IsOmega ω) (point : M.mem u₀ B) (sub : M.MemberSubset δ γ)
    (extension : SharpSeedMeasuredExtension_d Z W W' δ) (reflect : Pe_d (W'.toClass_m Z))
    {j : (la_model_l S (ZF.models_kpi_l Z)).Domain → (la_model_l S (ZF.models_kpi_l Z)).Domain} (elem : Pe_d j)
    (graph : ∀ x y : (la_model_l S (ZF.models_kpi_l Z)).Domain, Rd_entry_d x.val y.val k → j x = y)
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (params : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p) (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V)
    (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed) :
    ∃ b, M.mem b ω ∧ SharpSeedClassBit_d Z W W' E E' k k' V b j r φ := by
  let T := rt_model_l W.target W.fullChart.layer.target_nonempty
  let T' := rt_model_l W'.target W'.fullChart.layer.target_nonempty
  let H := la_model_l S (ZF.models_kpi_l Z)
  have hHκ : M.MemberSubset W.indiscernibles W.height :=
    W.measure.ultra.1.1 W.indiscernibles W.large
  have hHX : M.MemberSubset W.indiscernibles W.target :=
    fun x hx => ((W.fullChart.layer.cut x).mp (hHκ x hx)).1
  have hBX : M.MemberSubset B W.target :=
    fun x hx => W.fullTerms.subset x ((W.seedUnion x).mpr (Or.inl hx))
  obtain ⟨A, Q, P₀, P₁, T₀, J, A₀, F₀, family, bp⟩ := blue.tasks
  obtain ⟨b, hb, truth⟩ := code.read_formula_l Z hw W.limit.1 W.source hHκ hHX hBX W.fullTerms.point
    family bp blue.indiscernible r rb params φ closed W.fullChart.layer.target_nonempty
  obtain ⟨F, fmap, diagonal⟩ := extension.inclusion
  refine ⟨b, hb, fun indices a rows increasing => ⟨
    named_seed_source_env_l Z left hw point indices a r rb rows, fun ρ edges => ?_⟩⟩
  have short (i : Fin n) := (left.restrict.2 (indices i) (a i)).mp (rows i)
  have ha (i : Fin n) : M.mem (a i) W.indiscernibles :=
    W.enumerates.1.1.output_mem_of_pairMember (short i).2
  have inc (i l : Fin n) (il : i < l) : M.mem (a i) (a l) :=
    left.increasing.2 (indices i) (short i).1 (indices l) (short l).1
      (increasing i l il) (a i) (a l) (rows i) (rows l)
  have longRows (i : Fin n) : Rd_entry_d (indices i) (a i) E' :=
    (right.restrict.2 (indices i) (a i)).mpr
      ⟨sub _ (short i).1, extension.enumeration _ _ (short i).1 (short i).2⟩
  have terms (i : Fin (n + m + 1)) :=
    left.stage.long_term_read_l Z right.stage hw sub extension _ _ (edges i)
  have longEdges (i : Fin (n + m + 1)) :
      Rd_entry_d (ρ.bound i).val (Pr_values_l a r u₀ i) k' := by
    obtain ⟨_, _, _, edge⟩ := terms i
    exact edge
  let τ : Env T (n + m + 1) := ⟨
    fun i => ⟨Pr_values_l a r u₀ i, (left.stage.layer_l Z).graph.output_mem_of_pairMember (edges i)⟩,
    fun _ => ⟨u₀, W.fullTerms.point⟩⟩
  let τ' : Env T' (n + m + 1) := ⟨
    fun i => ⟨Pr_values_l a r u₀ i, (right.stage.layer_l Z).graph.output_mem_of_pairMember (longEdges i)⟩,
    fun _ => ⟨u₀, W'.fullTerms.point⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W.relation) W.source.1.2.1) (n + m + 1) :=
    ⟨τ.bound, τ.free⟩
  let η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W'.relation) W'.source.1.2.1) (n + m + 1) :=
    ⟨τ'.bound, τ'.free⟩
  have pair (i : Fin (n + m + 1)) : Rd_entry_d (η.bound i).val (η'.bound i).val F := by
    obtain ⟨y, _, edge⟩ := fmap.1.1.2.2 (η.bound i).val (η.bound i).property
    exact (diagonal _ y edge).symm ▸ edge
  have sourceBit : M.mem b V ↔ Formula.satisfies τ φ := truth a ha inc
  have targetBit : M.mem b V ↔ Formula.satisfies τ' φ :=
    sourceBit.trans ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) W.source W.fullChart.layer.target_nonempty φ τ).trans
      ((smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw W.source.1 W'.source.1 fmap φ closed η η' pair).trans
        (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) W'.source W'.fullChart.layer.target_nonempty φ τ').symm))
  have same : (image_env_l (M := H) (N := H) j ρ).bound =
      (image_env_l (M := T') (N := H) (W'.toClass_m Z) τ').bound :=
    funext fun i => graph (ρ.bound i) (W'.toClass_m Z (τ'.bound i)) (edges i)
  have imageBit : M.mem b V ↔ Formula.satisfies (image_env_l j ρ) φ :=
    targetBit.trans ((reflect φ closed τ').trans (Formula.closed_env_l φ closed same).symm)
  exact ⟨longRows, terms, imageBit.trans (elem φ closed ρ).symm, imageBit⟩

/-- 从同一阶段族的原图构造非平凡初等移位，并用任意一份阶段原蓝图
    读回该移位。较长项窗由反射和实际枚举的一致性接入。 -/
theorem sharp_lx_named_blueprint_class_shift_l {ι : Type v}
    (window : ι → SharpSeedMeasuredWindow_m Z ω B S u₀) (δ C k E L : ι → M.Domain)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ts : M.TransitiveSet S)
    (point : M.mem u₀ B)
    (stage : ∀ i, SharpSeedMeasuredStage_d Z (window i) (δ i) (C i) (k i) (E i) (L i))
    (heightMono : ∀ i q, M.MemberSubset (δ i) (δ q) → M.MemberSubset (window i).height (window q).height)
    (reflects : ∀ i, Pe_d ((window i).toClass_m Z))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, Rd_entry_d a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i))
    (gap : ∃ i s b y, Rd_entry_d s b (E i) ∧ M.mem y b ∧ ¬ ∃ a, Rd_entry_d a y (k i)) :
    let H := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : H.Domain → H.Domain, Pe_d j ∧
      (∀ x y : H.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (k i)) ∧
      (∀ x : H.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∃ a, M.IsOrdinal a.val ∧ j a ≠ a) ∧
      ∀ i q, M.MemberSubset (δ i) (δ q) →
        ∀ D, SharpSeedMeasuredBlueprint_d Z (window i) D →
        ∀ {m : Nat} (r : Fin m → M.Domain), (∀ l, M.mem (r l) B) →
        ∃ p V, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V ∧
          ∀ {n : Nat} (φ : Formula 1 (n + m + 1)), φ.FreeClosed →
            ∃ b, M.mem b ω ∧
              SharpSeedClassBit_d Z (window i) (window q) (E i) (E q) (k i) (k q) V b j r φ := by
  dsimp only
  obtain ⟨j, elem, graph, fixed, moved⟩ := sharp_lx_class_shift_of_measured_stages_l Z
    window δ C k E L hw standard ts stage heightMono reflects names read unbounded gap
  refine ⟨j, elem, graph, fixed, moved, ?_⟩
  intro i q sub D blue m r rb
  have extend := (stage i).enumeration_extends_l Z (stage q) sub
    (fun a x y ax ay => (read i a x ax).trans (read q a y ay).symm)
  have extension := sharp_seed_measured_extension_of_class_l Z hw standard (heightMono i q sub)
    (reflects i) (reflects q) (stage i) (stage q) extend
  obtain ⟨p, params⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) r
  obtain ⟨V, code⟩ := sharp_seed_code_exists_l Z ω D p
  refine ⟨p, V, params, code, ?_⟩
  intro n φ closed
  exact blue.read_full_class_l Z (stage i) (stage q) hw point sub extension (reflects q) elem
    (fun x y xy => (graph x y).mpr ⟨i, xy⟩) r rb params code φ closed

end YesMetaZFC.SetTheory.InnerModel.Relative
