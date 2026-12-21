import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.BlueprintTermRows
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorGraph
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.PureFormulaJensenRecognition

/-! # Coded presentations with literal ordinal names -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Rename the values of the given injective graph by their ordinal indices.
    A Kuratowski pair with first coordinate `θ` supplies the name of each
    remaining point. The range and transported relation are internal sets. -/
private theoremₛ sharp_reindex_collapse_l {θ U E : M.Domain}
    (ord : M.IsOrdinal θ) (nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U))
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ U) (inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) E) :
    ∃ X R c n, Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X ∧
      (∀ i x, Rd_entry_d i x E → Rd_entry_d x i n) ∧
      ∀ a b x y, Rd_entry_d a x n → Rd_entry_d b y n →
        (M.mem a b ↔ Rd_entry_d x y R) := by
  classical
  obtainₛ single, hsingle := ⟪{θ}⟫
  obtainₛ tags, htags := ⟪single ×ₖ U⟫
  obtainₛ Y, hY := ⟪θ ∪ tags⟫
  have outside {x y : M.Domain} (tag : KPair_d M y θ x) : ¬ M.mem y θ := fun hy =>
    KP.mem_irrefl_d (ZF.modelsKP Z) θ (KPair_d.mem_l M tag ord.transitive hy).1
  obtainₛ n, fn, names := ⟪x ∈ U ↦ y ∈ Y | Rd_entry_d(y, x, E) ∨
    ((¬ ∃ i, Rd_entry_d(i, x, E)) ∧ KPair_d(y, θ, x))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x _
    by_cases h : ∃ i, Rd_entry_d i x E
    · obtain ⟨i, ix⟩ := h
      exact ⟨i, Or.inl ix⟩
    · obtain_dep ⟨y, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total θ x
      exact ⟨y, Or.inr ⟨h, tag⟩⟩
  case unique =>
    intro x _ y y' hy hy'
    rcases hy with yx | ⟨missing, tag⟩ <;> rcases hy' with y'x | ⟨missing', tag'⟩
    · exact inj y y' x yx y'x
    · exact (missing' ⟨y, yx⟩).elim
    · exact (missing ⟨y', y'x⟩).elim
    · exact kpair_unique_l M Z.1 tag tag'
  case bound =>
    intro x y hx hy
    rcases hy with yx | ⟨_, tag⟩
    · exact (hY y).mpr (Or.inl (en.input_mem_of_pairMember yx))
    · exact (hY y).mpr (Or.inr ((htags y).mpr ⟨θ, (hsingle θ).mpr rfl, x, hx, tag⟩))
  obtainₛ X, range := ⟪ranₛ(n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have reindex : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X :=
    ⟨fn.1, fn.2.1, fun x hx => (fn.2.2 x hx).imp fun y hy =>
      ⟨(range y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  have reindexInj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) n := by
    intro x x' y xy x'y
    rcases ((names x y).mp xy).2 with yx | ⟨_, tag⟩ <;>
      rcases ((names x' y).mp x'y).2 with yx' | ⟨_, tag'⟩
    · exact en.1.2 y x x' yx yx'
    · exact (outside tag' (en.input_mem_of_pairMember yx)).elim
    · exact (outside tag (en.input_mem_of_pairMember yx')).elim
    · exact (kpair_injective_l M tag tag').2
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) n U X :=
    ⟨⟨reindex, reindexInj⟩, fun y hy => ((range y).mp hy).imp fun x xy =>
      ⟨reindex.input_mem_of_pairMember xy, xy⟩⟩
  obtainₛ R, rel, read := ⟪x, y ∈ X | ∃ a b,
    Rd_entry_d(a, x, n) ∧ Rd_entry_d(b, y, n) ∧ a ∈ b⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨c, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total X R
  obtain ⟨a⟩ := nu
  obtain_dep ⟨x, hx, _⟩ := reindex.2.2 a.val a.property
  refine ⟨X, R, c, n, ⟨pair, ⟨x, hx⟩, rel⟩, bij,
    fun i a ia => (names a i).mpr ⟨en.output_mem_of_pairMember ia, Or.inl ia⟩, ?_⟩
  intro a b x y ax by₀
  constructor
  · intro ab
    exact (read x y).mpr ⟨reindex.output_mem_of_pairMember ax,
      reindex.output_mem_of_pairMember by₀, a, b, ax, by₀, ab⟩
  · intro xy
    obtain_dep ⟨_, _, a', b', a'x, b'y, ab⟩ := (read x y).mp xy
    have ha := reindexInj a' a x a'x ax
    have hb := reindexInj b' b y b'y by₀
    exact ha ▸ hb ▸ ab

/-- The row quotient of the original `qM` has a coded presentation with the
    original ordinal names. The value graph reads every original term row
    through the same presentation. -/
theoremₛ sharp_em_standardized_rows_l
    {ω θ B T Δ o p B₀ A W F Eq MemRows c₀ X₀ C S D K : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal θ)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B C S T D K)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ)) (ext : Extensional qM.model)
    (row : (fun X : M.Domain => {x // M.mem x X}) F → Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T → Prop)
    (rows : Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ A W F Eq MemRows row)
    (wf : WellFounded qM.model.mem)
    (nameOrder : ∀ i k : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))) :
    ∃ X R c g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
      (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R) ∧
      (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
      Fn0_d F X g ∧ ∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g := by
  let gen (i : (fun X : M.Domain => {x // M.mem x X}) θ) := qM.term (.gen (.inr i))
  have rowWf := sharp_em_rows_well_founded_l qM row rows.decode rows.read_mem wf
  obtain_dep ⟨_, _, _, U, _, v, _, _, values, _, nu, j, bij, mem, reads⟩ :=
    qM.internal_collapse_l Z ext row rows.decode rows.encode rows.eq_bound rows.read_eq rows.read_mem rowWf
  obtain_dep ⟨E, H, en, _, into, genRead⟩ :=
    sharp_em_generator_graph_l Z hw weak rows.base rows.alphabet rows.words rows.terms values qM j
      (fun a l w s ha pair code => reads ⟨a, ha⟩ s (rows.read_code a l w s ha pair code))
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) E := by
    intro i k x ix kx
    obtain_dep ⟨hi, ix'⟩ := (genRead i x).mp ix
    obtain_dep ⟨hk, kx'⟩ := (genRead k x).mp kx
    let a : (fun X : M.Domain => {x // M.mem x X}) θ := ⟨i, hi⟩
    let b : (fun X : M.Domain => {x // M.mem x X}) θ := ⟨k, hk⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem hi) (ord.mem hk) with eq | lt | gt
    · exact eq
    · have edge : M.mem (j (gen a)).val (j (gen b)).val := (mem _ _).mp ((nameOrder a b).mp lt)
      change M.mem (j (gen ⟨i, hi⟩)).val (j (gen ⟨k, hk⟩)).val at edge
      rw [ix', kx'] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) x edge).elim
    · have edge : M.mem (j (gen b)).val (j (gen a)).val := (mem _ _).mp ((nameOrder b a).mp gt)
      change M.mem (j (gen ⟨k, hk⟩)).val (j (gen ⟨i, hi⟩)).val at edge
      rw [kx', ix'] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) x edge).elim
  obtain_dep ⟨X, R, c, nameGraph, source, nameBijection, named, transported⟩ :=
    sharp_reindex_collapse_l Z ord nu (en.mono_target_l (kp_pair_l (ZF.modelsKP Z)) into) inj
  let fn := nameBijection.1.1
  have total (x : qM.model.Domain) : ∃ y : (fun X : M.Domain => {x // M.mem x X}) X, Rd_entry_d (j x).val y.val nameGraph := by
    obtain_dep ⟨y, hy, xy⟩ := fn.2.2 (j x).val (j x).property
    exact ⟨⟨y, hy⟩, xy⟩
  obtain ⟨repr, reprRead⟩ := Classical.axiomOfChoice total
  have reprInj : Function.Injective repr := by
    intro x y same
    apply bij.1
    exact Subtype.ext (nameBijection.1.2 _ _ _ (reprRead x) (same.symm ▸ reprRead y))
  have reprOnto : Function.Surjective repr := by
    intro y
    obtain_dep ⟨a, ha, ay⟩ := nameBijection.2 y.val y.property
    obtain ⟨x, hx⟩ := bij.2 ⟨a, ha⟩
    have valEq : (j x).val = a := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext (fn.1.2 _ _ _ (reprRead x) (valEq.symm ▸ ay))⟩
  have reprMem (x y : qM.model.Domain) :
      qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R :=
    (mem x y).trans (transported _ _ _ _ (reprRead x) (reprRead y))
  have nameRead (i : (fun X : M.Domain => {x // M.mem x X}) θ) : (repr (gen i)).val = i.val := by
    have entry : Rd_entry_d i.val (j (gen i)).val E := (genRead _ _).mpr ⟨i.property, rfl⟩
    exact fn.1.2 _ _ _ (reprRead (gen i)) (named _ _ entry)
  obtainₛ g, gf, comp := ⟪nameGraph ∘ v⟫ via (fn0_function_l (ZF.modelsKP Z) values), fn
  refine ⟨X, R, c, g, repr, source, ⟨reprInj, reprOnto⟩, reprMem, nameRead,
    fn0_of_function_l (ZF.modelsKP Z) gf, fun a s hs => ?_⟩
  exact (comp _ _).mpr ⟨a.property, (j (qM.term s)).val, reads a s hs, reprRead (qM.term s)⟩

section Source
variable (ZC : M.Models ZFC)

/-- A transitive source of the original blueprint supplies both the term rows
    and the standardized presentation of the given quotient. -/
theoremₛ sharp_em_standardized_of_transitive_source_l
    {ω θ₀ κ θ B H e c₀ X₀ R₀ C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ₀) (above : M.mem ω θ₀)
    (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ₀ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ₀)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ X₀ R₀) (tr : M.TransitiveSet X₀)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ X₀ B C S T D K)
    (BX : M.MemberSubset B X₀) (HX : M.MemberSubset H X₀) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c₀ X₀ B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ X₀ B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ X₀ B B H)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B θ T Δ)) (ext : Extensional qM.model)
    (wf : WellFounded qM.model.mem)
    (nameOrder : ∀ i k : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))) :
    ∃ o p B₀ A W F Eq MemRows, ∃ row, Bl_coded_term_rows_d (ZFC.models_zf_l ZC) ω B θ T Δ o p B₀ A W F Eq MemRows row ∧
      ∃ X R c g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X,
        Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
        (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R) ∧
        (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
        Fn0_d F X g ∧ ∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g := by
  obtain_dep ⟨o, p, B₀, A, W, F, Eq, MemRows, row, rows⟩ :=
    bl_long_term_rows_l ZC hw std card above ord oθ en inc src tr weak BX HX cap family bp ind
  exact ⟨o, p, B₀, A, W, F, Eq, MemRows, row, rows,
    sharp_em_standardized_rows_l (ZFC.models_zf_l ZC) hw oθ weak qM ext row rows wf nameOrder⟩

end Source

end YesMetaZFC.SetTheory.InnerModel
