import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenGenerators
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenTermHull

/-! # The full L Skolem hull of the same remarkable generators -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_remarkable_source_m ZC ω κ}

namespace Sharp_remarkable_l_shift_m

/-- An actual local term represents the object and gives its unique value formula in the
    stage and in full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). The actual generator graph reads the parameters on both sides. -/
theoremₛ generator_hull_at_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (wf : WellFounded M.mem) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}))
    (x : (shift.stages a).model.Domain) :
    ∃ (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val)) (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T))
      (φ : Formula 0 (b.length + 1)),
      b.Pairwise (fun i j => M.mem i.val j.val) ∧
      (shift.stages a).generator_term_value b.get t = x ∧
      (∀ i : Fin b.length, Rd_entry_d (b.get i).val (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val
        (shift.stages a).generator_graph) ∧ φ.FreeClosed ∧
      St_unique_d φ (fun _ => x) (fun i => (shift.stages a).generator (b.get i)) x ∧
      St_unique_d φ (fun _ => (shift.stages a).into_l x)
        (fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))) ((shift.stages a).into_l x) := by
  let stage := shift.stages a
  obtain_dep ⟨b, t, ordered, termValue⟩ := stage.generator_term_exists_l x
  obtain ⟨φ, closed, localValue⟩ := stage.generator_term_unique_formula_l b.get t
  rw [termValue] at localValue
  have row (i : Fin b.length) := (shift.generator_graph_read_l a (b.get i).val
    (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val).mpr
      ⟨(b.get i).property, ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i)).property, rfl⟩
  refine ⟨b, t, φ, ordered, termValue, row, closed, localValue, ?_⟩
  let ρ : Env stage.model (b.length + 1) := St_env_m (fun _ => x) (stage.generator ∘ b.get) x
  let args (i : Fin b.length) : Term (b.length + 1) := .bound i.castSucc
  let out : Term (b.length + 1) := .bound (Fin.last b.length)
  let ψ := st_unique_m φ args out
  have uniqueClosed : ψ.FreeClosed := st_unique_closed_l φ closed args (fun _ => rfl) out rfl
  have localExt := rt_model_ext_l (ZFC.models_zf_l ZC).1 (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer) stage.nonempty
  have inStage : (Definitional.Semantics.satisfies Semantics.interpretation) ρ ψ := by
    apply (st_unique_sat_l localExt ρ φ args out).mpr
    simpa only [ρ, args, out, St_env_m, Term.eval_bound, Fin.lastCases_castSucc,
      Fin.lastCases_last, Function.comp_apply] using localValue
  let η := image_env_l stage.into_l ρ
  have inL : (Definitional.Semantics.satisfies Semantics.interpretation) η ψ := (pure_raise_sat_l ψ η).mp
    ((sharp_remarkable_jensen_union_elementary_l wf shift.stages (pure_raise_m ψ)
      (pure_raise_closed_l ψ uniqueClosed) a ρ).mp ((pure_raise_sat_l ψ ρ).mpr inStage))
  have argsRead : (fun i => (args i).eval η) = fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i)) := by
    funext i
    change stage.into_l ((args i).eval ρ) = shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))
    simpa only [ρ, args, St_env_m, Term.eval_bound, Fin.lastCases_castSucc, Function.comp_apply]
      using (shift.generator_read a (b.get i)).symm
  have outRead : out.eval η = stage.into_l x := by
    change stage.into_l (out.eval ρ) = stage.into_l x
    simp only [ρ, out, St_env_m, Term.eval_bound, Fin.lastCases_last]
  have unique := (st_unique_sat_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) η φ args out).mp inL
  rw [argsRead, outRead] at unique
  exact unique

/-- Every constructible set has a finite term representation in an actual Jensen stage
    above any given ordinal. -/
theoremₛ generator_hull_above_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (wf : WellFounded M.mem)
    (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) {γ : M.Domain} (ord : M.IsOrdinal γ) :
    ∃ (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (y : (shift.stages a).model.Domain) (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val))
      (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) (φ : Formula 0 (b.length + 1)),
      M.mem γ a.val ∧ (shift.stages a).into_l y = x ∧ b.Pairwise (fun i j => M.mem i.val j.val) ∧
      (shift.stages a).generator_term_value b.get t = y ∧
      (∀ i : Fin b.length, Rd_entry_d (b.get i).val (shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))).val
        (shift.stages a).generator_graph) ∧
      (∀ z, M.mem z (shift.stages a).generator_range ↔ M.mem z a.val ∧ ∃ i, shift.generator_relation i z) ∧
      φ.FreeClosed ∧ St_unique_d φ (fun _ => y) (fun i => (shift.stages a).generator (b.get i)) y ∧
      St_unique_d φ (fun _ => x) (fun i => shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))) x := by
  let γ' : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := ⟨γ, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ord⟩
  let points : Fin 2 → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := Fin.cases x (fun _ => γ')
  obtain_dep ⟨a, inside⟩ := sharp_remarkable_stage_finite_cover_l shift.stages points
  let stage := shift.stages a
  have above : M.mem γ a.val :=
    (jh_uncountable_cardinal_height_l ZC source.omega a.property.1 a.property.2 stage.layer γ).mpr
      ⟨inside 1, ord⟩
  let y : stage.model.Domain := ⟨x.val, inside 0⟩
  have same : stage.into_l y = x := Subtype.ext rfl
  obtain_dep ⟨b, t, φ, sorted, value, rows, closed, localUnique, fullUnique⟩ :=
    shift.generator_hull_at_l wf a y
  rw [same] at fullUnique
  exact ⟨a, y, b, t, φ, above, same, sorted, value, rows, shift.generator_stage_range_l a,
    closed, localUnique, fullUnique⟩

/-- Convert the finite term specification into a unary schema for the class shift theorem. -/
theoremₛ generator_defines_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (wf : WellFounded M.mem) (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
    SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x := by
  obtain_dep ⟨a, _, b, _, φ, _, _, _, _, _, _, closed, _, unique⟩ :=
    shift.generator_hull_above_l wf x (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))
  let p (i : Fin b.length) := shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))
  let pos : Fin (b.length + 1) → Fin (b.length + 1) := Fin.lastCases 0 Fin.succ
  let ψ := pure_raise_m φ
  have ψClosed := pure_raise_closed_l φ closed
  have bodyClosed : (ψ.rename pos).FreeClosed :=
    (Definitional.Formula.freeClosed_rename pos ψ).mpr ψClosed
  let d : UnarySchema b.length := ⟨closedₛ[bodyClosed] ψ.rename pos⟩
  have read (y : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : d.denote ⟨p, fun _ => x⟩ y ↔ St_pred_d φ (fun _ => x) p y := by
    let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) b.length := ⟨p, fun _ => x⟩
    change d.denote ρ y ↔ (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free p y) φ
    have same : (Env.reindex (ρ.push y) pos).bound = (St_env_m ρ.free p y).bound := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [pos, Fin.lastCases_last, Env.reindex, Env.push, Function.comp_apply,
          fin_cases_zero, St_env_m]
      · simp only [pos, Fin.lastCases_castSucc, Env.reindex, Env.push, Function.comp_apply,
          fin_cases_succ, ρ, St_env_m]
    exact (UnarySchema.read_open (ψ.rename pos) bodyClosed ρ y).trans
      ((Formula.satisfies_rename (ρ.push y) pos ψ).trans
        ((Formula.closed_env_l ψ ψClosed same).trans (pure_raise_sat_l φ _)))
  refine ⟨b.length, p, d, fun i => ⟨(fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i), rfl⟩, ?_⟩
  intro y
  exact (read y).trans ⟨unique.2 y, fun eq => eq.symm ▸ unique.1⟩

/-- Any elementary map that takes the same successor action is the map read by the
    actual Jensen graphs. The same finite term formulas determine all values. -/
theoremₛ successor_unique_l (shift : (Sharp_remarkable_l_shift_m ZC source)) (wf : WellFounded M.mem)
    {j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain} (elem : Pe_d j)
    (next : ∀ a b, M.SuccessorOf b.val a.val → j (shift.generator a) = shift.generator b) :
    j = shift.map := by
  have onGenerator (i : {a : M.Domain // M.IsOrdinal a}) :
      j (shift.generator i) = shift.map (shift.generator i) := by
    obtain_dep ⟨k, ord, hs⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l ZC)) i.property
    exact (next i ⟨k, ord⟩ hs).trans (shift.successor i ⟨k, ord⟩ hs).symm
  funext x
  obtain_dep ⟨a, _, b, _, φ, _, _, _, _, _, _, closed, _, unique⟩ :=
    shift.generator_hull_above_l wf x (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))
  let p (i : Fin b.length) := shift.generator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))
  let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) (b.length + 1) := St_env_m (fun _ => x) p x
  let args (i : Fin b.length) : Term (b.length + 1) := .bound i.castSucc
  let out : Term (b.length + 1) := .bound (Fin.last b.length)
  let ψ := st_unique_m φ args out
  have ψClosed := st_unique_closed_l φ closed args (fun _ => rfl) out rfl
  have truth : (Definitional.Semantics.satisfies Semantics.interpretation) ρ ψ := by
    apply (st_unique_sat_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) ρ φ args out).mpr
    simpa only [args, out, ρ, St_env_m, Term.eval_bound, Fin.lastCases_castSucc,
      Fin.lastCases_last] using unique
  have transferred (f : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) (fe : Pe_d f) :
      St_unique_d φ (fun _ => f x) (fun i => f (p i)) (f x) := by
    let η := image_env_l f ρ
    have localTruth : (Definitional.Semantics.satisfies Semantics.interpretation) η ψ := (pure_raise_sat_l ψ η).mp
      ((fe (pure_raise_m ψ) (pure_raise_closed_l ψ ψClosed) ρ).mp ((pure_raise_sat_l ψ ρ).mpr truth))
    have localUnique := (st_unique_sat_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) η φ args out).mp localTruth
    simpa only [args, out, η, ρ, image_env_l, eval_image_env_l, St_env_m, Term.eval_bound,
      Fin.lastCases_castSucc, Fin.lastCases_last] using localUnique
  have jValue := transferred j elem
  have shiftValue := transferred shift.map shift.elementary
  have bind : (fun i => j (p i)) = fun i => shift.map (p i) :=
    funext fun i => onGenerator ((fun (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) => (⟨i.val, a.property.1.1.mem i.property⟩ : {x : M.Domain // M.IsOrdinal x})) a (b.get i))
  rw [bind] at jValue
  have sameTruth : St_pred_d φ (fun _ => j x) (fun i => shift.map (p i)) (j x) ↔
      St_pred_d φ (fun _ => shift.map x) (fun i => shift.map (p i)) (j x) :=
    pure_closed_env_l φ closed rfl
  exact shiftValue.2 (j x) (sameTruth.mp jValue.1)

end Sharp_remarkable_l_shift_m

/-- One cofinal well-founded realization of the original remarkable real supplies the
    actual Jensen graphs and an elementary successor map of full (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). Its generators
    define every constructible set by a finite tuple. -/
theoremₛ Sharp_pure_real_d.remarkable_full_l_l
    {ω κ a X c R B C S T D G H θ E real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real) (hw : M.IsOmega ω)
    (wf : WellFounded M.mem)
    (layer : J_d a X) (height : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (empty : ∀ x, ¬ M.mem x B) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G)
    (cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ) (cofinal : M.IsCofinalSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (remarkable : Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real) :
    ∃ (source : Sharp_remarkable_source_m ZC ω κ) (shift : Sharp_remarkable_l_shift_m ZC source),
      source.real = real ∧ source.X = X ∧ source.H = H ∧ source.T = T ∧
      SharpOrderIndiscernible_d shift.generator ∧
      (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
      (∀ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d j →
        (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) →
        j = shift.map) := by
  obtain_dep ⟨source, sameReal, sameLayer, sameGenerators, sameLabels⟩ :=
    code.remarkable_source_l ZC hw layer height empty src weak cardinal en inc cofinal ind remarkable
  obtain ⟨shift⟩ := source.full_l_successor_l ZC wf
  exact ⟨source, shift, sameReal, sameLayer, sameGenerators, sameLabels,
    shift.indiscernible_l, shift.generator_defines_l wf,
    fun _ elementary next => shift.successor_unique_l wf elementary next⟩

end YesMetaZFC.SetTheory.InnerModel
