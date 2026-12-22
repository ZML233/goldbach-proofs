import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredRealTrace

/-! # 全相对类的一元命名查询由正规种子读取 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

namespace Sharp_relative_measured_window_m

variable {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source)

/-- 在全 L[a] 中分离出满足原扩充查询的 κ 子集。用保持迹名称的同一
    正规对角把整个分离条件搬到像集合，再以原临界种子读出原测度成员资格。 -/
theoremₛ real_critical_truth_set_l (above : M.mem ω κ) (T : (ja_model_l (ZFC.models_zf_l C) a).Domain)
    (named : T.val = a) (fixed : window.shift T = T)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    let c : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩
    let pred (x : L.Domain) := M.mem x.val a
    ∃ B : L.Domain,
      (∀ x : L.Domain, M.mem x.val B.val ↔ M.mem x.val κ ∧
        lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p) ∧
      (M.mem B.val U ↔ lp_expanded_satisfies_l pred ⟨fun _ => c, fun _ => T⟩ p) := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  let ZL := ja_model_zf_l (ZFC.models_zf_l C) a
  let c : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩
  let pred (x : L.Domain) := M.mem x.val a
  have namePred : (fun x : L.Domain => L.mem x T) = pred := by
    funext x
    change M.mem x.val T.val = M.mem x.val a
    rw [named]
  let query : Formula 1 2 := sharp_named_formula_m p (.bound 1) (fun _ => .newest)
  have queryClosed : query.FreeClosed := sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)
  let schema : UnarySchema 1 := ⟨Definitional.ClosedFormula.of_open query queryClosed⟩
  let ρ : Env L 1 := ⟨fun _ => T, fun _ => T⟩
  have schemaRead (x : L.Domain) : schema.denote ρ x ↔
      lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p := by
    rw [← namePred, UnarySchema.denote_iff]
    change Formula.satisfies (ρ.push x) (Definitional.ClosedFormula.of_open query queryClosed).erase ↔ _
    rw [Definitional.ClosedFormula.erase_of_open]
    exact sharp_named_formula_sat_l ZL.1 p closed T (.bound 1) (fun _ => .newest)
      (ρ.push x) ⟨fun _ => x, fun _ => T⟩ rfl (fun _ => rfl)
  obtain ⟨B, members⟩ := ZF.separation_exists_d ZL schema ρ c
  have sourceRead (x : L.Domain) : M.mem x.val B.val ↔ M.mem x.val κ ∧
      lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p :=
    (members x).trans (and_congr_right fun _ => schemaRead x)
  have subset : M.MemberSubset B.val κ := fun x hx =>
    ((sourceRead ⟨x, B.property.transitive_l (ZFC.models_zf_l C) hx⟩).mp hx).1
  let params (b d t : L.Domain) : Env L 3 :=
    ⟨Fin.cases b (Fin.cases d (fun _ => t)), fun _ => t⟩
  let body : Formula 1 4 := sharp_named_formula_m p (.bound 3) (fun _ => .newest)
  let law : Formula 1 3 := Formula.forallMem (.bound 1)
    (.iff (.mem .newest (.bound 1)) body)
  have lawClosed : law.FreeClosed := (Formula.forallMem_freeClosed _ _).mpr
    ⟨rfl, ⟨rfl, rfl⟩, sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)⟩
  have lawRead (b d t : L.Domain) : Formula.satisfies (params b d t) law ↔
      ∀ x, L.mem x d → (L.mem x b ↔
        lp_expanded_satisfies_l (fun y : L.Domain => L.mem y t) ⟨fun _ => x, fun _ => t⟩ p) := by
    simp only [law, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]
    exact forall_congr' fun x => imp_congr Iff.rfl (iff_congr Iff.rfl
      (sharp_named_formula_sat_l ZL.1 p closed t (.bound 3) (fun _ => .newest)
        ((params b d t).push x) ⟨fun _ => x, fun _ => t⟩ rfl (fun _ => rfl)))
  have before : Formula.satisfies (params B c T) law := (lawRead B c T).mpr (by
    intro x hx
    rw [namePred]
    exact (sourceRead x).trans (and_iff_right hx))
  have imageParams : image_env_l window.shift (params B c T) =
      params (window.shift B) (window.shift c) T := by
    change (⟨fun i => window.shift ((params B c T).bound i), fun _ => window.shift T⟩ : Env L 3) = _
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => fixed))), funext (fun _ => fixed)⟩
  have after := (window.elementary law lawClosed (params B c T)).mp before
  rw [imageParams] at after
  have seedIn : L.mem c (window.shift c) := by
    change M.mem κ (window.shift c).val
    rw [window.action]
    exact window.critical_move
  have seedRead := (lawRead (window.shift B) (window.shift c) T).mp after c seedIn
  rw [namePred] at seedRead
  exact ⟨B, sourceRead, (window.real_class_measure_l C above B subset).trans seedRead⟩

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
