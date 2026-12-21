import Conjectures.YesMetaSetTheory.RelativeOrdinalPredicateDefModelsEqual.PredicateSeedAgreement
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.BoundedPredicateShift
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift

/-! # 同一集合的种子锐锋与谓词锐锋 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

variable {M : Structure.{u}}

/-- 如果原序列的每一条记录都进入相对 Jensen 构造，则原集合就是其全局迹。 -/
theorem sharp_ja_parameter_of_owned_members_l (Z : M.Models ZF) {A : M.Domain}
    (owned : ∀ x, M.mem x A → Ja_member_d A x) : Ja_member_d A A := by
  obtain ⟨T, inClass, trace, _⟩ := ja_union_trace_l (M := M) Z A
  have same : T = A := by
    apply Z.1.eq_of_same_members T A
    intro x
    exact (trace x).trans ⟨fun hx => hx.1, fun hx => ⟨hx, owned x hx⟩⟩
  exact Eq.mp (congrArg (Ja_member_d (M := M) A) same) inClass

/-- 原谓词记录全属于构造并类时，沿原种子并类的同一映射构造谓词并类映射。
    取值、种子固定和谓词语言真值都由原图决定。 -/
theorem sharp_ja_of_seed_shift_l (Z : M.Models ZF) {A S : M.Domain}
    (tc : Tc_d A S) (owned : ∀ x, M.mem x A → Ja_member_d A x)
    (j : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain →
      (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain)
    (elementary : Pe_d j)
    (fixed : ∀ x : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain,
      x.val = S ∨ M.mem x.val S → j x = x) :
    let L := ja_model_l Z A
    ∃ (f : L.Domain → (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain)
      (e : L.Domain → L.Domain) (a : L.Domain),
      Pe_d e ∧ (∀ x : L.Domain, (f x).val = x.val) ∧
      (∀ x : L.Domain, (e x).val = (j (f x)).val) ∧ a.val = A ∧ e a = a ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → e x = x) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l e ρ) p := by
  let L := ja_model_l Z A
  let X := Relative.la_model_l S (ZF.models_kpi_l Z)
  have name : Ja_member_d A A := sharp_ja_parameter_of_owned_members_l Z owned
  have same (x : M.Domain) : Relative.La_d S x ↔ Ja_member_d A x :=
    (la_eq_ja_iff_contains_parameter_l Z tc).mpr name x
  let f (x : L.Domain) : X.Domain := ⟨x.val, (same x.val).mpr x.property⟩
  let g (x : X.Domain) : L.Domain := ⟨x.val, (same x.val).mp x.property⟩
  have ontoF : Function.Surjective f := fun x => ⟨g x, Subtype.ext rfl⟩
  have ontoG : Function.Surjective g := fun x => ⟨f x, Subtype.ext rfl⟩
  let e (x : L.Domain) : L.Domain := g (j (f x))
  have elem : Pe_d (M := L) (N := L) e := by
    intro n p closed ρ
    exact (formula_image_l (M := L) (N := X) f ontoF (fun _ _ => Iff.rfl) p ρ).trans
      ((elementary p closed (image_env_l f ρ)).trans
        (formula_image_l (M := X) (N := L) g ontoG (fun _ _ => Iff.rfl) p
          (image_env_l j (image_env_l f ρ))))
  have fixedSeed (x : L.Domain) (hx : x.val = S ∨ M.mem x.val S) : e x = x :=
    Subtype.ext (congrArg (fun t : X.Domain => t.val) (fixed (f x) hx))
  let a : L.Domain := ⟨A, name⟩
  have fixedA := fixedSeed a (Or.inr tc.2.1)
  refine ⟨f, e, a, elem, (fun _ => rfl), (fun _ => rfl), rfl, fixedA, fixedSeed, ?_⟩
  intro n p closed ρ
  exact sharp_ja_trace_truth_l Z a (fun _ => Iff.rfl) e elem fixedA p closed ρ

/-- 把实际局部种子图拼成的自嵌入送到原序列谓词并类，保留每一条原图边和移动序数。 -/
theorem sharp_ja_of_seed_layer_maps_l (Z : M.Models ZF) {ω A S : M.Domain}
    (hw : M.IsOmega ω) (tc : Tc_d A S) (owned : ∀ x, M.mem x A → Ja_member_d A x)
    {ι : Type v} (C X β g : ι → M.Domain)
    (stage : ∀ i, Relative.SharpSeedLayerMap_d Z S (C i) (X i) (β i) (g i))
    (compatible : ∀ i j a b c, Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let L := ja_model_l Z A
    ∃ (e : L.Domain → L.Domain) (a : L.Domain),
      Pe_d e ∧ (∀ x y : L.Domain, e x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      a.val = A ∧ e a = a ∧ (∃ x : L.Domain, M.IsOrdinal x.val ∧ e x ≠ x) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → e x = x) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l e ρ) p := by
  let L := ja_model_l Z A
  let K := ZF.models_kpi_l Z
  let T := Relative.la_model_l S K
  obtain ⟨j, ej, graph, fixed, _⟩ :=
    Relative.sharp_lx_class_shift_l Z hw tc.1 C X β g stage compatible domainCofinal moved
  obtain ⟨f, e, a, elem, vals, read, name, fixedA, fixedSeed, truth⟩ :=
    sharp_ja_of_seed_shift_l Z tc owned j ej fixed
  have original (x y : L.Domain) : e x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i) := by
    have move : e x = y ↔ j (f x) = f y := by
      constructor
      · intro eq
        apply Subtype.ext
        exact (read x).symm.trans ((congrArg (fun z : L.Domain => z.val) eq).trans (vals y).symm)
      · intro eq
        apply Subtype.ext
        exact (read x).trans ((congrArg (fun z : T.Domain => z.val) eq).trans (vals y))
    exact move.trans (by simpa only [vals] using graph (f x) (f y))
  obtain ⟨i, α, γ, ord, edge, nontrivial⟩ := moved
  let x : L.Domain := ⟨α, ja_member_ordinal_l Z A ord⟩
  let γ' : T.Domain := ⟨γ, β i, X i, ⟨(stage i).height, (stage i).level⟩,
    (stage i).graph.output_mem_of_pairMember edge⟩
  have readγ : (j (f x)).val = γ := by
    have hit : j (f x) = γ' := (graph (f x) γ').mpr ⟨i, by simpa only [vals] using edge⟩
    exact congrArg (fun t : T.Domain => t.val) hit
  refine ⟨e, a, elem, original, name, fixedA, ⟨x, ord, ?_⟩, fixedSeed, @truth⟩
  intro same
  exact nontrivial (readγ.symm.trans ((read x).symm.trans
    (congrArg (fun t : L.Domain => t.val) same)))

end YesMetaZFC.SetTheory.InnerModel
