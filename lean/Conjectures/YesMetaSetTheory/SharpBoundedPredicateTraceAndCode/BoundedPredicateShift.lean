import Conjectures.YesMetaSetTheory.SharpRelativeDelta0ClassTruth.NormalMeasureEmbedding

/-! # 全局谓词迹与低秩参数的正规对角 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v

variable {M : Structure.{u}}

/-- 沿同一初等图把实际命名集合的公式搬到原谓词的 Jensen 并类。 -/
theorem sharp_ja_trace_formula_image_l {S : Structure.{v}} (Z : M.Models ZF)
    {A : M.Domain} (ext : Extensional S) (a : S.Domain) (T : (ja_model_l Z A).Domain)
    (trace : ∀ x : (ja_model_l Z A).Domain, M.mem x.val A ↔ M.mem x.val T.val)
    (e : S.Domain → (ja_model_l Z A).Domain)
    (elem : Pe_d (M := S) (N := ja_model_l Z A) e) (name : e a = T)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) (ρ : Env S n) :
    lp_expanded_satisfies_l (fun x : S.Domain => S.mem x a) ρ p ↔
      lp_expanded_satisfies_l (fun x : (ja_model_l Z A).Domain => M.mem x.val A)
        (image_env_l e ρ) p := by
  let L := ja_model_l Z A
  have predicate : (fun x : L.Domain => M.mem x.val A) = (fun x : L.Domain => L.mem x T) :=
    funext fun x => propext (trace x)
  rw [predicate]
  let t : Term (n + 1) := .newest
  let v (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t v
  have cq : q.FreeClosed := sharp_named_formula_closed_l p closed t v rfl (fun _ => rfl)
  have before := sharp_named_formula_sat_l ext p closed a t v (ρ.push a) ρ rfl (fun _ => rfl)
  have after := sharp_named_formula_sat_l (ja_model_zf_l Z A).1 p closed T t v
    (image_env_l e (ρ.push a)) (image_env_l e ρ) name (fun _ => rfl)
  exact before.symm.trans ((elem q cq (ρ.push a)).trans after)

/-- 实际层内的全局谓词迹允许用纯语言读出原扩张语言。 -/
theorem sharp_ja_trace_truth_l (Z : M.Models ZF) {A : M.Domain}
    (T : (ja_model_l Z A).Domain)
    (trace : ∀ x : (ja_model_l Z A).Domain, M.mem x.val A ↔ M.mem x.val T.val)
    (e : (ja_model_l Z A).Domain → (ja_model_l Z A).Domain)
    (elem : Pe_d e) (fixed : e T = T)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (ρ : Env (ja_model_l Z A) n) :
    lp_expanded_satisfies_l (fun x : (ja_model_l Z A).Domain => M.mem x.val A) ρ p ↔
      lp_expanded_satisfies_l (fun x : (ja_model_l Z A).Domain => M.mem x.val A)
        (image_env_l e ρ) p := by
  let L := ja_model_l Z A
  have predicate : (fun x : L.Domain => L.mem x T) = (fun x : L.Domain => M.mem x.val A) :=
    funext fun x => propext (trace x).symm
  have read := sharp_ja_trace_formula_image_l Z (A := A) (ja_model_zf_l Z A).1
    T T trace e elem fixed p closed ρ
  have same := congrArg
    (fun P : L.Domain → Prop => lp_expanded_satisfies_l (A := L) P ρ p) predicate
  exact (Iff.of_eq same.symm).trans read

/-- 用原集合谓词的全局迹命名同一正规对角，并读回原谓词语言及各点的原商值。
    两个谓词的 Jensen 层逐层相同。 -/
theorem sharp_ja_bounded_measure_trace_l (C : M.Models ZFC) {ω κ U V A : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V) (aV : M.mem A V) :
    let Z := ZFC.models_zf_l C
    let L := ja_model_l Z A
    let b : L.Domain := ⟨κ, ja_member_ordinal_l Z A hκ⟩
    ∃ (T : L.Domain) (e : L.Domain → L.Domain),
      (∀ x, M.mem x T.val ↔ M.mem x A ∧ Ja_member_d A x) ∧
      (∀ α X, M.IsOrdinal α → (Ja_value_d A α X ↔ Ja_value_d T.val α X)) ∧
      Pe_d e ∧ M.mem κ (e b).val ∧ e T = T ∧
      (∀ x : L.Domain, M.mem x.val V → e x = x) ∧
      (∀ x : L.Domain, Nu_diagonal_value_d Z measure.ultra x.val (e x).val) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l e ρ) p := by
  let Z := ZFC.models_zf_l C
  let L := ja_model_l Z A
  obtain ⟨T, own, trace, levels⟩ := ja_union_trace_l Z A
  obtain ⟨e, elementary, moved, fixed, action⟩ :=
    sharp_ja_normal_measure_read_l C hw wκ hκ measure rank aV
  let t : L.Domain := ⟨T, own⟩
  have tV := v_subset_mem_l (kp_pair_l (ZF.modelsKP Z)) rank aV
    (fun x hx => ((trace x).mp hx).1)
  have tFixed : e t = t := fixed t tV
  refine ⟨t, e, trace, levels, elementary, moved, tFixed, fixed, action, ?_⟩
  intro n p closed ρ
  have cut (x : L.Domain) : M.mem x.val A ↔ M.mem x.val t.val :=
    ⟨fun yes => (trace x.val).mpr ⟨yes, x.property⟩, fun yes => ((trace x.val).mp yes).1⟩
  exact sharp_ja_trace_truth_l Z t cut e elementary tFixed p closed ρ

end YesMetaZFC.SetTheory.InnerModel
