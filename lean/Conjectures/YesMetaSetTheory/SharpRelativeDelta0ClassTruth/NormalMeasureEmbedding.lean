import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.CofinalTarget
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMReal

/-! # 从正规测度得到相对 Jensen 并类的初等自嵌入

先将常值对角限制到原始超幂内的相对并类。由实际坍塌拼成的成员满回嵌
在序数上共尾，故目标正是背景中同一集合谓词生成的全类。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 相对 Jensen 并类上的正规测度嵌入逐点保留原对角坍塌值。 -/
theoremₛ sharp_ja_normal_measure_read_l {ω κ U V A : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V) (aV : M.mem A V) :
    let L := ja_model_l (ZFC.models_zf_l hZFC) A
    let b : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l hZFC) A hκ⟩
    ∃ e : L.Domain → L.Domain, Pe_d (M := L) (N := L) e ∧ M.mem κ (e b).val ∧
      (∀ x : L.Domain, M.mem x.val V → e x = x) ∧
      ∀ x : L.Domain, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra x.val (e x).val := by
  let L := ja_model_l (ZFC.models_zf_l hZFC) A
  let b : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l hZFC) A hκ⟩
  change ∃ e : L.Domain → L.Domain, Pe_d (M := L) (N := L) e ∧ M.mem κ (e b).val ∧
      (∀ x : L.Domain, M.mem x.val V → e x = x) ∧
      ∀ x : L.Domain, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra x.val (e x).val
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC measure.ultra)
  obtain ⟨i, j, elem, inj, full, cofinal, fixed, moved, diagonal, _⟩ :=
    nu_normal_collapsed_diagonal_read_l hZFC measure.ultra hw wκ hκ
      measure.nonprincipal measure.complete measure.normal rank
  obtain ⟨r, er, rval⟩ := sharp_ja_elementary_l (ZFC.models_zf_l hZFC) W j elem A
  obtain ⟨k, ek, _, kval⟩ := sharp_ja_cofinal_inclusion_l (ZFC.models_zf_l hZFC) W i inj full cofinal (fixed A aV)
  let e (x : L.Domain) : L.Domain := k (r x)
  have read (x : L.Domain) : (e x).val = i (j x.val) :=
    (kval (r x)).trans (congrArg i (rval x))
  refine ⟨e, ?_, ?_, (fun x hx => Subtype.ext ((read x).trans (fixed x.val hx))), ?_⟩
  · intro n φ cp ρ
    exact (er φ cp ρ).trans (ek φ cp (image_env_l r ρ))
  · exact Eq.mpr (congrArg (M.mem κ) (read b)) moved
  · intro x
    rw [read x]
    exact diagonal x.val

/-- 正规测度把低秩谓词的相对 Jensen 并类初等地嵌入自身，且临界点是原测度基数。 -/
theoremₛ sharp_ja_normal_measure_l {ω κ U V A : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V) (aV : M.mem A V) :
    let L := ja_model_l (ZFC.models_zf_l hZFC) A
    let b : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l hZFC) A hκ⟩
    ∃ e : L.Domain → L.Domain, Pe_d (M := L) (N := L) e ∧ M.mem κ (e b).val ∧
      ∀ x : L.Domain, M.mem x.val V → e x = x := by
  obtain ⟨e, elem, moved, fixed, _⟩ := sharp_ja_normal_measure_read_l hZFC hw wκ hκ measure rank aV
  exact ⟨e, elem, moved, fixed⟩

/-- 实数谓词的正规对角同时保留实数参数、扩张语言真值和每个点的坍塌读回。 -/
theoremₛ sharp_ja_real_normal_measure_read_l {ω κ U A : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (real : M.MemberSubset A ω) :
    let L := ja_model_l (ZFC.models_zf_l hZFC) A
    let b : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l hZFC) A hκ⟩
    let a : L.Domain := ⟨A, sharp_relative_em_real_in_l (ZFC.models_zf_l hZFC) hw real⟩
    ∃ e : L.Domain → L.Domain, Pe_d (M := L) (N := L) e ∧ M.mem κ (e b).val ∧
      (∀ x : L.Domain, M.mem x.val κ → e x = x) ∧ e a = a ∧
      (∀ x : L.Domain, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra x.val (e x).val) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l e ρ) p := by
  dsimp only
  let L := ja_model_l (ZFC.models_zf_l hZFC) A
  let a : L.Domain := ⟨A, sharp_relative_em_real_in_l (ZFC.models_zf_l hZFC) hw real⟩
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hκ
  have aV : M.mem A V := v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank wκ) real
  obtain ⟨e, elem, moved, fixed, read⟩ := sharp_ja_normal_measure_read_l hZFC hw wκ hκ measure rank aV
  have ea : e a = a := fixed a aV
  refine ⟨e, elem, moved, (fun x hx => fixed x (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank hx)), ea, read, ?_⟩
  intro n p cp ρ
  let t : Term (n + 1) := .newest
  let v (k : Fin n) : Term (n + 1) := .bound k.succ
  let φ := sharp_named_formula_m p t v
  have closed := sharp_named_formula_closed_l p cp t v rfl (fun _ => rfl)
  have ext := (ja_model_zf_l (ZFC.models_zf_l hZFC) A).1
  have left := sharp_named_formula_sat_l ext p cp a t v (ρ.push a) ρ rfl (fun _ => rfl)
  have right := sharp_named_formula_sat_l ext p cp a t v (image_env_l e (ρ.push a))
    (image_env_l e ρ) ea (fun _ => rfl)
  exact left.symm.trans ((elem φ closed (ρ.push a)).trans right)

/-- 实数谓词的同一自嵌入固定原实数，并保持其扩张语言的全部公式。 -/
theoremₛ sharp_ja_real_normal_measure_l {ω κ U A : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    (real : M.MemberSubset A ω) :
    let L := ja_model_l (ZFC.models_zf_l hZFC) A
    let b : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l hZFC) A hκ⟩
    let a : L.Domain := ⟨A, sharp_relative_em_real_in_l (ZFC.models_zf_l hZFC) hw real⟩
    ∃ e : L.Domain → L.Domain, Pe_d (M := L) (N := L) e ∧ M.mem κ (e b).val ∧
      (∀ x : L.Domain, M.mem x.val κ → e x = x) ∧ e a = a ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l e ρ) p := by
  obtain ⟨e, elem, moved, fixed, named, _, expanded⟩ :=
    sharp_ja_real_normal_measure_read_l hZFC hw wκ hκ measure real
  exact ⟨e, elem, moved, fixed, named, @expanded⟩

end YesMetaZFC.SetTheory.InnerModel
