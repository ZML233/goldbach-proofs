import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalReflectionCode

/-! # 同一正规对角的有限查询真值 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- S 恰好收集请求中的原生位，P 记录其中的正答案。每一条请求均可在原临界
轨道的任意有限移位上按全 L(ℝ) 真值读回。 -/
structure SharpLRDiagonalQueryPatch_d (ω : M.Domain)
    (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (requests : List (HodCriticalQuery × M.Domain)) (S P : M.Domain) : Prop where
  native : ∀ q b, (q, b) ∈ requests → HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b
  domain : ∀ b, M.mem b S ↔ ∃ q : HodCriticalQuery, (q, b) ∈ requests
  natural : M.MemberSubset S ω
  positive : M.MemberSubset P S
  read : ∀ q b, (q, b) ∈ requests → ∀ k,
    M.mem b P ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC)))
      (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0

private theorem sharp_lr_requested_bits_l (hKP : M.Models KP) (xs : List M.Domain) :
    ∃ S : M.Domain, ∀ b, M.mem b S ↔ b ∈ xs := by
  induction xs with
  | nil =>
    obtain ⟨S, empty⟩ := KP.exists_empty hKP
    exact ⟨S, fun b => ⟨fun h => (empty b h).elim, fun h => (List.not_mem_nil h).elim⟩⟩
  | cons x xs ih =>
    obtain ⟨T, tail⟩ := ih
    obtain ⟨S, insert⟩ := KP.exists_insert hKP T x
    exact ⟨S, fun b => by
      rw [insert b, tail b, List.mem_cons]
      exact or_comm⟩

/-- 从反射窗的局部实数分离出请求范围内的正答案，并保留请求域。 -/
theorem sharp_lr_query_patch_of_reflection_l {ω δ A F G η W Y E H D : M.Domain}
    (hw : M.IsOmega ω) {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    {r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (requests : List (HodCriticalQuery × M.Domain))
    (native : ∀ q b, (q, b) ∈ requests → HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b)
    (window : SharpLRDiagonalReflectedQueryCode_d hZFC (ω := ω)
      e s r (requests.map Prod.fst) δ A F G η W Y E H D) :
    ∃ S P, SharpLRDiagonalQueryPatch_d hZFC ω s r requests S P ∧
      ∀ b, M.mem b P ↔ M.mem b S ∧ M.mem b D := by
  obtain ⟨S, bits⟩ := sharp_lr_requested_bits_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) (requests.map Prod.snd)
  have domain (b : M.Domain) : M.mem b S ↔ ∃ q : HodCriticalQuery, (q, b) ∈ requests := by
    rw [bits b, List.mem_map]
    constructor
    · rintro ⟨⟨q, a⟩, row, eq⟩
      change a = b at eq
      subst a
      exact ⟨q, row⟩
    · rintro ⟨q, row⟩
      exact ⟨(q, b), row, rfl⟩
  obtainₛ P, answers := ⟪b ∈ S | b ∈ D⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  refine ⟨S, P, ⟨native, domain, ?_, fun b hb => ((answers b).mp hb).1, ?_⟩, answers⟩
  · intro b hb
    obtain ⟨q, row⟩ := (domain b).mp hb
    exact HodCriticalNativeCode_d.mem_l (ZFC.models_zf_l hZFC) hw (native q b row)
  · intro q b row k
    have hb := (domain b).mpr ⟨q, row⟩
    have hq : q ∈ requests.map Prod.fst := List.mem_map.mpr ⟨(q, b), row, rfl⟩
    exact (answers b).trans ((and_iff_right hb).trans (window.fullRead q hq b (native q b row) k))

/-- 若第二组请求包含第一组，则第一组的正答案正好是第二组在第一请求域上的限制。 -/
theorem SharpLRDiagonalQueryPatch_d.restrict_l {ω S T P Q : M.Domain}
    {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {earlier later : List (HodCriticalQuery × M.Domain)}
    (small : SharpLRDiagonalQueryPatch_d hZFC ω s r earlier S P)
    (large : SharpLRDiagonalQueryPatch_d hZFC ω s r later T Q)
    (incl : ∀ row, row ∈ earlier → row ∈ later) :
    ∀ b, M.mem b P ↔ M.mem b S ∧ M.mem b Q := by
  intro b
  constructor
  · intro hp
    have hs := small.positive b hp
    obtain ⟨q, row⟩ := (small.domain b).mp hs
    exact ⟨hs, (large.read q b (incl (q, b) row) 0).mpr ((small.read q b row 0).mp hp)⟩
  · rintro ⟨hs, hq⟩
    obtain ⟨q, row⟩ := (small.domain b).mp hs
    exact (small.read q b row 0).mpr ((large.read q b (incl (q, b) row) 0).mp hq)

/-- 在同一原对角与固定参数上，为两组请求构造一个共同反射窗。联合域和联合
正答案分别是两个旧集合的二元并，联合实数的读回限制到各旧请求域。 -/
theorem sharp_lr_diagonal_join_query_patches_l {ω κ U B δ V A F G S₁ P₁ S₂ P₂ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ a, (e a).val = d a.val) {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (source : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G)
    (inA : ∀ x, M.mem x B → M.mem x A)
    (fixed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val B → e x = x)
    (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (real : ∀ x, x ∈ r → M.mem x.val B)
    {first second : List (HodCriticalQuery × M.Domain)}
    (left : SharpLRDiagonalQueryPatch_d hZFC ω s r first S₁ P₁)
    (right : SharpLRDiagonalQueryPatch_d hZFC ω s r second S₂ P₂) :
    ∃ η W Y E H D S P,
      SharpLRDiagonalReflectedQueryCode_d hZFC (ω := ω)
        e s r ((first ++ second).map Prod.fst) δ A F G η W Y E H D ∧
      SharpLRDiagonalQueryPatch_d hZFC ω s r (first ++ second) S P ∧
      M.IsUnionOfTwo S S₁ S₂ ∧ M.IsUnionOfTwo P P₁ P₂ ∧
      (∀ b, M.mem b P ↔ M.mem b S ∧ M.mem b D) ∧
      (∀ b, M.mem b P₁ ↔ M.mem b S₁ ∧ M.mem b P) ∧
      (∀ b, M.mem b P₂ ↔ M.mem b S₂ ∧ M.mem b P) ∧
      (∀ b, M.mem b S₁ → M.mem b S₂ → (M.mem b P₁ ↔ M.mem b P₂)) := by
  have native (q : HodCriticalQuery) (b : M.Domain) (row : (q, b) ∈ first ++ second) :
      HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b :=
    (List.mem_append.mp row).elim (left.native q b) (right.native q b)
  obtain ⟨η, W, Y, E, H, D, window⟩ := sharp_lr_diagonal_reflected_query_code_l hZFC
    hw wκ measure wf d values elem same source inA fixed r real ((first ++ second).map Prod.fst)
  obtain ⟨S, P, joined, answers⟩ := sharp_lr_query_patch_of_reflection_l hZFC hw
    (first ++ second) native window
  have readLeft := SharpLRDiagonalQueryPatch_d.restrict_l hZFC left joined
    (fun _ row => List.mem_append_left _ row)
  have readRight := SharpLRDiagonalQueryPatch_d.restrict_l hZFC right joined
    (fun _ row => List.mem_append_right _ row)
  have domains : M.IsUnionOfTwo S S₁ S₂ := by
    intro b
    constructor
    · intro hb
      obtain ⟨q, hq⟩ := (joined.domain b).mp hb
      exact (List.mem_append.mp hq).elim
        (fun row => Or.inl ((left.domain b).mpr ⟨q, row⟩))
        (fun row => Or.inr ((right.domain b).mpr ⟨q, row⟩))
    · rintro (hb | hb)
      · obtain ⟨q, row⟩ := (left.domain b).mp hb
        exact (joined.domain b).mpr ⟨q, List.mem_append_left _ row⟩
      · obtain ⟨q, row⟩ := (right.domain b).mp hb
        exact (joined.domain b).mpr ⟨q, List.mem_append_right _ row⟩
  have positives : M.IsUnionOfTwo P P₁ P₂ := by
    intro b
    constructor
    · intro hp
      exact ((domains b).mp (joined.positive b hp)).elim
        (fun hl => Or.inl ((readLeft b).mpr ⟨hl, hp⟩))
        (fun hr => Or.inr ((readRight b).mpr ⟨hr, hp⟩))
    · intro hp
      exact hp.elim (fun hl => ((readLeft b).mp hl).2) (fun hr => ((readRight b).mp hr).2)
  refine ⟨η, W, Y, E, H, D, S, P, window, joined, domains, positives, answers,
    readLeft, readRight, ?_⟩
  intro b hl hr
  exact ((readLeft b).trans (and_iff_right hl)).trans
    ((readRight b).trans (and_iff_right hr)).symm

end YesMetaZFC.SetTheory.InnerModel.Relative
