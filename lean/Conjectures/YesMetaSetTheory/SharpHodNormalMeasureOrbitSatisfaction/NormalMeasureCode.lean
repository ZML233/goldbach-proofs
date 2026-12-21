import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.DiagonalOrbitSource
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CommonDomainCode
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeAgreement

/-! # 同一正规测度坍塌上的 HOD 临界序列实数

从原正规超幂构造共同 HOD 自嵌入与临界轨道。用共同序数上的 OD 子集比较恢复整个
HOD 的同一性。临界点为原测度基数，源与目标在同一轨道图及其像上读回公式。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

private theorem hod_member_full_collapse_eq_l {N : Structure.{v}}
    (ext : Extensional M) (wf : WellFounded M.mem) (i j : N.Domain → M.Domain)
    (fullI : ∀ q x, M.mem x (i q) ↔ ∃ r, N.mem r q ∧ i r = x)
    (fullJ : ∀ q x, M.mem x (j q) ↔ ∃ r, N.mem r q ∧ j r = x)
    (q : N.Domain) : i q = j q := by
  have agree : ∀ x : M.Domain, ∀ p : N.Domain, i p = x → i p = j p := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro p eq
      have pred (r : N.Domain) (rp : N.mem r p) : i r = j r := by
        have edge : M.mem (i r) (i p) := (fullI p (i r)).mpr ⟨r, rp, rfl⟩
        have smaller : M.mem (i r) x := Eq.mp (congrArg (M.mem (i r)) eq) edge
        exact ih (i r) smaller r rfl
      apply ext.eq_of_same_members
      intro y
      constructor
      · intro yp
        obtain ⟨r, rp, ry⟩ := (fullI p y).mp yp
        exact (fullJ p y).mpr ⟨r, rp, (pred r rp).symm.trans ry⟩
      · intro yp
        obtain ⟨r, rp, ry⟩ := (fullJ p y).mp yp
        exact (fullI p y).mpr ⟨r, rp, (pred r rp).trans ry⟩
  exact agree (i q) q rfl

/-- 原正规商与背景在共同序数上的 OD 子集一致时，同一测度产生临界轨道及两侧的实数读回。 -/
theorem sharp4HOD_normal_measure_code_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) (wf : WellFounded M.mem)
    (bounded : HodCountableOrdBound_d M)
    (agreeOrd :
      let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
      ∀ α : Q.Domain, Q.IsOrdinal α → ∀ β : M.Domain,
        Nu_collapse_value_d (ZFC.models_zf_l hZFC) measure.ultra α β →
        ∀ B : M.Domain, M.MemberSubset B β →
          (Od_d (M := M) B ↔
            ∃ A : Q.Domain, Od_d (M := Q) A ∧ Nu_collapse_value_d (ZFC.models_zf_l hZFC) measure.ultra A B)) :
    let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
    let W := ZFC.models_zf_l (nu_models_zfc_l hZFC measure.ultra)
    let HN := hod_model_l W
    ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain)
        (r : ((hod_model_l (ZFC.models_zf_l hZFC))).Domain → HN.Domain) (k : HN.Domain → ((hod_model_l (ZFC.models_zf_l hZFC))).Domain)
        (s : Nat → ((hod_model_l (ZFC.models_zf_l hZFC))).Domain) (α V X F G D : M.Domain),
      Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
      (∀ q x, M.mem x (i q) ↔ ∃ p, Q.mem p q ∧ i p = x) ∧
      (∀ q, Nu_collapse_value_d (ZFC.models_zf_l hZFC) measure.ultra q (i q)) ∧
      HodCommonDomain_d (ZFC.models_zf_l hZFC) W f i r k ∧ Pe_d (k ∘ r) ∧ Function.Injective (k ∘ r) ∧
      (∀ x : ((hod_model_l (ZFC.models_zf_l hZFC))).Domain, (k (r x)).val = i (f x.val)) ∧ M.mem κ (i (f κ)) ∧
      HodClosedRankRestriction_d (ZFC.models_zf_l hZFC) κ α V X F (i ∘ f) ∧ (s 0).val = κ ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω X ∧ (∀ n, M.mem (s n).val X) ∧
      HodCriticalOrbitCode_d (ZFC.models_zf_l hZFC) ω (k ∘ r) s G D ∧
      Q.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) (f G) (f ω) (f X) ∧
      (∀ n a, Num_d n a → Rd_entry_d a (r (s n)).val (f G)) ∧
      Q.IsOmega (f ω) ∧ i (f D) = D ∧
      HodCriticalInternalRead_d W (f ω) (f D) (r ∘ s) ∧
      HodCriticalCanonicalReal_d W (f ω) (f D) (r ∘ s) := by
  let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC measure.ultra)
  obtain ⟨V₀, rank₀⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hκ
  obtain ⟨i, f, elem, inj, full, cofinal, fixed, movedκ, diagonal, _⟩ :=
    nu_normal_collapsed_diagonal_read_l hZFC measure.ultra hw wκ hκ
      measure.nonprincipal measure.complete measure.normal rank₀
  obtain ⟨p, pValues, _, pFull⟩ := nu_collapse_class_l hZFC measure.ultra hw wκ measure.complete
  have values (q : Q.Domain) : Nu_collapse_value_d (ZFC.models_zf_l hZFC) measure.ultra q (i q) := by
    rw [hod_member_full_collapse_eq_l (N := Q) (ZFC.models_zf_l hZFC).1 wf i p full pFull q]
    exact pValues q
  have ordCover (a : M.Domain) (oa : M.IsOrdinal a) :
      ∃ b : Q.Domain, Q.IsOrdinal b ∧ i b = a := by
    obtain ⟨c, hc⟩ := cofinal a oa
    obtain ⟨b, _, eq⟩ := (full c a).mp hc
    have ob : M.IsOrdinal (i b) := by simpa only [eq] using oa
    exact ⟨b, (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP (ZFC.models_zf_l hZFC)) i inj full).mpr ob, eq⟩
  have agreement : HodOrdinalSubsetAgreement_d (M := Q) (N := M) i := by
    intro α oα B sub
    refine (agreeOrd α oα (i α) (values α) B sub).trans ⟨?_, ?_⟩
    · rintro ⟨A, odA, value⟩
      exact ⟨A, odA, nu_collapse_value_unique_l (ZFC.models_zf_l hZFC) measure.ultra (values A) value⟩
    · rintro ⟨A, odA, rfl⟩
      exact ⟨A, odA, values A⟩
  have equalHod := (hod_ordinal_subset_agreement_iff_l W (ZFC.models_zf_l hZFC) i inj full ordCover).mp agreement
  have moved : i (f κ) ≠ κ := by
    intro eq
    have loop : M.mem κ κ := Eq.mp (congrArg (M.mem κ) eq) movedκ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) κ loop
  have trace := hod_normal_diagonal_bounded_orbit_graph_l hZFC W hw wκ hκ measure
    f elem i inj full diagonal
  obtain ⟨α, V, X, F, r, k, s, G, D, restriction, common, hodElem, hodInj,
      graph, inside, source, originalFixed, originalNext, imageGraph, imageRows,
      imageOmega, realEq, targetRead, targetCanonical⟩ :=
    sharp4HOD_common_domain_code_l (ZFC.models_zf_l hZFC) W wf bounded f elem i inj full equalHod hw hκ moved trace
  have seed : (s 0).val = κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) (source.ordinal 0) hκ with eq | small | large
    · exact eq
    · have eq : (s 1).val = (s 0).val :=
        (originalNext 0).trans (fixed (s 0).val (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank₀ small))
      have grows := source.increasing 0 1 Nat.zero_lt_one
      rw [eq] at grows
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) _ grows).elim
    · exact (moved (originalFixed κ large)).elim
  exact ⟨i, f, r, k, s, α, V, X, F, G, D, elem, inj, full, values, common, hodElem, hodInj,
    HodCommonDomain_d.value_l (ZFC.models_zf_l hZFC) W common, movedκ, restriction, seed, graph, inside, source,
    imageGraph, imageRows, imageOmega, realEq, targetRead, targetCanonical⟩

end YesMetaZFC.SetTheory.InnerModel
