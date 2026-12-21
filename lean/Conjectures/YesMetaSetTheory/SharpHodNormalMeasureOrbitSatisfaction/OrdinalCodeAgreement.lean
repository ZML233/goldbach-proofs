import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeImage
import YesMetaZFC.SetTheory.InnerModel.HOD.Presentation
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 共同序数的 OD 子集与整个 HOD 的比较

用共同的 OD 序数载体及规范位集传输遗传可定义对象的成员关系。以实际坍塌
图识别原对象，并从 HOD 的比较反推出同一个 OD 子集条件。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 对源的每个序数，在目标中有界的 OD 子集恰是源中 OD 子集的像。 -/
def HodOrdinalSubsetAgreement_d (e : M.Domain → N.Domain) : Prop :=
  ∀ α, M.IsOrdinal α → ∀ B, N.MemberSubset B (e α) →
    (Od_d (M := N) B ↔ ∃ A : M.Domain, Od_d (M := M) A ∧ e A = B)

variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

private theorem hod_ordinal_presentation_l {x : M.Domain} (hx : Hod_d x) :
    ∃ α C R T F, M.IsOrdinal α ∧ M.MemberSubset C α ∧
      M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R C ∧ Od_d C ∧ Od_d R ∧
      Fn0_d C T F ∧ Wc_graph_d C R F ∧ ∃ a, Rd_entry_d a x F := by
  obtainₛ A, empty := ⟪∅[M]⟫
  have ordinal := Structure.IsOrdinal.of_no_members empty
  obtain_dep ⟨α, C, R, T, F, oα, sub, bound, odC, odR, fn, graph, value⟩ :=
    hb_presentation_l Z (hb_of_hod_l Z A hx)
  have rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R C := by
    constructor
    · intro p hp
      obtain_dep ⟨a, b, _, _, pair⟩ := bound p hp
      exact ⟨a, b, pair⟩
    · rintro a b ⟨p, pair, hp⟩
      obtain_dep ⟨c, d, hc, hd, pair'⟩ := bound p hp
      obtain ⟨rfl, rfl⟩ := ((kp_pair_l (ZF.modelsKP Z))).injective pair' pair
      exact ⟨hc, hd⟩
  exact ⟨α, C, R, T, F, oα, sub, rel, (ob_ordinal_parameter_l Z ordinal).mp odC,
    (ob_ordinal_parameter_l Z ordinal).mp odR, fn, graph, value⟩

include Z in
private theorem hod_ordinal_collapse_l {α C R T F x : M.Domain}
    (ordinal : M.IsOrdinal α) (sub : M.MemberSubset C α) (odC : Od_d C) (odR : Od_d R)
    (fn : Fn0_d C T F) (graph : Wc_graph_d C R F) (value : ∃ a, Rd_entry_d a x F) :
    Hod_d x := by
  have identityFull (a y : M.Domain) : M.mem y a ↔ ∃ b, M.mem b a ∧ b = y :=
    ⟨fun h => ⟨y, h, rfl⟩, fun ⟨b, hb, eq⟩ => eq ▸ hb⟩
  have identityInj : Function.Injective (id : M.Domain → M.Domain) :=
    fun _ _ eq => eq
  obtain_dep ⟨y, hy, eq⟩ := collapse_hb_recover_l (M := M) (N := M) id
    identityInj identityFull Z Z (ob_of_od_l Z α odC) (ob_of_od_l Z α odR)
    (fun a ha => ob_ordinal_l Z α (ordinal.mem (sub a ha))) fn graph value
  have same : y = x := eq
  exact same ▸ (hb_ordinal_parameter_l Z ordinal).mp hy

include Z W inj full

/-- 源的 HOD 对象沿同一成员满嵌入保持。 -/
private theorem hod_ordinal_subset_agreement_image_l (agree : HodOrdinalSubsetAgreement_d e)
    {x : M.Domain} (hx : Hod_d x) : Hod_d (M := N) (e x) := by
  obtain_dep ⟨α, C, R, T, F, oα, sub, relR, odC, odR, fn, graph, value⟩ :=
    hod_ordinal_presentation_l Z hx
  obtainₛ P, product := ⟪α × α⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨η, G, square⟩ := oc_square_exists_l Z oα product
  obtain_dep ⟨B, odB, bSub, readR⟩ := hod_ordinal_relation_encode_l Z square odR
  have oα' := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full).mp oα
  have sub' := (image_subset_iff_l e inj full).mpr sub
  have odC' := (agree α oα (e C) sub').mpr ⟨C, odC, rfl⟩
  have odB' := (agree η square.2.2.1 (e B) ((image_subset_iff_l e inj full).mpr bSub)).mpr
    ⟨B, odB, rfl⟩
  obtain_dep ⟨S, odS, relS, readS⟩ := hod_ordinal_relation_decode_l W oα' odC' odB'
  have eq := hod_ordinal_relation_image_eq_l Z W e inj full
    (fun a ha => oα.mem (sub a ha)) relR relS
    (fun a b ha hb => readR a b (sub a ha) (sub b hb))
    (fun a b ha hb => (readS a b).trans ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩)
  have odR' : Od_d (M := N) (e R) := eq.symm ▸ odS
  have fn' := fn0_of_function_l (ZF.modelsKP W)
    (KP.kp_function_from_to_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full (fn0_function_l (ZF.modelsKP Z) fn))
  have graph' := image_collapse_graph_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1 graph
  obtain ⟨a, row⟩ := value
  have row' : Rd_entry_d (e a) (e x) (e F) :=
    (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1 a x F).mp row
  exact hod_ordinal_collapse_l W oα' sub' odC' odR' fn' graph' ⟨e a, row'⟩

/-- 从目标 HOD 对象的同一份呈现恢复有精确成员满像的源 HOD 对象。 -/
private theorem hod_ordinal_subset_agreement_recover_l (agree : HodOrdinalSubsetAgreement_d e)
    (ordCover : ∀ α : N.Domain, N.IsOrdinal α → ∃ β : M.Domain, M.IsOrdinal β ∧ e β = α)
    {x : N.Domain} (hx : Hod_d x) : ∃ y : M.Domain, Hod_d y ∧ e y = x := by
  obtain_dep ⟨α, C, R, T, F, oα, sub, relR, odC, odR, fn, graph, value⟩ :=
    hod_ordinal_presentation_l W hx
  obtain_dep ⟨α₀, oα₀, eqα⟩ := ordCover α oα
  subst α
  let α' := e α₀
  obtainₛ P, product := ⟪α' × α'⟫ using (kp_pair_l (ZF.modelsKP W))
  obtain_dep ⟨η, G, square⟩ := oc_square_exists_l W oα product
  obtain_dep ⟨B, odB, bSub, readR⟩ := hod_ordinal_relation_encode_l W square odR
  obtain_dep ⟨η₀, oη₀, eqη⟩ := ordCover η square.2.2.1
  subst η
  obtain_dep ⟨C₀, odC₀, eqC⟩ := (agree α₀ oα₀ C sub).mp odC
  subst C
  obtain_dep ⟨B₀, odB₀, eqB⟩ := (agree η₀ oη₀ B bSub).mp odB
  subst B
  have sub₀ := (image_subset_iff_l e inj full).mp sub
  obtain_dep ⟨S₀, odS₀, relS₀, readS₀⟩ := hod_ordinal_relation_decode_l Z oα₀ odC₀ odB₀
  have eq := hod_ordinal_relation_image_eq_l Z W e inj full
    (fun a ha => oα₀.mem (sub₀ a ha)) relS₀ relR
    (fun a b ha hb => (readS₀ a b).trans ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩)
    (fun a b ha hb => readR a b (sub a ha) (sub b hb))
  have targetGraph : Wc_graph_d (e C₀) (e S₀) F := eq.symm ▸ graph
  obtain_dep ⟨y, hy, same⟩ := collapse_hb_recover_l e inj full Z W
    (ob_of_od_l Z α₀ odC₀) (ob_of_od_l Z α₀ odS₀)
    (fun a ha => ob_ordinal_l Z α₀ (oα₀.mem (sub₀ a ha))) fn targetGraph value
  exact ⟨y, (hb_ordinal_parameter_l Z oα₀).mp hy, same⟩

/-- 在序数满射的成员满嵌入下，整个 HOD 的同一性等价于共同序数上的 OD 子集同一性。 -/
theorem hod_ordinal_subset_agreement_iff_l
    (ordCover : ∀ α : N.Domain, N.IsOrdinal α → ∃ β : M.Domain, M.IsOrdinal β ∧ e β = α) :
    HodOrdinalSubsetAgreement_d e ↔
      ∀ x : N.Domain, Hod_d (M := N) x ↔ ∃ y : M.Domain, Hod_d (M := M) y ∧ e y = x := by
  constructor
  · intro agree x
    refine ⟨hod_ordinal_subset_agreement_recover_l Z W e inj full agree ordCover, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hod_ordinal_subset_agreement_image_l Z W e inj full agree hy
  · intro same α oα B sub
    refine ⟨?_, ?_⟩
    · intro odB
      have oα' := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full).mp oα
      have hodB := hod_bounded_l (ZF.modelsKP W) oα'.transitive (fun _ ha => od_ordinal_l W (oα'.mem ha)) odB sub
      obtain ⟨A, hA, eq⟩ := (same B).mp hodB
      exact ⟨A, hod_od_l hA, eq⟩
    · rintro ⟨A, odA, rfl⟩
      have subA := (image_subset_iff_l e inj full).mp sub
      have hodA := hod_bounded_l (ZF.modelsKP Z) oα.transitive (fun _ ha => od_ordinal_l Z (oα.mem ha)) odA subA
      exact hod_od_l ((same (e A)).mpr ⟨A, hodA, rfl⟩)

end YesMetaZFC.SetTheory.InnerModel
