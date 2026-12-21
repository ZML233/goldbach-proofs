import YesMetaZFC.SetTheory.InnerModel.OD.Relations
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate

/-! # 序数关系的序数子集编码

用同一个规范序数方块编码和解码序数关系。可定义性只使用边长及原关系或原子集，
方块的编号图提供实际值域和逐对读回。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原序数关系在指定方块上有同一个可定义的序数位集。 -/
theorem hod_ordinal_relation_encode_l {α P η F R : M.Domain}
    (square : Oc_square_d α P η F) (odR : Od_d R) :
    ∃ B, Od_d B ∧ M.MemberSubset B η ∧
      ∀ a b, M.mem a α → M.mem b α →
        (Rd_entry_d a b R ↔ ∃ c, M.mem c B ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c) := by
  let ρ : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 3))
      (oc_pair_m (𝒞 := kpair_convention_l) (.bound 1) .newest (.bound 2)))) }
  have sat (c : M.Domain) : φ.denote ρ c ↔
      ∃ a b, Rd_entry_d a b R ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, oc_pair_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1]
    rfl
  have oη : M.IsOrdinal η := square.2.2.1
  obtain_dep ⟨B, odB, rows⟩ := oa_separation_l Z false α φ ρ
    (fun _ => oa_bracket_l.mpr (ob_of_od_l Z α odR))
    (X := η) (oa_bracket_l.mpr (ob_ordinal_l Z α oη))
  have read (c : M.Domain) : M.mem c B ↔ M.mem c η ∧
      ∃ a b, Rd_entry_d a b R ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c :=
    (rows c).trans (and_congr_right fun _ => sat c)
  refine ⟨B, (ob_ordinal_parameter_l Z square.1).mp (oa_bracket_l.mp odB),
    fun c hc => ((read c).mp hc).1, fun a b ha hb => ?_⟩
  constructor
  · intro edge
    obtain_dep ⟨p, hp, pair⟩ := square.2.1.2 a ha b hb
    obtain_dep ⟨c, hc, pc⟩ := square.2.2.2.1.2.1 p hp
    have code := ((square.codes_l Z a b c).mpr ⟨p, hp, pair, pc⟩).1
    exact ⟨c, (read c).mpr ⟨hc, a, b, edge, code⟩, code⟩
  · rintro ⟨c, hc, code⟩
    obtain_dep ⟨_, x, y, xy, xyCode⟩ := (read c).mp hc
    obtain ⟨xa, yb⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z xyCode code
    simpa only [xa, yb] using xy

/-- 序数位集在指定可定义载体上恢复可定义关系，逐边保持原规范配对。 -/
theorem hod_ordinal_relation_decode_l {α C B : M.Domain} (oα : M.IsOrdinal α)
    (odC : Od_d C) (odB : Od_d B) :
    ∃ R, Od_d R ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R C ∧
      ∀ a b, Rd_entry_d a b R ↔ M.mem a C ∧ M.mem b C ∧
        ∃ c, M.mem c B ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c := by
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  let φ : BinarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (oc_pair_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest) }
  have sat (a b : M.Domain) : φ.denote ρ a b ↔ ∃ c, M.mem c B ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, oc_pair_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1]
    rfl
  obtain_dep ⟨R, odR, rel, rows⟩ := ob_relation_l Z α φ ρ
    (fun _ => ob_of_od_l Z α odB) (ob_of_od_l Z α odC)
  exact ⟨R, (ob_ordinal_parameter_l Z oα).mp odR, rel, fun a b =>
    (rows a b).trans (and_congr_right fun _ => and_congr_right fun _ => sat a b)⟩

end YesMetaZFC.SetTheory.InnerModel
