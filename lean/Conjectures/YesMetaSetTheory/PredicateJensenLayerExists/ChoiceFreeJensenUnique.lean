import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import Conjectures.YesMetaSetTheory.PredicateJensenLayerExists.ChoiceFreePredicateClosure

/-! # 谓词 Jensen 层的递归唯一性

从像集证书直接读出实际像，用谓词 rud 闭包的唯一性比较递归算子值，
由此应用基线中的递归唯一性。
-/

namespace YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 单值部分关系的像集证书给出精确像。 -/
theorem S1_binary.image_actual_l {n : Nat} (φ : S1_binary n) (ρ : Env M n)
    (X Y : M.Domain)
    (det : ∀ x, M.mem x X → ∀ y z, φ.schema.denote ρ x y → φ.schema.denote ρ x z → y = z)
    (image : φ.image.schema.denote ρ X Y) :
    ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ φ.schema.denote ρ x y := by
  rw [S1_binary.sat_l] at image
  simp only [UnarySchema.denote_iff, ClosedFormula.erase_of_open, S1_binary.image,
    Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, S1_binary.matrix_sat_l] at image
  change
    (∃ T, (∀ x, M.mem x X → ∃ y, M.mem y Y ∧ ∃ w, M.mem w T ∧
      φ.matrix_binary.toBinarySchema.denote (ρ.push x) y w) ∧
      (∀ y, M.mem y Y → ∃ x, M.mem x X ∧ ∃ w, M.mem w T ∧
        φ.matrix_binary.toBinarySchema.denote (ρ.push x) y w)) at image
  obtain ⟨_, to_image, from_image⟩ := image
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, w, _, hw⟩ := from_image y hy
    exact ⟨x, hx, (φ.sat_l ρ x y).mpr ⟨w, hw⟩⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz, w, _, hw⟩ := to_image x hx
    exact (det x hx z y ((φ.sat_l ρ x z).mpr ⟨w, hw⟩) hxy) ▸ hz

end YesMetaZFC.SetTheory.Definitional.Project

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem ja_unique_step_det_l (K : M.Models KPi)
    {A X Y Z : M.Domain} (hy : Ja_step_d A X Y) (hz : Ja_step_d A X Z) : Y = Z := by
  obtain ⟨S, hs, hy⟩ := hy
  obtain ⟨T, ht, hz⟩ := hz
  have same := Structure.SuccessorOf.eq (KPi.models_iff_l.mp K).1.1 hs ht
  subst T
  exact ra_closure_unique_choice_free_l K hy hz

private noncomputable def ja_unique_unary_s (k : Rd_sym) : S1_binary 1 := S1_binary.of_delta0 {
  code := closedₛ rd_graph_m k (.bound 1) (.bound 1) (.bound 1) .newest
  delta0 := deltaₛ rd_graph_delta_l .. }

private theorem ja_unique_unary_sat_l (K : M.Models KP) (k : Rd_sym) (ρ : Env M 1) (x y : M.Domain) :
    (ja_unique_unary_s k).schema.denote ρ x y ↔ Rd_fun_d k x x x y := by
  rw [ja_unique_unary_s, S1_binary.of_delta0_sat_l]
  exact readₛ rd_graph_sat_l K _ k _ _ _ _

private noncomputable def ja_unique_step_s : S1_binary 1 :=
  (S1_binary.of_delta0 {
    code := closedₛ KP.succ0_m .newest (.bound 1)
    delta0 := deltaₛ KP.succ0_delta_l .. }).comp ra_closure_s

private theorem ja_unique_step_sat_l (K : M.Models KP) (ρ : Env M 1) (X Y : M.Domain) :
    ja_unique_step_s.schema.denote ρ X Y ↔ Ja_step_d (ρ.bound 0) X Y := by
  rw [ja_unique_step_s, S1_binary.comp_sat_l K]
  apply exists_congr
  intro S
  rw [ra_closure_sat_l K.1, S1_binary.of_delta0_sat_l]
  exact and_congr (readₛ KP.succ0_sat_l K.1 _ _ _) Iff.rfl

private def ja_unique_env (A : M.Domain) : Env M 1 := ⟨fun _ => A, fun _ => A⟩

private noncomputable def ja_unique_op_s : S1_binary 1 :=
  (ja_unique_unary_s .range).comp (ja_unique_step_s.image.comp (ja_unique_unary_s .union))

private theorem ja_unique_op_read_l (K : M.Models KPi)
    (A F Y : M.Domain) (hy : ja_unique_op_s.schema.denote (ja_unique_env A) F Y) :
    ∃ R P, Rd_fun_d .range F F F R ∧
      (∀ t, M.mem t P ↔ ∃ x, M.mem x R ∧ Ja_step_d A x t) ∧
      Rd_fun_d .union P P P Y := by
  let hKP := (KPi.models_iff_l.mp K).1
  simp only [ja_unique_op_s, S1_binary.comp_sat_l hKP, ja_unique_unary_sat_l hKP] at hy
  obtain ⟨R, hr, P, hp, hy⟩ := hy
  have reads x y : ja_unique_step_s.schema.denote (ja_unique_env A) x y ↔ Ja_step_d A x y :=
    ja_unique_step_sat_l hKP (ja_unique_env A) x y
  have actual := ja_unique_step_s.image_actual_l (ja_unique_env A) R P
    (fun x _ y z hy hz => ja_unique_step_det_l K ((reads x y).mp hy) ((reads x z).mp hz)) hp
  exact ⟨R, P, hr, fun t => (actual t).trans
    (exists_congr (fun x => and_congr_right (fun _ => reads x t))), hy⟩

private theorem ja_unique_op_det_l (K : M.Models KPi) (A F V W : M.Domain)
    (hv : ja_unique_op_s.schema.denote (ja_unique_env A) F V)
    (hw : ja_unique_op_s.schema.denote (ja_unique_env A) F W) : V = W := by
  let hKP := (KPi.models_iff_l.mp K).1
  obtain ⟨R, P, hr, hp, hv⟩ := ja_unique_op_read_l K A F V hv
  obtain ⟨R', P', hr', hp', hw⟩ := ja_unique_op_read_l K A F W hw
  have er := rd_fun_unique_l hKP.1 hr hr'
  subst R'
  have ep := hKP.1.eq_of_same_members P P' (fun t => (hp t).trans (hp' t).symm)
  subst P'
  exact rd_fun_unique_l hKP.1 hv hw

/-- 两个谓词 Jensen 层证书在同一索引产生同一层。 -/
theorem ja_value_unique_choice_free_l (K : M.Models KPi)
    {A a X Y : M.Domain} (hx : Ja_value_d A a X) (hy : Ja_value_d A a Y) : X = Y := by
  let hKP := (KPi.models_iff_l.mp K).1
  change (rc_value_s ja_unique_op_s).schema.denote (ja_unique_env A) a X at hx
  change (rc_value_s ja_unique_op_s).schema.denote (ja_unique_env A) a Y at hy
  exact rc_value_unique_l K ja_unique_op_s (ja_unique_env A) (ja_unique_op_det_l K A)
    ((rc_value_sat_l hKP.1 ja_unique_op_s (ja_unique_env A) a X).mp hx)
    ((rc_value_sat_l hKP.1 ja_unique_op_s (ja_unique_env A) a Y).mp hy)

end YesMetaZFC.SetTheory.InnerModel

/-! # 谓词 Jensen 层存在性

在同一模块的唯一性证明之后追加。后继先构造 `X ∪ {X}` 的相对 rud 闭包。
递归算子收集前层的这种后继并取并集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem ja_unique_op_total_l (K : M.Models KPi) (A F : M.Domain) :
    ∃ Y, ja_unique_op_s.schema.denote (ja_unique_env A) F Y := by
  let hKP := (KPi.models_iff_l.mp K).1
  let ρ := ja_unique_env A
  obtain ⟨R, hR⟩ := rd_fun_exists_l hKP .range F F F
  have read (x y : M.Domain) : ja_unique_step_s.schema.denote ρ x y ↔ Ja_step_d A x y :=
    ja_unique_step_sat_l hKP ρ x y
  have stepTotal (x : M.Domain) (_ : M.mem x R) : ∃ y, ja_unique_step_s.schema.denote ρ x y := by
    obtain ⟨S, hS⟩ := KP.exists_successor hKP x
    obtain ⟨Y, hY⟩ := ra_closure_exists_choice_free_l K A S
    exact ⟨Y, (read x Y).mpr ⟨S, hS, hY⟩⟩
  have stepDet (x : M.Domain) (_ : M.mem x R) (y z : M.Domain)
      (hy : ja_unique_step_s.schema.denote ρ x y) (hz : ja_unique_step_s.schema.denote ρ x z) : y = z :=
    ja_unique_step_det_l K ((read x y).mp hy) ((read x z).mp hz)
  obtain ⟨P, hP⟩ := KP.s1_image_l hKP ja_unique_step_s ρ R stepTotal stepDet
  have hImage := (S1_binary.image_sat_l hKP ja_unique_step_s ρ R P stepTotal stepDet).mpr hP
  obtain ⟨Y, hY⟩ := rd_fun_exists_l hKP .union P P P
  exact ⟨Y, (S1_binary.comp_sat_l hKP (ja_unique_unary_s .range)
    (ja_unique_step_s.image.comp (ja_unique_unary_s .union)) ρ F Y).mpr
    ⟨R, (ja_unique_unary_sat_l hKP .range ρ F R).mpr hR,
      (S1_binary.comp_sat_l hKP ja_unique_step_s.image (ja_unique_unary_s .union) ρ R Y).mpr
      ⟨P, hImage, (ja_unique_unary_sat_l hKP .union ρ P Y).mpr hY⟩⟩⟩

/-- 所有内部索引都具有原 `Ja_value_d` 谓词刻画的 Jensen 层。 -/
theorem ja_value_exists_choice_free_l (K : M.Models KPi) (A a : M.Domain) :
    ∃ Y, Ja_value_d A a Y := by
  let hKP := (KPi.models_iff_l.mp K).1
  obtain ⟨Y, hY⟩ := rc_value_exists_choice_free_l K ja_unique_op_s (ja_unique_env A)
    (ja_unique_op_total_l K A) (ja_unique_op_det_l K A) a
  refine ⟨Y, ?_⟩
  change (rc_value_s ja_unique_op_s).schema.denote (ja_unique_env A) a Y
  exact (rc_value_sat_l hKP.1 ja_unique_op_s (ja_unique_env A) a Y).mpr hY

end YesMetaZFC.SetTheory.InnerModel
