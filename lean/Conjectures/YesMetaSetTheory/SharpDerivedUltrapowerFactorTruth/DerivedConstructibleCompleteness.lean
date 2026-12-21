import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.DerivedConstructibleFilter

/-! # 派生测度对 L 中函数的完备性和正规性

短交与退缩函数的性质均从原内部函数图的像读出。短交中的函数图属于 L，
其各行在背景测度中的大性由外部逐行给出。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}
variable {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain} {κ : (l_model_l (ZF.models_kpi_l Z)).Domain}

namespace SharpDerivedLMeasure_m

/-- (l_model_l (ZF.models_kpi_l Z)) 中集合图的有序对成员资格与背景模型相同。 -/
theoremₛ entry_background_l (x y F : (l_model_l (ZF.models_kpi_l Z)).Domain) :
    Rd_entry_d x y F ↔ Rd_entry_d x.val y.val F.val := by
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 3 := ⟨Fin.cases x (Fin.cases y (fun _ => F)), fun _ => F⟩
  exact (rd_entry0_sat_l (l_model_ext_l (ZF.models_kpi_l Z)) ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((l_model_delta_l (ZF.models_kpi_l Z) (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ρ) .newest (.bound 1) (.bound 2)))

/-- (l_model_l (ZF.models_kpi_l Z)) 中集合图的实际坐标仍属于 (l_model_l (ZF.models_kpi_l Z))。 -/
theoremₛ entry_coordinates_l {F : (l_model_l (ZF.models_kpi_l Z)).Domain} {x y : M.Domain}
    (entry : Rd_entry_d x y F.val) : L_d x ∧ L_d y := by
  obtain ⟨a, U, layer, inside⟩ := F.property
  have coordinates := rd_entry_transitive_l (jh_value_transitive_l (ZF.models_kpi_l Z) layer.2) inside entry
  exact ⟨⟨a, U, layer, coordinates.1⟩, ⟨a, U, layer, coordinates.2⟩⟩

theoremₛ function_image_l (d : SharpDerivedLMeasure_m Z j κ) {D B F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (fn : Fn0_d D B F) : Fn0_d (j D) (j B) (j F) := by
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 3 := ⟨Fin.cases D (Fin.cases B (fun _ => F)), fun _ => F⟩
  let φ : Formula 1 3 := fn0_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
  have read (η : Env (l_model_l (ZF.models_kpi_l Z)) 3) : Formula.satisfies η φ ↔ Fn0_d (η.bound 0) (η.bound 1) (η.bound 2) :=
    fn0_sat_l (l_model_ext_l (ZF.models_kpi_l Z)) _ .newest (.bound 1) (.bound 2)
  exact (read (image_env_l j ρ)).mp ((d.elementary φ closed ρ).mp ((read ρ).mpr fn))

theoremₛ entry_image_l (d : SharpDerivedLMeasure_m Z j κ) (x y F : (l_model_l (ZF.models_kpi_l Z)).Domain) :
    Rd_entry_d x y F ↔ Rd_entry_d (j x) (j y) (j F) := by
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 3 := ⟨Fin.cases x (Fin.cases y (fun _ => F)), fun _ => F⟩
  let φ : Formula 1 3 := rd_entry0_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  exact (rd_entry0_sat_l (l_model_ext_l (ZF.models_kpi_l Z)) ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((d.elementary φ closed ρ).trans
      (rd_entry0_sat_l (l_model_ext_l (ZF.models_kpi_l Z)) (image_env_l j ρ) .newest (.bound 1) (.bound 2)))

/-- 4.4(v)。长度小于临界点的 (l_model_l (ZF.models_kpi_l Z)) 内部序列的实际交仍然是大集。空序列的交是 κ。 -/
theoremₛ complete_internal_l (d : SharpDerivedLMeasure_m Z j κ) {a F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (low : (l_model_l (ZF.models_kpi_l Z)).mem a κ) (fn : Fn0_d a d.power F)
    (large : ∀ i B : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i B F → M.mem B.val d.measure) :
    ∃ A : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem A.val d.measure ∧
      ∀ x : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem x A ↔
        (l_model_l (ZF.models_kpi_l Z)).mem x κ ∧ ∀ i B : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i B F → (l_model_l (ZF.models_kpi_l Z)).mem x B := by
  let V := l_model_zf_l Z
  let env (f : (l_model_l (ZF.models_kpi_l Z)).Domain) : Env (l_model_l (ZF.models_kpi_l Z)) 1 := ⟨fun _ => f, fun _ => f⟩
  let ψ : UnarySchema 1 := ⟨closedₛ .forallE (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)))⟩
  have read (f x : (l_model_l (ZF.models_kpi_l Z)).Domain) :
      ψ.denote (env f) x ↔ ∀ i B : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i B f → (l_model_l (ZF.models_kpi_l Z)).mem x B := by
    simp only [ψ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l V.1] <;> rfl
  obtain ⟨A, hA⟩ := ZF.separation_exists_d V ψ (env F) κ
  have move := sharp_separation_image_l d.elementary ψ (env F) hA κ
  have ord : (l_model_l (ZF.models_kpi_l Z)).IsOrdinal κ := (l_ordinal_iff_l (ZF.models_kpi_l Z) κ).mpr d.critical_ordinal
  have fn' := d.function_image_l fn
  have hit : (l_model_l (ZF.models_kpi_l Z)).mem κ (j A) := by
    refine move.mpr ⟨d.critical_move, (read (j F) κ).mpr ?_⟩
    intro i B edge
    have hi := (fn'.bound_l edge).1
    rw [d.critical_fixed a low] at hi
    obtain ⟨C, _, row⟩ := fn.2.1 i hi
    have row' := (d.entry_image_l i C F).mp row
    rw [d.critical_fixed i (ord.transitive a low i hi)] at row'
    have eq := (fn0_function_l (ZF.modelsKP V) fn').1.2 i (j C) B row' edge
    rw [← eq]
    exact ((d.read C).mp (large i C row)).2
  exact ⟨A, (d.mem_iff_l (A := A) (fun x hx => ((hA x).mp hx).1)).mpr hit,
    fun x => (hA x).trans (and_congr_right fun _ => read F x)⟩

/-- 同一个短交在背景模型的全部元素及实际函数坐标上成立。 -/
theoremₛ complete_background_l (d : SharpDerivedLMeasure_m Z j κ) {a F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (low : (l_model_l (ZF.models_kpi_l Z)).mem a κ) (fn : Fn0_d a d.power F)
    (large : ∀ i B : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i B F → M.mem B.val d.measure) :
    ∃ A : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem A.val d.measure ∧ ∀ x : M.Domain,
      M.mem x A.val ↔ M.mem x κ.val ∧
        ∀ i B : M.Domain, Rd_entry_d i B F.val → M.mem x B := by
  obtain ⟨A, hA, cut⟩ := d.complete_internal_l low fn large
  refine ⟨A, hA, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let x₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) A.property hx⟩
    have h := (cut x₀).mp hx
    refine ⟨h.1, fun i B edge => ?_⟩
    have coordinates := entry_coordinates_l (Z := Z) (F := F) edge
    let i₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨i, coordinates.1⟩
    let B₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨B, coordinates.2⟩
    exact h.2 i₀ B₀ ((entry_background_l (Z := Z) i₀ B₀ F).mpr edge)
  · intro hx
    let x₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) κ.property hx.1⟩
    exact (cut x₀).mpr ⟨hx.1,
      fun i B edge => hx.2 i.val B.val ((entry_background_l (Z := Z) i B F).mp edge)⟩

/-- (l_model_l (ZF.models_kpi_l Z)) 中短序列有一个实际共同成员。 -/
theoremₛ meet_internal_l (d : SharpDerivedLMeasure_m Z j κ) {a F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (low : (l_model_l (ZF.models_kpi_l Z)).mem a κ) (fn : Fn0_d a d.power F)
    (large : ∀ i B : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i B F → M.mem B.val d.measure) :
    ∃ x : M.Domain, M.mem x κ.val ∧
      ∀ i B : M.Domain, Rd_entry_d i B F.val → M.mem x B := by
  obtain ⟨A, hA, cut⟩ := d.complete_background_l low fn large
  obtain ⟨x, hx⟩ := d.ultra_l.proper A.val hA
  exact ⟨x, (cut x).mp hx⟩

/-- (l_model_l (ZF.models_kpi_l Z)) 中在大集上退缩的函数有大纤维。目标图在 κ 处的值严格低于 κ，
故原嵌入固定该值，纤维沿同一分离方程读回。 -/
theoremₛ normal_internal_l (d : SharpDerivedLMeasure_m Z j κ) {A F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (large : M.mem A.val d.measure) (fn : Fn0_d A κ F)
    (regressive : ∀ i y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i y F → (l_model_l (ZF.models_kpi_l Z)).mem y i) :
    ∃ y : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem y κ ∧ ∃ B : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem B.val d.measure ∧
      ∀ x : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem x B ↔ (l_model_l (ZF.models_kpi_l Z)).mem x A ∧ Rd_entry_d x y F := by
  let V := l_model_zf_l Z
  let env (f : (l_model_l (ZF.models_kpi_l Z)).Domain) : Env (l_model_l (ZF.models_kpi_l Z)) 1 := ⟨fun _ => f, fun _ => f⟩
  let φ : Formula 1 1 := .forallE (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 1))))
  have closed : φ.FreeClosed := ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, ⟨rfl, rfl⟩⟩
  have read (f : (l_model_l (ZF.models_kpi_l Z)).Domain) :
      Formula.satisfies (env f) φ ↔ ∀ i y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i y f → (l_model_l (ZF.models_kpi_l Z)).mem y i := by
    simp only [φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l V.1] <;> rfl
  have image := (read (j F)).mp ((d.elementary φ closed (env F)).mp ((read F).mpr regressive))
  obtain ⟨y, _, row⟩ := (d.function_image_l fn).2.1 κ ((d.read A).mp large).2
  have low := image κ y row
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 2 := ⟨Fin.cases F (fun _ => y), fun _ => F⟩
  let ψ : UnarySchema 2 := ⟨closedₛ rd_entry0_m .newest (.bound 2) (.bound 1)⟩
  have fibre (η : Env (l_model_l (ZF.models_kpi_l Z)) 2) (x : (l_model_l (ZF.models_kpi_l Z)).Domain) :
      ψ.denote η x ↔ Rd_entry_d x (η.bound 1) (η.bound 0) :=
    (UnarySchema.denote_iff ψ η x).trans (rd_entry0_sat_l V.1 _ .newest (.bound 2) (.bound 1))
  obtain ⟨B, hB⟩ := ZF.separation_exists_d V ψ ρ A
  have move := sharp_separation_image_l d.elementary ψ ρ hB κ
  have imageRow : Rd_entry_d κ (j y) (j F) := by
    rw [d.critical_fixed y low]
    exact row
  have hit := move.mpr ⟨((d.read A).mp large).2, (fibre (image_env_l j ρ) κ).mpr imageRow⟩
  have sub := (d.power_spec A).mp ((d.read A).mp large).1
  exact ⟨y, low, B, (d.mem_iff_l (A := B) (fun x hx => sub x ((hB x).mp hx).1)).mpr hit,
    fun x => (hB x).trans (and_congr_right fun _ => fibre ρ x)⟩

/-- 退缩函数的大纤维也按背景模型的全部元素读取。 -/
theoremₛ normal_background_l (d : SharpDerivedLMeasure_m Z j κ) {A F : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (large : M.mem A.val d.measure) (fn : Fn0_d A κ F)
    (regressive : ∀ i y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i y F → (l_model_l (ZF.models_kpi_l Z)).mem y i) :
    ∃ y : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem y κ ∧ ∃ B : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem B.val d.measure ∧
      ∀ x : M.Domain, M.mem x B.val ↔ M.mem x A.val ∧ Rd_entry_d x y.val F.val := by
  obtain ⟨y, low, B, hB, cut⟩ := d.normal_internal_l large fn regressive
  refine ⟨y, low, B, hB, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let x₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) B.property hx⟩
    have h := (cut x₀).mp hx
    exact ⟨h.1, (entry_background_l (Z := Z) x₀ y F).mp h.2⟩
  · intro hx
    let x₀ : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) A.property hx.1⟩
    exact (cut x₀).mpr ⟨hx.1, (entry_background_l (Z := Z) x₀ y F).mpr hx.2⟩

end SharpDerivedLMeasure_m
end YesMetaZFC.SetTheory.InnerModel
