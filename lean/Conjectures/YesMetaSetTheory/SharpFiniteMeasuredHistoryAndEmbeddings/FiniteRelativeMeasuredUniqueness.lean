import YesMetaZFC.Model.SetTheory.EM.InitialSegment
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredReal

/-! # 同一正规测度的相对实数码唯一性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 子窗中一条实际 ω 长递增列提供每个内部有限元数的读码元组。 -/
theoremₛ Sharp_relative_real_d.window_l {ω c X B a H zero D W e : M.Domain}
    (code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D) (hw : M.IsOmega ω)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H) (empty : ∀ x, ¬ M.mem x zero)
    (inside : M.MemberSubset W H) (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω W)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e ω) : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a W zero D := by
  intro v
  refine (code v).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨q, n, l, F, r, i, hn, num, pair, form, all⟩
    exact ⟨q, n, l, F, r, i, hn, num, pair, form,
      fun s hs si => all s (hs.mono_target_l inside) si⟩
  · rintro ⟨q, n, l, F, r, i, hn, num, pair, form, all⟩
    obtain ⟨P, s, _, sub, _, fs, si⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
      (hw.transitive (ZF.modelsKP Z) n hn) enum inc
    have hs : Fn0_d n W s := (fn0_of_function_l (ZF.modelsKP Z) fs.1.1).mono_target_l sub
    have read := code.read_tuple_l Z hw ind form hn num pair empty (hs.mono_target_l inside) si
    exact ((code v).mp (read.mpr (all s hs si))).2

/-- 同一测度的交集给出共同的 ω 长窗口。两份实数逐位采用原来的公式编号和配对。 -/
theoremₛ sharp_relative_real_common_measure_l {ω κ U c X B a H L zero D E : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (largeH : M.mem H U) (largeL : M.mem L U) (empty : ∀ x, ¬ M.mem x zero)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H) (indL : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a L)
    (left : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H zero D)
    (right : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a L zero E) :
    ∃ W e, M.MemberSubset W H ∧ M.MemberSubset W L ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω W ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e ω ∧ Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a W zero D ∧
      Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a W zero E ∧ D = E := by
  obtainₛ A, spec := ⟪x ∈ H | x ∈ L⟫
  have large := FilterZF.inter_mem_d measure.ultra.1 largeH largeL spec
  obtain ⟨f, fn, fi⟩ := nm_large_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z ord measure.ultra measure.nonprincipal measure.complete large
  obtain ⟨W, e, _, sub, _, enum, inc⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.isOrdinal (ZF.modelsKP Z))
    (ord.transitive ω above) fn.1.1 fi
  have inH : M.MemberSubset W H := fun x hx => ((spec x).mp (sub x hx)).1
  have inL : M.MemberSubset W L := fun x hx => ((spec x).mp (sub x hx)).2
  have leftW := left.window_l Z hw indH empty inH enum.1.1 inc
  have rightW := right.window_l Z hw indL empty inL enum.1.1 inc
  exact ⟨W, e, inH, inL, enum, inc, leftW, rightW, Sharp_relative_real_d.unique_l Z leftW rightW⟩

include Z in
/-- 相同精确序数高度确定宏索引，再由层递归唯一性确定载体。 -/
private theorem sharp_relative_measured_level_eq_l {ω κ a α β X Y : M.Domain}
    (hw : M.IsOmega ω) (oα : M.IsOrdinal α) (oβ : M.IsOrdinal β)
    (left : Ja_value_d a α X) (right : Ja_value_d a β Y)
    (heightX : Ra_height_d κ X) (heightY : Ra_height_d κ Y) : α = β ∧ X = Y := by
  have αβ := ja_index_le_of_ordinals_l Z hw oα oβ left right fun x hx ox =>
    ((heightY x).mp ((heightX x).mpr ⟨hx, ox⟩)).1
  have βα := ja_index_le_of_ordinals_l Z hw oβ oα right left fun x hx ox =>
    ((heightX x).mp ((heightY x).mpr ⟨hx, ox⟩)).1
  have eq := Z.1.eq_of_same_members α β fun x => ⟨αβ x, βα x⟩
  subst β
  exact ⟨rfl, ja_value_unique_l (ZF.models_kpi_l Z) left right⟩

/-- 对齐实际宏索引、载体、隶属关系编码和空参数，再在共同窗口比较实数。 -/
theoremₛ sharp_relative_measured_code_eq_l
    {ω κ U a α β X Y c d R S B C H L D E : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (oα : M.IsOrdinal α) (oβ : M.IsOrdinal β) (levelX : Ja_value_d a α X) (levelY : Ja_value_d a β Y)
    (heightX : Ra_height_d κ X) (heightY : Ra_height_d κ Y)
    (srcX : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (srcY : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (emptyB : ∀ x, ¬ M.mem x B) (emptyC : ∀ x, ¬ M.mem x C)
    (largeH : M.mem H U) (largeL : M.mem L U)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H) (indL : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω d Y C a L)
    (left : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H B D) (right : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω d Y C a L C E) :
    α = β ∧ X = Y ∧ c = d ∧ R = S ∧ B = C ∧ D = E := by
  obtain ⟨indexEq, carrierEq⟩ := sharp_relative_measured_level_eq_l Z hw oα oβ levelX levelY heightX heightY
  subst β
  subst Y
  obtain ⟨codeEq, relationEq⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 srcX srcY
  subst d
  subst S
  have emptyEq := Z.1.eq_of_empty_l emptyB emptyC
  subst C
  obtain ⟨_, _, _, _, _, _, _, _, eq⟩ :=
    sharp_relative_real_common_measure_l Z hw ord above measure largeH largeL emptyB indH indL left right
  exact ⟨rfl, rfl, rfl, rfl, rfl, eq⟩

end YesMetaZFC.SetTheory.InnerModel
